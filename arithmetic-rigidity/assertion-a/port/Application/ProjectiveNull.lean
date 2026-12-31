module

public import Application.PairTarget
public import Reusable.Analysis.IncidenceDef
import Reusable.MeasureTheory.DiffuseFiber
import Reusable.Analysis.ClosedIncidence
import Reusable.Analysis.ProjectiveIncidence
import Application.AngularSingleton

/-!
# Kernel and singleton exceptions in the joint projective limit

All statements use only the observed joint law of the base and the
projective inputs. Unit vectors are arbitrary lifts. No conditional
convergence or choice of a measurable kernel vector is used.
-/

public section

open MeasureTheory EuclideanGeometry Metric Set

namespace PriceEntropy

variable {K T Ω : Type*} [RCLike K]
  [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {P : Measure Ω} {μ : Measure T} {t : Ω → T}
  {z z' w w' : Ω → sphere (0 : EuclideanSpace K (Fin 2)) 1}
  {L : T → Matrix (Fin 2) (Fin 2) K}

omit [MetricSpace T] [BorelSpace T] in
/-- Projection to both input marginals preserves their independence of
the base. The two inputs themselves need not be independent. -/
theorem uniform_pair_projections
    (ht : Measurable t) (hz : Measurable z) (hz' : Measurable z')
    (hlaw : P.map (fun x => (t x, H (z x), H (z' x))) = μ.prod Π₂) :
    P.map (fun x => (t x, H (z x))) = μ.prod σ ∧
    P.map (fun x => (t x, H (z' x))) = μ.prod σ := by
  have hm : Measurable (fun x => (t x, H (z x), H (z' x))) := ht.prodMk (((H).continuous.measurable.comp hz).prodMk
    ((H).continuous.measurable.comp hz'))
  have aux {f : Z × Z → Z} (hf : Measurable f) (he : (uniformDirectionPair K).map f =
      uniformDirections K) :
      P.map (fun x => (t x, f (H (z x), H (z' x)))) = μ.prod σ := by
    have hmap : (Π₂).map f = σ := by
      rw [← he, ProbabilityMeasure.toMeasure_map]
    rw [← hmap, ← Measure.map_id (μ := μ), Measure.map_prod_map _ _ measurable_id hf,
      ← hlaw, Measure.map_map (measurable_id.prodMap hf) hm]
    rfl
  exact ⟨aux measurable_fst (map_fst_uniformDirectionPair K),
    aux measurable_snd (map_snd_uniformDirectionPair K)⟩

/-- For any moving nonzero matrix, the exceptional input line has mass zero. -/
theorem ae_avoid_projective_kernel (hL : Continuous L) (ht : Measurable t)
    (hz : Measurable z) (hlaw : P.map (fun x => (t x, H (z x))) = μ.prod σ) :
    ∀ᵐ x ∂P, L (t x) ≠ 0 → (L (t x)).toEuclideanLin (z x).val ≠ 0 := by
  let := nullSingletonClass_uniformDirections K
  let C : Set (T × X) := {p | (L p.1).toEuclideanLin p.2.val = 0}
  have hc : IsClosed C := by
    have hv : Continuous (fun p : T × X => p.2.val.ofLp) :=
      continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_snd.subtype_val
    have hh := (hL.comp (continuous_fst (Y := X))).matrix_mulVec hv
    have hv' : Continuous (fun p : T × X => (L p.1).toEuclideanLin p.2.val) :=
      (PiLp.continuous_toLp 2 _).comp hh
    exact isClosed_eq hv' continuous_const
  exact ae_notMem_of_map_prod_subsingleton (w := z) (H).continuous
    (ht.prodMk ((H).continuous.measurable.comp hz)) hlaw
    (isOpen_ne_fun hL (continuous_const (y := 0))).measurableSet hc
    (fun a ha b c hb hc' => Subtype.ext (hopfCoords_eq_of_ker ha
      (mem_sphere_zero_iff_norm.mp b.2) (mem_sphere_zero_iff_norm.mp c.2) hb hc'))

/-- On the invertible part, each specified output has zero probability.
The null set can depend on the output. -/
theorem ae_avoid_projective_atom (hL : Continuous L) (ht : Measurable t)
    (hz : Measurable z) (hlaw : P.map (fun x => (t x, H (z x))) = μ.prod σ)
    (hi : ∀ᵐ x ∂P, projectiveIncidence (L (t x)) (z x).val (w x).val)
    (b : Z) :
    ∀ᵐ x ∂P, (L (t x)).det ≠ 0 → H (w x) ≠ b := by
  let := nullSingletonClass_uniformDirections K
  let C : Set (T × (X × X)) := {p |
    projectiveIncidence (L p.1) p.2.1.val p.2.2.val ∧ H p.2.2 = b}
  have hc : IsClosed C :=
    (isClosed_projectiveIncidence (hL.comp continuous_fst)
      continuous_snd.fst.subtype_val continuous_snd.snd.subtype_val).inter
      (isClosed_eq ((H).continuous.comp continuous_snd.snd) continuous_const)
  have h := ae_notMem_of_map_prod_subsingleton (P := P)
    (t := t) (w := fun x => (z x, w x)) (f := fun p : X × X => H p.1)
    ((H).continuous.comp continuous_fst)
    (ht.prodMk ((H).continuous.measurable.comp hz)) hlaw
    (isOpen_ne_fun hL.matrix_det (continuous_const (y := 0))).measurableSet hc
    (fun a ha c d hc' hd' => Subtype.ext (hopfCoords_eq_of_det_ne_zero_of_hopfCoords ha
      (mem_sphere_zero_iff_norm.mp c.1.2) (mem_sphere_zero_iff_norm.mp d.1.2)
      (mem_sphere_zero_iff_norm.mp c.2.2) (mem_sphere_zero_iff_norm.mp d.2.2)
      hc'.1 hd'.1 (congrArg Subtype.val (hc'.2.trans hd'.2.symm))))
  filter_upwards [h,hi] with x hx hi'
  exact fun ha he => hx ha ⟨hi',he⟩

end PriceEntropy

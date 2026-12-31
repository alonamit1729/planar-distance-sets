module

public import Application.OffsetBoundary
public import Application.ProjectiveNull
import Application.AngularSingleton
import Reusable.Analysis.ClosedIncidence
import Reusable.MeasureTheory.DiffuseFiber
import Reusable.MeasureTheory.ProductEvent

/-!
# No loss at the point boundary of a joint limit in §3.4

The projective input has a continuous distribution independent of
the point and the matrix. A compact witness gives a null exceptional
locus without choosing an exceptional direction measurably. On the
complement, either offset detects point escape. The two offset norms
are independent under the unconditional law.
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
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {P : Measure Ω} {μ : Measure T} {t : Ω → T}
  {z z' w w' : Ω → sphere (0 : EuclideanSpace K (Fin 2)) 1}
  {L : T → Matrix (Fin 2) (Fin 2) K}
  {D : T → EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)}
  {q q' : Ω → ℝ}

/-- For an invertible matrix almost surely, the rescaled offset attains
its boundary precisely when the rescaled point attains its boundary. -/
theorem ae_offset_escape_iff (hL : Continuous L) (hD : Continuous D)
    (ht : Measurable t) (hz : Measurable z)
    (hlaw : P.map (fun x => (t x, H (z x))) = μ.prod σ)
    (hd : ∀ᵐ x ∂P, (L (t x)).det ≠ 0)
    (hi : ∀ᵐ x ∂P, projectiveIncidence (L (t x)) (z x).val (w x).val)
    (ho : ∀ᵐ x ∂P, offsetIncidence (D (t x)) (w x).val (q x)) :
    ∀ᵐ x ∂P, ‖D (t x)‖ = 1 ↔ q x = 1 := by
  have := nullSingletonClass_uniformDirections K
  let G : Set T := {a | (L a).det ≠ 0 ∧ ‖D a‖ = 1}
  have hg : MeasurableSet G :=
    (isOpen_ne_fun hL.matrix_det (continuous_const (y := 0))).measurableSet.inter
      (isClosed_eq hD.norm (continuous_const (y := 1))).measurableSet
  let C : Set (T × X × X) := {p | projectiveIncidence (L p.1) p.2.1.val p.2.2.val ∧
    offsetIncidence (D p.1) p.2.2.val 0}
  have hc : IsClosed C :=
    (isClosed_projectiveIncidence (hL.comp continuous_fst) continuous_snd.fst.subtype_val
      continuous_snd.snd.subtype_val).inter
    (isClosed_offsetIncidence (hD.comp continuous_fst) continuous_snd.snd.subtype_val
      continuous_const)
  have hn := ae_notMem_of_map_prod_subsingleton
    (w := fun x => (z x, w x)) ((H).continuous.comp (continuous_fst (Y := X)))
    (ht.prodMk ((H).continuous.measurable.comp hz)) hlaw hg hc
    (fun _ ha b c hb hc' => Subtype.ext (hopfCoords_eq_of_boundary ha.1 ha.2
      (mem_sphere_zero_iff_norm.mp b.1.2) (mem_sphere_zero_iff_norm.mp c.1.2)
      (mem_sphere_zero_iff_norm.mp b.2.2) (mem_sphere_zero_iff_norm.mp c.2.2)
      hb.1 hc'.1 hb.2 hc'.2 zero_ne_one zero_ne_one))
  filter_upwards [hd,hi,ho,hn] with x hdet hinc hoff havoid
  refine ⟨fun hnorm => ?_,hoff.eq_one_imp⟩
  by_contra hq
  apply havoid ⟨hdet,hnorm⟩
  refine ⟨hinc,?_⟩
  rw [offsetIncidence,hnorm,sub_self,mul_zero] at hoff
  change offsetIncidence (D (t x)) (w x).val 0
  rw [offsetIncidence, zero_mul, (mul_eq_zero.mp hoff).resolve_left (sub_ne_zero.mpr (Ne.symm hq)),
    mul_zero]

/-- No escape in a joint limit after excluding singular matrices.
Any positive mass away from the point boundary suffices. We do not need
bounds on the rescalings, nor a product law for the input pair. -/
theorem ae_no_point_escape {ν : Measure ℝ} [SFinite ν]
    (hL : Continuous L) (hD : Continuous D)
    (ht : Measurable t) (hz : Measurable z) (hz' : Measurable z')
    (hlaw : P.map (fun x => (t x, H (z x), H (z' x))) = μ.prod Π₂)
    (hd : ∀ᵐ x ∂P, (L (t x)).det ≠ 0)
    (hi : ∀ᵐ x ∂P, projectiveIncidence (L (t x)) (z x).val (w x).val)
    (hi' : ∀ᵐ x ∂P, projectiveIncidence (L (t x)) (z' x).val (w' x).val)
    (ho : ∀ᵐ x ∂P, offsetIncidence (D (t x)) (w x).val (q x))
    (ho' : ∀ᵐ x ∂P, offsetIncidence (D (t x)) (w' x).val (q' x))
    (hq : Measurable q) (hq' : Measurable q')
    (hpair : P.map (fun x => (q x, q' x)) = ν.prod ν)
    (hp : P {x | ‖D (t x)‖ ≠ 1} ≠ 0) :
    ∀ᵐ x ∂P, ‖D (t x)‖ ≠ 1 := by
  obtain ⟨hl,hr⟩ := uniform_pair_projections ht hz hz' hlaw
  have ha := ae_offset_escape_iff hL hD ht hz hl hd hi ho
  have hb := ae_offset_escape_iff hL hD ht hz' hr hd hi' ho'
  exact ae_of_map_prod_event (hq.prodMk hq') hpair
    (measurableSet_singleton (1 : ℝ)).compl (measurableSet_singleton (1 : ℝ)).compl hp
    (ha.mono fun _ h => not_congr h) (hb.mono fun _ h => not_congr h)

end PriceEntropy

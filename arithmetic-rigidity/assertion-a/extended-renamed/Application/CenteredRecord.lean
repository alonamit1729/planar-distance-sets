module

public import Application.LiftedObservations
public import Reusable.Analysis.IncidenceDef
import Mathlib.Tactic.Ring

/-!
# The actual normalized representatives and their first moments

The projective graph is closed even for singular limiting matrices.
The moment identity is transported by weak convergence without
a constant label set or convergence of individual matrices.
-/

@[expose] public section

open MeasureTheory EuclideanGeometry Metric Set Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "Y" => V × V
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι}

/-- The left-normalized lift, common to all point matrices in the block. -/
noncomputable def Normalization.rep (N : P.Normalization) (i : ι) : X :=
  ⟨directionImage N.A (P.u i), mem_sphere_zero_iff_norm.mpr (N.unit i)⟩

/-- The inverse change of direction can be recorded at any scalar scale. -/
theorem Route.inverse_incidence (R : P.Route) (N : P.Normalization)
    (y : Y) (i : ι) (c : K) :
    projectiveIncidence (c • (N.A * (R.B y)⁻¹)) (R.rep y i).val (N.rep i).val := by
  have he : (N.rep i).val =
      directionImage (N.A * (R.B y)⁻¹) (R.rep y i).val :=
    (directionImage_comp_inv ((R.valid y).determinant.trans_ne one_ne_zero)
      N.A (P.ref.unit i)).symm
  rw [he]
  unfold projectiveIncidence
  rw [map_smul, LinearMap.smul_apply]
  simp only [directionImage, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar tests of the common output's mean vanish for the original point
measure, including zero posterior weights. -/
theorem Normalization.center_test (N : P.Normalization) (F : E →L[ℝ] ℝ) :
    (∫ y, ∑ i, P.p y i * F (H (N.rep i)).val ∂(P.pointLaw : Measure Y)) = 0 := by
  let u (i : ι) := (H (N.rep i)).val
  have hint (i : ι) : Integrable (fun y => P.f y * P.p y i) := by
    refine P.int.mono' (P.int.aemeasurable.mul
      (P.meas.eval (a := i)).aemeasurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (P.pos y).le (P.nonneg y i))]
    exact mul_le_of_le_one_right (P.pos y).le
      ((Finset.single_le_sum (fun k _ => P.nonneg y k) (Finset.mem_univ i)).trans_eq (P.prob y))
  have hc : (∑ i, (∫ y, P.f y * P.p y i) • u i) = 0 := N.centered
  change (∫ y, ∑ i, P.p y i * F (u i) ∂volume.withDensity (fun y => ENNReal.ofReal (P.f y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ P.int.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.pos _).le, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hint i).mul_const _)]
  simp only [integral_mul_const]
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg F hc

local notation "Obs" => X × X × Set.Icc (0:ℝ) 1

variable {T J : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  {l : Filter J} [l.NeBot] {κ : J → Type*} [∀ n, Fintype (κ n)]
  {Q : ∀ n, BlockLaw K (κ n)}

/-- Weak convergence passes the exact zero mean to the output direction law. -/
theorem Normalization.center_limit
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization) {t : J → Y → T}
    {a : J → FiniteMeasure (T × Obs)} {ρ : FiniteMeasure (T × Obs)}
    (ha : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p ((r n).singleData (N n) (t n)))
    (hρ : Tendsto a l (𝓝 ρ)) :
    (∫ u : Z, u.val ∂(ρ : Measure (T × Obs)).map (fun x => H x.2.2.1)) = 0 := by
  let g : T × Obs → Z := fun x => H x.2.2.1
  have hg : Continuous g := (H).continuous.comp continuous_snd.snd.fst
  let ν := (ρ : Measure (T × Obs)).map g
  let v := ∫ u : Z, u.val ∂ν
  let F := innerSL ℝ v
  have hint : Integrable (fun u : Z => u.val) ν :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun u => F u.val, F.continuous.comp continuous_subtype_val⟩
  let b : BoundedContinuousFunction (T × Obs) ℝ := f.compContinuous ⟨g,hg⟩
  have he (n : J) : (∫ x, b x ∂(a n : Measure (T × Obs))) = 0 :=
    ((ha n).integral b).trans ((N n).center_test F)
  have hz := tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ b)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))
  have hv : (∫ u : Z, F u.val ∂ν) = 0 := by
    unfold ν
    erw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact hz
  rw [F.integral_comp_comm hint] at hv
  exact (inner_self_eq_zero (𝕜 := ℝ) (x := v)).mp hv

end PriceEntropy.BlockLaw

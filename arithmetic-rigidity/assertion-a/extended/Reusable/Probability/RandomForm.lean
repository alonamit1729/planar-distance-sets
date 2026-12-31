module

public import Reusable.LinearAlgebra.Matrix.ProjectiveForm
public import Reusable.Probability.RankOneMoment
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Deterministic positive definite forms from second moments

Combines the measurable rank-one moment theorem with projective separation.
The measure on representatives is allowed to be any nonzero s-finite measure
of full support. No upper bound on the condition numbers is required.
-/

public section

open MeasureTheory Matrix RCLike
open scoped ComplexOrder ENNReal

namespace ProbabilityTheory

variable {K n U Ω : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
  [Fintype n] [DecidableEq n] [Nonempty n] [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U]
  [SecondCountableTopology U]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace Ω] {μ : Measure U} [μ.IsOpenPosMeasure]
  [NeZero μ] [SFinite μ] {P : Measure Ω} [NeZero P] [SFinite P]

/-- A random positive definite matrix of fixed nonzero determinant is almost
surely constant if inverse powers of the form have a rank-one second moment
kernel almost everywhere on pairs of directions. Only the scalar quadratic
evaluations need be continuous, so no global continuous section is required. -/
theorem ae_constant_matrix_of_rank_one_moment {H : Ω → Matrix n n K} (hm : Measurable H)
    {δ : K} (hδ : δ ≠ 0) (hh : ∀ᵐ ω ∂P, (H ω).PosDef ∧ (H ω).det = δ)
    {d : U → n → K}
    (hd : ∀ A : Matrix n n K, Continuous fun u => re (star (d u) ⬝ᵥ (A *ᵥ d u)))
    (hne : ∀ u, d u ≠ 0)
    (hspan : ∀ x : n → K, x ≠ 0 → ∃ u t, x = (t : K) • d u)
    {k : ℕ} (hk : k ≠ 0) {r : U → ℝ} (hr : Measurable r) (hr' : ∀ᵐ u ∂μ, 0 < r u)
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (he : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ ω, ENNReal.ofReal
      ((re (star (d u) ⬝ᵥ (H ω *ᵥ d u)) ^ k)⁻¹ * (re (star (d v) ⬝ᵥ (H ω *ᵥ d v)) ^ k)⁻¹) ∂P =
        c * ENNReal.ofReal (r u * r v)) :
    ∃ A : Matrix n n K, A.PosDef ∧ A.det = δ ∧ ∀ᵐ ω ∂P, H ω = A := by
  let X (u : U) (ω : Ω) := (re (star (d u) ⬝ᵥ (H ω *ᵥ d u)) ^ k)⁻¹
  have hq : Measurable (Function.uncurry (fun u ω =>
      re (star (d u) ⬝ᵥ (H ω *ᵥ d u)))) := by
    apply measurable_uncurry_of_continuous_of_measurable (fun ω => hd (H ω))
    intro u
    have hform : Continuous (fun A : Matrix n n K => re (star (d u) ⬝ᵥ (A *ᵥ d u))) :=
      RCLike.continuous_re.comp (continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const))
    exact hform.measurable.comp hm
  have hmx : Measurable (Function.uncurry X) := (hq.pow_const k).inv
  have hcx : ∀ᵐ ω ∂P, Continuous fun u => X u ω := by
    filter_upwards [hh] with ω hω
    exact ((hd (H ω)).pow k).inv₀
      fun u => (pow_pos (hω.1.re_dotProduct_pos (hne u)) k).ne'
  have hnx : ∀ᵐ ω ∂P, ∀ u, 0 ≤ X u ω := by
    filter_upwards [hh] with ω hω u
    exact (inv_pos.mpr (pow_pos (hω.1.re_dotProduct_pos (hne u)) k)).le
  obtain ⟨a, _, ha⟩ := ae_proportional_of_rank_one_moment hc hr hr' hmx hcx hnx he
  obtain ⟨w, hw, hwc, hw'⟩ := (hh.and (hcx.and ha)).exists
  refine ⟨H w, hw.1, hw.2, ?_⟩
  filter_upwards [hh, hcx, ha] with z hz hzc hz'
  obtain ⟨v, hv, hv'⟩ := (hw'.and hz').exists
  apply hz.1.eq_of_inverse_power_ratios hw.1 (hz.2.trans hw.2.symm) (hw.2 ▸ hδ)
    d hne hspan hk v
  have heq : (fun u => X u z * X v w) = fun u => X v z * X u w := by
    refine Measure.eq_of_ae_eq (μ := μ) ?_ (hzc.mul continuous_const) (continuous_const.mul hwc)
    filter_upwards [hz', hw'] with u hu hu'
    rw [hu, hu', hv, hv']
    ac_rfl
  exact congrFun heq

end ProbabilityTheory

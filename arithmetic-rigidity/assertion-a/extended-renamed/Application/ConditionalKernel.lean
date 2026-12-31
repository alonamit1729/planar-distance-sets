module

public import Application.ConditionalForm
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurable fields in the conditional identification

Construct the matrix fields simultaneously at almost every base point, keeping
the order of quantifiers in the disintegrated identity. The conditional kernel
is an input, not constructed here.
-/

public section

open MeasureTheory ProbabilityTheory Matrix RCLike Module
open scoped ComplexOrder ENNReal

namespace PriceEntropy

variable {K U Z : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U]
  [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace Z] {μ : Measure U} [μ.IsOpenPosMeasure] [NeZero μ] [SFinite μ]
  {ν : Measure Z}

local notation "M" => Matrix (Fin 2) (Fin 2) K

/-- A Markov kernel satisfying (3.12) is a.e. Dirac and admits measurable fields
with the identities in (3.13). The construction uses coordinate integrals,
which are finite at the relevant base points by the point-mass conclusion. -/
theorem conditional_kernel_of_pair_density
    (κ : Kernel Z M) [IsMarkovKernel κ]
    (hh : ∀ᵐ z ∂ν, ∀ᵐ H ∂κ z, H.PosDef ∧ H.det = 1)
    {d : U → Fin 2 → K}
    (hd : ∀ A : Matrix (Fin 2) (Fin 2) K, Continuous fun u => re (star (d u) ⬝ᵥ (A *ᵥ d u)))
    (hne : ∀ u, d u ≠ 0)
    (hspan : ∀ x : Fin 2 → K, x ≠ 0 → ∃ u t, x = (t : K) • d u)
    {p : Z → U → ℝ} (hp : ∀ᵐ z ∂ν, Measurable (p z))
    (hp' : ∀ᵐ z ∂ν, ∀ᵐ u ∂μ, 0 < p z u)
    {F : Z → ℝ} (hm : Measurable F) (hF : ∀ᵐ z ∂ν, 0 < F z)
    (he : ∀ᵐ z ∂ν, ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ H, ENNReal.ofReal
      ((re (star (d u) ⬝ᵥ (H *ᵥ d u)) ^ (2 * finrank ℝ K))⁻¹ *
       (re (star (d v) ⬝ᵥ (H *ᵥ d v)) ^ (2 * finrank ℝ K))⁻¹) ∂κ z =
        ENNReal.ofReal ((((finrank ℝ K : ℝ) + 1) * F z)⁻¹) * ENNReal.ofReal (p z u * p z v)) :
    ∃ A R : Z → M, Measurable A ∧ Measurable R ∧ ∀ᵐ z ∂ν,
      (A z).PosDef ∧ (A z).det = 1 ∧ κ z = Measure.dirac (A z) ∧ (R z).PosDef ∧
      R z = (↑((((finrank ℝ K : ℝ) + 1) * F z) ^
        (-((4 * finrank ℝ K : ℕ) : ℝ)⁻¹)) : K) • A z ∧
      (∀ᵐ u ∂μ, re (star (d u) ⬝ᵥ (R z *ᵥ d u)) = p z u ^ (-((2 * finrank ℝ K : ℕ) : ℝ)⁻¹)) ∧
      F z = ((finrank ℝ K : ℝ) + 1)⁻¹ * (re (R z).det ^ (2 * finrank ℝ K))⁻¹ := by
  let A (z : Z) : M := Matrix.of fun i j => ∫ H, H i j ∂κ z
  let s (z : Z) := (((finrank ℝ K : ℝ) + 1) * F z) ^ (-((4 * finrank ℝ K : ℕ) : ℝ)⁻¹)
  let R (z : Z) : M := (s z : K) • A z
  have ha : Measurable A := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (Matrix.measurable_apply.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hs : Measurable s := (measurable_const.mul hm).pow_const _
  have hr : Measurable R := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (RCLike.continuous_ofReal.measurable.comp hs).mul ha.eval_matrix
  refine ⟨A, R, ha, hr, ?_⟩
  filter_upwards [hh, hp, hp', hF, he] with z hhz hpz hpz' hFz hez
  obtain ⟨B, T, hb, hdB, hκ, ht, hT, hq, hdet⟩ :=
    conditional_form_of_pair_density (H := id) measurable_id hhz hd hne hspan hpz hpz' hFz hez
  rw [Measure.map_id] at hκ
  have hA : A z = B := by
    ext i j
    simp only [A, Matrix.of_apply, hκ, integral_dirac]
  have hR : R z = T := by rw [hT]; unfold R; rw [hA]
  rw [hA, hR]
  exact ⟨hb, hdB, hκ, ht, hT, hq, hdet⟩

end PriceEntropy

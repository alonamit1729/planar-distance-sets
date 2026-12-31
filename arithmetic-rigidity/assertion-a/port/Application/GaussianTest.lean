module

public import Application.IntegratedTest
public import Application.FloorScale
public import Reusable.Analysis.RadialNormalization
public import Reusable.MeasureTheory.GaussianKernelBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Normalized translated tests with a Gaussian coupling

The test is allowed to depend on the first output coordinate. Its second
coordinate is translated separately for each match. Integrating first in
this coordinate yields a uniform bound after widening the Gaussian.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {σ R ε n V Q J : ℝ} [DecidableEq Y] [Fintype Y]

/-- Density of the isotropic noise evaluated at the difference of the outputs. -/
noncomputable def gaussianDifference (σ : ℝ) (u : X × X) : ℝ :=
  radialGaussian (Module.finrank ℝ X) ((2 * π) ^ (-(Module.finrank ℝ X : ℝ) / 2))
    σ ‖u.1 - u.2‖

/-- Restrict to allowed matches, then translate the second argument of the test. -/
noncomputable def shiftedTest (S : Finset Y) (Z : Y → X) (W : X × X → ℝ) (u : X × X) (y : Y) :=
  if y ∈ S then W (u.1, u.2 - Z y) else 0

theorem gaussianDifference_measurable (σ : ℝ) :
    Measurable (gaussianDifference σ : X × X → ℝ) := by
  have h : Measurable (fun u : X × X => ‖u.1 - u.2‖) := (measurable_fst.sub measurable_snd).norm
  exact measurable_const.mul (((h.pow_const 2).neg.div_const _).exp)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem gaussianDifference_nonneg (hs : 0 < σ) (u : X × X) :
    0 ≤ gaussianDifference σ u := by
  unfold gaussianDifference radialGaussian
  positivity

/-- The noise factor integrates to one on vertical slices. Its integral on
a cylinder is bounded by the volume of the base. -/
theorem gaussianDifference_region (hs : 0 < σ) {A : Set X} (ha : MeasurableSet A)
    (hfin : volume A ≠ ⊤) :
    let f := (Prod.snd ⁻¹' A : Set (X × X)).indicator (gaussianDifference σ)
    Integrable f (volume.prod volume) ∧ (∫ u, f u ∂volume.prod volume) ≤ volume.real A := by
  intro f
  have hg : Integrable (A.indicator (1 : X → ℝ)) volume :=
    (integrable_indicator_iff ha).mpr (integrableOn_const hfin)
  have hf : Measurable f := (gaussianDifference_measurable σ).indicator (ha.preimage measurable_snd)
  have hp (u : X × X) : 0 ≤ (f ∘ Prod.swap) u :=
    Set.indicator_nonneg (fun v _ => gaussianDifference_nonneg hs v) _
  let k (x y : X) := gaussianDifference σ (y,x)
  have hk (x) : (∫ y, k x y) = 1 := integral_radialGaussian_sub x hs
  have hb (u : X × X) : (f ∘ Prod.swap) u ≤ 1 * A.indicator 1 u.1 * k u.1 u.2 := by
    by_cases h : u.1 ∈ A <;> simp [f, Set.indicator, h, k, Prod.swap]
  have hi := integrable_prod_of_kernel_majorant
    (hf.comp measurable_swap).aestronglyMeasurable (ae_of_all _ hp) hg (ae_of_all _ hk)
    (ae_of_all _ hb)
  refine ⟨integrable_swap_iff.mp hi.1, ?_⟩
  rw [← integral_prod_swap f]
  exact hi.2.trans_eq (by rw [one_mul, integral_indicator_one ha])

variable {S : Finset Y} {Z : Y → X} {W : X × X → ℝ}

omit [Fintype Y] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem measurable_shiftedTest (S : Finset Y) (Z : Y → X) (hm : Measurable W) (y : Y) :
    Measurable (fun u => shiftedTest S Z W u y) := by
  by_cases hy : y ∈ S
  · simp only [shiftedTest, ite_eq_left hy]
    exact hm.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  · simp only [shiftedTest, ite_eq_right hy]
    exact measurable_const

/-- The main term in (4.8) has bounded integral. All normalizations and
support assumptions are imposed directly on the unshifted test. -/
theorem shifted_power_integral (S : Finset Y) (Z : Y → X)
    (ha : (Fintype.card Y : ℝ) = n ^ 2) (hn : 0 < n)
    (hm : Measurable W) (hw : ∀ u, 0 ≤ W u) (hsupp : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ R)
    (h₁ : ∀ x, (∫ y, W (x,y) ^ (4 / 3 : ℝ)) = 1)
    (hs : 0 < σ) (hr : 0 ≤ R) (he : 0 < ε)
    {τ : ℝ} (hd : (Module.finrank ℝ X : ℝ) * ε ≤ τ / 2) (hR : R ^ 2 ≤ τ * ε * σ ^ 2) :
    let f (u : X × X) := testPower n (shiftedTest S Z W u) * gaussianDifference σ u
    Integrable f (volume.prod volume) ∧ (∫ u, f u ∂volume.prod volume) ≤ exp τ := by
  intro f
  let p (a : Y) (u : X × X) := shiftedTest S Z W u a ^ (4 / 3 : ℝ)
  let F (a : Y) (u : X × X) := p a u * gaussianDifference σ u
  have hi (a : Y) : Integrable (F a) (volume.prod volume) ∧
      (∫ u, F a u ∂volume.prod volume) ≤ exp τ := by
    by_cases h : a ∈ S
    · have hp (u) : 0 ≤ p a u := by
        simp only [p, shiftedTest, ite_eq_left h]
        exact rpow_nonneg (hw _) _
      have ht (u) (hu : p a u ≠ 0) : ‖u.2 - Z a‖ ≤ R := by
        apply hsupp (u.1, u.2 - Z a)
        intro hzero
        apply hu
        simp [p, shiftedTest, h, hzero]
      have hnorm (x : X) : (∫ y, p a (x,y)) = 1 := by
        simp only [p, shiftedTest, ite_eq_left h]
        rw [integral_sub_right_eq_self (fun y => W (x,y) ^ (4 / 3 : ℝ)), h₁ x]
      have he' := integral_radialGaussian_sub (Z a) (mul_pos (by positivity : 0 < 1 + ε) hs)
      have hx := integrable_mul_radialGaussian_of_support (by positivity :
        0 ≤ (2 * π) ^ (-(Module.finrank ℝ X : ℝ) / 2)) hs he hr
        ((measurable_shiftedTest S Z hm a).pow_const (4 / 3 : ℝ)) hp ht hnorm he'
      exact ⟨hx.1, hx.2.trans (gaussian_dilation he hs hd hR)⟩
    · have hzero : F a = fun _ => 0 := by ext; simp [F,p,shiftedTest,h]
      rw [hzero]
      simp [(exp_pos τ).le]
  have hsum := integrable_finsetSum univ (fun a _ => (hi a).1)
  have heq : f = fun u => (∑ a, F a u) / n ^ 2 := by
    ext u
    simp only [f, F, p, testPower, ← sum_mul, div_mul_eq_mul_div]
  rw [heq]
  refine ⟨hsum.div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun a _ => (hi a).1), div_le_iff₀ (by positivity)]
  refine (sum_le_card_nsmul univ _ _ (fun a _ => (hi a).2)).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, ha, mul_comm]

end PriceEntropy

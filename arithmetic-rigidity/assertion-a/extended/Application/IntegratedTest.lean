module

public import Application.TestFloor
public import Reusable.MeasureTheory.FiniteMajorant
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integration of the motion-dependent reference

The output space may carry any measure. The input to the integral bound
consists of the one-test mass and the mass of the common support under
the noise factor. The proof derives integrability for each motion from
the pointwise incidence estimate before interchanging sums and integrals.
-/

@[expose] public section

open Finset Real MeasureTheory

namespace PriceEntropy

variable {G Y Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  [MeasurableSpace Ω] {μ : Measure Ω}
  {M : G → Finset Y} {T : Finset G} {n K C B H δ : ℝ} {w : Ω → Y → ℝ}
  {φ : Ω → ℝ} {E : Set Ω}

/-- The density used as a floor in §4.3. It vanishes off the allowed region. -/
noncomputable def floorPower (n δ : ℝ) (E : Set Ω) (w : Ω → Y → ℝ) :=
  E.indicator (fun u => testPower n (w u) + δ)

/-- The reference density in (4.8), including the mass of the motion.
The division by zero off the allowed region gives zero. -/
noncomputable def motionTest (n δ : ℝ) (E : Set Ω) (w : Ω → Y → ℝ) (φ : Ω → ℝ)
    (S : Finset Y) (u : Ω) : ℝ :=
  refMass n S * (matchMean S (w u) ^ 2 / √(floorPower n δ E w u) * φ u)

omit [DecidableEq Y] in
private theorem motionTest_measurable (hE : MeasurableSet E) (hφ : Measurable φ)
    (hw : ∀ y, Measurable (fun u => w u y)) (S : Finset Y) :
    Measurable (motionTest n δ E w φ S) := by
  have h₁ : Measurable (fun u => matchMean S (w u)) :=
    (S.measurable_fun_sum fun y _ => hw y).div_const _
  have h₂ : Measurable (fun u => testPower n (w u)) :=
    (univ.measurable_fun_sum fun y _ => (hw y).pow_const (4 / 3 : ℝ)).div_const _
  have h₃ : Measurable (floorPower n δ E w) := (h₂.add_const δ).indicator hE
  exact measurable_const.mul (((h₁.pow_const 2).div h₃.sqrt).mul hφ)

/-- An integrated version of the pointwise weighted estimate, with explicit
dependence on both scalar integrals. No integrability of the output densities
is assumed. The floor localizes them to E. -/
theorem MiddleGeometry.integrated_test (h : MiddleGeometry M T n K C)
    (hk : (8 * C) ^ 2 ≤ K) (hB : 0 < B) (hH : 0 ≤ H) (hd : 0 < δ)
    (V : Finset Y) (hw : ∀ u y, 0 ≤ w u y) (hu : ∀ u y, w u y ≤ B)
    (hv : ∀ u y, y ∉ V → w u y = 0) (hm : ∀ y, Measurable (fun u => w u y))
    (hφ : Measurable φ) (hp : ∀ u, 0 ≤ φ u) (hE : MeasurableSet E)
    (hi : Integrable (fun u => testPower n (w u) * φ u) μ)
    (he : Integrable (E.indicator φ) μ) :
    (∀ g, Integrable (motionTest n δ E w φ (M g ∩ V)) μ) ∧
    (∑ g, refMass n (M g ∩ V) *
      ∫ u, matchMean (M g ∩ V) (w u) ^ 2 / √(floorPower n δ E w u) * φ u ∂μ) ≤
      testConstant C H * (4 * (∫ u, testPower n (w u) * φ u ∂μ) +
        (B ^ 2 / √K + B ^ 2 * exp (-2 * H)) / √δ * ∫ u, E.indicator φ u ∂μ) := by
  let e := (B ^ 2 / √K + B ^ 2 * exp (-2 * H)) / √δ
  let f (g : G) := motionTest n δ E w φ (M g ∩ V)
  have hL := one_le_log_twice h.size
  have hn : 0 < n := by linarith [h.size]
  have hc := h.constant
  have hf (g : G) : AEStronglyMeasurable (f g) μ :=
    (motionTest_measurable hE hφ hm _).aestronglyMeasurable
  have hf' (g : G) : ∀ᵐ u ∂μ, 0 ≤ f g u := by
    refine ae_of_all _ fun u => ?_
    have := hp u
    unfold f motionTest refMass
    positivity
  have hx := ((hi.const_mul (4 : ℝ)).add (he.const_mul e)).const_mul (testConstant C H)
  have hb (u : Ω) : ∑ g, f g u ≤
      testConstant C H * (4 * (testPower n (w u) * φ u) + e * E.indicator φ u) := by
    by_cases hmem : u ∈ E
    · have h₀ := mul_le_mul_of_nonneg_right (h.pointwise_test hk hB hH hd V (hw u) (hu u)
        (hv u)) (hp u)
      simp only [f, motionTest, floorPower, Set.indicator_of_mem hmem, ← mul_assoc, ← sum_mul]
      exact h₀.trans_eq (by unfold e; ring)
    · have ht : 0 ≤ testPower n (w u) :=
        div_nonneg (sum_nonneg fun y _ => rpow_nonneg (hw u y) _) (sq_nonneg _)
      simp only [f, motionTest, floorPower, Set.indicator_of_notMem hmem, sqrt_zero, div_zero,
        zero_mul, mul_zero, sum_const_zero, add_zero]
      have := hp u
      unfold testConstant
      positivity
  obtain ⟨h₁,h₂⟩ := integrable_finsetSum_of_majorant hf hf' hx (ae_of_all μ hb)
  refine ⟨h₁, ?_⟩
  simp only [f, motionTest, Pi.add_apply, integral_const_mul] at h₂
  rw [integral_add (hi.const_mul (4 : ℝ)) (he.const_mul e), integral_const_mul,
    integral_const_mul] at h₂
  exact h₂

end PriceEntropy

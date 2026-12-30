import Mathlib

/-!
# Requests 2a and 2b as Lean statements

Written by Claude for Alon Amit, 30 December 2026.
Checked with Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
the toolchain of PriceEntropy24. The file states propositions and one easy implication.
It proves nothing about planar sets.
-/

open Filter Finset Real Module
open scoped ComplexConjugate

namespace Requests

/-- The number of distinct distances of a finite planar set, counted as in
`PriceEntropy.assertion_A`. -/
noncomputable def distances (P : Finset ℂ) : ℕ :=
  (P.offDiag.image (fun s => dist s.1 s.2)).card

/-- The conclusion of `PriceEntropy.assertion_A`, with the coefficient `K` in the degree bound. -/
def InField (K : ℝ) (n : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
    (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
    (finrank ℚ F:ℝ) ≤ K*(log (log (2*(n:ℝ))))^2

/-- Assertion A with a general threshold `ψ n` for the number of distances
and a general coefficient `K`. -/
def AssertionA (ψ : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → (distances P:ℝ) ≤ ψ n → InField K n P

/-- The statement of the archived theorem `PriceEntropy.assertion_A`. -/
def Archived : Prop := AssertionA (fun n => n / √(log (2*(n:ℝ)))) 100

/-- `Archived` is word for word the type of `PriceEntropy.assertion_A`
(`Application/PriceDegree.lean`). -/
example : Archived ↔
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / √(log (2*(n:ℝ))) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := Iff.rfl

/-- Request 2a. Every constant `C` in the threshold. The coefficient `K` may depend on `C`. -/
def Request2a : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, AssertionA (fun n => C * n / √(log (2*(n:ℝ)))) K

/-- Request 2b. The threshold `n / (log 2n)^θ`. The case `θ = 1/2`, `K = 100` is `Archived`.
A smaller `θ` is a stronger statement. -/
def Request2b (θ : ℝ) : Prop :=
  ∃ K : ℝ, AssertionA (fun n => n / (log (2*(n:ℝ)))^θ) K

/-- Any exponent below `1/2` in 2b gives 2a. -/
theorem request2a_of_request2b {θ : ℝ} (hθ : θ < 1/2) (h : Request2b θ) : Request2a := by
  intro C hC
  obtain ⟨K, hK⟩ := h
  refine ⟨K, ?_⟩
  have hL : Tendsto (fun n : ℕ => log (2*(n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hpow : Tendsto (fun n : ℕ => (log (2*(n:ℝ)))^(1/2 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hL
  filter_upwards [hK, hpow.eventually_ge_atTop C, hL.eventually_gt_atTop 0] with n hn hCn hpos
  intro P hP hD
  refine hn P hP (hD.trans ?_)
  have hsplit : √(log (2*(n:ℝ))) = (log (2*(n:ℝ)))^θ * (log (2*(n:ℝ)))^(1/2 - θ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
    congr 1
    ring
  have ha : 0 < (log (2*(n:ℝ)))^θ := Real.rpow_pos_of_pos hpos _
  have hb : 0 < (log (2*(n:ℝ)))^(1/2 - θ) := Real.rpow_pos_of_pos hpos _
  rw [hsplit, div_le_div_iff₀ (mul_pos ha hb) ha]
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hCn (mul_nonneg hn0 ha.le)]

end Requests

#print axioms Requests.request2a_of_request2b

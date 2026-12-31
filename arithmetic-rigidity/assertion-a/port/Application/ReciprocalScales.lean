module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit scale comparisons for the contracting difference of §8.5

The two unknown constants controlling the embedding moduli and their
separation are fixed before the eventual quantifier.
-/

public section
open Filter Real

namespace PriceEntropy

private theorem gap_threshold {W D : ℝ} (hW : 8 * D ≤ W) (hD : 2 ≤ D) :
    let m : ℝ := ⌈W ^ 2⌉₊
    let H := W ^ 2000
    let G := D * m * H
    3 ≤ H ∧ 2 * H ≤ G ∧ 4 * G ≤ W ^ 2010 := by
  have hw : 1 ≤ W := by linarith only [hW,hD]
  have hd : 0 ≤ D := by linarith only [hD]
  have hw₀ := zero_le_one.trans hw
  have hm : 1 ≤ (⌈W ^ 2⌉₊ : ℝ) := (one_le_pow₀ hw).trans (Nat.le_ceil _)
  have hm' : (⌈W ^ 2⌉₊ : ℝ) ≤ 2 * W ^ 2 := by
    have h : (⌈W ^ 2⌉₊ : ℝ) < W ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
    linarith only [h,one_le_pow₀ hw (n := 2)]
  have h₁ : 3 ≤ W ^ 2000 := by
    apply le_trans _ (pow_le_pow_right₀ hw (by decide : 1 ≤ 2000))
    rw [pow_one]
    linarith only [hW,hD]
  have h₂ : 2 ≤ D * (⌈W ^ 2⌉₊ : ℝ) := hD.trans (le_mul_of_one_le_right hd hm)
  have h₃ : 4 * (D * (⌈W ^ 2⌉₊ : ℝ)) ≤ W ^ 3 := by
    rw [pow_succ' W 2]
    have h := mul_le_mul_of_nonneg_right hW (sq_nonneg W)
    linarith only [h,mul_le_mul_of_nonneg_left hm' hd]
  refine ⟨h₁,mul_le_mul_of_nonneg_right h₂ (pow_nonneg hw₀ _),?_⟩
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hw₀ _)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ hw (by decide)

/-- The simultaneous scalar assumptions in the nearly real reduction,
the rounding lemmas and the contraction estimate hold at both choices
of (A,T) for the actual number m of selected embedding orbits. -/
theorem eventually_contraction_size {C D : ℝ} (hC : 0 ≤ C) (hD : 2 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ A T : ℝ,
      ((A = L ^ (3/10000 : ℝ) ∧ T = L ^ (1/1000 : ℝ)) ∨
       (A = log L ^ 3000 ∧ T = L ^ (1/20000 : ℝ))) →
      let W := log L
      let m : ℝ := ⌈W ^ 2⌉₊
      let H := W ^ 2000
      let G := D * m * H
      let R := L ^ (1/10000 : ℝ)
      4 * (C + 1) ≤ W ∧ 4 * (C * W ^ 3) + 2 ≤ R ∧ 2 * (G + 3) ≤ R ∧
      3 ≤ H ∧ 2 * H ≤ G ∧ G + 2 ≤ W ^ 2010 ∧ G + 4 ≤ A / 2 ∧ G + 4 ≤ 10 * T := by
  have ho := isLittleO_log_rpow_rpow_atTop ((2010 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/20000)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (8 * (C + D + 1))),
    ho.bound zero_lt_one] with L hL hW h
  have hw : 1 ≤ log L := by linarith only [hC,hD,hW]
  have hL₀ := zero_lt_one.trans_le hL
  rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hw) _),
      Real.norm_of_nonneg (rpow_nonneg hL₀.le _),one_mul] at h
  have hR := h.trans (rpow_le_rpow_of_exponent_le hL (by norm_num : (1/20000 : ℝ) ≤ 1/10000))
  have hC₁ : 4 * (C + 1) ≤ log L := by linarith only [hC,hD,hW]
  have hC₂ : 4 * (C * log L ^ 3) + 2 ≤ L ^ (1/10000 : ℝ) := by
    have h₁ : 4 * (C * log L ^ 3) + 2 ≤ log L ^ 4 := by
      rw [pow_succ' (log L) 3]
      linarith only [one_le_pow₀ hw (n := 3),
        mul_le_mul_of_nonneg_right hC₁ (pow_nonneg (zero_le_one.trans hw) 3)]
    exact h₁.trans ((pow_le_pow_right₀ hw (by decide : 4 ≤ 2010)).trans hR)
  have hW' : 8 * D ≤ log L := by linarith only [hW,hC]
  obtain ⟨hH,hG,hG'⟩ := gap_threshold hW' hD
  intro A T hc
  have hAT : log L ^ 2010 ≤ A ∧ log L ^ 2010 ≤ T := by
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h.trans (rpow_le_rpow_of_exponent_le hL (by norm_num)),
        h.trans (rpow_le_rpow_of_exponent_le hL (by norm_num))⟩
    · exact ⟨pow_le_pow_right₀ hw (by decide), h⟩
  refine ⟨hC₁,hC₂,?_,hH,hG,?_,?_,?_⟩ <;>
    linarith only [hG,hG',hH,hAT.1,hAT.2,hR]

/-- Amplification of the scalar rounding error in §8.3 remains harmless
in the nonseparated regime. Even a fixed prefactor times the fourth
power of W, enough for all entries of a matrix of dimension O(W²),
can be included before the threshold is taken. -/
theorem eventually_rounding_small {M : ℝ} (hM : 0 < M) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ, (r : ℝ) ≤ 10 * log L ^ 2 →
      let W := log L
      let T := L ^ (1/20000 : ℝ)
      let R := L ^ (1/10000 : ℝ)
      M * W ^ 4 * exp (r * W ^ 3000) * exp (-R/2) ≤ exp (-10 * T) := by
  have ho := isLittleO_log_rpow_rpow_atTop ((3002 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/20000)
  have h₀ : (0 : ℝ) < 100 := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (M+1)),
    ho.bound (inv_pos.mpr h₀)] with L hL hW h
  have hw : 1 ≤ log L := by linarith only [hW,hM]
  have hL₀ := zero_lt_one.trans_le hL
  have hw₀ := zero_le_one.trans hw
  have hs : 100 * log L ^ 3002 ≤ L ^ (1/20000 : ℝ) := by
    rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg hw₀ _),
      Real.norm_of_nonneg (rpow_nonneg hL₀.le _)] at h
    exact (le_inv_mul_iff₀ h₀).mp h
  have ht : 100 ≤ L ^ (1/20000 : ℝ) := by linarith only [hs,one_le_pow₀ hw (n := 3002)]
  have hR : 100 * L ^ (1/20000 : ℝ) ≤ L ^ (1/10000 : ℝ) := by
    apply (mul_le_mul_of_nonneg_right ht (rpow_nonneg hL₀.le _)).trans
    rw [←rpow_add hL₀,show (1/20000:ℝ) + 1/20000 = 1/10000 by norm_num]
  have hp : log (M * log L ^ 4) ≤ log L ^ 3002 := by
    apply (log_le_self (by positivity : 0 ≤ M * log L ^ 4)).trans
    apply (mul_le_mul_of_nonneg_right (show M ≤ log L by linarith only [hW])
      (pow_nonneg hw₀ 4)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ hw (by decide)
  intro r hr
  have hr' : (r : ℝ) * log L ^ 3000 ≤ 10 * log L ^ 3002 := by
    apply (mul_le_mul_of_nonneg_right hr (pow_nonneg hw₀ _)).trans
    rw [mul_assoc,←pow_add]
  dsimp only
  rw [←exp_log (by positivity : 0 < M * log L ^ 4),←exp_add,←exp_add,exp_le_exp]
  linarith only [hp,hr',hs,hR,ht]

end PriceEntropy


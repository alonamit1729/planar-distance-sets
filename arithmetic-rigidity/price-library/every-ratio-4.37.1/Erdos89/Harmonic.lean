module

public import Erdos89.PrimeLog

@[expose] public section

/-!
# Harmonic sums over integral ideals

A dyadic decomposition applied to the ideal count gives both the
logarithmic bound at exponent one and a uniform bound at exponent two.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

theorem ideal_shell {b : ℝ} (hb : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card:ℝ) ≤ b*X)
    {T : Finset (NZ K)} {X Y : ℝ} (hx : 0 < X) (hy : 1 ≤ Y)
    (h : ∀ I ∈ T, X ≤ sizeI I ∧ sizeI I ≤ Y) (k : ℕ) :
    (∑ I ∈ T, 1 / sizeI I ^ k) ≤ b*Y / X^k := by
  have hct : (T.card : ℝ) ≤ b*Y :=
    (Nat.cast_le.mpr (card_le_card (show T ⊆ ideals K Y from
      fun I hi => mem_ideals.mpr (h I hi).2))).trans (hb Y hy)
  have hh := sum_le_card_nsmul T (fun I => 1 / sizeI I ^ k) (1 / X^k)
    (fun I hi => one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le (h I hi).1 k))
  rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
  exact hh.trans (div_le_div_of_nonneg_right hct (by positivity))

theorem harmonic_dyadic {b : ℝ} (hb : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card:ℝ) ≤ b*X)
    (m : ℕ) :
    (∑ I ∈ ideals K (2^m), 1 / sizeI I) ≤ b + 2*b*m ∧
    (∑ I ∈ ideals K (2^m), 1 / sizeI I ^ 2) ≤ 5*b - 4*b/2^m := by
  induction m with
  | zero =>
    have h (k) := ideal_shell hb one_pos (le_refl 1)
      (T := ideals K 1) (fun I hi => ⟨one_le_sizeI I, mem_ideals.mp hi⟩) k
    constructor
    · simpa using h 1
    · simpa [show 5*b-4*b=b by ring] using h 2
  | succ m ih =>
    have ht : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    have ht' : (1:ℝ) ≤ 2^(m+1) := one_le_pow₀ (by norm_num)
    have hsub := ideals_mono K (show (2:ℝ)^m ≤ 2^(m+1) by rw [pow_succ]; linarith)
    have h (k) := ideal_shell hb (one_pos.trans_le ht) ht'
      (T := ideals K (2^(m+1)) \ ideals K (2^m)) (fun I hi =>
        ⟨le_of_not_ge (fun hc => (mem_sdiff.mp hi).2 (mem_ideals.mpr hc)),
          mem_ideals.mp (mem_sdiff.mp hi).1⟩) k
    constructor
    · have hh := h 1
      simp only [pow_one] at hh
      rw [← sum_sdiff hsub]
      apply (add_le_add hh ih.1).trans_eq
      rw [pow_succ,Nat.cast_succ]
      field_simp
      ring
    · rw [← sum_sdiff hsub]
      apply (add_le_add (h 2) ih.2).trans_eq
      rw [pow_succ]
      field_simp
      ring

theorem harmonic (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 0 ≤ Y →
      (∑ I ∈ ideals K (Real.exp Y), 1 / sizeI I) ≤ D * (1 + Y) ∧
      (∑ I ∈ ideals K (Real.exp Y), 1 / sizeI I ^ 2) ≤ D := by
  obtain ⟨a,b,-,hb,h⟩ := ideal_bounds K
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hb' := one_pos.trans_le hb
  refine ⟨5*b + 2*b/Real.log 2, by positivity,?_⟩
  intro Y hy
  let m := ⌈Y/Real.log 2⌉₊
  have hm : Y ≤ m * Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hsub : ideals K (Real.exp Y) ⊆ ideals K (2^m) := by
    apply ideals_mono
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,Real.log_pow]
    exact hm
  obtain ⟨h₁,h₂⟩ := harmonic_dyadic (fun X hx => (h X hx).2) m
  constructor
  · apply (sum_le_sum_of_subset_of_nonneg hsub
      (fun I _ _ => (one_div_pos.mpr (sizeI_pos I)).le)).trans
    have hm' : (m:ℝ) ≤ Y/Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    apply h₁.trans
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*b))).trans
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hb'.le hl.le) hy]
  · apply (sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => by positivity)).trans
    exact h₂.trans ((sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end Erdos89.Lattice

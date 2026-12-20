/-
# Part IV, Lemma `cm:lem:dich` (dichotomy for type I sums): elementary tools

Paper: `hexagon/part3.tex`, Lemmas `cm:lem:lattice`(a), `cm:lem:onelattice`, `cm:lem:dich`.
See `DichMain.lean` for the main statement and the ISSUES block.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `four_mul_le`: `4 |s - round s| ≤ |1 - e(s)|` (the inequality `|1 - e(t)| ≥ 4‖t‖` of the
  proof of `cm:lem:onelattice`);
* `one_sub_sum_le_prod`, `prod_sub_le`: `∏ Y_i - ∏ (Y_i - δ_i) ≤ ∏ Y_i · ∑ δ_i / Y_i` (not used in
  the final proof);
* `harmonic_ideals`: `∑_{0 ≠ 𝔠, N𝔠 ≤ t} 1/N𝔠 ≤ C (1 + log t)` (from `ideal_count_le`; this is
  `cm:lem:lattice`(a) for `α = 1`, which the paper's dyadic decomposition gives).
-/
import ArithmeticRigidity.PartIV.LemRMinor

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Dich

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## `|1 - e(s)| ≥ 4 ‖s‖` -/

theorem four_mul_le (x : ℝ) : 4 * |x - round x| ≤ ‖1 - eC x‖ := by
  have h1 : eC x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [norm_sub_rev, h1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x - round x := ⟨_, rfl⟩
  rw [← ht]
  have habs : |t| ≤ 1 / 2 := ht ▸ abs_sub_round x
  have hs : |Real.sin (2 * Real.pi * x / 2)| = |Real.sin (Real.pi * t)| := by
    have e1 : Real.pi * t = Real.pi * x - (round x : ℤ) * Real.pi := by rw [ht]; ring
    have e2 : |((-1 : ℝ)) ^ (round x : ℤ)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [e1, Real.sin_sub_int_mul_pi, abs_mul, e2, one_mul]
    congr 2; ring
  rw [hs]
  have key : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at habs ⊢
      have h := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
      have e2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      rw [e2] at h
      exact h.trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at habs ⊢
      have h := Real.mul_le_sin (x := Real.pi * (-t)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have e2 : 2 / Real.pi * (Real.pi * (-t)) = 2 * (-t) := by field_simp
      rw [e2, show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at h
      exact h.trans (neg_le_abs _)
  linarith

/-! ## Products -/

theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - a i) ∧ 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨h0, h1⟩ := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨hj0, hj1⟩ := ha j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hs : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
    refine ⟨mul_nonneg (by linarith) h0, ?_⟩
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - a j)
    nlinarith

/-- `∏ Y_i - ∏ (Y_i - δ_i) ≤ ∏ Y_i · ∑ δ_i / Y_i` for `0 ≤ δ_i ≤ Y_i`, `Y_i > 0`. -/
theorem prod_sub_le {ι : Type*} (s : Finset ι) (Y δ : ι → ℝ) (hY : ∀ i ∈ s, 0 < Y i)
    (hδ : ∀ i ∈ s, 0 ≤ δ i ∧ δ i ≤ Y i) :
    ∏ i ∈ s, Y i - ∏ i ∈ s, (Y i - δ i) ≤ (∏ i ∈ s, Y i) * ∑ i ∈ s, δ i / Y i := by
  have h1 := (one_sub_sum_le_prod s (fun i => δ i / Y i) fun i hi =>
    ⟨div_nonneg (hδ i hi).1 (hY i hi).le, (div_le_one (hY i hi)).2 (hδ i hi).2⟩).2
  have h2 : ∏ i ∈ s, (Y i - δ i) = (∏ i ∈ s, Y i) * ∏ i ∈ s, (1 - δ i / Y i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (hY i hi).ne'
    field_simp
  have h3 : 0 ≤ ∏ i ∈ s, Y i := Finset.prod_nonneg fun i hi => (hY i hi).le
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-! ## The harmonic sum over ideals -/

variable (K : CField)

/-- **`∑_{0 ≠ 𝔠, N𝔠 ≤ t} 1/N𝔠 ≤ C (1 + log t)`** for `t ≥ 1`. -/
theorem harmonic_ideals : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    ∑ 𝔠 ∈ (idealsLe K t).filter (fun 𝔠 => 𝔠 ≠ ⊥), (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ)
      ≤ C * (1 + Real.log t) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := ideal_count_le K
  refine ⟨4 * Cτ, by positivity, fun t ht => ?_⟩
  set T := (idealsLe K t).filter (fun 𝔠 => 𝔠 ≠ ⊥) with hT
  set J := Nat.log 2 ⌊t⌋₊ with hJ
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hmem : ∀ 𝔠 ∈ T, 1 ≤ Ideal.absNorm 𝔠 ∧ Ideal.absNorm 𝔠 ≤ ⌊t⌋₊ := by
    intro 𝔠 h𝔠
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h𝔠
    have h3 := (mem_idealsLe (by linarith)).1 h1
    exact ⟨Nat.one_le_iff_ne_zero.2 fun h => h2 (Ideal.absNorm_eq_zero_iff.1 h), Nat.le_floor h3⟩
  have hmaps : ∀ 𝔠 ∈ T, Nat.log 2 (Ideal.absNorm 𝔠) ∈ Finset.range (J + 1) := fun 𝔠 h𝔠 =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (hmem 𝔠 h𝔠).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j ∈ Finset.range (J + 1),
      ∑ 𝔠 ∈ T.filter (fun 𝔠 => Nat.log 2 (Ideal.absNorm 𝔠) = j), (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ)
        ≤ 2 * Cτ := by
    intro j _
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have h1 : ∀ 𝔠 ∈ T.filter (fun 𝔠 => Nat.log 2 (Ideal.absNorm 𝔠) = j),
        (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ) ≤ 1 / 2 ^ j := by
      intro 𝔠 h𝔠
      obtain ⟨h𝔠T, hj⟩ := Finset.mem_filter.1 h𝔠
      have h3 : 2 ^ j ≤ Ideal.absNorm 𝔠 := by
        rw [← hj]
        exact Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 (hmem 𝔠 h𝔠T).1)
      have h4 : (2 : ℝ) ^ j ≤ (Ideal.absNorm 𝔠 : ℝ) := by exact_mod_cast h3
      exact one_div_le_one_div_of_le h2j h4
    have h2 : ((T.filter (fun 𝔠 => Nat.log 2 (Ideal.absNorm 𝔠) = j)).card : ℝ)
        ≤ Cτ * 2 ^ (j + 1) := by
      have h4 := hτ ((2 : ℝ) ^ (j + 1)) (one_le_pow₀ (by norm_num))
      refine le_trans ?_ h4
      have : (T.filter fun 𝔠 => Nat.log 2 (Ideal.absNorm 𝔠) = j) ⊆ idealsLe K ((2 : ℝ) ^ (j + 1)) := by
        intro 𝔠 h𝔠
        obtain ⟨-, hj⟩ := Finset.mem_filter.1 h𝔠
        rw [mem_idealsLe (by positivity)]
        have h5 : Ideal.absNorm 𝔠 < 2 ^ (j + 1) := by
          rw [← hj]
          exact Nat.lt_pow_succ_log_self (by norm_num) _
        exact_mod_cast h5.le
      exact_mod_cast Finset.card_le_card this
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((T.filter (fun 𝔠 => Nat.log 2 (Ideal.absNorm 𝔠) = j)).card : ℝ) * (1 / 2 ^ j)
        ≤ Cτ * 2 ^ (j + 1) * (1 / 2 ^ j) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * Cτ := by rw [pow_succ]; field_simp
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJle : (J : ℝ) ≤ 2 * Real.log t := by
    have h1 := Real.natLog_le_logb ⌊t⌋₊ 2
    have h2 : Real.logb (2 : ℕ) (⌊t⌋₊ : ℝ) ≤ Real.logb 2 t := by
      have hfl : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast ht)
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (Nat.floor_le (by linarith))
    have h3 : Real.logb 2 t ≤ 2 * Real.log t := by
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    rw [← hJ] at h1
    linarith
  push_cast
  nlinarith

end

end Dich
end PartIV
end ArithmeticRigidity

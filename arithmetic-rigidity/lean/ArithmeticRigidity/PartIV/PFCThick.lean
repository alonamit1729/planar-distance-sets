/-
# Part IV, Proposition `nc:prop:F`, Step 3: the sets `𝒫_χ` are thick

Paper: `hexagon/part4.tex`, lines 2633-2636 (`nc:eq:Ppsi`, first statement).

## Result

  `PFC.thickChar_of_charMertens : Sieve.SplitMertens K → CharMertens K → ThickChar K`

and so `PFC.patternCount_of_charMertens`, `PFC.patternsOccur_of_charMertens`.

## The hypotheses, both (L)

* `Sieve.SplitMertens K` (`nc:eq:Ppr`): `∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 = ½ log log y + O(1)`; already a
  hypothesis of `PF.propositionF_of_steps`.
* `CharMertens K`: for `M ≥ 1`, a character `χ ≠ 1` of `𝒢^{(M)}` and `ε > 0`,
  `|∑_{𝔭 split, N𝔭 ≤ y} Re χ([τ𝔓/𝔓]) / N𝔭| ≤ ε log log y + C` for `y ≥ 3` (`𝔓` a prime of `K`
  over `𝔭`; the term is `1/N𝔭` if `𝔭 ∣ M`). This is what partial summation gives from
  `nc:eq:PIT` for the character `χ'(𝔠) = χ(τ𝔠/𝔠)` of the ideal class group of `K` (the primes
  of `K` of degree two over `F` contribute `O(1)`); in fact the sum is `O(1)`, because
  `L(1, χ') ≠ 0`.

## The argument (elementary)

Let `S_A`, `S_B` be the sums of `1/N𝔭` over the split primes `𝔭` of norm `≤ y` in `𝒫_χ` and not
in `𝒫_χ`. Then `S_A + S_B ≥ ½ L - C₁` (`L = log log y`), and
`-S_A + ½ S_B ≤ ∑ Re χ/N𝔭 ≤ L/28 + C₂`, so `3 S_A ≥ (½ - 1/14) L - C₁ - 2C₂`, i.e.
`S_A ≥ L/7 - C`. (The paper's constant `1/7` is any constant below `1/6`.)

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFCOccur

open NumberField
open scoped nonZeroDivisors Classical

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

open PartIII PF IsDedekindDomain HeightOneSpectrum FractionalIdeal Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (M : ℕ)

/-- `Re χ([τ𝔓/𝔓])` for a prime `𝔓` of `K` over the split prime `𝔭` of `F` (the two primes over
`𝔭` give conjugate values); `0` if `𝔭` does not split. -/
def reChi (χ : GM K M →* ℂˣ) (𝔭 : PrimeF K) : ℝ :=
  if h : IsSplitPrime K 𝔭 then ((χ (gOf K M h.choose) : ℂˣ) : ℂ).re else 0

/-- **(L) Mertens' theorem with a class character** (from `nc:eq:PIT` by partial summation, or
from `L(1, χ') ≠ 0`): for `M ≥ 1`, a character `χ ≠ 1` of `𝒢^{(M)}` and `ε > 0`,
`|∑_{𝔭 split, N𝔭 ≤ y} Re χ([τ𝔓/𝔓]) / N𝔭| ≤ ε log log y + C` for `y ≥ 3`. -/
def CharMertens : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ χ : GM K M →* ℂˣ, χ ≠ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
      |∑ 𝔭 ∈ splitUpTo K y, reChi K M χ 𝔭 / (qv K 𝔭 : ℝ)| ≤ ε * Real.log (Real.log y) + C

variable {K M}

theorem reChi_ge (χ : GM K M →* ℂˣ) (𝔭 : PrimeF K) : -1 ≤ reChi K M χ 𝔭 := by
  unfold reChi
  split_ifs with h
  · have h1 := Complex.abs_re_le_norm ((χ (gOf K M h.choose) : ℂˣ) : ℂ)
    rw [norm_char] at h1
    exact (abs_le.1 h1).1
  · norm_num

theorem reChi_gt_of_notMem (χ : GM K M →* ℂˣ) {𝔭 : PrimeF K} (hs : IsSplitPrime K 𝔭)
    (h : 𝔭 ∉ Pchi K M χ) : 1 / 2 < reChi K M χ 𝔭 := by
  unfold reChi
  rw [dif_pos hs]
  obtain ⟨hov, hst⟩ := hs.choose_spec
  by_cases hab : aboveM K M hs.choose
  · unfold gOf
    rw [dif_neg (not_not.2 hab), map_one, Units.val_one, Complex.one_re]
    norm_num
  · by_contra hcon
    exact h ⟨hs.choose, hov, hst, hab, not_lt.1 hcon⟩

theorem loglog_three_pos : 0 < Real.log (Real.log 3) := by
  apply Real.log_pos
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_three

variable (K)

/-- **`nc:eq:Ppsi`, first statement**, for the characters of `𝒢^{(M)}`: the sets `𝒫_χ` are
thick. -/
theorem thickChar_of_charMertens (hSM : SplitMertens K) (hCM : CharMertens K) : ThickChar K := by
  intro M hM χ hχ
  refine ⟨fun 𝔭 ⟨𝔓, hov, hst, _, _⟩ => ⟨𝔓, hov, hst⟩, ?_⟩
  obtain ⟨C₁, hC₁⟩ := hSM
  obtain ⟨C₂, hC₂⟩ := hCM M hM χ hχ (1 / 28) (by norm_num)
  refine ⟨(C₁ + 2 * C₂) / 3, fun y hy => ?_⟩
  set L := Real.log (Real.log y) with hL
  set U := splitUpTo K y with hU
  set A := U.filter fun 𝔭 => 𝔭 ∈ Pchi K M χ with hA
  set B := U.filter fun 𝔭 => 𝔭 ∉ Pchi K M χ with hB
  set SA : ℝ := ∑ 𝔭 ∈ A, 1 / (qv K 𝔭 : ℝ) with hSA
  set SB : ℝ := ∑ 𝔭 ∈ B, 1 / (qv K 𝔭 : ℝ) with hSB
  have hsplit : ∀ f : PrimeF K → ℝ, ∑ 𝔭 ∈ U, f 𝔭 = ∑ 𝔭 ∈ A, f 𝔭 + ∑ 𝔭 ∈ B, f 𝔭 := fun f =>
    (Finset.sum_filter_add_sum_filter_not U (fun 𝔭 => 𝔭 ∈ Pchi K M χ) f).symm
  have h1 : 1 / 2 * L - C₁ ≤ SA + SB := by
    have := (abs_le.1 (hC₁ y hy)).1
    rw [hsplit] at this
    linarith
  have hq : ∀ 𝔭 : PrimeF K, (0 : ℝ) ≤ 1 / (qv K 𝔭 : ℝ) := fun 𝔭 => by positivity
  have h2 : -SA + 1 / 2 * SB ≤ 1 / 28 * L + C₂ := by
    have h := (abs_le.1 (hC₂ y hy)).2
    rw [hsplit] at h
    have hA' : -SA ≤ ∑ 𝔭 ∈ A, reChi K M χ 𝔭 / (qv K 𝔭 : ℝ) := by
      rw [hSA, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun 𝔭 _ => ?_
      have := mul_le_mul_of_nonneg_right (reChi_ge χ 𝔭) (hq 𝔭)
      rw [div_eq_mul_one_div (reChi K M χ 𝔭)]
      linarith
    have hB' : 1 / 2 * SB ≤ ∑ 𝔭 ∈ B, reChi K M χ 𝔭 / (qv K 𝔭 : ℝ) := by
      rw [hSB, Finset.mul_sum]
      refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
      obtain ⟨h𝔭U, h𝔭P⟩ := Finset.mem_filter.1 h𝔭
      have := mul_le_mul_of_nonneg_right
        (reChi_gt_of_notMem χ (mem_splitUpTo.1 h𝔭U).1 h𝔭P).le (hq 𝔭)
      rw [div_eq_mul_one_div (reChi K M χ 𝔭)]
      exact this
    linarith
  have h3 : 1 / 7 * L - (C₁ + 2 * C₂) / 3 ≤ SA := by linarith
  refine h3.trans ?_
  have hfin := FibF.finite_qv_le (K := K) (Pchi K M χ) y
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hSA]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun 𝔭 _ _ => hq 𝔭
  intro 𝔭 h𝔭
  obtain ⟨h𝔭U, h𝔭P⟩ := Finset.mem_filter.1 h𝔭
  exact hfin.mem_toFinset.2 ⟨h𝔭P, (mem_splitUpTo.1 h𝔭U).2⟩

/-- `nc:eq:patterns` from the two (L) statements on primes. -/
theorem patternCount_of_charMertens (𝔞 : FI K) (hSM : SplitMertens K) (hCM : CharMertens K) :
    PatternCount K 𝔞 :=
  patternCount_of_thickChar K 𝔞 (thickChar_of_charMertens K hSM hCM)

/-- "Every pattern occurs" from the two (L) statements on primes. -/
theorem patternsOccur_of_charMertens (𝔞 : FI K) (hSM : SplitMertens K) (hCM : CharMertens K) :
    PatternsOccur K 𝔞 :=
  patternsOccur_of_thickChar K 𝔞 (thickChar_of_charMertens K hSM hCM)

/-- Steps 1-6 of the proof of Proposition `nc:prop:F` (`PF.propFTypical_of_steps`) with
`PatternCount` replaced by the two (L) statements on primes. -/
theorem propFTypical_of_charMertens (𝔞 : FI K) (hW : WithinPattern K 𝔞) (hSM : SplitMertens K)
    (hCM : CharMertens K) (hA : PatternAverage K 𝔞) : FibF.PropFTypical K 𝔞 :=
  propFTypical_of_steps K 𝔞 hW (patternCount_of_charMertens K 𝔞 hSM hCM) hA

end
end PFC
end PartIV
end ArithmeticRigidity

/-
Assertion B of Price's manuscript: the last paragraph of the proof.

Manuscript: T. Price, Hexagon 2612.03581v1, end of Section 25.6. Report:
`arithmetic-rigidity/assertion-b/assertion-b.pdf` in this repository, end of Section 5.2.

The proof of Assertion B ends as follows. "In both cases a subset of size `≫_δ n` has the
claimed box with parameter `R^20` using the relabeled input size in its volume bound.
Increasing by a constant depending only on `δ` accommodates the size of that subset itself.
Since `R^20 = L^{δ/5}`, this fits `L^δ` for the original size."

This file proves that paragraph.

* `isBoxData_of_bound`: the conditions of a box of parameter `T` for a set `S`, with a
  number `n ≤ e^u |S|` in place of `|S|` in the bound for the product of the radii, give a
  box of every parameter `T' ≥ T + u` for `S`.
* `PriceBCore c`: the statement `PriceB c` of `PriceB.lean` with the conclusion replaced by
  what the proof produces before its last paragraph: a subset `S` of at least `c₀ n` points
  and a box of parameter `L^{δ/5}` for it, with `n = |P|` in the bound for the product of
  the radii.
* `priceB_of_core`: for `c > 1/2`, `PriceBCore c` implies `PriceB c`.

So a formal proof of Assertion B has to prove `PriceBCore (9/10)`, or `PriceBCore 1` with
the cut of Section 25.6 moved. Nothing in Sections 9 to 25 is proved here.
-/
import ArithmeticRigidity.PriceB

open NumberField

namespace ArithmeticRigidity.AssertionB

/-- **A box counted with `n` is a box for the subset.** Suppose that the data
`(a, b, K₀, 𝔞, R)` satisfy the conditions of a box of parameter `T` for the set `S`
(`IsBoxData`), except that the product of the radii is bounded by `n e^T N𝔞` with some
number `n` in place of `|S|`. If `n ≤ e^u |S|` and `u ≥ 0`, the data are a box of every
parameter `T' ≥ T + u` for `S`. -/
theorem isBoxData_of_bound {S : Finset ℂ} {T T' n u : ℝ} {a b : ℂ}
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀} {R : (K₀ →+* ℂ) → ℝ}
    (hu : 0 ≤ u) (hn : n ≤ Real.exp u * S.card) (hT : T + u ≤ T')
    (hdisc : Real.log |(NumberField.discr K₀ : ℝ)| ≤ T)
    (hprod : ∏ σ : K₀ →+* ℂ, R σ
      ≤ n * Real.exp T * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ))
    (hpts : ∀ z ∈ S, ∃ h : a * z + b ∈ K₀,
      (∀ σ : K₀ →+* ℂ, ‖σ ⟨a * z + b, h⟩‖ ≤ R σ) ∧
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧ (m : K₀) * ⟨a * z + b, h⟩ ∈ 𝔞) :
    IsBoxData S T' a b K₀ 𝔞 R := by
  have hN : (0 : ℝ) ≤ ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg 𝔞
  have hTT' : T ≤ T' := by linarith
  refine ⟨hdisc.trans hTT', hprod.trans ?_, fun z hz => ?_⟩
  · have h1 : n * Real.exp T ≤ S.card * Real.exp T' := by
      calc n * Real.exp T ≤ Real.exp u * S.card * Real.exp T :=
            mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
        _ = S.card * Real.exp (T + u) := by
            rw [Real.exp_add]
            ring
        _ ≤ S.card * Real.exp T' :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hT) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 hN
  · obtain ⟨hmem, hσ, m, hm1, hm2, hm3⟩ := hpts z hz
    exact ⟨hmem, hσ, m, hm1, hm2.trans (Real.exp_le_exp.2 hTT'), hm3⟩

/-- **What the proof of Assertion B produces before its last paragraph**, with proportion
`c`. For all `C`, all `δ > 0` and all `c₀ < c` there is `n₁` such that every set `P` of
`n ≥ n₁` points with `D(P) ≤ C n / √L` that lies, after a similarity, in a
conjugation-stable number field of degree at most `100 W²`, has a subset `S` of at least
`c₀ n` points with the following data: a conjugation-stable number field `K₀` of degree at
most `100 W²`, a direct similarity `z ↦ a z + b`, a nonzero fractional ideal `𝔞` of `K₀`,
and radii `R_σ`, such that, with `T = L^{δ/5}`,

* `log |disc K₀| ≤ T`;
* `∏_σ R_σ ≤ n e^T N𝔞`, with `n = |P|` and not `|S|`;
* every `z' = a z + b`, `z ∈ S`, lies in `K₀`, has `|σ z'| ≤ R_σ` for all `σ`, and has an
  integer `1 ≤ m ≤ e^T` with `m z' ∈ 𝔞`.

Here `L` and `W` are those of `P`. In the manuscript the parameter is `R^20 = L^{δ/5}` for a
relabelled set with at most `n` points, whose `L` is at most that of `P`; this is the same
statement with the larger numbers. -/
def PriceBCore (c : ℝ) : Prop :=
  ∀ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ c₀ : ℝ, c₀ < c → ∃ n₁ : ℕ,
    ∀ P : Finset ℂ, n₁ ≤ P.card → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ S ⊆ P, c₀ * P.card ≤ S.card ∧
        ∃ K₀ : IntermediateField ℚ ℂ, ∃ hfin : FiniteDimensional ℚ K₀,
          haveI : NumberField K₀ := numberFieldOfFinite K₀ hfin
          (Module.finrank ℚ K₀ : ℝ) ≤ 100 * Wof P ^ 2 ∧ ConjStable K₀ ∧
          ∃ a b : ℂ, a ≠ 0 ∧
          ∃ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀, 𝔞 ≠ 0 ∧
          ∃ R : (K₀ →+* ℂ) → ℝ, IsRadii K₀ R ∧
            Real.log |(NumberField.discr K₀ : ℝ)| ≤ Lof P ^ (δ / 5) ∧
            ∏ σ : K₀ →+* ℂ, R σ ≤ P.card * Real.exp (Lof P ^ (δ / 5))
              * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ∧
            ∀ z ∈ S, ∃ h : a * z + b ∈ K₀,
              (∀ σ : K₀ →+* ℂ, ‖σ ⟨a * z + b, h⟩‖ ≤ R σ) ∧
              ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (Lof P ^ (δ / 5)) ∧
                (m : K₀) * ⟨a * z + b, h⟩ ∈ 𝔞

/-- For `x ≥ 2`, `x + 1 ≤ x^5`. -/
theorem add_one_le_pow_five {x : ℝ} (hx : 2 ≤ x) : x + 1 ≤ x ^ 5 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have h5 : x ^ 5 = x * x ^ 4 := by ring
  have h16 : x * 16 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- If `L ≥ 2^{5/δ}`, `δ > 0`, then `L^{δ/5} + 1 ≤ L^δ`. -/
theorem rpow_fifth_add_one_le {L δ : ℝ} (hδ : 0 < δ) (hL : (2 : ℝ) ^ (5 / δ) ≤ L) :
    L ^ (δ / 5) + 1 ≤ L ^ δ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (5 / δ) := Real.rpow_pos_of_pos (by norm_num) _
  have hL0 : 0 < L := lt_of_lt_of_le h2 hL
  have hx : 2 ≤ L ^ (δ / 5) := by
    have h := Real.rpow_le_rpow h2.le hL (by positivity : (0 : ℝ) ≤ δ / 5)
    have e : ((2 : ℝ) ^ (5 / δ)) ^ (δ / 5) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      have : 5 / δ * (δ / 5) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [e] at h
    exact h
  have e5 : L ^ δ = (L ^ (δ / 5)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  rw [e5]
  exact add_one_le_pow_five hx

/-- **The last paragraph of the proof of Assertion B.** For `c > 1/2`, the statement
`PriceBCore c` implies `PriceB c`: the subset has at least `n / 2` points, so its box of
parameter `L^{δ/5}`, counted with `n`, is a box of parameter `L^{δ/5} + 1 ≤ L^δ` for the
subset itself. -/
theorem priceB_of_core {c : ℝ} (hc : 1 / 2 < c) (h : PriceBCore c) : PriceB c := by
  intro C δ hδ c₀ hc₀
  obtain ⟨n₁, hn₁⟩ := h C δ hδ (max c₀ (1 / 2)) (max_lt hc₀ hc)
  obtain ⟨n₀, hn₀⟩ := PriceDeduction.large_n ((2 : ℝ) ^ (5 / δ))
  refine ⟨max n₁ n₀, fun P hP hF hK => ?_⟩
  have hP₁ : n₁ ≤ P.card := le_trans (le_max_left _ _) hP
  have hP₀ : n₀ ≤ P.card := le_trans (le_max_right _ _) hP
  obtain ⟨S, hSP, hcard, K₀, hfin, hdeg, hconj, a, b, ha, 𝔞, h𝔞, R, hR, hdisc, hprod, hpts⟩ :=
    hn₁ P hP₁ hF hK
  have hL : (2 : ℝ) ^ (5 / δ) ≤ Lof P := (hn₀ P.card hP₀).2.1
  have hn0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  -- the subset has at least `c₀ n` points and at least `n / 2` points
  have hcard₀ : c₀ * P.card ≤ S.card :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) hcard
  have hhalf : (1 / 2 : ℝ) * P.card ≤ S.card :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0) hcard
  have he : (P.card : ℝ) ≤ Real.exp 1 * S.card := by
    have h1 := Real.exp_one_gt_d9
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  refine ⟨S, hSP, hcard₀, Module.finrank ℚ K₀, hdeg, K₀, rfl, hfin, hconj, a, b, ha, 𝔞, h𝔞,
    R, hR, ?_⟩
  have : NumberField K₀ := numberFieldOfFinite K₀ hfin
  exact isBoxData_of_bound (by norm_num) he (rpow_fifth_add_one_le hδ hL) hdisc hprod hpts

end ArithmeticRigidity.AssertionB

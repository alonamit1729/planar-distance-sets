/-
Price's Assertion B: the statement that a formal proof should target, and what it gives.

Report: `arithmetic-rigidity/assertion-b/assertion-b.pdf` in this repository, a reading of the
proof of Assertion B in Price's manuscript (Hexagon 2612.03581v1: Sections 2, 5, 6, 8.5, 8.6 and
9 to 25) with its constants. This file states the uniform statement `B(c)` of Section 2.3 of the
report and proves the two deductions of its Section 9. Nothing here is assumed: there is no
`sorry`. `PriceB` itself is a statement here, not a theorem. Since 2 January 2027, `PriceB (9/10)`,
copied word for word, is proved in Lean 4.35.0 from Price's own Lean library extended to every
ratio bound (`arithmetic-rigidity/price-library/every-ratio/`); this project (Lean 4.37.1) cannot
import that library, so the theorems below keep `PriceB` as a hypothesis.

* `PriceB c`: for every constant `C` in the bound on distances, every `δ > 0` and every
  `c₀ < c` there is `n₁` such that every set `P` of `n ≥ n₁` points with `D(P) ≤ C n / √L` that
  lies, after a similarity, in a conjugation-stable number field of degree at most `100 W²` has
  a subset of at least `c₀ n` points that admits a box of parameter `L^δ` and some degree at
  most `100 W²`. Here `L = log (2n)` and `W = log L` are those of `P`.

  According to the report, the proof in the manuscript gives `PriceB (9/10)`, and gives
  `PriceB 1` when the cut of its Section 25.6 is moved. The printed Assertion B (a sequence of
  sets with `D(P) = o(n / √L)`, an unspecified proportion) does not imply (P2).

* `priceP2_of_priceB`: `PriceB (9/10)` implies (P2) of Hypothesis `qr:hyp:P` (`PriceP2 δ₀`) for
  every `δ₀ > 0`.
* `prop39_of_priceB`: (P1) and `PriceB c` with `c > 1/5` imply Goel's Proposition 3.9 for the
  distance constant `1` and every `δ > 0` (`PlanarDistinctDistances.Prop39 1 δ`), which is the
  form that the deduction of Theorem D uses (`goelHypothesis_of_inputs` at `C = 1`).
* `liesInField_of_fewDistances`: for every constant `C`, the field hypothesis of `PriceB` holds
  for all large sets with `D(P) ≤ C n / √L`. This is Assertion A at the constant `C`
  (`AssertionA.every_constant`), a theorem of this library since 31 December 2026: the proof is
  the Lean package `priceEntropy24` of ChatGPT (GPT-6.3 Astra).
* `prop39_of_priceB_of_constant`: so `PriceB c` with `c > 1/5` alone implies Goel's Proposition
  3.9 for every distance constant `C` and every `δ > 0`.
* `goelInputA_of_priceB`: `PriceB c` with `c > 1/5` and Goel's Proposition 4.5 (Assertion C) for
  every constant `C ≥ 1` imply `GoelInputA`, the one input of Goel's structure theorem that this
  library does not prove.
* `priceBoxIn_of_admitsBoxWithField`: a box in the sense of `Price.lean` is a box in the sense
  of Goel's `PriceBoxIn`, with the similarity of the box as the two extra arguments.

Why the quantifiers are in this order. `n₁` may depend on `C`, `δ` and `c₀`. The constant `C`
ranges over all reals: for `C ≤ 1` the statement follows from `C = 1`, and for `C > 1` the
field hypothesis is not supplied by Assertion A as printed. It is Goel's Proposition 3.4, and it
is proved here as `liesInField_of_fewDistances`. The degree of the box need not be the degree of
the field in which `P` lies.
-/
import ArithmeticRigidity.PriceDeduction
import ArithmeticRigidity.GoelBridge

open PlanarDistinctDistances (DistBound PriceBoxIn Prop39 Prop45)

namespace ArithmeticRigidity

/-- Statement `B(c)`: Price's Assertion B, uniform in the set, for every fixed constant in the
bound on distances, with every proportion below `c`. -/
def PriceB (c : ℝ) : Prop :=
  ∀ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ c₀ : ℝ, c₀ < c → ∃ n₁ : ℕ,
    ∀ P : Finset ℂ, n₁ ≤ P.card → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ S ⊆ P, c₀ * P.card ≤ S.card ∧ AdmitsBoxDegLE S (Lof P ^ δ) (100 * Wof P ^ 2)

/-- A smaller proportion is a weaker statement. -/
theorem PriceB.mono {c c' : ℝ} (h : c' ≤ c) (hB : PriceB c) : PriceB c' :=
  fun C δ hδ c₀ hc₀ => hB C δ hδ c₀ (lt_of_lt_of_le hc₀ h)

/-- `PriceB (9/10)` implies (P2) of Hypothesis `qr:hyp:P`, for every `δ₀ > 0`. -/
theorem priceP2_of_priceB {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hB : PriceB (9 / 10)) : PriceP2 δ₀ := by
  intro c₁ _ c₀ hc₀
  have h09 : (0.9 : ℝ) = 9 / 10 := by norm_num
  exact ⟨δ₀ / 6, by positivity, by linarith,
    hB c₁ (δ₀ / 6) (by positivity) c₀ (by rw [← h09]; exact hc₀)⟩

/-- A box in the sense of `Price.lean` is a box in the sense of Goel's `PriceBoxIn`: the two
definitions list the same conditions, and Goel's takes the similarity as an argument. -/
theorem priceBoxIn_of_admitsBoxWithField {S : Finset ℂ} {T : ℝ} {K : IntermediateField ℚ ℂ}
    (h : AdmitsBoxWithField S T K) : ∃ γ β : ℂ, PriceBoxIn S T K γ β := by
  obtain ⟨hfin, hconj, a, b, ha, 𝔞, h𝔞, R, hR, hdisc, hprod, hpts⟩ := h
  exact ⟨a, b, hfin, ha, hconj, hdisc, 𝔞, h𝔞, R, hR.1, hR.2, hprod, hpts⟩

/-- (P1) and `PriceB c` with `c > 1/5` imply Goel's Proposition 3.9 for the distance constant
`1` and every `δ > 0`. -/
theorem prop39_of_priceB {c : ℝ} (hc : 1 / 5 < c) (h1 : PriceP1) (hB : PriceB c)
    {δ : ℝ} (hδ : 0 < δ) : Prop39 1 δ := by
  obtain ⟨nA, hA⟩ := h1
  obtain ⟨n₁, h⟩ := hB 1 δ hδ (1 / 5) hc
  refine ⟨max (max nA n₁) 2, fun P hP hD => ?_⟩
  have hF : FewDistances 1 P := (fewDistances_iff_distBound 1 P).2 hD
  have hnA : nA ≤ P.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hn₁ : n₁ ≤ P.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have h2 : 2 ≤ P.card := le_trans (le_max_right _ _) hP
  obtain ⟨S, hSP, hcard, d, hd, K, hK, hbox⟩ :=
    h P hn₁ hF (PriceDeduction.liesInField_of_P1 hA P hnA h2 hF)
  obtain ⟨γ, β, hG⟩ := priceBoxIn_of_admitsBoxWithField hbox
  refine ⟨S, hSP, by linarith, K, γ, β, hG, ?_⟩
  rw [hK]
  exact hd

/-! ### With Assertion A at every constant -/

/-- **The field hypothesis of `PriceB` at every constant.** For every real `C` there is `n_A`
such that every set of `n ≥ n_A` points with `D(P) ≤ C n / √L` lies, after a similarity, in a
conjugation-stable number field of degree at most `100 W²`. This is Assertion A at the
constant `C` (`AssertionA.every_constant`) for sets that are not normalized. -/
theorem liesInField_of_fewDistances (C : ℝ) :
    ∃ nA : ℕ, ∀ P : Finset ℂ, nA ≤ P.card → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) := by
  obtain ⟨nA, hA⟩ := AssertionA.every_constant C
  exact ⟨max nA 2, fun P hP hF => PriceDeduction.liesInField_of_P1 hA P
    ((le_max_left _ _).trans hP) ((le_max_right _ _).trans hP) hF⟩

/-- `PriceB c` with `c > 1/5` implies Goel's Proposition 3.9 for every distance constant `C`
and every `δ > 0`. -/
theorem prop39_of_priceB_of_constant {c : ℝ} (hc : 1 / 5 < c) (hB : PriceB c) (C : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : Prop39 C δ := by
  obtain ⟨nA, hA⟩ := liesInField_of_fewDistances C
  obtain ⟨n₁, h⟩ := hB C δ hδ (1 / 5) hc
  refine ⟨max nA n₁, fun P hP hD => ?_⟩
  have hF : FewDistances C P := (fewDistances_iff_distBound C P).2 hD
  obtain ⟨S, hSP, hcard, d, hd, K, hK, hbox⟩ :=
    h P ((le_max_right _ _).trans hP) hF (hA P ((le_max_left _ _).trans hP) hF)
  obtain ⟨γ, β, hG⟩ := priceBoxIn_of_admitsBoxWithField hbox
  refine ⟨S, hSP, by linarith, K, γ, β, hG, ?_⟩
  rw [hK]
  exact hd

/-- `PriceB c` with `c > 1/5` and Goel's Proposition 4.5 for every constant `C ≥ 1` give
`GoelInputA`, which is Goel's Propositions 3.9 and 4.5 for every constant `C ≥ 1`. -/
theorem goelInputA_of_priceB {c : ℝ} (hc : 1 / 5 < c) (hB : PriceB c)
    (hC : ∀ C : ℝ, 1 ≤ C → Prop45 C) : GoelInputA :=
  ⟨fun C _ _ hδ _ => prop39_of_priceB_of_constant hc hB C hδ, hC⟩

end ArithmeticRigidity

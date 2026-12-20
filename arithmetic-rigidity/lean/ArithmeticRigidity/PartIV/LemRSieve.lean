/-
# Part IV, Lemma `nc:lem:R`: the sieve hypotheses and the upper bound `nc:eq:R1`

Paper: `hexagon/part4.tex`, Lemma `nc:lem:R` and items 0, 2, 4 of its proof; `part3.tex`,
Lemma `cm:lem:splitsieve`, `cm:eq:Vlower`, `cm:eq:Lambdab`, `cm:eq:absorb`, and
"Proof of `cm:eq:R1`".

## Hypotheses defined here (nothing is asserted)

* (`SplitSieve K 𝔞` is PROVED in `LemRParams.lean` (`splitSieve_of`) from (P) `SplitPair K`
  (`LemRIdeals.lean`) and (L) `BlockMertens K`; here it is a hypothesis.)
* **(P)** `SplitSieve K 𝔞`: Lemma `cm:lem:splitsieve` (the block sieve for split primes; item 0
  of the proof of `nc:lem:R`: "no change") together with the remark after `cm:eq:Lambdab`
  (for every `η` there is an even `b ≤ C_g log(2/η)` with `ε_b ≤ η`). The coefficients are real
  numbers with `|a_𝔠| ≤ 1` (the paper: values in `{-1, 0, 1}`); the level is
  `N𝔠 ≤ D₀ z^{4b+12}` (the paper: `D_b² = w₀^{2gw₀} z^{4b+12}`); `ε_b` is any function with the
  two properties used (the paper: `ε_b = Λ_g(b) e^{Λ_g(b)}`). The proof in the paper is
  combinatorial (Lemmas `cm:lem:comb`, `cm:lem:mainterms`) except for the choice of `w₀`, which
  uses Mertens' theorem for `ℚ`.
* **(L)** `VLower K`: `cm:eq:Vlower`, `V_𝒬 ≥ c (log 2z)^{-2g}` when all primes of `𝒬` have norm
  at most `z` (Mertens' theorem (M_ℚ) and "at most `g` primes of `F` above each rational
  prime").

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* `absorb`: `B x^{1-κ} (log 2x)^A log x ≤ x` for `x ≥ Y₀(κ, A, B)` (`cm:eq:absorb`);
* `R1Balanced K 𝔞 c`: the first half of `LemmaRBalanced` (`nc:eq:R1` for balanced radii);
* **`r1Balanced_of : 𝔞 ≠ 0 → SplitSieve K 𝔞 → VLower K → R1Balanced K 𝔞 c`**, with
  `γ₁ = 1/(8 · 2g · (4b+12))`.

## ISSUES

1. **The exponent of the level.** The paper takes `γ_b = 1/(50(2b+6))`, so that the level is
   `Δ = 𝓎^{1/10}`, and bounds the error by
   `ϱ^{2g-1} ∑_{N𝔠 ≤ Δ} N𝔠^{-1+1/2g} ≪ 𝓎^{1-1/2g+1/(20g)} (log 𝓎)^{2g-1}`. Here the cruder
   bound `ϱ^{2g-1} τ_K(Δ)` is used, with `Δ = D₀ 𝓎^{1/(4·2g)}`, i.e.
   `γ₁ = 1/(8·2g·(4b+12))`; this changes the constant `c_g` only (it still depends on `g`
   alone... on `K` through `2g` and the constant `C_g` of `SplitSieve`).
2. `N𝔢 ≤ log 𝓎` is used only through `N𝔢 ≤ log 𝓎` in `cm:eq:absorb`, as in the paper.
3. In `cm:eq:R1` the term `y = 0` does not occur (`ρ_𝒬(0) = 0`); the paper's display
   `∑_{0≠y} ϑ^+(y) = ∑_𝔠 a^+_𝔠 #(𝔢𝔠𝔞 ∩ P(Y) ∖ 0)` and its `+ 𝓎^{1/9}` are the term `- a_𝔠`
   in `weighted_count`.
-/
import ArithmeticRigidity.PartIV.LemRCount

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemR

open PartIII Geo Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## An elementary inequality (`cm:eq:absorb`) -/

theorem absorb {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (A : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ x : ℝ, Y₀ ≤ x →
      B * x ^ (1 - κ) * Real.log (2 * x) ^ A * Real.log x ≤ x := by
  set δ : ℝ := κ / (2 * (A + 1)) with hδ
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    nlinarith
  set B' : ℝ := B * (2 / δ) ^ (A + 1) with hB'
  have hB'0 : 0 < B' := by positivity
  refine ⟨max 3 (B' ^ (2 / κ)), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxB : B' ^ (2 / κ) ≤ x := (le_max_right _ _).trans hx
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 _
  have h1 : Real.log x ≤ 2 * x ^ δ / δ := by
    have := Real.log_le_rpow_div hx0.le hδ0
    refine this.trans ?_
    rw [div_le_div_iff_of_pos_right hδ0]
    linarith
  have h2 : Real.log (2 * x) ≤ 2 * x ^ δ / δ := by
    have := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * x) hδ0
    refine this.trans ?_
    rw [div_le_div_iff_of_pos_right hδ0, Real.mul_rpow (by norm_num) hx0.le]
    refine mul_le_mul_of_nonneg_right ?_ hxδ.le
    calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have hl1 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have h3 : Real.log (2 * x) ^ A * Real.log x ≤ (2 * x ^ δ / δ) ^ (A + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hl2 h2 A) h1 hl1 (by positivity)
  have h4 : (2 * x ^ δ / δ) ^ (A + 1) = (2 / δ) ^ (A + 1) * x ^ (κ / 2) := by
    rw [show 2 * x ^ δ / δ = 2 / δ * x ^ δ by ring, mul_pow, ← Real.rpow_natCast (x ^ δ),
      ← Real.rpow_mul hx0.le]
    congr 2
    rw [hδ]
    push_cast
    field_simp
  have h5 : B' ≤ x ^ (κ / 2) := by
    calc B' = (B' ^ (2 / κ)) ^ (κ / 2) := by
          rw [← Real.rpow_mul hB'0.le]
          have : 2 / κ * (κ / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ x ^ (κ / 2) := Real.rpow_le_rpow (by positivity) hxB (by positivity)
  have hx1 : 0 < x ^ (1 - κ) := Real.rpow_pos_of_pos hx0 _
  have hxk : 0 < x ^ (κ / 2) := Real.rpow_pos_of_pos hx0 _
  have h6 : x ^ (1 - κ) * x ^ (κ / 2) * x ^ (κ / 2) = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have : 1 - κ + κ / 2 + κ / 2 = 1 := by ring
    rw [this, Real.rpow_one]
  calc B * x ^ (1 - κ) * Real.log (2 * x) ^ A * Real.log x
      = B * x ^ (1 - κ) * (Real.log (2 * x) ^ A * Real.log x) := by ring
    _ ≤ B * x ^ (1 - κ) * ((2 / δ) ^ (A + 1) * x ^ (κ / 2)) := by
        rw [← h4]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = x ^ (1 - κ) * x ^ (κ / 2) * B' := by rw [hB']; ring
    _ ≤ x ^ (1 - κ) * x ^ (κ / 2) * x ^ (κ / 2) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = x := h6

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## The hypotheses -/

/-- The conclusions (i), (ii), (iii) of Lemma `cm:lem:splitsieve` for coefficients `a⁺`, `a^ℰ`,
with level `D` and loss `η`. -/
def SplitSieveAt (𝔞 : FI) (𝒬 : Finset (PrimeF K)) (D η : ℝ) (aP aE : Ideal (𝓞 K.K) → ℝ) : Prop :=
  (∀ 𝔠, |aP 𝔠| ≤ 1 ∧ |aE 𝔠| ≤ 1) ∧
  (∀ 𝔠, aP 𝔠 ≠ 0 ∨ aE 𝔠 ≠ 0 → 𝔠 ≠ ⊥ ∧
    (∀ 𝔓 : PrimeK K, 𝔠 ≤ 𝔓.asIdeal → ∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) ∧ (Ideal.absNorm 𝔠 : ℝ) ≤ D) ∧
  (∀ y : K.K, y ∈ 𝔞 → y ≠ 0 → sieveInd K 𝔞 𝒬 y ≤ theta K 𝔞 aP y ∧
    theta K 𝔞 aP y - sieveInd K 𝔞 𝒬 y ≤ theta K 𝔞 aE y) ∧
  (sieveV K 𝒬 ≤ ∑ᶠ 𝔠 : Ideal (𝓞 K.K), aP 𝔠 / (Ideal.absNorm 𝔠 : ℝ) ∧
    ∑ᶠ 𝔠 : Ideal (𝓞 K.K), aP 𝔠 / (Ideal.absNorm 𝔠 : ℝ) ≤ (1 + η) * sieveV K 𝒬) ∧
  (0 ≤ ∑ᶠ 𝔠 : Ideal (𝓞 K.K), aE 𝔠 / (Ideal.absNorm 𝔠 : ℝ) ∧
    ∑ᶠ 𝔠 : Ideal (𝓞 K.K), aE 𝔠 / (Ideal.absNorm 𝔠 : ℝ) ≤ η * sieveV K 𝒬)

/-- **(P) Lemma `cm:lem:splitsieve`** (sieve for split primes), with the choice of `b` after
`cm:eq:Lambdab`: there are `D₀ = w₀^{2gw₀}`, `C_g` and `ε_b` such that (1) for every `η ∈ (0,1)`
there is an even `b ≥ 2`, `b ≤ C_g log(2/η)`, with `ε_b ≤ η`; (2) for `z ≥ 2`, a set `𝒬` of
split primes of norm at most `z` and even `b ≥ 2` there are coefficients `a⁺_𝔠`, `a^ℰ_𝔠` with
(i) support on products of primes above `𝒬` of norm at most `D₀ z^{4b+12}`,
(ii) `0 ≤ ϑ⁺(y) - ρ_𝒬(y) ≤ ℰ(y)` for `y ∈ 𝔞 ∖ 0`,
(iii) `V_𝒬 ≤ ∑ a⁺_𝔠/N𝔠 ≤ (1 + ε_b) V_𝒬`, `0 ≤ ∑ a^ℰ_𝔠/N𝔠 ≤ ε_b V_𝒬`. -/
def SplitSieve (𝔞 : FI) : Prop :=
  ∃ (D₀ Cg : ℝ) (ε : ℕ → ℝ), 1 ≤ D₀ ∧ 0 < Cg ∧
    (∀ η : ℝ, 0 < η → η < 1 → ∃ b : ℕ, 2 ≤ b ∧ Even b ∧ (b : ℝ) ≤ Cg * Real.log (2 / η) ∧
      ε b ≤ η) ∧
    ∀ (z : ℝ) (𝒬 : Finset (PrimeF K)) (b : ℕ), 2 ≤ z →
      (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) → 2 ≤ b → Even b →
      ∃ aP aE : Ideal (𝓞 K.K) → ℝ, SplitSieveAt K 𝔞 𝒬 (D₀ * z ^ (4 * b + 12)) (ε b) aP aE

/-- **(L) `cm:eq:Vlower`**: `V_𝒬 ≥ c (log 2z)^{-2g}` if all primes of `𝒬` have norm at most `z`
(Mertens' theorem for `ℚ`). -/
def VLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (z : ℝ) (𝒬 : Finset (PrimeF K)), 2 ≤ z →
    (∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ z) → c / Real.log (2 * z) ^ K.degree ≤ sieveV K 𝒬

/-- **`nc:eq:R1` for balanced radii**: the first half of `LemmaRBalanced`. -/
def R1Balanced (𝔞 : FI) (c : ℝ) : Prop :=
  ∃ cg : ℝ, 0 < cg ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 → ∃ γ₁ Y₀ : ℝ,
    0 < γ₁ ∧ γ₁ < 1 ∧ cg / Real.log (2 / ε₁) ≤ γ₁ ∧
    ∀ (Y : (K.K →+* ℂ) → ℝ) (z : ℝ) (𝒬 : Finset (PrimeF K)), IsRadii K.K Y →
      IsBalanced K c Y → Y₀ ≤ xR K Y →
      2 ≤ z → z ≤ xR K Y ^ (2 * γ₁) → (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) →
      ∀ 𝔢 : Ideal (𝓞 K.K), 𝔢 ≠ ⊥ → (Ideal.absNorm 𝔢 : ℝ) ≤ Real.log (xR K Y) →
        (∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) → ¬ 𝔢 ≤ 𝔓.asIdeal) →
        ∑ᶠ y ∈ {y : K.K | y ∈ (𝔢 : FI) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y},
            sieveInd K 𝔞 𝒬 y
          ≤ (1 + ε₁) * sieveV K 𝒬 * (volBox K Y / (Ideal.absNorm 𝔢 * covolA K 𝔞))

/-! ## The error terms -/

/-- `κ = 3/(4 · 2g)`: all error terms are `O(𝓎^{1-κ})`. -/
def kap : ℝ := 3 / (4 * (K.degree : ℝ))

theorem kap_pos : 0 < kap K := by
  have : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  unfold kap; positivity

theorem kap_le_one : kap K ≤ 1 := by
  have h : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  unfold kap
  rw [div_le_one (by positivity)]
  linarith

/-- **Sums of sieve weights of level `D₀ 𝓎^{1/(4·2g)}`** over `𝔢𝔞 ∩ 𝔅(Y) ∖ 0`:
`|∑_{y} ϑ_a(y) - (vol 𝔅(Y)/(N𝔢 covol 𝔞)) ∑_𝔠 a_𝔠/N𝔠| ≤ C 𝓎^{1-κ}`. -/
theorem level_error {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : (K.K →+* ℂ) → ℝ) (hY : IsRadii K.K Y), IsBalanced K c Y →
      1 ≤ xR K Y → ∀ (𝒬 : Finset (PrimeF K)) (𝔢 : Ideal (𝓞 K.K)) (h𝔢 : 𝔢 ≠ ⊥),
      (∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) → ¬ 𝔢 ≤ 𝔓.asIdeal) →
      ∀ a : Ideal (𝓞 K.K) → ℝ, (∀ 𝔠, |a 𝔠| ≤ 1) →
      (∀ 𝔠, a 𝔠 ≠ 0 → 𝔠 ≠ ⊥ ∧ (∀ 𝔓 : PrimeK K, 𝔠 ≤ 𝔓.asIdeal → ∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) ∧
        (Ideal.absNorm 𝔠 : ℝ) ≤ D₀ * xR K Y ^ (1 / (4 * (K.degree : ℝ)))) →
      |∑ y ∈ (nzPts_finite h𝔞 h𝔢 hY).toFinset, theta K 𝔞 a y
          - volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞)
            * ∑ᶠ 𝔠 : Ideal (𝓞 K.K), a 𝔠 / (Ideal.absNorm 𝔠 : ℝ)|
        ≤ C * xR K Y ^ (1 - kap K) := by
  obtain ⟨Cw, hCw, hw⟩ := weighted_count K h𝔞 c
  obtain ⟨Cτ, hCτ, hτ⟩ := ideal_count_le K
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  refine ⟨Cτ * D₀ * (Cw * 2), by positivity, fun Y hY hbal hx1 𝒬 𝔢 h𝔢 hcop𝔢 a ha hsupp => ?_⟩
  have hx0 : 0 < xR K Y := by linarith
  set x := xR K Y with hx
  set D := D₀ * x ^ (1 / (4 * (K.degree : ℝ))) with hD
  have hxp : 1 ≤ x ^ (1 / (4 * (K.degree : ℝ))) := Real.one_le_rpow hx1 (by positivity)
  have hD1 : 1 ≤ D := by nlinarith
  set T := (idealsLe K D).filter fun 𝔠 => a 𝔠 ≠ 0 with hT
  have hTsupp : ∀ 𝔠, a 𝔠 ≠ 0 → 𝔠 ∈ T := fun 𝔠 h𝔠 =>
    Finset.mem_filter.2 ⟨(mem_idealsLe (by linarith)).2 (hsupp 𝔠 h𝔠).2.2, h𝔠⟩
  have hTcop : ∀ 𝔠 ∈ T, 𝔠 ≠ ⊥ ∧ IsCoprime 𝔢 𝔠 := fun 𝔠 h𝔠 => by
    have h1 := hsupp 𝔠 (Finset.mem_filter.1 h𝔠).2
    exact ⟨h1.1, isCoprime_of_primes hcop𝔢 h1.1 h1.2.1⟩
  have hmain := hw Y hY hbal 𝔢 h𝔢 T hTcop a ha hTsupp
  rw [finsum_div_eq_sum hTsupp]
  refine hmain.trans ?_
  have hcard : (T.card : ℝ) ≤ Cτ * D := by
    refine le_trans ?_ (hτ D hD1)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hxs : 1 ≤ x ^ (1 - 1 / (K.degree : ℝ)) := by
    refine Real.one_le_rpow hx1 ?_
    rw [sub_nonneg, div_le_one hd0]
    exact_mod_cast degree_pos K
  have hpow : x ^ (1 / (4 * (K.degree : ℝ))) * x ^ (1 - 1 / (K.degree : ℝ)) = x ^ (1 - kap K) := by
    rw [← Real.rpow_add hx0]
    congr 1
    unfold kap
    field_simp
    ring
  calc (T.card : ℝ) * (Cw * (1 + x ^ (1 - 1 / (K.degree : ℝ))))
      ≤ Cτ * D * (Cw * (2 * x ^ (1 - 1 / (K.degree : ℝ)))) := by
        refine mul_le_mul hcard ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hCw.le
    _ = Cτ * D₀ * (Cw * 2) * (x ^ (1 / (4 * (K.degree : ℝ))) * x ^ (1 - 1 / (K.degree : ℝ))) := by
        rw [hD]; ring
    _ = Cτ * D₀ * (Cw * 2) * x ^ (1 - kap K) := by rw [hpow]

/-- **`cm:eq:absorb`**: the error terms `C 𝓎^{1-κ}` are at most
`ε V_𝒬 vol 𝔅(Y)/(N𝔢 covol 𝔞)` for `𝓎 ≥ Y₀`, when `z ≤ 𝓎` and `N𝔢 ≤ log 𝓎`. -/
theorem small_error (hV : VLower K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → Y₀ ≤ xR K Y →
      ∀ (z : ℝ) (𝒬 : Finset (PrimeF K)), 2 ≤ z → z ≤ xR K Y → (∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ z) →
      ∀ 𝔢 : Ideal (𝓞 K.K), 𝔢 ≠ ⊥ → (Ideal.absNorm 𝔢 : ℝ) ≤ Real.log (xR K Y) →
      C * xR K Y ^ (1 - kap K)
        ≤ ε * (sieveV K 𝒬 * (volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞))) := by
  obtain ⟨c₀, hc₀, hVl⟩ := hV
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, K.degree = A := ⟨_, rfl⟩
  rw [hAdef] at hVl
  have hA := covolA_pos K h𝔞
  have hV₁ := volBox_one_pos K
  set V₁ := volBox K (fun _ => 1) with hV₁def
  set B : ℝ := C * covolA K 𝔞 / (ε * c₀ * V₁) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨Y₀, hY₀3, hY₀⟩ := absorb (kap_pos K) (kap_le_one K) A hB0
  refine ⟨Y₀, hY₀3, fun Y hY hx z 𝒬 hz hzx h𝒬 𝔢 h𝔢 hN𝔢 => ?_⟩
  have hx3 : (3 : ℝ) ≤ xR K Y := hY₀3.trans hx
  have hx0 : 0 < xR K Y := by linarith
  have habs := hY₀ _ hx
  have hv := hVl z 𝒬 hz h𝒬
  rw [volBox_eq K Y, ← hV₁def]
  set x := xR K Y with hxdef
  have hNe := one_le_absNorm h𝔢
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2z : 0 < Real.log (2 * z) := Real.log_pos (by linarith)
  have hlog2x : Real.log (2 * z) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogA : Real.log (2 * z) ^ A ≤ Real.log (2 * x) ^ A :=
    pow_le_pow_left₀ hlog2z.le hlog2x A
  have hlA0 : 0 < Real.log (2 * z) ^ A := by positivity
  have hlxA0 : 0 < Real.log (2 * x) ^ A := by
    have : 0 < Real.log (2 * x) := lt_of_lt_of_le hlog2z hlog2x
    positivity
  have hxk : 0 < x ^ (1 - kap K) := Real.rpow_pos_of_pos hx0 _
  -- `V ≥ c₀ / (log 2x)^A`
  have hv' : c₀ / Real.log (2 * x) ^ A ≤ sieveV K 𝒬 :=
    (div_le_div_of_nonneg_left hc₀.le hlA0 hlogA).trans hv
  -- `M ≥ V₁ x / (log x · covol)`
  have hM : V₁ * x / (Real.log x * covolA K 𝔞)
      ≤ V₁ * x / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hN𝔢 hA.le)
  have hprod : c₀ / Real.log (2 * x) ^ A * (V₁ * x / (Real.log x * covolA K 𝔞))
      ≤ sieveV K 𝒬 * (V₁ * x / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞)) :=
    mul_le_mul hv' hM (by positivity) (sieveV_nonneg K 𝒬)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod hε.le)
  -- now a statement about real numbers
  have key : B * x ^ (1 - kap K) * Real.log (2 * x) ^ A * Real.log x ≤ x := habs
  have e : ε * (c₀ / Real.log (2 * x) ^ A * (V₁ * x / (Real.log x * covolA K 𝔞)))
      = (ε * c₀ * V₁ / covolA K 𝔞) * (x / (Real.log (2 * x) ^ A * Real.log x)) := by
    field_simp
  rw [e]
  have h1 : B * x ^ (1 - kap K) ≤ x / (Real.log (2 * x) ^ A * Real.log x) := by
    rw [le_div_iff₀ (by positivity)]
    calc B * x ^ (1 - kap K) * (Real.log (2 * x) ^ A * Real.log x)
        = B * x ^ (1 - kap K) * Real.log (2 * x) ^ A * Real.log x := by ring
      _ ≤ x := key
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε * c₀ * V₁ / covolA K 𝔞)
  refine le_trans (le_of_eq ?_) h2
  rw [hB]
  field_simp

/-! ## The choice of `b` and `γ₁` -/

/-- `γ_b = 1/(8 · 2g · (4b+12))`. -/
def gam (b : ℕ) : ℝ := 1 / (8 * (K.degree : ℝ) * (4 * (b : ℝ) + 12))

theorem gam_pos (b : ℕ) : 0 < gam K b := by
  have : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  unfold gam; positivity

theorem gam_le (b : ℕ) : gam K b ≤ 1 / 96 := by
  have h : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  unfold gam
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The level: `z ≤ 𝓎^{2γ_b}` implies `z^{4b+12} ≤ 𝓎^{1/(4·2g)}`. -/
theorem level_le {x z : ℝ} (hx : 1 ≤ x) (hz : 2 ≤ z) (b : ℕ) (hzx : z ≤ x ^ (2 * gam K b)) :
    z ^ (4 * b + 12) ≤ x ^ (1 / (4 * (K.degree : ℝ))) := by
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  calc z ^ (4 * b + 12) ≤ (x ^ (2 * gam K b)) ^ (4 * b + 12) :=
        pow_le_pow_left₀ (by linarith) hzx _
    _ = x ^ (1 / (4 * (K.degree : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        unfold gam
        push_cast
        field_simp
        ring

theorem le_self_of_le_rpow {x z γ : ℝ} (hx : 1 ≤ x) (hγ : 2 * γ ≤ 1) (hzx : z ≤ x ^ (2 * γ)) :
    z ≤ x :=
  hzx.trans ((Real.rpow_le_rpow_of_exponent_le hx hγ).trans (Real.rpow_one x).le)

/-- `c_g`: `γ_b ≥ c_g / log(2/ε₁)` when `b ≤ C_g log(4/ε₁)`. -/
theorem gam_ge {Cg : ℝ} (hCg : 0 < Cg) {ε₁ : ℝ} (hε : 0 < ε₁) (hε1 : ε₁ < 1) {b : ℕ}
    (hb : (b : ℝ) ≤ Cg * Real.log (2 / (ε₁ / 2))) :
    1 / (8 * (K.degree : ℝ) * (8 * Cg + 18)) / Real.log (2 / ε₁) ≤ gam K b := by
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  have hL2 : Real.log 2 ≤ Real.log (2 / ε₁) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL0 : 0 < Real.log (2 / ε₁) := by linarith
  have e : Real.log (2 / (ε₁ / 2)) = Real.log 2 + Real.log (2 / ε₁) := by
    rw [show 2 / (ε₁ / 2) = 2 * (2 / ε₁) by field_simp, Real.log_mul (by norm_num) (by positivity)]
  rw [e] at hb
  have hb' : 4 * (b : ℝ) + 12 ≤ (8 * Cg + 18) * Real.log (2 / ε₁) := by
    nlinarith [mul_le_mul_of_nonneg_left hL2 hCg.le]
  unfold gam
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc 8 * (K.degree : ℝ) * (4 * (b : ℝ) + 12)
      ≤ 8 * (K.degree : ℝ) * ((8 * Cg + 18) * Real.log (2 / ε₁)) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = 8 * (K.degree : ℝ) * (8 * Cg + 18) * Real.log (2 / ε₁) := by ring

/-! ## `nc:eq:R1` -/

variable {K} in
/-- The sum over `𝔢𝔞 ∩ 𝔅(Y)` of a function vanishing at `0` is the sum over the nonzero
points. -/
theorem finsum_eq_sum_nz {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 : Ideal (𝓞 K.K)} (h𝔢 : 𝔢 ≠ ⊥)
    {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) {M : Type*} [AddCommMonoid M] (f : K.K → M)
    (hf : f 0 = 0) :
    ∑ᶠ y ∈ {y : K.K | y ∈ (𝔢 : FI) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y}, f y
      = ∑ y ∈ (nzPts_finite h𝔞 h𝔢 hY).toFinset, f y := by
  have hfin : {y : K.K | y ∈ (𝔢 : FI) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y}.Finite :=
    (cosetPts_finite K (coe_mul_ne_zero h𝔞 h𝔢) hY 0).subset fun y hy =>
      ⟨by simpa using hy.1, hy.2⟩
  rw [finsum_mem_eq_finite_toFinset_sum f hfin]
  symm
  refine Finset.sum_subset (fun y hy => ?_) fun y hy hny => ?_
  · rw [Set.Finite.mem_toFinset] at hy ⊢
    exact ⟨hy.1, hy.2.1⟩
  · rw [Set.Finite.mem_toFinset] at hy hny
    have : y = 0 := by
      by_contra h0
      exact hny ⟨hy.1, hy.2, h0⟩
    rw [this, hf]

/-- **`nc:eq:R1` for balanced radii**, from the sieve for split primes and `cm:eq:Vlower`. -/
theorem r1Balanced_of {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hS : SplitSieve K 𝔞) (hV : VLower K) :
    R1Balanced K 𝔞 c := by
  obtain ⟨D₀, Cg, ε, hD₀, hCg, hb, hsieve⟩ := hS
  obtain ⟨Ce, hCe, herr⟩ := level_error K h𝔞 c hD₀
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  refine ⟨1 / (8 * (K.degree : ℝ) * (8 * Cg + 18)), by positivity, fun ε₁ hε₁ hε₁1 => ?_⟩
  obtain ⟨b, hb2, hbe, hbC, hbε⟩ := hb (ε₁ / 2) (by positivity) (by linarith)
  obtain ⟨Y₀, hY₀3, hsmall⟩ := small_error K hV h𝔞 hCe (by positivity : 0 < ε₁ / 2)
  have hγ := gam_le K b
  refine ⟨gam K b, Y₀, gam_pos K b, by linarith, gam_ge K hCg hε₁ hε₁1 hbC,
    fun Y z 𝒬 hY hbal hx hz hzx h𝒬 𝔢 h𝔢 hN𝔢 hcop => ?_⟩
  have hx1 : 1 ≤ xR K Y := by linarith
  obtain ⟨aP, aE, ha, hsupp, hii, hiiiP, -⟩ := hsieve z 𝒬 b hz h𝒬 hb2 hbe
  have hlev : D₀ * z ^ (4 * b + 12) ≤ D₀ * xR K Y ^ (1 / (4 * (K.degree : ℝ))) :=
    mul_le_mul_of_nonneg_left (level_le K hx1 hz b hzx) (by linarith)
  have h1 := herr Y hY hbal hx1 𝒬 𝔢 h𝔢 hcop aP (fun 𝔠 => (ha 𝔠).1) (fun 𝔠 h𝔠 => by
    obtain ⟨h1, h2, h3⟩ := hsupp 𝔠 (Or.inl h𝔠)
    exact ⟨h1, h2, h3.trans hlev⟩)
  have h2 := hsmall Y hY hx z 𝒬 hz (le_self_of_le_rpow hx1 (by linarith) hzx)
    (fun 𝔭 h𝔭 => (h𝒬 𝔭 h𝔭).2) 𝔢 h𝔢 hN𝔢
  rw [finsum_eq_sum_nz h𝔞 h𝔢 hY _ (Sieve.sieveInd_zero K 𝔞 𝒬)]
  have h3 : ∑ y ∈ (nzPts_finite h𝔞 h𝔢 hY).toFinset, sieveInd K 𝔞 𝒬 y
      ≤ ∑ y ∈ (nzPts_finite h𝔞 h𝔢 hY).toFinset, theta K 𝔞 aP y := by
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Set.Finite.mem_toFinset] at hy
    exact (hii y (mem_of_mem_mul hy.1) hy.2.2).1
  set M := volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞) with hM
  have hM0 : 0 ≤ M := by
    have := covolA_pos K h𝔞
    have := one_le_absNorm h𝔢
    have := volBox_nonneg K fun σ => (hY.1 σ).le
    positivity
  have h4 := (abs_le.1 h1).2
  have h5 := mul_le_mul_of_nonneg_left hiiiP.2 hM0
  have h6 : (1 + ε b) * sieveV K 𝒬 ≤ (1 + ε₁ / 2) * sieveV K 𝒬 :=
    mul_le_mul_of_nonneg_right (by linarith) (sieveV_nonneg K 𝒬)
  have h7 := mul_le_mul_of_nonneg_left h6 hM0
  have e : (1 + ε₁) * sieveV K 𝒬 * M
      = M * ((1 + ε₁ / 2) * sieveV K 𝒬) + ε₁ / 2 * (sieveV K 𝒬 * M) := by ring
  rw [e]
  linarith

end

end LemR
end PartIV
end ArithmeticRigidity

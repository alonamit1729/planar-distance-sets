/-
# Part IV, Lemma `nc:lem:R`: `nc:eq:R2`, reduction to type I sums, and Lemma R for balanced radii

Paper: `hexagon/part4.tex`, Lemma `nc:lem:R`, items 3 to 7 of its proof; `part3.tex`,
Lemma `cm:lem:dich`, and in the proof of Lemma `cm:lem:R` the paragraphs "reduction to type I
sums", `cm:eq:Esum`, "Case (II)", "The Ramanujan-type sum", "Conclusion".

## Hypotheses defined here (nothing is asserted)

* **(P)** `Dichotomy K 𝔞 c`: Lemma `cm:lem:dich` (with item 3 of the proof of `nc:lem:R`), for
  the level `Δ = D₀ 𝓎^{1/(4·2g)}` (the paper: `Δ = 𝓎^{1/10}`; see ISSUES 1): for balanced `Y`
  with `𝓎 ≥ Y₁` and every `φ ∈ K_ℝ`, either (I) `∑_{0 ≠ 𝔠, N𝔠 ≤ Δ} |T_𝔠(φ)| ≤ C 𝓎 (log 𝓎)^{-2g-1}`,
  or (II) (`CaseTwo`) there is `t ∈ K` with `N𝔣_𝔞(t) ≤ H²` and `|φ - t|_σ ≤ H/ϱ` for all `σ`,
  `H = (log 𝓎)^{4g+1}`.
* **(P)** `CaseII K 𝔞 c`: items 5, 6, 7 of the proof of `nc:lem:R` (the archimedean integral
  `nc:eq:J`, the Ramanujan-type sum, the conclusion): the bound `nc:eq:R2` for the `φ` outside
  the major arcs that are in case (II), with constants `Q₁, 𝒦₁, γ₁, Y₀` as in the lemma.

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* `typeISum_eq`: `T_𝔠(φ) = 1 + ∑_{0 ≠ y ∈ 𝔠𝔞 ∩ 𝔅(Y)} e(⟨φ, y⟩)`;
* `reduction`: `|∑_{y ∈ 𝔞 ∩ 𝔅(Y)} ρ_𝒬(y) e(⟨φ,y⟩)| ≤ ∑_𝔠 (|T_𝔠(φ)| + 1) + ∑_{0≠y} ℰ(y)`
  (item 4: the reduction of `nc:eq:R2` to type I sums);
* `r2Balanced_of : 𝔞 ≠ 0 → SplitSieve K 𝔞 → VLower K → Dichotomy K 𝔞 c → CaseII K 𝔞 c →
  R2Balanced K 𝔞 c` (case (I) and `cm:eq:Esum` are proved; case (II) is the hypothesis);
* **`lemmaRBalanced_of : 𝔞 ≠ 0 → SplitSieve K 𝔞 → VLower K → Dichotomy K 𝔞 c → CaseII K 𝔞 c →
  LemmaRBalanced K 𝔞 c`**, and `lemmaR_of` (with `Sieve.lemmaR_of_balConst`).

## ISSUES

1. **Level.** As in `LemRSieve.lean` (ISSUES 1) the level is `Δ = D₀ 𝓎^{1/(8g)}` instead of
   `𝓎^{1/10}`. The proof of Lemma `cm:lem:dich` uses of `Δ` only `N𝔠 N𝔞 ≤ 𝓎` and
   `2H 𝓎^{-1/2g} < c (2Δ)^{-1/g}` for large `𝓎`, which hold for `Δ = D₀ 𝓎^{δ}` with any
   `δ < 1/2`. (For `g = 1`, `1/(8g) > 1/10`; this is harmless.)
2. Conclusion (II) is stated with the norms at the places, `|φ_σ - σ(t)| ≤ H/ϱ` for all `σ`
   (the paper: Euclidean norm in `K_ℝ`; the Euclidean norm bounds every coordinate).
3. In case (I) the paper bounds `|∑_𝔠 a⁺_𝔠 T_𝔠(φ)|`, and the term `y = 0` of each `T_𝔠` is
   accounted for by "`+ 𝓎^{1/9}`"; here it is the `+ 1` in `reduction`, bounded by `τ_K(Δ)`.
-/
import ArithmeticRigidity.PartIV.LemRSieve
import ArithmeticRigidity.PartIV.SieveMean

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemR

open PartIII Geo Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## Definitions and hypotheses -/

/-- `T_𝔠(φ) = ∑_{y ∈ 𝔠𝔞 ∩ 𝔅(Y)} e(⟨φ, y⟩)`. -/
def typeISum (𝔞 : FI) (𝔠 : Ideal (𝓞 K.K)) (Y : (K.K →+* ℂ) → ℝ) (φ : mixedSpace K.K) : ℂ :=
  ∑ᶠ y ∈ {y : K.K | y ∈ (𝔠 : FI) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y},
    eC (pairing K φ (mixedEmbedding K.K y))

/-- `H = (log 𝓎)^{4g+1}`. -/
def Hpar (x : ℝ) : ℝ := Real.log x ^ (2 * K.degree + 1)

/-- Case (II) of Lemma `cm:lem:dich`: there is `t ∈ K` with `N𝔣_𝔞(t) ≤ H²` and
`|φ - t| ≤ H/ϱ` at every place. -/
def CaseTwo (𝔞 : FI) (Y : (K.K →+* ℂ) → ℝ) (φ : mixedSpace K.K) : Prop :=
  ∃ t : K.K, (Ideal.absNorm (condIdeal K 𝔞 t) : ℝ) ≤ Hpar K (xR K Y) ^ 2 ∧
    ∀ w : InfinitePlace K.K,
      normAtPlace w (φ - mixedEmbedding K.K t) ≤ Hpar K (xR K Y) / rho K Y

/-- **(P) Lemma `cm:lem:dich`** (dichotomy for type I sums; item 3 of the proof of
`nc:lem:R`), for the level `D₀ 𝓎^{1/(4·2g)}`. -/
def Dichotomy (𝔞 : FI) (c : ℝ) : Prop :=
  ∀ D₀ : ℝ, 1 ≤ D₀ → ∃ C Y₁ : ℝ, ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → IsBalanced K c Y →
    Y₁ ≤ xR K Y → ∀ φ : mixedSpace K.K,
      (∑ 𝔠 ∈ (idealsLe K (D₀ * xR K Y ^ (1 / (4 * (K.degree : ℝ))))).filter (fun 𝔠 => 𝔠 ≠ ⊥),
          ‖typeISum K 𝔞 𝔠 Y φ‖ ≤ C * xR K Y / Real.log (xR K Y) ^ (K.degree + 1)) ∨
        CaseTwo K 𝔞 Y φ

/-- The bound `nc:eq:R2` for `Y`, `𝒬`, `φ`. -/
def R2Concl (𝔞 : FI) (ε₁ : ℝ) (Y : (K.K →+* ℂ) → ℝ) (𝒬 : Finset (PrimeF K))
    (φ : mixedSpace K.K) : Prop :=
  ‖∑ᶠ y ∈ modelSetK K 𝔞 Y,
      (sieveInd K 𝔞 𝒬 y : ℂ) * eC (pairing K φ (mixedEmbedding K.K y))‖
    ≤ ε₁ * sieveV K 𝒬 * (volBox K Y / covolA K 𝔞)

/-- **(P) Case (II) of the proof of `nc:eq:R2`** (items 5, 6, 7 of the proof of `nc:lem:R`):
`nc:eq:R2` for `φ ∉ 𝔐_𝔞(Q₁, 𝒦₁; Y)` in case (II). -/
def CaseII (𝔞 : FI) (c : ℝ) : Prop :=
  ∃ cg : ℝ, 0 < cg ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 → ∃ Q₁ 𝒦₁ γ₁ Y₀ : ℝ,
    1 ≤ Q₁ ∧ 1 ≤ 𝒦₁ ∧ 0 < γ₁ ∧ γ₁ < 1 ∧ cg / Real.log (2 / ε₁) ≤ γ₁ ∧
    ∀ (Y : (K.K →+* ℂ) → ℝ) (z : ℝ) (𝒬 : Finset (PrimeF K)), IsRadii K.K Y →
      IsBalanced K c Y → Y₀ ≤ xR K Y →
      2 ≤ z → z ≤ xR K Y ^ (2 * γ₁) → (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) →
      ∀ φ : mixedSpace K.K, φ ∉ majorArcs K 𝔞 Q₁ 𝒦₁ Y → CaseTwo K 𝔞 Y φ → R2Concl K 𝔞 ε₁ Y 𝒬 φ

/-- **`nc:eq:R2` for balanced radii**: the second half of `LemmaRBalanced`. -/
def R2Balanced (𝔞 : FI) (c : ℝ) : Prop :=
  ∃ cg : ℝ, 0 < cg ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 → ∃ Q₁ 𝒦₁ γ₁ Y₀ : ℝ,
    1 ≤ Q₁ ∧ 1 ≤ 𝒦₁ ∧ 0 < γ₁ ∧ γ₁ < 1 ∧ cg / Real.log (2 / ε₁) ≤ γ₁ ∧
    ∀ (Y : (K.K →+* ℂ) → ℝ) (z : ℝ) (𝒬 : Finset (PrimeF K)), IsRadii K.K Y →
      IsBalanced K c Y → Y₀ ≤ xR K Y →
      2 ≤ z → z ≤ xR K Y ^ (2 * γ₁) → (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) →
      ∀ φ : mixedSpace K.K, φ ∉ majorArcs K 𝔞 Q₁ 𝒦₁ Y → R2Concl K 𝔞 ε₁ Y 𝒬 φ

/-! ## Lemma R for balanced radii from its two halves -/

variable {K} in
/-- `LemmaRBalanced` from `nc:eq:R1` and `nc:eq:R2` for balanced radii. -/
theorem lemmaRBalanced_of_R1_R2 {𝔞 : FI} {c : ℝ} (h1 : R1Balanced K 𝔞 c)
    (h2 : R2Balanced K 𝔞 c) : LemmaRBalanced K 𝔞 c := by
  obtain ⟨cg₁, hcg₁, h1⟩ := h1
  obtain ⟨cg₂, hcg₂, h2⟩ := h2
  refine ⟨min cg₁ cg₂, lt_min hcg₁ hcg₂, fun ε₁ hε₁ hε₁1 => ?_⟩
  obtain ⟨γ₁, Y₁, hγ₁0, hγ₁1, hγ₁, hR1⟩ := h1 ε₁ hε₁ hε₁1
  obtain ⟨Q₁, 𝒦₁, γ₂, Y₂, hQ₁, h𝒦₁, hγ₂0, hγ₂1, hγ₂, hR2⟩ := h2 ε₁ hε₁ hε₁1
  have hL : 0 < Real.log (2 / ε₁) := Real.log_pos (by rw [lt_div_iff₀ hε₁]; linarith)
  refine ⟨Q₁, 𝒦₁, min γ₁ γ₂, max (max Y₁ Y₂) 1, hQ₁, h𝒦₁, lt_min hγ₁0 hγ₂0,
    lt_of_le_of_lt (min_le_left _ _) hγ₁1, ?_, fun Y z 𝒬 hY hbal hx hz hzx h𝒬 => ?_⟩
  · rw [le_min_iff]
    exact ⟨(div_le_div_of_nonneg_right (min_le_left _ _) hL.le).trans hγ₁,
      (div_le_div_of_nonneg_right (min_le_right _ _) hL.le).trans hγ₂⟩
  · have hx1 : 1 ≤ xR K Y := (le_max_right _ _).trans hx
    have hxY₁ : Y₁ ≤ xR K Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hxY₂ : Y₂ ≤ xR K Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hz1 : z ≤ xR K Y ^ (2 * γ₁) := hzx.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left γ₁ γ₂]))
    have hz2 : z ≤ xR K Y ^ (2 * γ₂) := hzx.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_right γ₁ γ₂]))
    exact ⟨fun 𝔢 h𝔢 hN hcop => hR1 Y z 𝒬 hY hbal hxY₁ hz hz1 h𝒬 𝔢 h𝔢 hN hcop,
      fun φ hφ => hR2 Y z 𝒬 hY hbal hxY₂ hz hz2 h𝒬 φ hφ⟩

/-! ## Reduction to type I sums -/

theorem top_ne_bot' : (⊤ : Ideal (𝓞 K.K)) ≠ ⊥ := top_ne_bot

variable {K} in
theorem modelSetK_eq_top (𝔞 : FI) (Y : (K.K →+* ℂ) → ℝ) :
    modelSetK K 𝔞 Y = {y : K.K | y ∈ ((⊤ : Ideal (𝓞 K.K)) : FI) * 𝔞 ∧
      mixedEmbedding K.K y ∈ box K Y} := by
  unfold modelSetK
  rw [FractionalIdeal.coeIdeal_top, one_mul]

variable {K} in
/-- `T_𝔠(φ) = 1 + ∑_{0 ≠ y ∈ 𝔠𝔞 ∩ 𝔅(Y)} e(⟨φ, y⟩)`. -/
theorem typeISum_eq {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔠 : Ideal (𝓞 K.K)} (h𝔠 : 𝔠 ≠ ⊥)
    {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) (φ : mixedSpace K.K) :
    typeISum K 𝔞 𝔠 Y φ = 1 + ∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset.filter
      (fun y => y ∈ (𝔠 : FI) * 𝔞), eC (pairing K φ (mixedEmbedding K.K y)) := by
  have hfin : {y : K.K | y ∈ (𝔠 : FI) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y}.Finite :=
    (cosetPts_finite K (coe_mul_ne_zero h𝔞 h𝔠) hY 0).subset fun y hy =>
      ⟨by simpa using hy.1, hy.2⟩
  have hset : hfin.toFinset = insert 0 ((nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset.filter
      (fun y => y ∈ (𝔠 : FI) * 𝔞)) := by
    ext y
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_filter,
      nzPts]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y = 0
      · exact Or.inl hy
      · refine Or.inr ⟨⟨?_, h2, hy⟩, h1⟩
        rw [FractionalIdeal.coeIdeal_top, one_mul]
        exact mem_of_mem_mul h1
    · rintro (rfl | ⟨⟨-, h2, -⟩, h1⟩)
      · exact ⟨FractionalIdeal.zero_mem _, zero_mem_box hY⟩
      · exact ⟨h1, h2⟩
  unfold typeISum
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hset,
    Finset.sum_insert (by simp [nzPts]), map_zero, pairing_zero_right, eC_zero]

variable {K} in
/-- **Reduction of `nc:eq:R2` to type I sums** (item 4 of the proof of `nc:lem:R`). -/
theorem reduction {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    {𝒬 : Finset (PrimeF K)} {D η : ℝ} {aP aE : Ideal (𝓞 K.K) → ℝ}
    (hs : SplitSieveAt K 𝔞 𝒬 D η aP aE) (T : Finset (Ideal (𝓞 K.K)))
    (hT : ∀ 𝔠, aP 𝔠 ≠ 0 → 𝔠 ∈ T) (hT0 : ∀ 𝔠 ∈ T, 𝔠 ≠ ⊥) (φ : mixedSpace K.K) :
    ‖∑ᶠ y ∈ modelSetK K 𝔞 Y,
        (sieveInd K 𝔞 𝒬 y : ℂ) * eC (pairing K φ (mixedEmbedding K.K y))‖
      ≤ ∑ 𝔠 ∈ T, (‖typeISum K 𝔞 𝔠 Y φ‖ + 1)
        + ∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset, theta K 𝔞 aE y := by
  obtain ⟨ha, -, hii, -, -⟩ := hs
  rw [modelSetK_eq_top, finsum_eq_sum_nz h𝔞 (top_ne_bot' K) hY _ (by simp)]
  set E := (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset with hE
  set e : K.K → ℂ := fun y => eC (pairing K φ (mixedEmbedding K.K y)) with he
  have hmem : ∀ y ∈ E, y ∈ 𝔞 ∧ y ≠ 0 := by
    intro y hy
    rw [hE, Set.Finite.mem_toFinset] at hy
    exact ⟨mem_of_mem_mul hy.1, hy.2.2⟩
  have hsplit : ∑ y ∈ E, (sieveInd K 𝔞 𝒬 y : ℂ) * e y
      = ∑ y ∈ E, (theta K 𝔞 aP y : ℂ) * e y
        - ∑ y ∈ E, ((theta K 𝔞 aP y - sieveInd K 𝔞 𝒬 y : ℝ) : ℂ) * e y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have h1 : ∀ y, (theta K 𝔞 aP y : ℂ) * e y
        = ∑ 𝔠 ∈ T, if y ∈ (𝔠 : FI) * 𝔞 then (aP 𝔠 : ℂ) * e y else 0 := by
      intro y
      rw [theta_eq_sum 𝔞 hT, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun 𝔠 _ => ?_
      split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔠 h𝔠 => ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := typeISum_eq h𝔞 (hT0 𝔠 h𝔠) hY φ
    have h3 : ∑ y ∈ E.filter (fun y => y ∈ (𝔠 : FI) * 𝔞), e y = typeISum K 𝔞 𝔠 Y φ - 1 := by
      rw [h2]; simp [he, hE]
    rw [h3]
    have h4 : ‖typeISum K 𝔞 𝔠 Y φ - 1‖ ≤ ‖typeISum K 𝔞 𝔠 Y φ‖ + 1 := by
      have := norm_sub_le (typeISum K 𝔞 𝔠 Y φ) 1
      rwa [norm_one] at this
    have h5 := (ha 𝔠).1
    have h6 := norm_nonneg (typeISum K 𝔞 𝔠 Y φ - 1)
    nlinarith [abs_nonneg (aP 𝔠)]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    obtain ⟨hy1, hy0⟩ := hmem y hy
    have h1 := hii y hy1 hy0
    rw [norm_mul, he, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 h1.1)]
    exact h1.2

/-! ## Case (I) -/

/-- The error `C 𝓎 (log 𝓎)^{-2g-1}` of case (I) is at most `ε V_𝒬 vol 𝔅(Y)/covol 𝔞` for
`𝓎 ≥ Y₀`. -/
theorem log_error (hV : VLower K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → Y₀ ≤ xR K Y →
      ∀ (z : ℝ) (𝒬 : Finset (PrimeF K)), 2 ≤ z → z ≤ xR K Y → (∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ z) →
      C * xR K Y / Real.log (xR K Y) ^ (K.degree + 1)
        ≤ ε * (sieveV K 𝒬 * (volBox K Y / covolA K 𝔞)) := by
  obtain ⟨c₀, hc₀, hVl⟩ := hV
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, K.degree = A := ⟨_, rfl⟩
  rw [hAdef] at hVl ⊢
  have hA := covolA_pos K h𝔞
  have hV₁ := volBox_one_pos K
  set V₁ := volBox K (fun _ => 1) with hV₁def
  set L₀ : ℝ := C * 2 ^ A * covolA K 𝔞 / (ε * c₀ * V₁) with hL₀
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, fun Y hY hx z 𝒬 hz hzx h𝒬 => ?_⟩
  have hx3 : (3 : ℝ) ≤ xR K Y := (le_max_left _ _).trans hx
  have hv := hVl z 𝒬 hz h𝒬
  rw [volBox_eq K Y, ← hV₁def]
  set x := xR K Y with hxdef
  have hx0 : 0 < x := by linarith
  have hL : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hlogx : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2
  have hlog2z : 0 < Real.log (2 * z) := Real.log_pos (by linarith)
  have hlog2x : Real.log (2 * z) ≤ 2 * Real.log x := by
    have h1 : Real.log (2 * z) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  have hlogA : Real.log (2 * z) ^ A ≤ 2 ^ A * Real.log x ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog2z.le hlog2x A
  have hv' : c₀ / (2 ^ A * Real.log x ^ A) ≤ sieveV K 𝒬 :=
    (div_le_div_of_nonneg_left hc₀.le (by positivity) hlogA).trans hv
  have hM0 : 0 ≤ V₁ * x / covolA K 𝔞 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv' hM0) hε.le)
  rw [div_le_iff₀ (by positivity)]
  have e : ε * (c₀ / (2 ^ A * Real.log x ^ A) * (V₁ * x / covolA K 𝔞)) * Real.log x ^ (A + 1)
      = (ε * c₀ * V₁ / (2 ^ A * covolA K 𝔞)) * Real.log x * x := by
    rw [pow_succ]
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hx0.le
  have h1 : C = (ε * c₀ * V₁ / (2 ^ A * covolA K 𝔞)) * L₀ := by
    rw [hL₀]; field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left hL (by positivity)

theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

/-- **`nc:eq:R2` for balanced radii**, from the sieve for split primes, `cm:eq:Vlower`, the
dichotomy for type I sums and case (II). -/
theorem r2Balanced_of {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hS : SplitSieve K 𝔞) (hV : VLower K)
    (hD : Dichotomy K 𝔞 c) (hII : CaseII K 𝔞 c) : R2Balanced K 𝔞 c := by
  obtain ⟨D₀, Cg, ε, hD₀, hCg, hb, hsieve⟩ := hS
  obtain ⟨Ce, hCe, herr⟩ := level_error K h𝔞 c hD₀
  obtain ⟨Cτ, hCτ, hτ⟩ := ideal_count_le K
  obtain ⟨Cd, Y₁, hdich⟩ := hD D₀ hD₀
  obtain ⟨cg₂, hcg₂, hII⟩ := hII
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  set cg₁ : ℝ := 1 / (8 * (K.degree : ℝ) * (8 * Cg + 18)) with hcg₁
  have hcg₁0 : 0 < cg₁ := by positivity
  refine ⟨min cg₁ cg₂, lt_min hcg₁0 hcg₂, fun ε₁ hε₁ hε₁1 => ?_⟩
  obtain ⟨b, hb2, hbe, hbC, hbε⟩ := hb (ε₁ / 2) (by positivity) (by linarith)
  obtain ⟨Q₁, 𝒦₁, γ₂, Y₂, hQ₁, h𝒦₁, hγ₂0, hγ₂1, hγ₂, hR2⟩ := hII ε₁ hε₁ hε₁1
  obtain ⟨Ya, hYa3, hsmall_a⟩ := small_error K hV h𝔞 hCe (by positivity : 0 < ε₁ / 6)
  obtain ⟨Yb, hYb3, hsmall_b⟩ := small_error K hV h𝔞 (by positivity : 0 < Cτ * D₀)
    (by positivity : 0 < ε₁ / 6)
  obtain ⟨Yc, hYc3, hsmall_c⟩ := log_error K hV h𝔞 (lt_of_lt_of_le one_pos (le_max_right Cd 1))
    (by positivity : 0 < ε₁ / 6)
  have hγb := gam_le K b
  have hL : 0 < Real.log (2 / ε₁) := Real.log_pos (by rw [lt_div_iff₀ hε₁]; linarith)
  refine ⟨Q₁, 𝒦₁, min (gam K b) γ₂, max (max (max Ya Yb) (max Yc Y₁)) Y₂, hQ₁, h𝒦₁,
    lt_min (gam_pos K b) hγ₂0, lt_of_le_of_lt (min_le_right _ _) hγ₂1, ?_,
    fun Y z 𝒬 hY hbal hx hz hzx h𝒬 φ hφ => ?_⟩
  · rw [le_min_iff]
    exact ⟨(div_le_div_of_nonneg_right (min_le_left _ _) hL.le).trans
        (gam_ge K hCg hε₁ hε₁1 hbC),
      (div_le_div_of_nonneg_right (min_le_right _ _) hL.le).trans hγ₂⟩
  have hxa : Ya ≤ xR K Y :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxb : Yb ≤ xR K Y :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxc : Yc ≤ xR K Y :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx1' : Y₁ ≤ xR K Y :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx2 : Y₂ ≤ xR K Y := (le_max_right _ _).trans hx
  have hx3 : (3 : ℝ) ≤ xR K Y := hYa3.trans hxa
  have hx1 : 1 ≤ xR K Y := by linarith
  have hzb : z ≤ xR K Y ^ (2 * gam K b) := hzx.trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left (gam K b) γ₂]))
  have hz2 : z ≤ xR K Y ^ (2 * γ₂) := hzx.trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_right (gam K b) γ₂]))
  rcases hdich Y hY hbal hx1' φ with hI | hTwo
  swap
  · exact hR2 Y z 𝒬 hY hbal hx2 hz hz2 h𝒬 φ hφ hTwo
  -- case (I)
  have hzx' : z ≤ xR K Y := le_self_of_le_rpow hx1 (by linarith) hzb
  have h𝒬' : ∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ z := fun 𝔭 h𝔭 => (h𝒬 𝔭 h𝔭).2
  obtain ⟨aP, aE, hs⟩ := hsieve z 𝒬 b hz h𝒬 hb2 hbe
  have hs' := hs
  obtain ⟨ha, hsupp, hii, hiiiP, hiiiE⟩ := hs'
  have hlev : D₀ * z ^ (4 * b + 12) ≤ D₀ * xR K Y ^ (1 / (4 * (K.degree : ℝ))) :=
    mul_le_mul_of_nonneg_left (level_le K hx1 hz b hzb) (by linarith)
  set D := D₀ * xR K Y ^ (1 / (4 * (K.degree : ℝ))) with hDdef
  have hxp : 1 ≤ xR K Y ^ (1 / (4 * (K.degree : ℝ))) := Real.one_le_rpow hx1 (by positivity)
  have hD1 : 1 ≤ D := by nlinarith
  set T := (idealsLe K D).filter (fun 𝔠 => 𝔠 ≠ ⊥) with hT
  have hTmem : ∀ 𝔠, aP 𝔠 ≠ 0 → 𝔠 ∈ T := fun 𝔠 h𝔠 => by
    obtain ⟨h1, -, h3⟩ := hsupp 𝔠 (Or.inl h𝔠)
    exact Finset.mem_filter.2 ⟨(mem_idealsLe (by linarith)).2 (h3.trans hlev), h1⟩
  have hred := reduction h𝔞 hY hs T hTmem (fun 𝔠 h𝔠 => (Finset.mem_filter.1 h𝔠).2) φ
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hred
  -- the three error terms
  have htop : ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) → ¬ (⊤ : Ideal (𝓞 K.K)) ≤ 𝔓.asIdeal :=
    fun 𝔓 _ h => 𝔓.isPrime.ne_top (top_le_iff.1 h)
  have hN1 : ((Ideal.absNorm (⊤ : Ideal (𝓞 K.K)) : ℕ) : ℝ) = 1 := by
    rw [Ideal.absNorm_top]; norm_num
  have hNtop : ((Ideal.absNorm (⊤ : Ideal (𝓞 K.K)) : ℕ) : ℝ) ≤ Real.log (xR K Y) := by
    rw [hN1]; exact one_le_log_of_three_le hx3
  have hE := herr Y hY hbal hx1 𝒬 ⊤ (top_ne_bot' K) htop aE (fun 𝔠 => (ha 𝔠).2) (fun 𝔠 h𝔠 => by
    obtain ⟨h1, h2, h3⟩ := hsupp 𝔠 (Or.inr h𝔠)
    exact ⟨h1, h2, h3.trans hlev⟩)
  have hsa := hsmall_a Y hY hxa z 𝒬 hz hzx' h𝒬' ⊤ (top_ne_bot' K) hNtop
  have hsb := hsmall_b Y hY hxb z 𝒬 hz hzx' h𝒬' ⊤ (top_ne_bot' K) hNtop
  have hsc := hsmall_c Y hY hxc z 𝒬 hz hzx' h𝒬'
  rw [hN1, one_mul] at hE hsa hsb
  set M := volBox K Y / covolA K 𝔞 with hM
  have hM0 : 0 ≤ M := by
    have := covolA_pos K h𝔞
    have := volBox_nonneg K fun σ => (hY.1 σ).le
    positivity
  have hVM : 0 ≤ sieveV K 𝒬 * M := mul_nonneg (sieveV_nonneg K 𝒬) hM0
  -- the sum of `ℰ`
  have h1 : ∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset, theta K 𝔞 aE y
      ≤ ε₁ / 2 * (sieveV K 𝒬 * M) + ε₁ / 6 * (sieveV K 𝒬 * M) := by
    have h4 := (abs_le.1 hE).2
    have h5 := mul_le_mul_of_nonneg_left hiiiE.2 hM0
    have h6 : ε b * sieveV K 𝒬 ≤ ε₁ / 2 * sieveV K 𝒬 :=
      mul_le_mul_of_nonneg_right hbε (sieveV_nonneg K 𝒬)
    have h7 := mul_le_mul_of_nonneg_left h6 hM0
    have e : M * (ε₁ / 2 * sieveV K 𝒬) = ε₁ / 2 * (sieveV K 𝒬 * M) := by ring
    linarith
  -- the number of ideals
  have h2 : (T.card : ℝ) ≤ ε₁ / 6 * (sieveV K 𝒬 * M) := by
    have hcard : (T.card : ℝ) ≤ Cτ * D := by
      refine le_trans ?_ (hτ D hD1)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hpow : xR K Y ^ (1 / (4 * (K.degree : ℝ))) ≤ xR K Y ^ (1 - kap K) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      unfold kap
      rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
      linarith
    calc (T.card : ℝ) ≤ Cτ * D := hcard
      _ = Cτ * D₀ * xR K Y ^ (1 / (4 * (K.degree : ℝ))) := by rw [hDdef]; ring
      _ ≤ Cτ * D₀ * xR K Y ^ (1 - kap K) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ ε₁ / 6 * (sieveV K 𝒬 * M) := hsb
  -- the type I sums
  have h3 : ∑ 𝔠 ∈ T, ‖typeISum K 𝔞 𝔠 Y φ‖ ≤ ε₁ / 6 * (sieveV K 𝒬 * M) := by
    refine hI.trans (le_trans ?_ hsc)
    have hlog : 0 < Real.log (xR K Y) ^ (K.degree + 1) := by
      have := one_le_log_of_three_le hx3
      positivity
    refine div_le_div_of_nonneg_right ?_ hlog.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  unfold R2Concl
  refine hred.trans ?_
  have e : ε₁ * sieveV K 𝒬 * M = ε₁ / 6 * (sieveV K 𝒬 * M) + ε₁ / 6 * (sieveV K 𝒬 * M)
      + (ε₁ / 2 * (sieveV K 𝒬 * M) + ε₁ / 6 * (sieveV K 𝒬 * M)) := by ring
  rw [e]
  linarith

/-- **Lemma `nc:lem:R` for balanced radii**, from the sieve for split primes (P), `cm:eq:Vlower`
(L), the dichotomy for type I sums (P) and case (II) (P). -/
theorem lemmaRBalanced_of {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hS : SplitSieve K 𝔞) (hV : VLower K)
    (hD : Dichotomy K 𝔞 c) (hII : CaseII K 𝔞 c) : LemmaRBalanced K 𝔞 c :=
  lemmaRBalanced_of_R1_R2 (r1Balanced_of K h𝔞 c hS hV) (r2Balanced_of K h𝔞 c hS hV hD hII)

/-- **Lemma `nc:lem:R`**, from the same hypotheses for the balancing constant `Geo.balConst K`. -/
theorem lemmaR_of {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (hS : SplitSieve K 𝔞) (hV : VLower K)
    (hD : Dichotomy K 𝔞 (balConst K)) (hII : CaseII K 𝔞 (balConst K)) : LemmaR K 𝔞 :=
  Sieve.lemmaR_of_balConst (lemmaRBalanced_of K h𝔞 (balConst K) hS hV hD hII)

end

end LemR
end PartIV
end ArithmeticRigidity

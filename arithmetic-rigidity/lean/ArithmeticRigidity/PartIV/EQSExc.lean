/-
# Part IV, Section `nc:sec:EQ`: Step 2, the count of the exceptional norms

Paper: `hexagon/part4.tex`, lines 1250 to 1256 (Step 2), Lemma `nc:lem:integral`(b) (line 1185),
`nc:eq:group` (line 997), Lemma `nc:lem:G0`(c) (line 1009). See the header of `EQSIdeal.lean`
for the files of the package.

Proved: `exceptionalBound_of`: the bound `ExceptionalBound K 𝔞` of `EQSStep2.lean` from the two
statements below; `integralityDefect_of`: `IntegralityDefect K 𝔞` from them. The step
"`𝔪_ν ∈ S` for `ν ∈ N(K^×) ∩ 𝔫₀`" is `EQSNorm.mem_SNorm_of_norm` (proved, no literature).

(P) `IntegralB K`: Lemma `nc:lem:integral`(b), on ideals of `F` (Hecke for class characters of
`K` and Delange in the paper).
`Tails K 𝔞` (a hypothesis here): `nc:eq:group` and Lemma `nc:lem:G0`(c) with `ζ₀ = 1`: from a
count of ideals to a count of elements of `𝔫₀ ∩ λ𝒟`. It is proved in `EQSTails.lean`
(`EQSTails.tails`).
-/
import ArithmeticRigidity.PartIV.EQSNorm
import ArithmeticRigidity.PartIV.EQSCells

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQS

open PartIII EQ

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The ideals `𝔪 ∈ S` with `𝗉_γ(𝔪) < n`. -/
def fewSet (γ : Ggrp K) (n : ℕ) : Set (Ideal (𝓞 K.F)) := {𝔪 | 𝔪 ∈ SNorm K ∧ pGammaI K γ 𝔪 < n}

/-- **(P) Lemma `nc:lem:integral`(b)**: for `γ ≠ 1` and every `n ≥ 0`,
`#{𝔪 ∈ S : N𝔪 ≤ y, 𝗉_γ(𝔪) < n} ≤ C_{K,n} y (log(2+y))^{-1/2-κ₀}`, `κ₀ = 1/(4|𝒢|)`. (`S` in the
form `SNorm`, see `EQSNorm.lean`.) The paper's proof uses (H) for the class characters of `K`
and (D). -/
def IntegralB : Prop :=
  ∀ γ : Ggrp K, γ ≠ 1 → ∀ n : ℕ, ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    (({𝔪 | 𝔪 ∈ fewSet K γ n ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) ≤
      C * y * Real.log (2 + y) ^ (-(1 / 2 + 1 / (4 * (Nat.card (Ggrp K) : ℝ))))

/-- The `ν` with `𝔪_ν ∈ 𝒜`. -/
def withIdeal (𝒜 : Set (Ideal (𝓞 K.F))) : Set K.F :=
  {ν | ∃ 𝔪 ∈ 𝒜, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν}

/-- **Tails** (proved in `EQSTails.lean`) (`nc:eq:group` with `Ξ = 1_𝒜`, `h₀ = 1`, and Lemma `nc:lem:G0`(c) with
`ζ₀ = 1`): if a set `𝒜` of nonzero integral ideals of `F` has
`#{𝔪 ∈ 𝒜 : N𝔪 ≤ y} ≤ C₀ y (log(2+y))^{-β'}` for all `y ≥ 1`, then for a cell `𝒟` the number of
`ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ 𝒜` is `O(x (log x)^{-β'})`, `x = λ^g` (for `𝔞 ≠ 0`). No literature is
needed for this: it is geometry of numbers (the count `nc:eq:cosetcount` of the units in a box). -/
def Tails : Prop :=
  𝔞 ≠ 0 → ∀ (𝒜 : Set (Ideal (𝓞 K.F))) (C₀ β' : ℝ), 0 ≤ β' → (∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥) →
    (∀ y : ℝ, 1 ≤ y → (({𝔪 | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) ≤
      C₀ * y * Real.log (2 + y) ^ (-β')) →
    ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ((dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x 𝒟 Set.univ).ncard : ℝ) ≤ C * x * Real.log x ^ (-β')

/-- An exceptional norm has `𝔪_ν` in one of the sets `fewSet γ (2|𝒢|)`, `γ ≠ 1`. -/
theorem exceptional_subset (h𝔞 : 𝔞 ≠ 0) (x : ℝ) (𝒟 : Set (mixedSpace K.F)) (T : Finset (Ggrp K))
    (hT : ∀ γ : Ggrp K, γ ≠ 1 → γ ∈ T) :
    dilSet K 𝔞 (exceptional K 𝔞) x 𝒟 Set.univ ⊆
      ⋃ γ ∈ T.filter (· ≠ 1), dilSet K 𝔞 (withIdeal K 𝔞 (fewSet K γ (2 * Nat.card (Ggrp K)))) x 𝒟
        Set.univ := by
  rintro ν ⟨⟨hN, γ, hγ, hlt⟩, ν', rfl, h3, h4⟩
  obtain ⟨𝔪, h𝔪⟩ := exists_mIdeal K 𝔞 h𝔞 ν'.2
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hT γ hγ, hγ⟩)) ?_
  refine ⟨⟨𝔪, ⟨mem_SNorm_of_norm K 𝔞 h𝔞 h𝔪 hN, ?_⟩, h𝔪⟩, ν', rfl, h3, h4⟩
  rw [← pGamma_eq K 𝔞 h𝔞 h𝔪]; exact hlt

/-- `C (log x)^{-β} x ≤ ε x/√(log x)` for large `x`, if `β > 1/2`. -/
theorem eventually_le_sa (C β : ℝ) (hβ : 1 / 2 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * x * Real.log x ^ (-β) ≤ ε * sa x := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (-(β - 1 / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp Real.tendsto_log_atTop
  have h2 := (h1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (|C| + 1) by positivity)))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max x₁ (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hlog0 : 0 < Real.log x := by linarith
  have ht := hx₁ x ((le_max_left _ _).trans hx)
  have hsplit : Real.log x ^ (-β) = Real.log x ^ (-(β - 1 / 2)) * (Real.sqrt (Real.log x))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlog0.le, ← Real.rpow_add hlog0]
    congr 1; ring
  have ht0 : 0 ≤ Real.log x ^ (-(β - 1 / 2)) := Real.rpow_nonneg hlog0.le _
  have hC : C * Real.log x ^ (-(β - 1 / 2)) ≤ ε := by
    have hC1 : (0 : ℝ) < |C| + 1 := by positivity
    calc C * Real.log x ^ (-(β - 1 / 2)) ≤ (|C| + 1) * Real.log x ^ (-(β - 1 / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) ht0
      _ ≤ (|C| + 1) * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left ht.le hC1.le
      _ = ε := by field_simp
  have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hlog0
  unfold sa
  rw [hsplit]
  calc C * x * (Real.log x ^ (-(β - 1 / 2)) * (Real.sqrt (Real.log x))⁻¹)
      = (C * Real.log x ^ (-(β - 1 / 2))) * (x / Real.sqrt (Real.log x)) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ ε * (x / Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hC (div_nonneg hx0.le hs.le)

/-- **The count of the exceptional norms** (Step 2 of the proof of Theorem `nc:thm:EQ`, second and
third sentences) from Lemma `nc:lem:integral`(b) and the tail bound. -/
theorem exceptionalBound_of (hB : IntegralB K) (hT : Tails K 𝔞) : ExceptionalBound K 𝔞 := by
  intro 𝒟 h𝒟 ε hε
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞
    refine ⟨0, fun x _ => ?_⟩
    have : dilSet K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (exceptional K 0) x 𝒟
        Set.univ = ∅ := by
      ext ν
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hN, -⟩, ν', rfl, -, -⟩
      have := n0_zero_eq K (ν' : K.F) ν'.2
      rw [this] at hN
      exact zero_notMem_normK K hN
    rw [this, Set.ncard_empty, Nat.cast_zero]
    unfold sa
    exact mul_nonneg hε.le (div_nonneg ‹_› (Real.sqrt_nonneg _))
  letI : Fintype (Ggrp K) := Fintype.ofFinite _
  set n : ℕ := 2 * Nat.card (Ggrp K) with hn
  set β : ℝ := 1 / 2 + 1 / (4 * (Nat.card (Ggrp K) : ℝ)) with hβ
  have hcard : (0 : ℝ) < Nat.card (Ggrp K) := by exact_mod_cast Nat.card_pos
  have hβ1 : 1 / 2 < β := by
    have : 0 < 1 / (4 * (Nat.card (Ggrp K) : ℝ)) := by positivity
    linarith
  have key : ∀ γ : Ggrp K, ∃ C x₀ : ℝ, γ ≠ 1 → ∀ x : ℝ, x₀ ≤ x →
      ((dilSet K 𝔞 (withIdeal K 𝔞 (fewSet K γ n)) x 𝒟 Set.univ).ncard : ℝ) ≤
        C * x * Real.log x ^ (-β) := by
    intro γ
    by_cases hγ : γ = 1
    · exact ⟨0, 0, fun h => absurd hγ h⟩
    obtain ⟨C₀, hC₀⟩ := hB γ hγ n
    obtain ⟨C, x₀, h⟩ := hT h𝔞 (fewSet K γ n) C₀ β (by linarith) (fun 𝔪 h𝔪 => h𝔪.1.1) hC₀ 𝒟 h𝒟
    exact ⟨C, x₀, fun _ => h⟩
  choose C x₀ hC using key
  obtain ⟨x₁, hx₁⟩ := eventually_le_sa (∑ γ ∈ Finset.univ.filter (· ≠ (1 : Ggrp K)), C γ) β hβ1 hε
  refine ⟨max 1 (max x₁ (Finset.univ.sup' Finset.univ_nonempty x₀)), fun x hx' => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx')
  have hx : max x₁ (Finset.univ.sup' Finset.univ_nonempty x₀) ≤ x := (le_max_right _ _).trans hx'
  have hsub := exceptional_subset K 𝔞 h𝔞 x 𝒟 Finset.univ (fun γ _ => Finset.mem_univ γ)
  have hfin : (⋃ γ ∈ Finset.univ.filter (· ≠ (1 : Ggrp K)),
      dilSet K 𝔞 (withIdeal K 𝔞 (fewSet K γ n)) x 𝒟 Set.univ).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) (fun γ _ => ?_)
    exact dilSet_finite K 𝔞 _ hx0 Set.univ (isCell_placeBounded K h𝒟)
  have h1 := (Set.ncard_le_ncard hsub hfin).trans (Finset.set_ncard_biUnion_le _ _)
  calc ((dilSet K 𝔞 (exceptional K 𝔞) x 𝒟 Set.univ).ncard : ℝ)
      ≤ ∑ γ ∈ Finset.univ.filter (· ≠ (1 : Ggrp K)),
          ((dilSet K 𝔞 (withIdeal K 𝔞 (fewSet K γ n)) x 𝒟 Set.univ).ncard : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ γ ∈ Finset.univ.filter (· ≠ (1 : Ggrp K)), C γ * x * Real.log x ^ (-β) := by
        refine Finset.sum_le_sum (fun γ hγ => ?_)
        exact hC γ (Finset.mem_filter.1 hγ).2 x
          (((Finset.le_sup' x₀ (Finset.mem_univ γ)).trans (le_max_right _ _)).trans hx)
    _ = (∑ γ ∈ Finset.univ.filter (· ≠ (1 : Ggrp K)), C γ) * x * Real.log x ^ (-β) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ε * sa x := hx₁ x ((le_max_left _ _).trans hx)

/-- `IntegralityDefect` (Step 2) from Lemma `nc:lem:integral`(b) and the tail bound. -/
theorem integralityDefect_of (hB : IntegralB K) (hT : Tails K 𝔞) : IntegralityDefect K 𝔞 :=
  integralityDefect_of_exceptional K 𝔞 (exceptionalBound_of K 𝔞 hB hT)

end
end EQS
end PartIV
end ArithmeticRigidity

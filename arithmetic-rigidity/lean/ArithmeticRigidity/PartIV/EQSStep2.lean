/-
# Part IV, Section `nc:sec:EQ`: Step 2 of the proof of Theorem `nc:thm:EQ` (integrality)

Paper: `hexagon/part4.tex`, lines 1166 to 1225 (Lemma `nc:lem:integral`) and 1250 to 1256
(Step 2). See the header of `EQSIdeal.lean` for the files of the package.

Proved: `integralityDefect_of_exceptional`: `IntegralityDefect K 𝔞` (the bound of Step 2, as
`EQMain.lean` states it) from Lemma `nc:lem:integral`(a) (`EQSIdeal.integral_a`, proved) and the
bound `ExceptionalBound` for the number of exceptional norms.

(P) `ExceptionalBound K 𝔞`: for a cell `𝒟`, the number of `ν ∈ N(K^×) ∩ 𝔫₀ ∩ λ𝒟` with
`𝗉_γ(𝔪_ν) < 2|𝒢|` for some `γ ∈ 𝒢 ∖ {1}` is `o(λ^g/√(log λ^g))`. In the paper this is:
`𝔪_ν ∈ S` for `ν ∈ N(K^×) ∩ 𝔫₀` (Lemma `nc:lem:hasse`(a) with Lemma `nc:lem:localnorms`),
Lemma `nc:lem:integral`(b) (Hecke for class characters of `K`, Delange with exponent
`ϖ = 1/2 - κ_γ/2`), `nc:eq:group` and Lemma `nc:lem:G0`(c) with `β' = 1/2 + κ₀`, `ζ₀ = 1`. It
was the only part of `EQ.Step2` not formalized in this file; it is reduced to (P) `IntegralB`
(Lemma `nc:lem:integral`(b)) in `EQSExc.lean` and `EQSTails.lean`.
-/
import ArithmeticRigidity.PartIV.EQSIdeal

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

/-- The exceptional norms of Step 2: `ν ∈ N(K^×)` with `𝗉_γ(𝔪_ν) < 2|𝒢|` for some
`γ ∈ 𝒢 ∖ {1}`. -/
def exceptional : Set K.F :=
  {ν | ν ∈ normK K ∧ ∃ γ : Ggrp K, γ ≠ 1 ∧ pGamma K 𝔞 γ ν < 2 * Nat.card (Ggrp K)}

/-- **(P) The exceptional norms are few** (Lemma `nc:lem:integral`(b), `nc:eq:group`, Lemma
`nc:lem:G0`(c); Step 2 of the proof of Theorem `nc:thm:EQ` without part (a) of the lemma): for a
cell `𝒟`, `#{ν ∈ N(K^×) ∩ 𝔫₀ ∩ λ𝒟 : 𝗉_γ(𝔪_ν) < 2|𝒢| for some γ ≠ 1} = o(𝒶(λ^g))`. (The paper
proves `O(λ^g (log λ)^{-1/2-κ₀})`, `κ₀ = 1/(4|𝒢|)`.) -/
def ExceptionalBound : Prop :=
  ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ((dilSet K 𝔞 (exceptional K 𝔞) x 𝒟 Set.univ).ncard : ℝ) ≤ ε * sa x

/-- Lemma `nc:lem:integral`(a) as an inclusion: a norm from `K^×` in `𝔫₀` that is not the norm of
an element of `𝔞` is exceptional. -/
theorem defect_subset_exceptional (x : ℝ) (𝒟 : Set (mixedSpace K.F)) :
    dilSet K 𝔞 (normK K \ normSetA K 𝔞) x 𝒟 Set.univ ⊆
      dilSet K 𝔞 (exceptional K 𝔞) x 𝒟 Set.univ := by
  rintro ν ⟨⟨hN, hnA⟩, ν', rfl, h3, h4⟩
  refine ⟨⟨hN, ?_⟩, ν', rfl, h3, h4⟩
  by_contra hcon
  push Not at hcon
  exact hnA (integral_a K 𝔞 ν'.2 hN hcon)

/-- **Step 2 of the proof of Theorem `nc:thm:EQ`**: the integrality defect is negligible, from
Lemma `nc:lem:integral`(a) (proved) and the count of the exceptional norms (P). -/
theorem integralityDefect_of_exceptional (h : ExceptionalBound K 𝔞) : IntegralityDefect K 𝔞 := by
  intro 𝒟 h𝒟 ε hε
  obtain ⟨x₀, hx₀⟩ := h 𝒟 h𝒟 ε hε
  refine ⟨max 1 x₀, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
  have hfin : (dilSet K 𝔞 (exceptional K 𝔞) x 𝒟 Set.univ).Finite :=
    dilSet_finite K 𝔞 _ hx0 Set.univ (isCell_placeBounded K h𝒟)
  have := Set.ncard_le_ncard (defect_subset_exceptional K 𝔞 x 𝒟) hfin
  calc ((dilSet K 𝔞 (normK K \ normSetA K 𝔞) x 𝒟 Set.univ).ncard : ℝ)
      ≤ ((dilSet K 𝔞 (exceptional K 𝔞) x 𝒟 Set.univ).ncard : ℝ) := by exact_mod_cast this
    _ ≤ ε * sa x := hx₀ x ((le_max_right _ _).trans hx)

/-- `EQ.Step2` from the count of the exceptional norms. -/
theorem step2_of_exceptional (h : EQLiterature K → ExceptionalBound K 𝔞) : EQ.Step2 K 𝔞 :=
  fun hL => integralityDefect_of_exceptional K 𝔞 (h hL)

end

end EQS
end PartIV
end ArithmeticRigidity

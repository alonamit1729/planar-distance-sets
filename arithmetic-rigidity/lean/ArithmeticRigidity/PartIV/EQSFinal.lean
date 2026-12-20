/-
# Part IV, Section `nc:sec:EQ`: Theorem `nc:thm:EQ` from the remaining hypotheses

See the header of `EQSIdeal.lean` for the files of the package and for the ISSUES.

Round ten (`EQFinal.lean`) left three (P) statements: `EQ.Step1 K 𝔞`, `EQ.Step2 K 𝔞`,
`EQ.LocalBridge K 𝔞`. After this package:

* `LocalBridge K 𝔞` is proved (`EQSBridge.localBridge`), no hypotheses.
* `Step2 K 𝔞` follows from (P) `IntegralB K` (Lemma `nc:lem:integral`(b)) (`step2_of`); parts (a)
  of that lemma, `𝔪_ν ∈ S`, `nc:eq:group` and Lemma `nc:lem:G0`(a), (c) are proved.
* `Step1 K 𝔞` follows from (P) `OneCell K 𝔞` (Proposition `nc:prop:onecell`) (`step1_of'`);
  `RangePos K 𝔞` (the local norms have positive Haar measure) is proved in `EQSRange.lean`.

`theoremEQ_of'`, `lemmaT_of'`: Theorem `nc:thm:EQ` and Lemma `nc:lem:T` from the two (P)
statements `OneCell K 𝔞` and `IntegralB K`. The cited theorems (L) of `EQClassical.lean` enter
only through these two. (`theoremEQ_of`, `lemmaT_of`, `step1_of` are the earlier forms with
`RangePos` as a hypothesis.)

`mem_cellOf_iff`: the cells of `OneCell` are the residue classes of `𝔫₀` modulo `p^N 𝔫₀`,
`p ∣ M`; these are the paper's local cells `C(a, c)` with `k_v = N e_v - a_v`.
-/
import ArithmeticRigidity.PartIV.EQSTails
import ArithmeticRigidity.PartIV.EQSBridge
import ArithmeticRigidity.PartIV.EQSRange

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQS

open PartIII EQ

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. The cells are residue classes of `𝔫₀` -/

/-- The trace on `𝔫₀` of the cell of level `N` of `ν₀`: `ν ≡ ν₀` modulo `p^N 𝔫₀` for every prime
`p ∣ M`. Since `p^N 𝔫₀ ⊗ ℤ_p = ∏_{v ∣ p} 𝔭_v^{N e_v} 𝔫_{0,v}`, this is the paper's local cell
`C(a, c)` of `ν₀` with `a_v = v(𝔪_{ν₀})` and `k_v = N e_v - a_v` (for `N e_v > a_v`):
`ν₀ (1 + 𝔭_v^{k_v}) = ν₀ + 𝔭_v^{k_v + a_v} 𝔫_{0,v}`. -/
theorem mem_cellOf_iff (M N : ℕ) (ν ν₀ : N0 K 𝔞) :
    diagN K 𝔞 ν ∈ cellOf K 𝔞 M N ν₀ ↔
      ∀ p : Nat.Primes, (p : ℕ) ∣ M → ∃ w : N0 K 𝔞, ν - ν₀ = ((p : ℕ) ^ N) • w := by
  rw [mem_gridN]
  have key : ∀ (p : Nat.Primes) (k : IdxN K 𝔞),
      (PadicInt.toZModPow N (diagN K 𝔞 ν p k) = PadicInt.toZModPow N (diagN K 𝔞 ν₀ p k) ↔
        (((p : ℕ) ^ N : ℕ) : ℤ) ∣ (basisN K 𝔞).repr (ν - ν₀) k) := by
    intro p k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4 : PadicInt.toZModPow N (diagNP K 𝔞 p (ν - ν₀) k) =
        (((basisN K 𝔞).repr (ν - ν₀) k : ℤ) : ZMod ((p : ℕ) ^ N)) := by
      show PadicInt.toZModPow N ((((basisN K 𝔞).repr (ν - ν₀) k : ℤ) : ℤ_[(p : ℕ)])) = _
      rw [map_intCast]
    rw [← h4, diagNP_sub]
    simp only [Pi.sub_apply, map_sub]
    rw [sub_eq_zero]
    rfl
  constructor
  · intro h p hp
    exact exists_eq_nsmul_of_dvd K 𝔞 ((p : ℕ) ^ N) (ν - ν₀) (fun k => (key p k).1 (h p hp k))
  · intro h p hp k
    obtain ⟨w, hw⟩ := h p hp
    rw [key p k, hw, map_nsmul]
    exact ⟨(basisN K 𝔞).repr w k, by simp⟩

/-! ## 2. Theorem `nc:thm:EQ` from the remaining hypotheses -/

/-- **Step 1** of the proof of Theorem `nc:thm:EQ` from (P) `OneCell` and (P) `RangePos`. -/
theorem step1_of (h1 : EQLiterature K → OneCell K 𝔞) (h2 : EQLiterature K → RangePos K 𝔞) :
    EQ.Step1 K 𝔞 :=
  step1_of_cells K 𝔞 h1 (fun hL => tailMeasure_of_rangePos K 𝔞 (h2 hL))

/-- **Step 2** of the proof of Theorem `nc:thm:EQ` from (P) `IntegralB`. -/
theorem step2_of (h : EQLiterature K → IntegralB K) : EQ.Step2 K 𝔞 :=
  fun hL => integralityDefect_of_integralB K 𝔞 (h hL)

/-- **Theorem `nc:thm:EQ`** from the three statements that remain: (P) `OneCell K 𝔞` (Proposition
`nc:prop:onecell`), (P) `RangePos K 𝔞` (a consequence of Lemma `nc:lem:localnorms`) and (P)
`IntegralB K` (Lemma `nc:lem:integral`(b)). The cited theorems enter only through these. -/
theorem theoremEQ_of (cK : ℝ) (h1 : OneCell K 𝔞) (h2 : RangePos K 𝔞) (h3 : IntegralB K) :
    TheoremEQ K 𝔞 cK :=
  theoremEQ_of_steps K 𝔞 cK (eqDil_of_cells K 𝔞 h1 (tailMeasure_of_rangePos K 𝔞 h2))
    (integralityDefect_of_integralB K 𝔞 h3)

/-- The same with `LocalNorms` (Lemma `nc:lem:localnorms`, measures) in place of `RangePos`. -/
theorem theoremEQ_of_localNorms (cK : ℝ) (h1 : OneCell K 𝔞) (h2 : LocalNorms K 𝔞)
    (h3 : IntegralB K) : TheoremEQ K 𝔞 cK :=
  theoremEQ_of K 𝔞 cK h1 (rangePos_of_localNorms K 𝔞 h2) h3

/-- **Lemma `nc:lem:T`** from the same three statements. -/
theorem lemmaT_of (cK : ℝ) (h1 : OneCell K 𝔞) (h2 : RangePos K 𝔞) (h3 : IntegralB K) :
    LemmaT K 𝔞 cK :=
  lemmaT_of_steps K 𝔞 cK (eqDil_of_cells K 𝔞 h1 (tailMeasure_of_rangePos K 𝔞 h2))
    (integralityDefect_of_integralB K 𝔞 h3)

/-- Theorem `nc:thm:EQ` in the form of `EQFinal.lean`: from the cited theorems (L) and the three
(P) statements as consequences of them. -/
theorem theoremEQ_of_literature' (cK : ℝ) (hL : EQLiterature K)
    (h1 : EQLiterature K → OneCell K 𝔞) (h2 : EQLiterature K → RangePos K 𝔞)
    (h3 : EQLiterature K → IntegralB K) : TheoremEQ K 𝔞 cK :=
  theoremEQ_of_literature K 𝔞 cK hL (step1_of K 𝔞 h1 h2) (step2_of K 𝔞 h3)

/-! ## 3. The final form: two (P) statements -/

/-- **Step 1** of the proof of Theorem `nc:thm:EQ` from (P) `OneCell` alone. -/
theorem step1_of' (h1 : EQLiterature K → OneCell K 𝔞) : EQ.Step1 K 𝔞 :=
  step1_of K 𝔞 h1 (fun _ => rangePos K 𝔞)

/-- **Theorem `nc:thm:EQ`** from the two statements that remain: (P) `OneCell K 𝔞` (Proposition
`nc:prop:onecell`) and (P) `IntegralB K` (Lemma `nc:lem:integral`(b)). -/
theorem theoremEQ_of' (cK : ℝ) (h1 : OneCell K 𝔞) (h3 : IntegralB K) : TheoremEQ K 𝔞 cK :=
  theoremEQ_of K 𝔞 cK h1 (rangePos K 𝔞) h3

/-- **Lemma `nc:lem:T`** from the same two statements. -/
theorem lemmaT_of' (cK : ℝ) (h1 : OneCell K 𝔞) (h3 : IntegralB K) : LemmaT K 𝔞 cK :=
  lemmaT_of K 𝔞 cK h1 (rangePos K 𝔞) h3

/-- Theorem `nc:thm:EQ` in the form of `EQFinal.lean`: from the cited theorems (L) and the two
(P) statements as consequences of them. -/
theorem theoremEQ_of_literature'' (cK : ℝ) (hL : EQLiterature K)
    (h1 : EQLiterature K → OneCell K 𝔞) (h3 : EQLiterature K → IntegralB K) :
    TheoremEQ K 𝔞 cK :=
  theoremEQ_of_literature K 𝔞 cK hL (step1_of' K 𝔞 h1) (step2_of K 𝔞 h3)

end
end EQS
end PartIV
end ArithmeticRigidity


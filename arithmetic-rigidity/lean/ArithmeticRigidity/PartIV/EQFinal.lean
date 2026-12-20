/-
# Part IV, Section `nc:sec:EQ` (Norms by type): assembly

`theoremEQ_of_literature`, `lemmaT_of_literature`: Theorem `nc:thm:EQ` and Lemma `nc:lem:T` from
the cited theorems (L) (`EQLiterature`) and the two steps of the paper that are not formalized
(P) (`Step1`, `Step2`). Proved in Lean (files `EQLemmaT`, `EQMain`, `EQCells`): Step 3 of the
proof of the theorem (balanced radii, with the cells `𝒟^±` and the compact set `𝔛`), the passage
from `N(K^×) ∩ 𝔫₀` to `𝒩_𝔞` given the bound of Step 2, and Lemma `nc:lem:T`.

See the header of `EQLemmaT.lean` for the list of files, hypotheses and ISSUES.
-/
import ArithmeticRigidity.PartIV.EQCells
import ArithmeticRigidity.PartIV.EQClassical

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQ

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **Theorem `nc:thm:EQ`** from `nc:eq:EQdil` for `N(K^×)` (Step 1 of its proof) and the
integrality bound (Step 2). Step 3 is proved. -/
theorem theoremEQ_of_steps (cK : ℝ) (h1 : EQDil K 𝔞 (normK K)) (h2 : IntegralityDefect K 𝔞) :
    TheoremEQ K 𝔞 cK :=
  (theoremEQOf_normSetA K 𝔞 cK).1 (theoremEQOf_of_dil K 𝔞 _ cK (cellApprox K) (cellScale K)
    (fun _ hR hb => cvec_mem_normalizedIn K cK hR hb) (eqDil_normSetA K 𝔞 h1 h2))

/-- The last sentence of Theorem `nc:thm:EQ`: the same count for `N(K^×) ∩ 𝔫₀`. -/
theorem theoremEQ_normK_of_step1 (cK : ℝ) (h1 : EQDil K 𝔞 (normK K)) :
    TheoremEQOf K 𝔞 (normK K) cK :=
  theoremEQOf_of_dil K 𝔞 _ cK (cellApprox K) (cellScale K)
    (fun _ hR hb => cvec_mem_normalizedIn K cK hR hb) h1

/-- **Lemma `nc:lem:T`** from the same two steps. -/
theorem lemmaT_of_steps (cK : ℝ) (h1 : EQDil K 𝔞 (normK K)) (h2 : IntegralityDefect K 𝔞) :
    LemmaT K 𝔞 cK :=
  lemmaTStep K 𝔞 cK (theoremEQ_of_steps K 𝔞 cK h1 h2)

/-- **(L) The cited theorems used in Section `nc:sec:EQ`** ("It uses (H) for `F` and for class
characters of `K`, (D), (N), (P), (WA) and nothing else"; (SW) is used in Lemma `nc:lem:weak`
and (LC) in Lemma `nc:lem:localnorms`; (LC) is part of `LocalSymbols`). -/
structure EQLiterature : Prop where
  delange : Delange
  heckeF : HeckeL K.F
  zetaF : HeckeZeta K.F
  heckeK : HeckeL K.K
  zetaK : HeckeZeta K.K
  hasse : HasseNormTheorem K
  symbols : LocalSymbols K
  product : SymbolProductFormula K
  weakApprox : WeakApproximation K
  charExt : CharacterExtension
  charDense : CharactersDense

/-- **(P) Step 1 of the proof of Theorem `nc:thm:EQ`**, with everything it rests on:
Lemmas `nc:lem:localnorms`, `nc:lem:hasse`, `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak`,
`nc:lem:G0`, `nc:lem:cellmeasure`, Proposition `nc:prop:onecell`, and the decomposition of `Ω`
into local cells: `nc:eq:EQdil` for `N(K^×) ∩ 𝔫₀`, from the cited theorems. Not formalized. -/
def Step1 : Prop := EQLiterature K → EQDil K 𝔞 (normK K)

/-- **(P) Step 2 of the proof of Theorem `nc:thm:EQ`** (Lemma `nc:lem:integral`, with
`nc:eq:group` and Lemma `nc:lem:G0`(c)), from the cited theorems. Not formalized. -/
def Step2 : Prop := EQLiterature K → IntegralityDefect K 𝔞

/-- **Theorem `nc:thm:EQ`** from the cited theorems (L) and Steps 1, 2 (P). -/
theorem theoremEQ_of_literature (cK : ℝ) (hL : EQLiterature K) (hS1 : Step1 K 𝔞)
    (hS2 : Step2 K 𝔞) : TheoremEQ K 𝔞 cK :=
  theoremEQ_of_steps K 𝔞 cK (hS1 hL) (hS2 hL)

/-- **Lemma `nc:lem:T`** from the cited theorems (L) and Steps 1, 2 (P). -/
theorem lemmaT_of_literature (cK : ℝ) (hL : EQLiterature K) (hS1 : Step1 K 𝔞)
    (hS2 : Step2 K 𝔞) : LemmaT K 𝔞 cK :=
  lemmaT_of_steps K 𝔞 cK (hS1 hL) (hS2 hL)

/-! ## `HasseIntegral` -/

/-- **(P) bridge between the model `𝔫_{0,p} = ℤ_p^g` and the completions `F_v`**: an element of
`𝔫₀ ∖ {0}` that is a norm from `𝔞_p` for every rational prime `p` is a norm from `K ⊗_F F_v` at
every prime `v` of `F`. (It needs the decomposition `𝔞 ⊗ ℤ_p = ∏_{v ∣ p} 𝔞_v`, which is not
available for the model of `SettingAdelic.lean`; see its ISSUES 5.) -/
def LocalBridge : Prop :=
  ∀ ν : n0 K 𝔞, (ν : K.F) ≠ 0 →
    (∀ p : Nat.Primes, diagNP K 𝔞 p ν ∈ Set.range (normHatP K 𝔞 p)) →
    ∀ v : PrimeF K, IsLocalNorm K v ((ν : K.F) : v.adicCompletion K.F)

/-- `HasseIntegral` of `SettingStatements.lean` from Hasse's norm theorem (L) and the bridge
(P). -/
theorem hasseIntegral_of (hN : HasseNormTheorem K) (hB : LocalBridge K 𝔞) :
    HasseIntegral K 𝔞 := by
  intro ν hν hpos hloc
  obtain ⟨z, -, hz⟩ := (hN (ν : K.F) hν).2 ⟨hB ν hν hloc, fun ρ h => hpos ρ h⟩
  exact ⟨z, hz⟩

/-! ## Lemma `nc:lem:hasse`(a) from (N) -/

theorem coe_completion_ne_zero (v : PrimeF K) {ν : K.F} (hν : ν ≠ 0) :
    ((ν : K.F) : v.adicCompletion K.F) ≠ 0 :=
  (map_ne_zero (algebraMap K.F (v.adicCompletion K.F))).2 hν

/-- **Lemma `nc:lem:hasse`(a)**, first statement: for `ν ∈ F^×` positive at the Euclidean
places, `ν ∈ N(K^×)` if and only if `v(ν)` is even at every inert prime (`𝔪_ν ∈ S` when
`ν ∈ 𝔫₀`, since `v(𝔫₀)` is even at inert `v`) and `η_v(ν) = 1` for all `v ∈ Ram`. -/
theorem hasse_a (hN : HasseNormTheorem K) (hS : LocalSymbols K) {ν : K.F} (hν : ν ≠ 0)
    (hpos : ∀ ρ : InfinitePlace K.F, IsNormAtInf K ρ ν) :
    ν ∈ normK K ↔
      (∀ v : PrimeF K, ¬ IsSplitPrime K v → ¬ IsRamPrime K v →
        ∃ b : v.adicCompletion K.F, Valued.v ((ν : K.F) : v.adicCompletion K.F) = Valued.v b ^ 2) ∧
      ∀ v : PrimeF K, IsRamPrime K v → IsLocalNorm K v ((ν : K.F) : v.adicCompletion K.F) := by
  rw [hN ν hν]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨fun v h1 h2 => ((hS v).2.1 h1 h2 _ (coe_completion_ne_zero K v hν)).1 (h v),
      fun v _ => h v⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, hpos⟩
    by_cases hs : IsSplitPrime K v
    · exact (hS v).1 hs _ (coe_completion_ne_zero K v hν)
    · by_cases hr : IsRamPrime K v
      · exact h2 v hr
      · exact ((hS v).2.1 hs hr _ (coe_completion_ne_zero K v hν)).2 (h1 v hs hr)

/-- **Lemma `nc:lem:hasse`(a)**, second statement (`η_Ram(ν) = 1` if `𝔪_ν ∈ S`): under the same
conditions at the infinite and the inert places, the number of ramified primes `v` with
`η_v(ν) = -1` is even. -/
theorem hasse_a_ram_even (hP : SymbolProductFormula K) (hS : LocalSymbols K) {ν : K.F}
    (hν : ν ≠ 0) (hpos : ∀ ρ : InfinitePlace K.F, IsNormAtInf K ρ ν)
    (hev : ∀ v : PrimeF K, ¬ IsSplitPrime K v → ¬ IsRamPrime K v →
      ∃ b : v.adicCompletion K.F, Valued.v ((ν : K.F) : v.adicCompletion K.F) = Valued.v b ^ 2) :
    Even {v : PrimeF K | IsRamPrime K v ∧
      ¬ IsLocalNorm K v ((ν : K.F) : v.adicCompletion K.F)}.ncard := by
  have h1 : {v : PrimeF K | ¬ IsLocalNorm K v ((ν : K.F) : v.adicCompletion K.F)}
      = {v : PrimeF K | IsRamPrime K v ∧
          ¬ IsLocalNorm K v ((ν : K.F) : v.adicCompletion K.F)} := by
    ext v
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hr
      by_cases hs : IsSplitPrime K v
      · exact h ((hS v).1 hs _ (coe_completion_ne_zero K v hν))
      · exact h (((hS v).2.1 hs hr _ (coe_completion_ne_zero K v hν)).2 (hev v hs hr))
    · exact fun h => h.2
  have h2 : {ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ ν} = ∅ := by
    ext ρ; simp [hpos ρ]
  have := (hP ν hν).2
  rwa [h1, h2, Set.ncard_empty, add_zero] at this

end

end EQ
end PartIV
end ArithmeticRigidity

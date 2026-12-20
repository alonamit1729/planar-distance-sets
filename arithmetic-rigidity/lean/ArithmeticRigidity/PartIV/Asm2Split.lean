/-
# Part IV: the two primes of `K` above a split prime of `F`

`Asm2.splitPair : LemR.SplitPair K`: above a split prime `𝔭` of `F` there are exactly two primes
of `K`, namely `𝔓` and `τ𝔓`, they are different, and both have norm `N𝔭`
(`part4.tex`, Subsection `nc:sub:setting`; `Setting.lean`, ISSUES 6). This removes the hypothesis
(P) `SplitPair K` of `LemRIdeals.lean`.

Proof: `LemX.over_cases` (the primes above `𝔭` are `𝔓`, `τ𝔓`), `LemG.not_stable_of_split`
(no prime above a split prime is `τ`-stable) and `NKLevel.exists_quot_equiv` with `k = 1`
(`𝒪_F/𝔭 ≅ 𝒪_K/𝔓`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.LemXTrich
import ArithmeticRigidity.PartIV.NKLevelSplit
import ArithmeticRigidity.PartIV.LemRIdeals

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Asm2

open PartIII

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-- A prime of `K` above a split prime of `F` contains an element whose conjugate it does not
contain. -/
theorem exists_mem_tau_not_mem {𝔭 : PrimeF K} (hs : IsSplitPrime K 𝔭) {𝔓 : PrimeK K}
    (ho : LiesOver K 𝔓 𝔭) : ∃ t ∈ 𝔓.asIdeal, tauO K t ∉ 𝔓.asIdeal := by
  by_contra hcon
  push Not at hcon
  exact LemG.not_stable_of_split hs ho ((LemG.conjStable_iff 𝔓).2 hcon)

/-- A prime of `K` above a split prime `𝔭` of `F` has norm `N𝔭`. -/
theorem absNorm_of_split {𝔭 : PrimeF K} (hs : IsSplitPrime K 𝔭) {𝔓 : PrimeK K}
    (ho : LiesOver K 𝔓 𝔭) : Ideal.absNorm 𝔓.asIdeal = qv K 𝔭 := by
  obtain ⟨t, ht, ht'⟩ := exists_mem_tau_not_mem hs ho
  obtain ⟨φ, -⟩ := NKLevel.exists_quot_equiv K 𝔓.isMaximal 𝔭.isMaximal ho ht ht' 1
  rw [pow_one, pow_one] at φ
  unfold qv
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact (Nat.card_congr φ.toEquiv).symm

/-- A prime of `K` above a split prime of `F` is different from its conjugate. -/
theorem conjPrime_ne_of_split {𝔭 : PrimeF K} (hs : IsSplitPrime K 𝔭) {𝔓 : PrimeK K}
    (ho : LiesOver K 𝔓 𝔭) : 𝔓 ≠ LemX.conjPrime 𝔓 := by
  intro h
  obtain ⟨t, ht, ht'⟩ := exists_mem_tau_not_mem hs ho
  have h1 : 𝔓.asIdeal = 𝔓.asIdeal.comap (tauO K) := congrArg (·.asIdeal) h
  rw [h1] at ht
  exact ht' (Ideal.mem_comap.1 ht)

variable (K) in
/-- **The splitting fact**: above a split prime `𝔭` of `F` there are exactly two primes of `K`,
conjugate and different, each of norm `N𝔭`. -/
theorem splitPair : LemR.SplitPair K := by
  classical
  obtain ⟨𝔓₀⟩ := LemX.nonempty_primeK K
  refine ⟨fun 𝔭 => if h : IsSplitPrime K 𝔭 then h.choose else 𝔓₀,
    fun 𝔭 => if h : IsSplitPrime K 𝔭 then LemX.conjPrime h.choose else 𝔓₀, fun 𝔭 hs => ?_⟩
  simp only [hs, ↓reduceDIte]
  have ho : LiesOver K hs.choose 𝔭 := hs.choose_spec.1
  refine ⟨conjPrime_ne_of_split hs ho, fun 𝔓 => ⟨fun h => ?_, ?_⟩, absNorm_of_split hs ho,
    absNorm_of_split hs (LemX.conjPrime_liesOver ho)⟩
  · rcases LemX.over_cases ho h with h1 | h1
    · exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext h1)
    · exact Or.inr (IsDedekindDomain.HeightOneSpectrum.ext h1)
  · rintro (rfl | rfl)
    · exact ho
    · exact LemX.conjPrime_liesOver ho

end Asm2
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Asm2.splitPair
end AxiomCheck

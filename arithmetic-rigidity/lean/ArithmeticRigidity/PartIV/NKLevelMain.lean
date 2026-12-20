/-
# Part IV: the norm Kneser inequality at finite level, Theorem `cm:thm:NK` (`NormKneserLevel K`)

Paper: `hexagon/part3.tex`, Section `cm:sub:NK` (Definition `cm:def:local`, Lemma `cm:lem:local`,
Theorem `cm:thm:NK`), used by Part IV in Section `nc:sec:NK`.

## Result

`normKneserLevel_of_unitNorms : UnitNormsInert K → UnitNormsRamified K → NormKneserLevel K`.

The two hypotheses are the two facts of local class field theory quoted in the paper as (LC),
at finite level:

* (L) `UnitNormsInert K`: at an inert prime `𝔭` (residue field of `q` elements), the fibre over
  `1` of `N : 𝒪_K/𝔭^k𝒪_K → 𝒪_F/𝔭^k` has at most `(q+1)/q · #(𝒪_K/𝔭^k𝒪_K) / q^k` elements.
  Since `#(𝒪_K/𝔭^k𝒪_K) = q^{2k}` this is `#ker ≤ (q+1) q^{k-1}`, i.e. the norm
  `(𝒪_K/𝔭^k)^× → (𝒪_F/𝔭^k)^×` is onto ((LC), unramified case).
* (L) `UnitNormsRamified K`: at a ramified prime, the same fibre has at most
  `2 · #(𝒪_K/𝔭^k𝒪_K) / q^k = 2 q^k` elements, i.e. the norms of units have index at most 2 in
  `(𝒪_F/𝔭^k)^×` ((LC): `[F_v^× : N K_v^×] = 2`; this includes the wildly ramified primes
  above 2).

**Status of the two hypotheses** (`NKLevelTame.lean`): `UnitNormsInert K` is proved there
(`unitNormsInert`), and `UnitNormsRamified K` is proved at every ramified prime not above 2;
it is reduced to `UnitNormsWild K` (ramified primes above 2), the only remaining (L) hypothesis:
`normKneserLevel_of_wild : UnitNormsWild K → NormKneserLevel K`, and
`normKneserLevel_of_two_unramified` when no prime above 2 ramifies.

Everything else in the proof of Theorem `cm:thm:NK` is proved:

| step of the paper | Lean |
|---|---|
| induction over the places, Fubini (`ds:thm:NK`) | `NKLevelChain.lean`: `normKneserLevel_of_local` |
| `cm:lem:local`(c), split | `NKLevelLocal.lean`: `twoSet_of_split`, `quot_pow_chain`; `NKLevelSplit.lean`: `splitStructure_of_isSplitPrime` |
| `cm:lem:local`(c), inert/ramified from (b) | `NKLevelLocal.lean`: `twoSet_of_fibre` |
| `cm:lem:local`(b) from the unit norms | `NKLevelFibre.lean`: `fibreBound_of_unit` |
| `cm:def:local`: `K_v` is `F_v × F_v`, unramified, ramified | `NKLevelSplit.lean`, `NKLevelStruct.lean` |

## ISSUES

1. No error was found in the paper's treatment of the ramified primes above 2. The proof of
   `cm:lem:local`(a), (b) uses in the ramified case only: `N(π)` is a uniformiser of `F_v`, and
   `[𝒪_v^× : N 𝒪_{K,v}^×] = 2`; both hold for wild extensions, and the Lean proof
   (`NonSplitData`, `(m, c) = (2, 1)`) does not distinguish tame from wild. At finite level the
   index of the norms of units in `(𝒪_F/𝔭^k)^×` is `1` for `k` below the conductor exponent of
   `K_v/F_v` and `2` from there on; the fibre bound `2 q^k` (weight `1/(½ q^k)` per class) holds
   in both ranges, so `levelFactor` with the limit density `½` is correct at every level.
2. The paper's proof of `cm:lem:local`(b) says "the proof of `ds:lem:local` applies with `ℤ_p`
   replaced by `𝒪_v`". The Part II Lean proof counts solutions of `a² + t ab + n b² = s` modulo
   `p^K` and does not generalise as it stands (it needs an integral generator of `𝒪_{K,v}` over
   `𝒪_v`); the proof here is different (multiplication by an inverse for unit classes, division
   by a uniformiser of `𝔓` otherwise) and needs no generator.
3. `Setting.lean`, ISSUES 6 ("not proved: that every prime of `F` has a prime of `K` above it and
   that the three kinds are what they should be") is settled by `NKLevelStruct.lean`.
4. `levelFactor`/`NormKneserLevel` are for `𝔞 = 𝒪_K` (as in `Setting.lean`, ISSUES 8).
-/
import ArithmeticRigidity.PartIV.NKLevelStruct

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

/-- (L) **Norms of units at inert primes** ((LC) of `part3.tex`, unramified case: the norm maps
`𝒪_{K,v}^×` onto `𝒪_v^×`), at finite level: the kernel of the norm on `𝒪_K/𝔭^k𝒪_K` has at most
`(q+1)/q · #(𝒪_K/𝔭^k𝒪_K)/q^k` elements. -/
def UnitNormsInert (K : CField) : Prop :=
  ∀ (𝔭 : PrimeF K) (k : ℕ), 0 < k → kindOf K 𝔭 = .inert →
    UnitFibreBound K 𝔭 k (localDensity K 𝔭)

/-- (L) **Norms of units at ramified primes** ((LC) of `part3.tex`: `N(𝒪_{K,v}^×)` has index 2
in `𝒪_v^×`, also for wildly ramified `v`), at finite level: the kernel of the norm on
`𝒪_K/𝔭^k𝒪_K` has at most `2 · #(𝒪_K/𝔭^k𝒪_K)/q^k` elements. -/
def UnitNormsRamified (K : CField) : Prop :=
  ∀ (𝔭 : PrimeF K) (k : ℕ), 0 < k → kindOf K 𝔭 = .ramified →
    UnitFibreBound K 𝔭 k (localDensity K 𝔭)

theorem localDensity_le_one (K : CField) (𝔭 : PrimeF K) : localDensity K 𝔭 ≤ 1 := by
  have hq : (0 : ℝ) ≤ qv K 𝔭 := Nat.cast_nonneg _
  unfold localDensity
  split
  · exact le_refl _
  · rw [div_le_one (by positivity)]; linarith
  · norm_num

/-- Lemma `cm:lem:local`(b) at finite level, at the inert and ramified primes. -/
theorem fibreBound_of_unitNorms (K : CField) (hI : UnitNormsInert K) (hR : UnitNormsRamified K)
    (𝔭 : PrimeF K) (k : ℕ) (h : kindOf K 𝔭 ≠ .split) :
    FibreBound K 𝔭 k (localDensity K 𝔭) := by
  rcases hkind : kindOf K 𝔭 with _ | _ | _
  · exact absurd hkind h
  · obtain ⟨D, _⟩ := nonSplitData_inert K 𝔭 hkind
    exact fibreBound_of_unit D _ (localDensity_pos K 𝔭) (localDensity_le_one K 𝔭)
      (fun j hj => hI 𝔭 j hj hkind) k
  · obtain ⟨D, _⟩ := nonSplitData_ramified K 𝔭 hkind
    exact fibreBound_of_unit D _ (localDensity_pos K 𝔭) (localDensity_le_one K 𝔭)
      (fun j hj => hR 𝔭 j hj hkind) k

/-- Lemma `cm:lem:local`(c) at finite level. -/
theorem localTwoSet_of_unitNorms (K : CField) (hI : UnitNormsInert K) (hR : UnitNormsRamified K) :
    LocalTwoSet K :=
  localTwoSet_of K (splitStructure_of_kindOf K)
    (fun 𝔭 k _ h => fibreBound_of_unitNorms K hI hR 𝔭 k h)

/-- **Theorem `cm:thm:NK`** (norm Kneser inequality at the finite places) for every `K/F`, from
the two statements (LC) on norms of local units. -/
theorem normKneserLevel_of_unitNorms (K : CField) (hI : UnitNormsInert K)
    (hR : UnitNormsRamified K) : NormKneserLevel K :=
  normKneserLevel_of_local K (localTwoSet_of_unitNorms K hI hR)

end

end NKLevel
end PartIV
end ArithmeticRigidity

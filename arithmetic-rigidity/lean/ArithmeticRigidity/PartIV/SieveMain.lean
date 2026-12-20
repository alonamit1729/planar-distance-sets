/-
# Part IV, Sections `nc:sec:sieve`, `nc:sec:setup`, `nc:sec:E`: summary of the results

For every `K : CField` and every fractional ideal `𝔞` of `K`:

* `Sieve.reductionLemma K 𝔞 : ReductionLemma K 𝔞` (Lemma `nc:lem:red`; no hypotheses;
  `SieveReduction.lean`).
* `countingBound : FibreMajorant K 𝔞 CG → SplitMertens K → LemmaR K 𝔞 → CountingBound K 𝔞`
  (`nc:eq:C4`).
* `theoremE : LemmaR K 𝔞 → FibreMajorant K 𝔞 CG → WindowsExist K →
    LemmaX K 𝔞 (2 * Geo.logConst K.K) → SplitMertens K → TheoremE K 𝔞` (Theorem `nc:thm:E`;
  `C_Λ = 2 · Geo.logConst K` is the constant of `reducedRep`).
* `lemmaR_of_balConst : LemmaRBalanced K 𝔞 (Geo.balConst K) → LemmaR K 𝔞` (`SieveEquiv.lean`),
  and the versions `countingBound_of_balanced`, `theoremE_of_balanced` with Lemma R for balanced
  radii as hypothesis.

Compared with `SieveCount.countingBound_of` and `SieveTheoremE.theoremE_of`, the hypotheses
`ReducedRep`, `FibreFinite`, `OrbitGen`, `PrimeZetaTwo`, `WindowReduced` and `CountingBound` have
been discharged (`reducedRep`, `Geo.fibreFinite`, `orbitGen`, `primeZetaTwo`, `windowReduced`).

## Remaining hypotheses

(L) literature:
* `SplitMertens K`: `∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 = ½ log log y + O(1)` (`nc:eq:Ppr`);
* `WindowsExist K`: windows of large mass exist (`nc:eq:Ppr`, first formula: Hecke).

(P) steps of the paper, not proved:
* `LemmaRBalanced K 𝔞 c` (Lemma `nc:lem:R` for balanced radii: items 0, 2 to 7 of its proof,
  i.e. the proof of Lemma `cm:lem:R` of Part III with the changes listed there);
* `FibreMajorant K 𝔞 CG` (Lemma `nc:lem:fibre`(c), Lemma G, in the form `nc:eq:majorant`);
* `LemmaX K 𝔞 CΛ` (Lemma `nc:lem:X`), with `C_Λ = 2 · Geo.logConst K`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveTheoremE
import ArithmeticRigidity.PartIV.SieveEquiv
import ArithmeticRigidity.PartIV.SieveZeta
import ArithmeticRigidity.PartIV.SieveWindowProof

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- **`nc:eq:C4`** (Lemma `nc:lem:count`, second statement). -/
theorem countingBound {CG : ℝ} (hCG : 0 ≤ CG) (hMaj : FibreMajorant K 𝔞 CG)
    (hM : SplitMertens K) (hLR : LemmaR K 𝔞) : CountingBound K 𝔞 :=
  countingBound_of hCG (reducedRep K) (Geo.fibreFinite K 𝔞) hMaj hM (primeZetaTwo K) hLR

/-- **Theorem `nc:thm:E`** (fibre sums on minor arcs). -/
theorem theoremE {CG : ℝ} (hCG : 0 ≤ CG) (hLR : LemmaR K 𝔞)
    (hMaj : FibreMajorant K 𝔞 CG) (hWE : WindowsExist K)
    (hX : LemmaX K 𝔞 (2 * Geo.logConst K.K)) (hM : SplitMertens K) : TheoremE K 𝔞 :=
  theoremE_of (mul_nonneg (by norm_num) (Geo.logConst_nonneg K.K)) hCG hLR
    (countingBound hCG hMaj hM hLR) (orbitGen K 𝔞) hMaj windowReduced hWE hX hM
    (primeZetaTwo K)

/-- `nc:eq:C4` from Lemma R for balanced radii. -/
theorem countingBound_of_balanced {CG : ℝ} (hCG : 0 ≤ CG) (hMaj : FibreMajorant K 𝔞 CG)
    (hM : SplitMertens K) (hLR : LemmaRBalanced K 𝔞 (Geo.balConst K)) : CountingBound K 𝔞 :=
  countingBound hCG hMaj hM (lemmaR_of_balConst hLR)

/-- Theorem `nc:thm:E` from Lemma R for balanced radii. -/
theorem theoremE_of_balanced {CG : ℝ} (hCG : 0 ≤ CG)
    (hLR : LemmaRBalanced K 𝔞 (Geo.balConst K)) (hMaj : FibreMajorant K 𝔞 CG)
    (hWE : WindowsExist K) (hX : LemmaX K 𝔞 (2 * Geo.logConst K.K))
    (hM : SplitMertens K) : TheoremE K 𝔞 :=
  theoremE hCG (lemmaR_of_balConst hLR) hMaj hWE hX hM

end

end Sieve
end PartIV
end ArithmeticRigidity

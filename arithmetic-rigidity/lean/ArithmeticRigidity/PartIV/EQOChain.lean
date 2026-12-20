/-
# Part IV, Section `nc:sec:EQ`: Proposition `nc:prop:onecell` (one local cell, one cell, dilation)

Paper: `hexagon/part4.tex`, lines 733 to 1163 (Lemmas `nc:lem:hasse`, `nc:lem:char`,
`nc:lem:dirichlet`, `nc:lem:weak`, `nc:lem:G0`, `nc:lem:cellmeasure`, Proposition
`nc:prop:onecell`). Target: `EQS.OneCell K 𝔞` of `EQSCells.lean`.

## Result

`oneCell_of_chain : EQLiterature K → Chain K 𝔞 → OneCell K 𝔞` (axioms `propext`,
`Classical.choice`, `Quot.sound`). `Chain K 𝔞` has seven fields, all (P):

| field | statement | paper |
|---|---|---|
| `char` | `EQLiterature K → LemChar K` | Lemma `nc:lem:char` |
| `dirichlet` | `EQLiterature K → LemDirichlet K` | Lemma `nc:lem:dirichlet` |
| `weak` | `… → LemHasseB K → LemHasseC K 𝔞 → LemChar K → LemDirichlet K → LemWeak K 𝔞` | Lemma `nc:lem:weak` (on characters of `𝕋_F`) |
| `step2` | `… → LemChar K → LemDirichlet K → LemWeak K 𝔞 → TwistNegligible K 𝔞` | Step 2 of the proof |
| `step3` | `… → LemDirichlet K → LemWeak K 𝔞 → Step3Limits K 𝔞` | Step 3, before "Comparing" |
| `lattice` | `LatticeCount K 𝔞` | `#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)` |
| `cellMeasure` | `EQLiterature K → CellMeasureEq K 𝔞` | Lemma `nc:lem:cellmeasure` |

(`…` stands for `EQLiterature K`.) Of the literature, the proved part uses only (N):
`oneCell_of_steps23`.

## Files

* `EQOBasic.lean`: orthogonality of the characters of `(𝒪_F/𝔮)^×` (`sum_mulChar_eq`); the symbols
  `η_v`, `η_J` as functions on `F` (`eta`, `etaJ`, `sum_etaJ_powerset`); the global model of the
  local cell: `Λ = m^N 𝔫₀` (`lamSet`, `mem_cellOf_iff_lamSet`), the conductor `𝔮' = (Λ : ν₀)`
  (`qIdeal`), `G' = (𝒪_F/𝔮')^×` (`RQ`), the class of `ν/ν₀` (`gOf`), `indicator_cong`.
* `EQOStep4.lean`: **Steps 1 and 4** of the proof (`oneCell_of_steps`): the count as a character
  sum, the pairs `(φ, J)` with a main term, `∑_{J' ⊆ Ram ∩ V} η_{J'} = 2^{|Ram ∩ V|} 1[…]`, the
  constant `2^{-r} 2^{1[r ≥ 1]} (1 + 1[r = 0]) b_K/ρ_F = β_K` (`const_eq`).
* `EQOHasse.lean`: **Lemma `nc:lem:hasse`(a)** from (N) (`hasseA`); `etaMul_of_localSymbols`.
* `EQOHasseBC.lean`, `EQOHasseC.lean`: **Lemma `nc:lem:hasse`(b), (c)** from (N) (`hasseB`,
  `hasseC`), and the remark after the lemma (`sgnE_eq_one_of_S`).
* `EQORam.lean`: `Ram` is finite and `|Ram| = r = numRam K` (`ramCount`; no hypothesis).
* `EQOLocal.lean`: `η_v` is constant on the cell (`locConst`, with `N₀ = L + ∑_{v ∣ M} f_v`);
  `k_v = N e_v - a_v > N - L` (`val_lt`); `𝔮' ⊆ 𝔭_v` (`qIdeal_le`).
* `EQOEta.lean`: `η_Ram` is not trivial on the units prime to a given ideal (`etaRamSurj`: weak
  approximation by the Chinese remainder theorem; `𝒪_F` is dense in `𝒪_v`).
* `EQOCell.lean`: the cell of `ν₀` is `C(a, c)`: `unitRep_iff_memPow`, `unitRep_iff_Sa`,
  `Ycount_eq` (`Y_a = #{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a}`).
* `EQOGroup.lean`: `nc:eq:group`, algebraic part: `ν ↦ 𝔪_ν` has the orbits of `U` as fibres
  (`fibre_eq_orbit`, `sum_elements_eq_sum_ideals`, `card_withIdeal`); orthogonality of class
  characters (`sum_monoidHom_eq`).
* `EQOStep3.lean`: Step 3 on ideals (`CountSa`), `untwistedCountU_of_countSa`; the elimination of
  `I_𝒟` (`step3_compare`, `countSa_of_limits`).
* `EQOLemmas.lean`: the statements `LemHasseB`, `LemHasseC`, `LemChar`, `LemDirichlet`,
  `LemWeak` and their vocabulary (`chiF`, `sgnE`, `Sa`, `dProd`, `bK`, `LocalChar`, `IsTorusChar`,
  `thetaChar`, `IsUnramGrossen`).
* `EQOChain.lean` (this file): `Chain`, `oneCell_of_chain`.

## Hypotheses

(L), all fields of `EQ.EQLiterature K` (`EQFinal.lean`); used by the proved part: `hasse`,
`symbols`, `product` ((N)) only.

(P), not proved (the fields of `Chain`):
* `LemChar K` (Lemma `nc:lem:char`; needs (P), (WA));
* `LemDirichlet K` (Lemma `nc:lem:dirichlet`; needs (H), (D));
* `LemWeak K 𝔞` (Lemma `nc:lem:weak` for the test functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)`);
* `TwistNegligible K 𝔞` (Step 2; with `nc:lem:G0`, `nc:eq:group`, (SW));
* `Step3Limits K 𝔞` (Step 3 up to "Comparing"; with `nc:lem:G0`, `nc:eq:group`, (SW));
* `LatticeCount K 𝔞` (lattice points of `𝔫₀` in `λ𝒟`; elementary, Mathlib has the count for integer
  dilations and `covolume_fractionalIdeal`; needs `N_{F/ℚ}(𝔫₀) = N_{K/ℚ}(𝔞)`);
* `CellMeasureEq K 𝔞` (Lemma `nc:lem:cellmeasure` for the measure `sn` of `SettingAdelic.lean`;
  `EQS.cellMeasure` gives `∏_p p^{-Ng}/Haar(N(𝔞_p))` from `RangePos` and `NormLocallyConstant`;
  missing: `Haar(N(𝔞_p)) = ∏_{v ∣ p}` local densities, and the identification of "`ν₀ ∈ N(𝔞_p)`"
  with `η_v(ν₀) = 1`, `v(𝔪_{ν₀})` even).

## Modelling

1. The local cell `C(a, c)` is not built from completions. For `ν₀ ∈ 𝔫₀` outside the tail `𝒵_L`
   and `N ≥ L`, the cell of `ν₀` (`cellOf`) meets `𝔫₀` in `ν₀ + Λ`, `Λ = ⋂_{p ∣ M} p^N 𝔫₀`; `G'` is
   `(𝒪_F/𝔮')^×` with `𝔮' = {u : u ν₀ ∈ Λ}` (in the paper's notation `∏_v 𝔭_v^{k_v}`,
   `k_v = N e_v - a_v`; proved here: `𝔮' ⊆ 𝔭_v` and `k_v > N - L`, not the product formula, which
   enters only through `CellMeasureEq`); the `ν ∈ 𝔫₀` with
   the valuations of `ν₀` are those with `ν ≡ u ν₀` modulo `Λ`, `u` a unit modulo `𝔮'`
   (`unitRep_iff_memPow`), and `c(ν) = u`. The paper's uniformisers `p_v` do not appear
   (`c` is taken relative to `ν₀`, so the cell of `ν₀` has `c = 1`).
2. `χ` (`chiF`) is defined on all nonzero integral ideals, with the value `1` at ramified primes.
   Then `χ((ν)) = η_Ram(ν) sgn_E(ν)` for all `ν ∈ 𝒪_F ∖ {0}` (the hypothesis "unit at `Ram`" of
   Lemma `nc:lem:hasse`(b) is not used), and `χ = 1` on `S`, `χ(𝔫₀) = 1` hold for every `r`.
3. `𝕋_F` is not constructed: its characters are the continuous characters of `F_ℝ^×` trivial on
   `U` and on `ℝ_{>0}`; Lemma `nc:lem:weak` is stated for the functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)`
   only. The passage to bounded functions with null set of discontinuities ((SW)), Lemma
   `nc:lem:G0` and the analytic half of `nc:eq:group` are inside `step2`, `step3`.
4. `LemHasseC` (last clause), `LemWeak`, `CellMeasureEq` are stated for `𝔞 ≠ 0`; `OneCell K 0` is
   proved directly (`oneCell_zero`: both sides are `0`).

## ISSUES

Paper:
1. Step 3 (lines 1124 to 1126): "`G_1` vanishes at `(ϑ, ζ)` unless the coset `ϑ` contains an
   element that is positive at the Euclidean places; when `r = 0` this means `sgn_E(ϑ) = 1`".
   Only the implication "contains a positive element ⟹ `sgn_E(ϑ) = 1`" holds in general (the
   converse needs units of every sign pattern with `sgn_E = 1` at the Euclidean places), and
   only this implication is used: on the support of `G_1` the density `1 + sgn_E(ϑ)` of Lemma
   `nc:lem:weak`(i) is `2`. The constant is not affected. "this means" should be "then".
2. Step 4 (lines 1142 to 1151): "for `r ≥ 1` the two families of pairs `(φ, J)` are disjoint" is
   correct; it uses that `η_Ram` is not trivial on `∏_v 𝒪_v^×` modulo `∏ (1 + 𝔭_v^{k_v})` also
   when `Ram ⊄ V` (then one of `J`, `Ram ∖ J` is not inside `V`) and when `Ram ⊆ V`
   (`φ_J = φ_{Ram ∖ J}` would make `η_Ram` unramified). In the global model this is
   `EtaRamSurj` (proved from (N) by the Chinese remainder theorem).
3. The main term: no discrepancy found. `β_K = 2^{1-r} b_K/ρ_F` is `PartIII.betaK` (`betaK_eq`, by
   `rfl`); `E = 𝓗_1(1)` contains the ramified factors `(1 - N𝔭⁻¹)⁻¹` (`PartIII.eulerE`: product
   over the `τ`-stable primes of `K`); `d_a 2^{|Ram ∩ V|}/|G'|` agrees with
   `∏_p p^{-Ng}/Haar(N(𝔞_p))` (densities `1`, `q/(q+1)`, `1/2`); `(1 + 1[r ≥ 1])(1 + 1[r = 0]) = 2`.
   `K = ℚ(i)`, `𝔞 = 1`, `M = 1`, `𝒟 = (0, 1)`: `β_K = (1/√2) ∏_{p ≡ 3 (4)} (1 - p⁻²)^{-1/2} =
   0.7642…`, the constant `π/4 · cSq` of `PartII.Classical.LandauTheorem`; for `M ≥ 1`, `a = 0`,
   the measure of a cell is `δ` of `PartII.Classical.PracharTheorem`. `K = ℚ(ω)`:
   `β_K = √(L(1, χ_{-3}) E/π) = 0.6389…` (`L = π/(3√3)`, `E = (3/2) ∏_{p ≡ 2 (3)} (1 - p⁻²)⁻¹`).
   `r = 0` (`K = ℚ(ζ₁₂)`, `F = ℚ(√3)`, `e = 2`): the factor `1 + 1[r = 0] = 2` is the sign
   obstruction of the remark after Lemma `nc:lem:hasse` (`sgnE_eq_one_of_S`). `e ≥ 1` always (the
   place `F ⊂ ℝ` is Euclidean), so `sgn_E ≠ 1`, as used at line 964. Euclidean places: `IsCell`
   allows only positive intervals; Lorentzian places impose nothing (`IsNormAtInf`).
4. Uniformity: the proposition is for a fixed cell `𝒟` and a fixed local cell; `OneCell` has
   `x₀` depending on `N`, `ν₀`, `𝒟`, `ε`, which is what the proof gives and what Theorem
   `nc:thm:EQ` uses (finitely many cells of level `N` outside the tail).

Lean definitions:
5. `EQS.OneCell K 𝔞` has no hypothesis `𝔞 ≠ 0`; it is true for `𝔞 = 0`.
6. `EQ.IsLocalNorm K v 0` holds (`x = y = 0`); `η_v` is used at nonzero arguments only.
7. `EQ.CharacterExtension`, `EQ.CharactersDense` quantify over groups in `Type` (universe `0`);
   sufficient for `U`, `F¹_ℝ`, `𝕋_F`, `I_F`.
8. `EQ.EQLiterature` has no field for the finiteness of the class group, Dirichlet's unit
   theorem or the finiteness of `Ram`: these are in Mathlib or proved (`ramCount`).
9. `EQ.LocalSymbols` at a prime that is neither split nor ramified says "`a` is a norm iff
   `|a|_v` is a square in the value group", without saying that the prime is unramified in `K`;
   the proofs here (`inert_isLocalNorm`, `even_vcount_SNorm`, `vcount_parity_n0`) do not need
   that.
-/
import ArithmeticRigidity.PartIV.EQOHasseC
import ArithmeticRigidity.PartIV.EQORam
import ArithmeticRigidity.PartIV.EQOStep3
import ArithmeticRigidity.PartIV.EQFinal

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P) The chain of the proof of Proposition `nc:prop:onecell`**: the statements of the paper
that are not proved in Lean, each in the form in which the paper derives it.

* `char`: Lemma `nc:lem:char`, from (P) and (WA);
* `dirichlet`: Lemma `nc:lem:dirichlet`, from (H) and (D);
* `weak`: Lemma `nc:lem:weak` on the characters of `𝕋_F`, from Lemmas `nc:lem:hasse`(b), (c),
  `nc:lem:char`, `nc:lem:dirichlet` and (P);
* `step2`: Step 2 of the proof of the proposition (a pair `(φ, J)` with neither `φ η_J` nor
  `φ η_{Ram ∖ J}` unramified contributes `o(λ^g/√(log λ))`), from Lemmas `nc:lem:char`,
  `nc:lem:dirichlet`(b), `nc:lem:weak`(ii), `nc:lem:G0` (the passage from ideals to the elements
  of a cell) and (SW);
* `step3`: Step 3 (the untwisted count `Y_a`) on the ideals of `S_a`, in the form `Step3Limits`
  (the two limits with the integral `I_𝒟`), from Lemmas `nc:lem:dirichlet`(a), (c),
  `nc:lem:weak`(i), (iii), `nc:lem:G0` and (SW);
* `lattice`: the lattice point count `#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)`;
* `cellMeasure`: Lemma `nc:lem:cellmeasure`, from (N) and Lemma `nc:lem:localnorms`.

Proved: Steps 1 and 4 of the proof (`oneCell_of_steps`), Lemma `nc:lem:hasse` (`hasseA`, `hasseB`,
`hasseC`), the properties of `η_v` used in Steps 1 and 4 (`etaMul_of_localSymbols`, `locConst`,
`etaRamSurj`), `|Ram| = r` (`ramCount`), and the passage from the cell of `ν₀` to `S_a` in Step 3
(`untwistedCountU_of_countSa`) with the elimination of `I_𝒟` (`countSa_of_limits`). -/
structure Chain : Prop where
  char : EQLiterature K → LemChar K
  dirichlet : EQLiterature K → LemDirichlet K
  weak : EQLiterature K → LemHasseB K → LemHasseC K 𝔞 → LemChar K → LemDirichlet K → LemWeak K 𝔞
  step2 : EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → TwistNegligible K 𝔞
  step3 : EQLiterature K → LemDirichlet K → LemWeak K 𝔞 → Step3Limits K 𝔞
  lattice : LatticeCount K 𝔞
  cellMeasure : EQLiterature K → CellMeasureEq K 𝔞

/-- **Proposition `nc:prop:onecell`** from the cited theorems and the chain. -/
theorem oneCell_of_chain (hL : EQLiterature K) (hC : Chain K 𝔞) : OneCell K 𝔞 := by
  have hB := hasseB K hL.symbols hL.product
  have hCc := hasseC K 𝔞 hL.symbols hL.product
  have hch := hC.char hL
  have hD := hC.dirichlet hL
  have hW := hC.weak hL hB hCc hch hD
  exact oneCell_of_steps K 𝔞 (hasseA K 𝔞 hL.hasse hL.symbols hL.product)
    (etaMul_of_localSymbols K hL.symbols) (locConst hL.symbols) (etaRamSurj K hL.symbols)
    (ramCount K) (hC.step2 hL hch hD hW) (untwistedCountU_of_countSa (countSa_of_limits (hC.step3 hL hD hW) hC.lattice))
    (hC.cellMeasure hL)

/-- What `oneCell_of_chain` uses of the chain: Steps 2 and 3 and Lemma `nc:lem:cellmeasure`; and
of the literature: (N). -/
theorem oneCell_of_steps23 (hN : HasseNormTheorem K) (hLS : LocalSymbols K)
    (hP : SymbolProductFormula K) (h2 : TwistNegligible K 𝔞) (h3 : CountSa K 𝔞)
    (hm : CellMeasureEq K 𝔞) : OneCell K 𝔞 :=
  oneCell_of_steps K 𝔞 (hasseA K 𝔞 hN hLS hP) (etaMul_of_localSymbols K hLS)
    (locConst hLS) (etaRamSurj K hLS) (ramCount K) h2 (untwistedCountU_of_countSa h3) hm

end
end EQO
end PartIV
end ArithmeticRigidity

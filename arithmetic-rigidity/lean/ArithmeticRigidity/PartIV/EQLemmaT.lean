/-
# Part IV, Section `nc:sec:EQ` (Norms by type): Lemma `nc:lem:T` from Theorem `nc:thm:EQ`

Paper: `hexagon/part4.tex`, Section `nc:sec:EQ` (lines 604 to 1315).

## Files of this package (`ArithmeticRigidity/PartIV/EQ*.lean`, namespace `PartIV.EQ`)

* `EQLemmaT.lean` (this file): `lemmaTStep : LemmaTStep K 𝔞 c`, that is
  `TheoremEQ K 𝔞 c → LemmaT K 𝔞 c` (Lemma `nc:lem:T`), in full. Also `normsIn_finite` (the norms
  of bounded type are finite in number: lattice points of `𝔫₀`).
* `EQMain.lean`: dilations `dilSet`, `EQDil` (`nc:eq:EQdil`); Step 3 of the proof of Theorem
  `nc:thm:EQ` (`theoremEQOf_of_dil`: balanced radii, uniformly); Step 2 as a deduction
  (`eqDil_normSetA`) from the bound `IntegralityDefect`; `x(R) = ∏ X_ρ^{n_ρ}`
  (`xR_eq_prod_Xrad`, with the two embeddings of `K` above an embedding of `F`) and
  `cvec_mem_normalizedIn` (the shapes of balanced radii lie in the compact set `𝔛`).
* `EQCells.lean`: geometry of cells: `cellScale` (`c𝒟` is a cell of volume `∏ c_ρ^{n_ρ} Leb 𝒟`)
  and `cellApprox` (the cells `𝒟^±` of Step 3).
* `EQClassical.lean`: the cited theorems (L) of Section `nc:sub:cited` that this section uses,
  for general `K/F`: `Delange`, `HeckeL`, `HeckeZeta`, `HeckePIT`, `HasseNormTheorem`,
  `LocalSymbols`, `SymbolProductFormula`, `WeakApproximation`, `CharacterExtension`,
  `CharactersDense`.
* `EQFinal.lean`: `theoremEQ_of_literature`, `lemmaT_of_literature`, `theoremEQ_normK_of_step1`,
  `hasseIntegral_of`, `hasse_a`, `hasse_a_ram_even`.

## What is proved, what is a hypothesis

Proved (axioms `propext`, `Classical.choice`, `Quot.sound`): Lemma `nc:lem:T` from the theorem;
Step 3 of the proof of the theorem; the deduction in Step 2; Lemma `nc:lem:hasse`(a) from (N).
(P), not formalized: `Step1` (`nc:eq:EQdil` for `N(K^×) ∩ 𝔫₀`: Lemmas `nc:lem:localnorms`,
`nc:lem:hasse`(b), (c), `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak`, `nc:lem:G0`,
`nc:lem:cellmeasure`, Proposition `nc:prop:onecell`, Step 1), `Step2` (the bound of
Lemma `nc:lem:integral`), `LocalBridge` (for `HasseIntegral`). `LocalNorms` is not proved.

## The proof of Lemma `nc:lem:T` here

The paper writes `𝒱` as a countable union of products `𝒟 × Ω` and makes them disjoint using
"differences of cells are finite disjoint unions of cells". Here a grid is used instead: for
each `n` the space `F_ℝ^∘ × 𝔫̂_{0,M}` is partitioned into the products of a cell of mesh `1/(n+1)`
(`gridF`: real coordinates by `⌈t(n+1)⌉` and sign, complex coordinates by `⌈|v|(n+1)⌉` and
`⌈arg v (n+1)/π⌉`) and a residue class modulo `p^n` at the primes `p ∣ M` (`gridN`). The pieces
inside `𝒱` exhaust `𝒱`; finitely many of them carry almost all of the measure; the theorem is
applied to each, and the counts add up because the pieces are disjoint and the set counted is
finite.

## ISSUES

1. `LemmaT` and `TheoremEQ` of `SettingStatements.lean` agree with the paper (with the modelling
   choices recorded there: level `M` through the rational primes `p ∣ M`; `ν ∈ Ω` through the
   element of `𝔫₀`). Lemma `nc:lem:T` has no constant `c₁` or `C_Λ`: the remark in
   `SettingStatements.lean`, ISSUES 6, concerns Lemma `nc:lem:count` only.
2. The last sentence of Theorem `nc:thm:EQ` (the count for `N(K^×) ∩ 𝔫₀`) is not in `TheoremEQ`;
   it is `TheoremEQOf K 𝔞 (normK K) c` in `EQMain.lean`.
3. `LocalNorms` states only the measures of Lemma `nc:lem:localnorms`, for the product over
   `v ∣ p`; the description of the sets and "`v(𝔫₀)` is even at inert `v`" are not stated.
4. Paper, Step 3 of the proof of Theorem `nc:thm:EQ` (lines 1253 to 1258): the inner cell `𝒟⁻`
   is a cell in the sense of the definition only if `ϱ'` is so small that
   `r₁ e^{ϱ'} < r₂ e^{-ϱ'}` at every complex place, and its interval factors can be empty (for an
   interval of length `0`, always). The definition of a cell should allow empty intervals (as
   `IsCell` does), and the proof should say "for `ϱ'` small". No other gap was found in Step 3,
   in Step 2 as a deduction, or in the proof of Lemma `nc:lem:T`.
5. Paper, proof of Lemma `nc:lem:T` (lines 1271 to 1274): the count must be finite for the
   statement to make sense; this uses that `𝒱` is bounded (`normsIn_finite`).
-/
import ArithmeticRigidity.PartIV.SettingMain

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

/-! ## 1. Finiteness: lattice points of `𝔫₀` with bounded type -/

theorem normAtPlace_typeAt (R : (K.K →+* ℂ) → ℝ) (hR : IsRadii K.K R) (ν : K.F)
    (ρ : InfinitePlace K.F) : normAtPlace ρ (typeAt K R ν) = ρ ν / Xrad K R ρ := by
  have hX : 0 < Xrad K R ρ := mul_pos (hR.1 _) (hR.1 _)
  have h0 := normAtPlace_apply ρ ν
  by_cases h : IsReal ρ
  · rw [normAtPlace_apply_of_isReal h] at h0 ⊢
    show ‖(mixedEmbedding K.F ν).1 ⟨ρ, h⟩ / Xrad K R ρ‖ = _
    rw [norm_div, h0, Real.norm_of_nonneg hX.le]
  · have h' := not_isReal_iff_isComplex.1 h
    rw [normAtPlace_apply_of_isComplex h'] at h0 ⊢
    show ‖(mixedEmbedding K.F ν).2 ⟨ρ, h'⟩ / (Xrad K R ρ : ℂ)‖ = _
    rw [norm_div, h0, Complex.norm_real, Real.norm_of_nonneg hX.le]

/-- The elements of `𝔫₀` whose type at scale `R` is bounded form a finite set. -/
theorem finite_bounded_type (R : (K.K →+* ℂ) → ℝ) (hR : IsRadii K.K R) (C : ℝ) :
    {ν : K.F | (∃ ν' : n0 K 𝔞, (ν' : K.F) = ν) ∧
      ∀ ρ : InfinitePlace K.F, normAtPlace ρ (typeAt K R ν) ≤ C}.Finite := by
  obtain ⟨d, hd, hint⟩ := (n0 K 𝔞).isFractional
  have hd0 : (d : K.F) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hd
    exact_mod_cast this
  -- a bound for all `|φ(dν)|`
  set B : ℝ := (∑ φ : K.F →+* ℂ, ‖φ (d : K.F)‖) * (|C| * ∑ ρ : InfinitePlace K.F, Xrad K R ρ)
    with hB
  have hfin := Embeddings.finite_of_norm_le K.F ℂ B
  refine Set.Finite.subset (hfin.preimage (f := fun ν : K.F => (d : K.F) * ν)
    (fun a _ b _ hab => mul_left_cancel₀ hd0 hab)) ?_
  rintro ν ⟨⟨ν', rfl⟩, hν⟩
  refine ⟨?_, fun φ => ?_⟩
  · obtain ⟨y, hy⟩ := hint ν' ν'.2
    have : (d : K.F) * (ν' : K.F) = algebraMap (𝓞 K.F) K.F y := by
      rw [hy, Algebra.smul_def]
    show IsIntegral ℤ ((d : K.F) * (ν' : K.F))
    rw [this]
    exact y.2
  · show ‖φ ((d : K.F) * (ν' : K.F))‖ ≤ B
    rw [map_mul, norm_mul, hB]
    have hXpos : ∀ ρ : InfinitePlace K.F, 0 < Xrad K R ρ := fun ρ => mul_pos (hR.1 _) (hR.1 _)
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · exact Finset.single_le_sum (f := fun φ : K.F →+* ℂ => ‖φ (d : K.F)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
    · have h1 := hν (mk φ)
      rw [normAtPlace_typeAt K R hR, div_le_iff₀ (hXpos _)] at h1
      have h2 : (mk φ) (ν' : K.F) = ‖φ (ν' : K.F)‖ := rfl
      rw [← h2]
      refine h1.trans (mul_le_mul (le_abs_self C) ?_ (hXpos _).le (abs_nonneg C))
      exact Finset.single_le_sum (f := fun ρ : InfinitePlace K.F => Xrad K R ρ)
        (fun ρ _ => (hXpos ρ).le) (Finset.mem_univ _)

theorem normsIn_finite (R : (K.K →+* ℂ) → ℝ) (hR : IsRadii K.K R)
    (𝒱 : Set (mixedSpace K.F × NHat K 𝔞))
    (hb : ∃ C : ℝ, ∀ x ∈ 𝒱, ∀ ρ : InfinitePlace K.F, normAtPlace ρ x.1 ≤ C) :
    (normsIn K 𝔞 R 𝒱).Finite := by
  obtain ⟨C, hC⟩ := hb
  refine (finite_bounded_type K 𝔞 R hR C).subset ?_
  rintro ν ⟨-, ν', rfl, h⟩
  exact ⟨⟨ν', rfl⟩, fun ρ => hC _ h ρ⟩

theorem normsIn_mono (R : (K.K →+* ℂ) → ℝ) {𝒱 𝒲 : Set (mixedSpace K.F × NHat K 𝔞)}
    (h : 𝒱 ⊆ 𝒲) : normsIn K 𝔞 R 𝒱 ⊆ normsIn K 𝔞 R 𝒲 := by
  rintro ν ⟨h1, ν', h2, h3⟩
  exact ⟨h1, ν', h2, h h3⟩

theorem normsIn_disjoint (R : (K.K →+* ℂ) → ℝ) {𝒱 𝒲 : Set (mixedSpace K.F × NHat K 𝔞)}
    (h : Disjoint 𝒱 𝒲) : Disjoint (normsIn K 𝔞 R 𝒱) (normsIn K 𝔞 R 𝒲) := by
  rw [Set.disjoint_left]
  rintro ν ⟨-, ν', h2, h3⟩ ⟨-, ν'', h2', h3'⟩
  have : ν' = ν'' := Subtype.ext (h2.trans h2'.symm)
  subst this
  exact Set.disjoint_left.1 h h3 h3'

/-- The sum of the cardinalities of pairwise disjoint subsets of a finite set. -/
theorem sum_ncard_le {α ι : Type*} (s : Finset ι) (A : ι → Set α) (T : Set α) (hT : T.Finite)
    (hA : ∀ i ∈ s, A i ⊆ T) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i ∈ s, (A i).ncard ≤ T.ncard := by
  have key : ∑ i ∈ s, (A i).ncard = (⋃ i ∈ s, A i).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert,
        ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]
      refine (Set.ncard_union_eq ?_ (hT.subset (hA a (Finset.mem_insert_self a s))) ?_).symm
      · rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hd a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      · exact hT.subset (Set.iUnion₂_subset fun i hi => hA i (Finset.mem_insert_of_mem hi))
  rw [key]
  exact Set.ncard_le_ncard (Set.iUnion₂_subset hA) hT

/-! ## 2. The grid of mesh `1/(n+1)` on `F_ℝ` and of level `n` on `𝔫̂_{0,M}` -/

/-- The code of a point of `F_ℝ` in the grid of mesh `1/(n+1)`: at a real place the integer
`⌈t(n+1)⌉` and the sign; at a complex place `⌈|v|(n+1)⌉` and `⌈arg v · (n+1)/π⌉`. -/
def codeF (n : ℕ) (t : mixedSpace K.F) :
    ({ρ : InfinitePlace K.F // IsReal ρ} → ℤ × SignType) ×
      ({ρ : InfinitePlace K.F // IsComplex ρ} → ℤ × ℤ) :=
  (fun ρ => (⌈t.1 ρ * (n + 1)⌉, SignType.sign (t.1 ρ)),
   fun ρ => (⌈‖t.2 ρ‖ * (n + 1)⌉, ⌈Complex.arg (t.2 ρ) * (n + 1) / Real.pi⌉))

/-- The cell of the grid that contains `x`. -/
def gridF (n : ℕ) (x : mixedSpace K.F) : Set (mixedSpace K.F) := {t | codeF K n t = codeF K n x}

/-- The code of a point of `𝔫̂₀` at level `n` at the primes dividing `M`. -/
def codeN (M n : ℕ) (δ : NHat K 𝔞) :
    ∀ p : {p : Nat.Primes // (p : ℕ) ∣ M}, IdxN K 𝔞 → ZMod ((p : ℕ) ^ n) :=
  fun p i => PadicInt.toZModPow n (δ p.1 i)

def gridN (M n : ℕ) (δ : NHat K 𝔞) : Set (NHat K 𝔞) := {δ' | codeN K 𝔞 M n δ' = codeN K 𝔞 M n δ}

theorem mem_gridF {n : ℕ} {x t : mixedSpace K.F} : t ∈ gridF K n x ↔
    (∀ ρ, ⌈t.1 ρ * (n + 1)⌉ = ⌈x.1 ρ * (n + 1)⌉ ∧ SignType.sign (t.1 ρ) = SignType.sign (x.1 ρ)) ∧
    ∀ ρ, ⌈‖t.2 ρ‖ * (n + 1)⌉ = ⌈‖x.2 ρ‖ * (n + 1)⌉ ∧
      ⌈Complex.arg (t.2 ρ) * (n + 1) / Real.pi⌉ = ⌈Complex.arg (x.2 ρ) * (n + 1) / Real.pi⌉ := by
  simp only [gridF, codeF, Set.mem_ofPred_eq, Prod.ext_iff, funext_iff]

theorem mem_gridN {M n : ℕ} {δ δ' : NHat K 𝔞} : δ' ∈ gridN K 𝔞 M n δ ↔
    ∀ p : Nat.Primes, (p : ℕ) ∣ M → ∀ i,
      PadicInt.toZModPow n (δ' p i) = PadicInt.toZModPow n (δ p i) := by
  simp only [gridN, codeN, Set.mem_ofPred_eq, funext_iff, Subtype.forall]

theorem levelSetN_gridN (M n : ℕ) (δ : NHat K 𝔞) : LevelSetN K 𝔞 M (gridN K 𝔞 M n δ) := by
  intro δ₁ δ₂ h
  rw [mem_gridN, mem_gridN]
  constructor
  · intro h1 p hp i; rw [← h p hp]; exact h1 p hp i
  · intro h1 p hp i; rw [h p hp]; exact h1 p hp i

theorem toZModPow_eq_iff {p : ℕ} [Fact p.Prime] (n : ℕ) (a b : ℤ_[p]) :
    PadicInt.toZModPow n a = PadicInt.toZModPow n b ↔ ‖a - b‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero]

theorem isClopen_toZModPow {p : ℕ} [Fact p.Prime] (n : ℕ) (c : ZMod (p ^ n)) :
    IsClopen {z : ℤ_[p] | PadicInt.toZModPow n z = c} := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have key : ∀ z y : ℤ_[p], y ∈ Metric.ball z ((p : ℝ) ^ (-(n : ℤ))) →
      PadicInt.toZModPow n y = PadicInt.toZModPow n z := by
    intro z y hy
    rw [toZModPow_eq_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  constructor
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    exact ⟨_, hpos, fun y hy => by
      show ¬ PadicInt.toZModPow n y = c
      rw [key z y hy]; exact hz⟩
  · rw [Metric.isOpen_iff]
    intro z hz
    exact ⟨_, hpos, fun y hy => by
      show PadicInt.toZModPow n y = c
      rw [key z y hy]; exact hz⟩

theorem finite_primesDvd {M : ℕ} (hM : 1 ≤ M) : Finite {p : Nat.Primes // (p : ℕ) ∣ M} := by
  refine Finite.of_injective
    (fun p : {p : Nat.Primes // (p : ℕ) ∣ M} =>
      (⟨(p.1 : ℕ), Nat.lt_succ_of_le (Nat.le_of_dvd hM p.2)⟩ : Fin (M + 1))) ?_
  intro p q h
  exact Subtype.ext (Subtype.ext (Fin.mk.inj h))

theorem isClopen_gridN {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (δ : NHat K 𝔞) :
    IsClopen (gridN K 𝔞 M n δ) := by
  have := finite_primesDvd hM
  have : gridN K 𝔞 M n δ = ⋂ p : {p : Nat.Primes // (p : ℕ) ∣ M}, ⋂ i : IdxN K 𝔞,
      (fun δ' : NHat K 𝔞 => δ' p.1 i) ⁻¹'
        {z | PadicInt.toZModPow n z = PadicInt.toZModPow n (δ p.1 i)} := by
    ext δ'
    simp only [mem_gridN, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall]
  rw [this]
  refine isClopen_iInter_of_finite fun p => isClopen_iInter_of_finite fun i => ?_
  exact (isClopen_toZModPow n _).preimage
    ((continuous_apply i).comp (continuous_apply (p.1 : Nat.Primes)))

/-! ## 3. The cells of the grid are small -/

theorem abs_sub_lt_of_ceil_eq {a b s : ℝ} (hs : 0 < s) (h : ⌈a * s⌉ = ⌈b * s⌉) :
    |a - b| < 1 / s := by
  have h1 := Int.ceil_lt_add_one (a * s)
  have h2 := Int.le_ceil (a * s)
  have h3 := Int.ceil_lt_add_one (b * s)
  have h4 := Int.le_ceil (b * s)
  rw [h] at h1 h2
  rw [lt_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_lt, sub_mul]
  constructor <;> linarith

theorem norm_sub_le_polar (v w : ℂ) :
    ‖v - w‖ ≤ |‖v‖ - ‖w‖| + ‖w‖ * |Complex.arg v - Complex.arg w| := by
  have hv := Complex.norm_mul_exp_arg_mul_I v
  have hw := Complex.norm_mul_exp_arg_mul_I w
  have e1 : v - w = ((‖v‖ - ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.arg v * Complex.I)
      + (‖w‖ : ℂ) * (Complex.exp (Complex.arg w * Complex.I) *
        (Complex.exp (Complex.I * ((Complex.arg v - Complex.arg w : ℝ) : ℂ)) - 1)) := by
    conv_lhs => rw [← hv, ← hw]
    have : Complex.exp (Complex.arg w * Complex.I) *
        Complex.exp (Complex.I * ((Complex.arg v - Complex.arg w : ℝ) : ℂ))
        = Complex.exp (Complex.arg v * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_sub, this]; push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w)]
    exact mul_le_mul_of_nonneg_left
      (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _)))
      (norm_nonneg w)

/-- A point of the cell of `x` is within `(2 + π ‖x‖)/(n+1)` of `x`. -/
theorem dist_lt_of_mem_gridF {n : ℕ} {x t : mixedSpace K.F} (h : t ∈ gridF K n x) :
    dist t x < (2 + Real.pi * ‖x‖) / (n + 1) := by
  rw [mem_gridF] at h
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hpi := Real.pi_pos
  have hpos : 0 < (2 + Real.pi * ‖x‖) / (n + 1) := by positivity
  have h1n : 1 / ((n : ℝ) + 1) ≤ (2 + Real.pi * ‖x‖) / (n + 1) := by
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith [norm_nonneg x]
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hpos, dist_pi_lt_iff hpos]
  refine ⟨fun ρ => ?_, fun ρ => ?_⟩
  · rw [Real.dist_eq]
    exact (abs_sub_lt_of_ceil_eq hn (h.1 ρ).1).trans_le h1n
  · rw [dist_eq_norm]
    have ha := abs_sub_lt_of_ceil_eq hn (h.2 ρ).1
    have hb : |Complex.arg (t.2 ρ) - Complex.arg (x.2 ρ)| < Real.pi / (n + 1) := by
      have := abs_sub_lt_of_ceil_eq (a := Complex.arg (t.2 ρ)) (b := Complex.arg (x.2 ρ))
        (s := (n + 1) / Real.pi) (by positivity)
        (by rw [← mul_div_assoc, ← mul_div_assoc]; exact (h.2 ρ).2)
      rwa [one_div_div] at this
    have hx : ‖x.2 ρ‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 ρ).trans (norm_snd_le x)
    calc ‖t.2 ρ - x.2 ρ‖ ≤ _ := norm_sub_le_polar _ _
      _ ≤ 1 / (n + 1) + ‖x‖ * (Real.pi / (n + 1)) :=
          add_le_add ha.le (mul_le_mul hx hb.le (abs_nonneg _) (norm_nonneg _))
      _ < (2 + Real.pi * ‖x‖) / (n + 1) := by
          have e : (2 + Real.pi * ‖x‖) / ((n : ℝ) + 1) = 2 / (n + 1) + ‖x‖ * (Real.pi / (n + 1)) := by
            ring
          have : 1 / ((n : ℝ) + 1) < 2 / (n + 1) := div_lt_div_of_pos_right (by norm_num) hn
          linarith

theorem volume_gridF_lt_top (n : ℕ) (x : mixedSpace K.F) : volume (gridF K n x) < ⊤ := by
  refine Bornology.IsBounded.measure_lt_top ?_
  refine (Metric.isBounded_ball (x := x) (r := (2 + Real.pi * ‖x‖) / (n + 1))).subset ?_
  intro t ht
  exact dist_lt_of_mem_gridF K ht

/-- The cells of the grid inside `F_ℝ^∘` are cells of Section `nc:sec:EQ`. -/
theorem isCell_gridF (n : ℕ) {x : mixedSpace K.F} (hx : x ∈ FRopen K) : IsCell K (gridF K n x) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun ρ => {t | ⌈t * (n + 1)⌉ = ⌈x.1 ρ * (n + 1)⌉ ∧
      SignType.sign t = SignType.sign (x.1 ρ)},
    fun ρ => {v | ⌈‖v‖ * (n + 1)⌉ = ⌈‖x.2 ρ‖ * (n + 1)⌉ ∧
      ⌈Complex.arg v * (n + 1) / Real.pi⌉ = ⌈Complex.arg (x.2 ρ) * (n + 1) / Real.pi⌉},
    fun ρ => ⟨?_, ?_, ?_⟩, fun ρ => ?_, ?_⟩
  · -- order connected
    refine ⟨fun a ha b hb t ht => ⟨?_, ?_⟩⟩
    · have h1 : ⌈a * (n + 1)⌉ ≤ ⌈t * ((n : ℝ) + 1)⌉ :=
        Int.ceil_mono (mul_le_mul_of_nonneg_right ht.1 hn.le)
      have h2 : ⌈t * ((n : ℝ) + 1)⌉ ≤ ⌈b * (n + 1)⌉ :=
        Int.ceil_mono (mul_le_mul_of_nonneg_right ht.2 hn.le)
      rw [ha.1] at h1; rw [hb.1] at h2
      exact le_antisymm h2 h1
    · have h1 : SignType.sign a ≤ SignType.sign t := SignType.sign.monotone ht.1
      have h2 : SignType.sign t ≤ SignType.sign b := SignType.sign.monotone ht.2
      rw [ha.2] at h1; rw [hb.2] at h2
      exact le_antisymm h2 h1
  · -- bounded
    refine (Metric.isBounded_ball (x := x.1 ρ) (r := 1 / ((n : ℝ) + 1))).subset ?_
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_sub_lt_of_ceil_eq hn ht.1
  · -- sign
    by_cases hE : IsEuclidean K ρ.1
    · left
      intro t ht
      have h0 := hx.1 ρ.1 hE
      have : SignType.sign t = 1 := by rw [ht.2]; exact sign_pos h0
      exact sign_eq_one_iff.1 this
    · have hL : IsLorentzian K ρ.1 := by
        by_contra hL; exact hE ⟨ρ.2, hL⟩
      have h0 := hx.2 ρ.1 hE
      rw [normAtPlace_apply_of_isReal ρ.2] at h0
      have h0' : x.1 ρ ≠ 0 := fun h => h0 (by rw [h]; simp)
      rcases lt_or_gt_of_ne h0' with h | h
      · right
        refine ⟨hL, fun t ht => ?_⟩
        have : SignType.sign t = -1 := by rw [ht.2]; exact sign_neg h
        exact sign_eq_neg_one_iff.1 this
      · left
        intro t ht
        have : SignType.sign t = 1 := by rw [ht.2]; exact sign_pos h
        exact sign_eq_one_iff.1 this
  · -- polar rectangle
    have hE : ¬ IsEuclidean K ρ.1 := fun h => (not_isReal_iff_isComplex.2 ρ.2) h.1
    have h0 := hx.2 ρ.1 hE
    rw [normAtPlace_apply_of_isComplex ρ.2] at h0
    have hpos : 0 < ‖x.2 ρ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    set k : ℤ := ⌈‖x.2 ρ‖ * (n + 1)⌉ with hk
    set j : ℤ := ⌈Complex.arg (x.2 ρ) * (n + 1) / Real.pi⌉ with hj
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℤ) < k := Int.ceil_pos.2 (mul_pos hpos hn)
      exact_mod_cast this
    have hpi := Real.pi_pos
    have hjle : (j : ℝ) ≤ n + 1 := by
      have : j ≤ ((n + 1 : ℕ) : ℤ) := by
        rw [hj, Int.ceil_le]
        rw [div_le_iff₀ hpi]
        push_cast
        nlinarith [Complex.arg_le_pi (x.2 ρ)]
      exact_mod_cast this
    have hjge : -((n : ℝ) + 1) < j := by
      have h1 := Int.le_ceil (Complex.arg (x.2 ρ) * (n + 1) / Real.pi)
      rw [← hj] at h1
      refine lt_of_lt_of_le ?_ h1
      rw [lt_div_iff₀ hpi]
      nlinarith [Complex.neg_pi_lt_arg (x.2 ρ)]
    have hjge' : -(n : ℝ) ≤ j := by
      have h1 : -((n : ℤ) + 1) < j := by exact_mod_cast hjge
      have h2 : -(n : ℤ) ≤ j := by omega
      exact_mod_cast h2
    refine ⟨(k - 1) / (n + 1), k / (n + 1), Real.pi * (j - 1) / (n + 1), Real.pi * j / (n + 1),
      div_nonneg (by linarith) hn.le, div_lt_div_of_pos_right (by linarith) hn,
      div_lt_div_of_pos_right (by nlinarith) hn, ?_, ?_⟩
    · rw [div_add' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn]
      nlinarith
    · ext v
      have hceil : ∀ (a : ℝ) (m : ℤ), ⌈a * ((n : ℝ) + 1)⌉ = m ↔
          ((m : ℝ) - 1) / (n + 1) < a ∧ a ≤ m / (n + 1) := by
        intro a m
        rw [Int.ceil_eq_iff, div_lt_iff₀ hn, le_div_iff₀ hn]
      have hceil' : ∀ (a : ℝ) (m : ℤ), ⌈a * ((n : ℝ) + 1) / Real.pi⌉ = m ↔
          Real.pi * ((m : ℝ) - 1) / (n + 1) < a ∧ a ≤ Real.pi * m / (n + 1) := by
        intro a m
        rw [Int.ceil_eq_iff, div_lt_iff₀ hn, le_div_iff₀ hn, lt_div_iff₀ hpi, div_le_iff₀ hpi]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [Set.mem_ofPred_eq]
      rw [hceil, hceil']
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨h1, h2, Complex.arg v, h3, h4, (Complex.norm_mul_exp_arg_mul_I v).symm⟩
      · rintro ⟨h1, h2, θ, h3, h4, h5⟩
        have hv : 0 < ‖v‖ := lt_of_le_of_lt (div_nonneg (by linarith) hn.le) h1
        have hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
          constructor
          · refine lt_of_le_of_lt ?_ h3
            rw [le_div_iff₀ hn]; nlinarith
          · refine h4.trans ?_
            rw [div_le_iff₀ hn]; nlinarith
        have harg : Complex.arg v = θ := by
          have e := Complex.arg_mul_cos_add_sin_mul_I hv hθ
          have h6 : (‖v‖ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) = v := by
            rw [← Complex.exp_mul_I]; exact h5.symm
          rw [h6] at e
          exact e
        exact ⟨⟨h1, h2⟩, by rw [harg]; exact h3, by rw [harg]; exact h4⟩
  · ext t
    rw [mem_gridF]
    rfl

/-- Inside an open set of level `M` the cells of the grid around a point are eventually
contained in the set. -/
theorem eventually_piece_subset {M : ℕ} (hM : 1 ≤ M) {𝒱 : Set (mixedSpace K.F × NHat K 𝔞)}
    (hopen : IsOpen 𝒱) (hlev : LevelSet K 𝔞 M 𝒱) {x : mixedSpace K.F × NHat K 𝔞} (hx : x ∈ 𝒱) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, gridF K n x.1 ×ˢ gridN K 𝔞 M n x.2 ⊆ 𝒱 := by
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1 hopen x.1 x.2 hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA x.1 hxA
  have := finite_primesDvd hM
  let _ : Fintype {p : Nat.Primes // (p : ℕ) ∣ M} := Fintype.ofFinite _
  let Φ : (∀ p : {p : Nat.Primes // (p : ℕ) ∣ M}, IdxN K 𝔞 → ℤ_[(p.1 : ℕ)]) → NHat K 𝔞 :=
    fun z p => if h : (p : ℕ) ∣ M then z ⟨p, h⟩ else x.2 p
  have hΦ : Continuous Φ := by
    refine continuous_pi fun p => ?_
    by_cases h : (p : ℕ) ∣ M
    · simp only [Φ, dite_eq_left h]; exact continuous_apply _
    · simp only [Φ, dite_eq_right h]; exact continuous_const
  let z₀ : ∀ p : {p : Nat.Primes // (p : ℕ) ∣ M}, IdxN K 𝔞 → ℤ_[(p.1 : ℕ)] := fun p => x.2 p.1
  have hz₀ : Φ z₀ = x.2 := by
    funext p
    by_cases h : (p : ℕ) ∣ M <;> simp [Φ, z₀, h]
  obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 (hB.preimage hΦ) z₀
    (by show Φ z₀ ∈ B; rw [hz₀]; exact hxB)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((2 + Real.pi * ‖x.1‖) / ε)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one hε' (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  rintro ⟨t, δ⟩ ⟨ht, hδ⟩
  have hpi := Real.pi_pos
  have hnum : 0 ≤ 2 + Real.pi * ‖x.1‖ := by positivity
  have h1 : t ∈ A := by
    refine hball (lt_of_lt_of_le (dist_lt_of_mem_gridF K ht) ?_)
    have hn1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left n₁ n₂).trans hn
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn₁
    nlinarith
  have h2 : Φ (fun p => δ p.1) ∈ B := by
    suffices h : (fun p : {p : Nat.Primes // (p : ℕ) ∣ M} => δ p.1) ∈ Metric.ball z₀ ε' from
      hball' h
    rw [Metric.mem_ball, dist_pi_lt_iff hε']
    intro p
    rw [dist_pi_lt_iff hε']
    intro i
    rw [dist_eq_norm]
    have h3 := (toZModPow_eq_iff n _ _).1 ((mem_gridN K 𝔞).1 hδ p.1 p.2 i)
    refine lt_of_le_of_lt (h3.trans ?_) hn₂
    have hp2 : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.2.two_le
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hn2 : n₂ ≤ n := (le_max_right n₁ n₂).trans hn
    calc (((p.1 : ℕ) : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 n)
      _ ≤ ((2 : ℝ) ^ n₂)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn2)
  have h3 : (t, Φ (fun p => δ p.1)) ∈ 𝒱 := hAB ⟨h1, h2⟩
  exact (hlev t _ δ (fun p hp => by simp [Φ, hp])).1 h3

theorem sa_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sa x := div_nonneg hx (Real.sqrt_nonneg _)

/-! ## 4. Lemma `nc:lem:T` from Theorem `nc:thm:EQ` -/

/-- **Lemma `nc:lem:T`** (types of norms) follows from Theorem `nc:thm:EQ`: this is the
statement `LemmaTStep` of `SettingMain.lean`. The open set `𝒱` is exhausted by the cells of a
grid (products of a cell of `F_ℝ` and a compact open set of level `M`) that lie inside it; a
finite number of them, pairwise disjoint, carry almost all of the measure, and Theorem
`nc:thm:EQ` is applied to each. -/
theorem lemmaTStep (c : ℝ) : LemmaTStep K 𝔞 c := by
  intro hEQ M 𝒱 hM hopen hlev hFR hbdd a ha
  set β : ℝ := betaK K / covolN K 𝔞 with hβ
  have hβpos : 0 < β := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), zero_mul] at ha
    exact not_lt_zero ha
  let pc : ℕ → (mixedSpace K.F × NHat K 𝔞) → Set (mixedSpace K.F × NHat K 𝔞) :=
    fun n x => gridF K n x.1 ×ˢ gridN K 𝔞 M n x.2
  let U : ℕ → Set (mixedSpace K.F × NHat K 𝔞) := fun n => {y | y ∈ 𝒱 ∧ ∀ m ≥ n, pc m y ⊆ 𝒱}
  have hUmono : Monotone U := fun n n' h y hy => ⟨hy.1, fun m hm => hy.2 m (h.trans hm)⟩
  have hUunion : ⋃ n, U n = 𝒱 := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hy⟩; exact hy.1
    · intro hy
      obtain ⟨n₀, hn₀⟩ := eventually_piece_subset K 𝔞 hM hopen hlev hy
      exact ⟨n₀, hy, hn₀⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := typeMeasure K 𝔞) hUmono
  rw [hUunion] at hlim
  have ht : ENNReal.ofReal (a / β) < typeMeasure K 𝔞 𝒱 := by
    rw [ENNReal.ofReal_div_of_pos hβpos]
    refine ENNReal.div_lt_of_lt_mul' ha
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 _ ht).exists
  -- the codes of the cells
  have := finite_primesDvd hM
  let code : mixedSpace K.F × NHat K 𝔞 → _ := fun y => (codeF K n y.1, codeN K 𝔞 M n y.2)
  have hpc : ∀ y, pc n y = code ⁻¹' {code y} := by
    intro y
    ext z
    show (codeF K n z.1 = codeF K n y.1 ∧ codeN K 𝔞 M n z.2 = codeN K 𝔞 M n y.2) ↔
      (codeF K n z.1, codeN K 𝔞 M n z.2) = (codeF K n y.1, codeN K 𝔞 M n y.2)
    exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  let J : Set _ := code '' U n
  have hJc : J.Countable := Set.to_countable J
  have hsub : U n ⊆ ⋃ j : J, code ⁻¹' {j.1} := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨code y, y, hy, rfl⟩, rfl⟩
  have := hJc.to_subtype
  have hle : typeMeasure K 𝔞 (U n) ≤ ∑' j : J, typeMeasure K 𝔞 (code ⁻¹' {j.1}) :=
    (measure_mono hsub).trans (measure_iUnion_le _)
  have hn' := lt_of_lt_of_le hn hle
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hn'
  obtain ⟨s, hs⟩ := hn'
  -- a representative of each cell
  have hrep : ∀ j : J, ∃ y, y ∈ U n ∧ code y = j.1 := fun j => j.2
  choose y hyU hyj using hrep
  have hB : ∀ j : J, code ⁻¹' {j.1} = gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2 := by
    intro j; rw [← hyj j, ← hpc]
  have hBsub : ∀ j : J, gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2 ⊆ 𝒱 := fun j =>
    (hyU j).2 n le_rfl
  have hBdisj : ∀ i j : J, i ≠ j → Disjoint (gridF K n (y i).1 ×ˢ gridN K 𝔞 M n (y i).2)
      (gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2) := by
    intro i j hij
    rw [← hB, ← hB, Set.disjoint_left]
    intro z hz hz'
    exact hij (Subtype.ext (hz.symm.trans hz'))
  let m : J → ℝ := fun j =>
    (sn K 𝔞 (gridN K 𝔞 M n (y j).2)).toReal * (volume (gridF K n (y j).1)).toReal
  have hprob : IsProbabilityMeasure (sn K 𝔞) := by unfold sn; infer_instance
  have hmeas : ∀ j : J, typeMeasure K 𝔞 (code ⁻¹' {j.1}) = ENNReal.ofReal (m j) := by
    intro j
    rw [hB, typeMeasure, Measure.prod_prod, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (volume_gridF_lt_top K n _).ne, mul_comm]
  have hS : a / β < ∑ j ∈ s, m j := by
    simp only [hmeas] at hs
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hs
    by_contra hcon
    exact absurd hs (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hcon)))
  have hS' : a < β * ∑ j ∈ s, m j := by
    rw [div_lt_iff₀ hβpos] at hS; linarith
  set ε : ℝ := (β * ∑ j ∈ s, m j - a) / (s.card + 1) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hall : ∀ j : J, ∃ x₀ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K c R →
      x₀ ≤ xR K R → (m j * β - ε) * sa (xR K R) ≤
        ((normsIn K 𝔞 R (gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2)).ncard : ℝ) := by
    intro j
    obtain ⟨x₀, hx₀⟩ := hEQ M (gridN K 𝔞 M n (y j).2) (gridF K n (y j).1) hM
      (isClopen_gridN K 𝔞 hM n _) (levelSetN_gridN K 𝔞 M n _)
      (isCell_gridF K n (hFR _ (hyU j).1)) ε hεpos
    refine ⟨x₀, fun R hR hbal hx => ?_⟩
    have := (abs_le.1 (hx₀ R hR hbal hx)).1
    have e : (m j * β - ε) * sa (xR K R) = m j * β * sa (xR K R) - ε * sa (xR K R) := by ring
    rw [e]
    linarith
  choose x₀ hx₀ using hall
  refine ⟨∑ j ∈ s, |x₀ j|, fun R hR hbal hx => ?_⟩
  have hsa : 0 ≤ sa (xR K R) := sa_nonneg (xR_pos K hR).le
  have hfin := normsIn_finite K 𝔞 R hR 𝒱 hbdd
  have hsum : ∑ j ∈ s, (normsIn K 𝔞 R (gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2)).ncard
      ≤ (normsIn K 𝔞 R 𝒱).ncard :=
    sum_ncard_le s _ _ hfin (fun j _ => normsIn_mono K 𝔞 R (hBsub j))
      (fun i _ j _ hij => normsIn_disjoint K 𝔞 R (hBdisj i j hij))
  have hsum' : (∑ j ∈ s,
      ((normsIn K 𝔞 R (gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2)).ncard : ℝ))
      ≤ ((normsIn K 𝔞 R 𝒱).ncard : ℝ) := by exact_mod_cast hsum
  refine le_trans ?_ hsum'
  have hlow : ∑ j ∈ s, (m j * β - ε) * sa (xR K R) ≤ ∑ j ∈ s,
      ((normsIn K 𝔞 R (gridF K n (y j).1 ×ˢ gridN K 𝔞 M n (y j).2)).ncard : ℝ) := by
    refine Finset.sum_le_sum fun j hj => hx₀ j R hR hbal ?_
    refine le_trans ?_ hx
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |x₀ j|) (fun _ _ => abs_nonneg _) hj)
  refine le_trans ?_ hlow
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hsa
  have e : (β * ∑ j ∈ s, m j - a) = ε * (s.card + 1) := by
    rw [hε, div_mul_cancel₀ _ (by positivity)]
  nlinarith [mul_comm (∑ j ∈ s, m j) β]

end

end EQ
end PartIV
end ArithmeticRigidity

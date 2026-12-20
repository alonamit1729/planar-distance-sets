/-
# Part IV, Section `nc:sec:EQ`: the measures of the tail and of the cells in the model

Paper: `hexagon/part4.tex`, lines 1086 to 1101 (Lemma `nc:lem:cellmeasure`) and 1236 to 1238
(`𝗇_M(𝒵_L) ≤ 2 ∑_v q_v^{-L}`). See the header of `EQSIdeal.lean` for the package.

The model `𝔫_{0,p} = ℤ_p^g` has no factors at the primes `v ∣ p` of `F`. What the paper proves
"one prime at a time" is obtained here from the lattice `𝔫₀` itself: the closures of the
sublattices `𝔭^L 𝔫₀` and of the residue classes `ν₀ + p^N 𝔫₀`.

## Proved (axioms `propext`, `Classical.choice`, `Quot.sound`)

* `exists_diagN_mem_gridN`: every cell of level `N` at the primes dividing `M` contains an
  element of `𝔫₀` (Chinese remainder theorem). So `tailHat` is the union of the cells of the
  elements of the tail.
* `haarNP_ballP`: a residue class modulo `p^N` has Haar measure `p^{-Ng}`.
* `snP_apply`: `𝗇_p(H) = Haar(H ∩ N(𝔞_p)) / Haar(N(𝔞_p))` if `Haar(N(𝔞_p)) ≠ 0`;
  `sn_preimage_eval`, `sn_cellOf`: `𝗇` of a cell is the product of the `𝗇_p` over `p ∣ M`.
* `tailMeasure_of_rangePos : RangePos K 𝔞 → TailMeasure K 𝔞`: the closure of `𝔭^L 𝔫₀` has `L`
  pairwise disjoint translates (by elements of `𝔫₀` of exact valuation `0, …, L-1` at `𝔭`,
  `exists_memPow_not_succ`), hence Haar measure at most `1/L`.
* `cellMeasure`: **Lemma `nc:lem:cellmeasure`** in the model, from `RangePos` and the purity of
  the cell (`NormLocallyConstant`).
* `rangePos_of_localNorms : LocalNorms K 𝔞 → RangePos K 𝔞` (`densityM_pos`).

## (P)

* `RangePos K 𝔞`: `Haar(N(𝔞_p)) > 0` (Lemma `nc:lem:localnorms`; weaker than `LocalNorms`).
  Proved afterwards in `EQSRange.lean` (`rangePos`).
* `NormLocallyConstant K 𝔞`: on a cell away from the tail, of level `N ≥ N₀(M, L)`, the
  property "`δ_p ∈ N(𝔞_p)`" is constant (Lemma `nc:lem:localnorms`, description of the sets;
  Lemma `nc:lem:cellmeasure`, first sentence). Used only in `cellMeasure`.

## ISSUES

1. Lemma `nc:lem:cellmeasure` is stated in the paper with `d_a`, `|G'|` and `η_v`. In the model
   the same number is `∏_{p ∣ M} p^{-Ng} / Haar(N(𝔞_p))` on the cells where `ν₀` is a local norm,
   because `a_v + k_v = N e_v` and `∑_{v ∣ p} e_v f_v = g`. This identity of constants
   (`[F : ℚ] = ∑ e_v f_v` and `LocalNorms`) is not formalized.
2. The bound for the tail here is `C/L` instead of `2 ∑_v q_v^{-L}`; only the limit `0` is used.
-/
import ArithmeticRigidity.PartIV.EQSCells
import Mathlib.Data.Nat.ChineseRemainder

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

/-- `𝔫₀` as a type with its module structure (the same type as `↥(n0 K 𝔞)`). -/
abbrev N0 : Type := ((n0 K 𝔞 : Submodule (𝓞 K.F) K.F))

/-! ## 1. Arithmetic of `𝔫₀` -/

theorem diagNP_add (p : ℕ) [Fact p.Prime] (ν ν' : N0 K 𝔞) :
    diagNP K 𝔞 p (ν + ν') = diagNP K 𝔞 p ν + diagNP K 𝔞 p ν' := by
  funext i
  simp [diagNP]

theorem diagNP_sub (p : ℕ) [Fact p.Prime] (ν ν' : N0 K 𝔞) :
    diagNP K 𝔞 p (ν - ν') = diagNP K 𝔞 p ν - diagNP K 𝔞 p ν' := by
  funext i
  simp [diagNP]

/-- An element of `𝔫₀` whose coordinates are divisible by `n` is `n` times an element of `𝔫₀`. -/
theorem exists_eq_nsmul_of_dvd (n : ℕ) (ν : N0 K 𝔞)
    (h : ∀ i, (n : ℤ) ∣ (basisN K 𝔞).repr ν i) : ∃ ν' : N0 K 𝔞, ν = n • ν' := by
  choose c hc using h
  refine ⟨∑ i, c i • basisN K 𝔞 i, ?_⟩
  conv_lhs => rw [← (basisN K 𝔞).sum_repr ν]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i, mul_smul, natCast_zsmul]

theorem memPow_add {𝔭 : PrimeF K} {j : ℕ} {ν ν' : K.F} (h : MemPow K 𝔞 𝔭 j ν)
    (h' : MemPow K 𝔞 𝔭 j ν') : MemPow K 𝔞 𝔭 j (ν + ν') :=
  Submodule.add_mem ((((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 : FIF K) :
    Submodule (𝓞 K.F) K.F) h h'

theorem memPow_sub {𝔭 : PrimeF K} {j : ℕ} {ν ν' : K.F} (h : MemPow K 𝔞 𝔭 j ν)
    (h' : MemPow K 𝔞 𝔭 j ν') : MemPow K 𝔞 𝔭 j (ν - ν') :=
  Submodule.sub_mem ((((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 : FIF K) :
    Submodule (𝓞 K.F) K.F) h h'

theorem memPow_anti {𝔭 : PrimeF K} {j j' : ℕ} (hj : j ≤ j') {ν : K.F}
    (h : MemPow K 𝔞 𝔭 j' ν) : MemPow K 𝔞 𝔭 j ν := by
  have h1 : ((𝔭.asIdeal ^ j' : Ideal (𝓞 K.F)) : FIF K) ≤ ((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal _).2 (Ideal.pow_le_pow_right hj)
  exact mul_le_mul_left h1 (n0 K 𝔞) h

/-- If the rational prime `p` lies in `𝔭`, then `p^N 𝔫₀ ⊆ 𝔭^N 𝔫₀`. -/
theorem memPow_nsmul {𝔭 : PrimeF K} {p : ℕ} (hp : (p : 𝓞 K.F) ∈ 𝔭.asIdeal) (N : ℕ)
    (ν : N0 K 𝔞) : MemPow K 𝔞 𝔭 N (((p ^ N • ν : N0 K 𝔞) : K.F)) := by
  have h1 : ((p ^ N : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal ^ N := by
    rw [Nat.cast_pow]; exact Ideal.pow_mem_pow hp N
  have h2 : (((p ^ N • ν : N0 K 𝔞) : K.F)) =
      algebraMap (𝓞 K.F) K.F ((p ^ N : ℕ) : 𝓞 K.F) * (ν : K.F) := by
    rw [Submodule.coe_smul_of_tower, nsmul_eq_mul, map_natCast]
  rw [MemPow, h2]
  exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨_, h1, rfl⟩) ν.2

theorem n0_ne_zero (h𝔞 : 𝔞 ≠ 0) : n0 K 𝔞 ≠ 0 := by
  intro h
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ 𝔞, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h𝔞 (FractionalIdeal.eq_zero_iff.2 hcon)
  have h1 := FibAd.relNorm_mem_n0 K 𝔞 hy
  rw [h] at h1
  exact hy0 ((relNorm_eq_zero K).1 ((FractionalIdeal.mem_zero_iff _).1 h1))

/-- The chain `𝔫₀ ⊋ 𝔭 𝔫₀ ⊋ 𝔭² 𝔫₀ ⊋ …` is strict. -/
theorem exists_memPow_not_succ (h𝔞 : 𝔞 ≠ 0) (𝔭 : PrimeF K) (j : ℕ) :
    ∃ x : N0 K 𝔞, MemPow K 𝔞 𝔭 j (x : K.F) ∧ ¬ MemPow K 𝔞 𝔭 (j + 1) (x : K.F) := by
  by_contra hcon
  push Not at hcon
  have hn0 := n0_ne_zero K 𝔞 h𝔞
  have hle : ((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 ≤
      ((𝔭.asIdeal ^ (j + 1) : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 := by
    intro x hx
    have hx0 : x ∈ n0 K 𝔞 := by
      have : ((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 ≤ 1 * n0 K 𝔞 :=
        mul_le_mul_left FractionalIdeal.coeIdeal_le_one _
      rw [one_mul] at this
      exact this hx
    exact hcon ⟨x, hx0⟩ hx
  have hle' : ((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) ≤
      ((𝔭.asIdeal ^ (j + 1) : Ideal (𝓞 K.F)) : FIF K) := by
    have := mul_le_mul_left hle (n0 K 𝔞)⁻¹
    rwa [mul_assoc, mul_assoc, mul_inv_cancel₀ hn0, mul_one, mul_one] at this
  have h1 := (FractionalIdeal.coeIdeal_le_coeIdeal _).1 hle'
  exact absurd h1 (not_le_of_gt (Ideal.pow_succ_lt_pow 𝔭.ne_bot j))

/-- A prime of `F` that divides `M ≥ 1` contains a rational prime that divides `M`. -/
theorem exists_prime_of_divM {M : ℕ} (hM : 1 ≤ M) {𝔭 : PrimeF K} (h : DivM K M 𝔭) :
    ∃ p : Nat.Primes, (p : ℕ) ∣ M ∧ ((p : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have hM1 : M ≠ 1 := by
      rintro rfl
      have h' : ((1 : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal := h
      rw [Nat.cast_one] at h'
      exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h')
    obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd hM1
    obtain ⟨m, rfl⟩ := hqM
    have h' : ((q : ℕ) : 𝓞 K.F) * (m : 𝓞 K.F) ∈ 𝔭.asIdeal := by
      have h'' : ((q * m : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal := h
      rwa [Nat.cast_mul] at h''
    rcases 𝔭.isPrime.mem_or_mem h' with h1 | h1
    · exact ⟨⟨q, hq⟩, dvd_mul_right _ _, h1⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
      have hlt : m < q * m := by nlinarith [hq.two_le]
      obtain ⟨p, hp, hp'⟩ := ih m hlt hm h1
      exact ⟨p, hp.mul_left _, hp'⟩

theorem finite_divM {M : ℕ} (hM : 1 ≤ M) : {𝔭 : PrimeF K | DivM K M 𝔭}.Finite := by
  have hne : Ideal.span {(M : 𝓞 K.F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (by omega : M ≠ 0)
  refine (Ideal.finite_factors hne).subset ?_
  intro 𝔭 h
  show 𝔭.asIdeal ∣ Ideal.span {(M : 𝓞 K.F)}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact h

/-! ## 2. Every cell contains an element of `𝔫₀` (Chinese remainder theorem) -/

theorem exists_diagN_mem_gridN {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (δ : NHat K 𝔞) :
    ∃ ν₀ : n0 K 𝔞, diagN K 𝔞 ν₀ ∈ gridN K 𝔞 M N δ := by
  have := finite_primesDvd hM
  let _ : Fintype {p : Nat.Primes // (p : ℕ) ∣ M} := Fintype.ofFinite _
  have hs : ∀ q ∈ (Finset.univ : Finset {p : Nat.Primes // (p : ℕ) ∣ M}),
      ((q.1 : ℕ) ^ N) ≠ 0 := fun q _ => pow_ne_zero _ q.1.2.ne_zero
  have hpp : Set.Pairwise ((Finset.univ : Finset {p : Nat.Primes // (p : ℕ) ∣ M}) : Set _)
      (Function.onFun Nat.Coprime fun q : {p : Nat.Primes // (p : ℕ) ∣ M} => (q.1 : ℕ) ^ N) := by
    intro q _ q' _ hne
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes q.1.2 q'.1.2).2 ?_)
    exact fun h => hne (Subtype.ext (Subtype.ext h))
  let k : IdxN K 𝔞 → ℕ := fun i => Nat.chineseRemainderOfFinset
    (fun q : {p : Nat.Primes // (p : ℕ) ∣ M} => (PadicInt.toZModPow N (δ q.1 i)).val)
    (fun q => (q.1 : ℕ) ^ N) Finset.univ hs hpp
  have hk : ∀ (i : IdxN K 𝔞) (q : {p : Nat.Primes // (p : ℕ) ∣ M}),
      ((k i : ℕ) : ZMod ((q.1 : ℕ) ^ N)) = PadicInt.toZModPow N (δ q.1 i) := by
    intro i q
    have h1 := (Nat.chineseRemainderOfFinset
      (fun q : {p : Nat.Primes // (p : ℕ) ∣ M} => (PadicInt.toZModPow N (δ q.1 i)).val)
      (fun q => (q.1 : ℕ) ^ N) Finset.univ hs hpp).2 q (Finset.mem_univ q)
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    have : NeZero ((q.1 : ℕ) ^ N) := ⟨pow_ne_zero _ q.1.2.ne_zero⟩
    rw [ZMod.natCast_zmod_val] at h2
    exact h2
  let ν₀ : N0 K 𝔞 := (basisN K 𝔞).repr.symm (Finsupp.equivFunOnFinite.symm fun i => (k i : ℤ))
  refine ⟨ν₀, ?_⟩
  rw [mem_gridN]
  intro p hp i
  have h3 : diagN K 𝔞 ν₀ p i = ((k i : ℕ) : ℤ_[(p : ℕ)]) := by
    show (((basisN K 𝔞).repr ν₀ i : ℤ) : ℤ_[(p : ℕ)]) = _
    simp [ν₀]
  rw [h3, map_natCast]
  exact hk i ⟨p, hp⟩

/-! ## 3. Haar measure of a set with disjoint translates -/

section Haar

variable (p : ℕ) [Fact p.Prime]

theorem haarNP_univ : haarNP K 𝔞 p Set.univ = 1 := by
  unfold haarNP
  have := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (NHatP K 𝔞 p)))
  simpa using this

instance : (haarNP K 𝔞 p).IsAddLeftInvariant := by unfold haarNP; infer_instance

/-- A measurable set with `L` pairwise disjoint translates has Haar measure at most `1/L`. -/
theorem haarNP_le_inv {H : Set (NHatP K 𝔞 p)} (hH : MeasurableSet H) (L : ℕ)
    (x : ℕ → NHatP K 𝔞 p)
    (hd : ∀ i < L, ∀ j < L, i ≠ j →
      Disjoint ((fun z => x i + z) ⁻¹' H) ((fun z => x j + z) ⁻¹' H)) :
    (L : ℝ≥0∞) * haarNP K 𝔞 p H ≤ 1 := by
  have h1 : haarNP K 𝔞 p (⋃ i ∈ Finset.range L, (fun z => x i + z) ⁻¹' H) =
      ∑ i ∈ Finset.range L, haarNP K 𝔞 p ((fun z => x i + z) ⁻¹' H) := by
    refine measure_biUnion_finset ?_ (fun i _ => hH.preimage (measurable_const_add _))
    intro i hi j hj hij
    exact hd i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij
  have h2 : ∑ i ∈ Finset.range L, haarNP K 𝔞 p ((fun z => x i + z) ⁻¹' H) =
      (L : ℝ≥0∞) * haarNP K 𝔞 p H := by
    rw [Finset.sum_congr rfl (fun i _ => measure_preimage_add (haarNP K 𝔞 p) (x i) H),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← h2, ← h1, ← haarNP_univ K 𝔞 p]
  exact measure_mono (Set.subset_univ _)

/-- `𝗇_p` is the normalised restriction of the Haar measure to `N(𝔞_p)`, if that set has
positive measure. -/
theorem snP_apply (hpos : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ 0)
    {H : Set (NHatP K 𝔞 p)} (hH : MeasurableSet H) :
    snP K 𝔞 p H = (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ *
      haarNP K 𝔞 p (H ∩ Set.range (normHatP K 𝔞 p)) := by
  have hfin : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [haarNP_univ]; exact ENNReal.one_ne_top
  have hprob : IsProbabilityMeasure ((haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ •
      (haarNP K 𝔞 p).restrict (Set.range (normHatP K 𝔞 p))) := by
    constructor
    rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]
  unfold snP PartII.Fibres.toProb
  rw [ite_eq_left hprob, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply hH, smul_eq_mul]

theorem snP_le (hpos : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ 0)
    {H : Set (NHatP K 𝔞 p)} (hH : MeasurableSet H) :
    snP K 𝔞 p H ≤ (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ * haarNP K 𝔞 p H := by
  rw [snP_apply K 𝔞 p hpos hH]
  gcongr
  exact Set.inter_subset_left

end Haar

/-- The marginal of `𝗇` at `p` is `𝗇_p`. -/
theorem sn_preimage_eval (p : Nat.Primes) {H : Set (NHatP K 𝔞 p)} (hH : MeasurableSet H) :
    sn K 𝔞 {δ | δ p ∈ H} = snP K 𝔞 p H := by
  have h := Measure.infinitePi_map_eval (μ := fun q : Nat.Primes => snP K 𝔞 q) p
  have h2 : sn K 𝔞 {δ | δ p ∈ H} = (sn K 𝔞).map (fun δ : NHat K 𝔞 => δ p) H := by
    rw [Measure.map_apply (measurable_pi_apply p) hH]; rfl
  rw [h2]
  unfold sn
  rw [h]

/-! ## 4. The measure of the tail -/

/-- **(P) `N(𝔞_p)` has positive Haar measure in `𝔫_{0,p}`** (Lemma `nc:lem:localnorms`: the
measure is the product of the local densities `1`, `q_v/(q_v+1)`, `1/2` over `v ∣ p`). -/
def RangePos : Prop :=
  ∀ p : Nat.Primes, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ 0

/-- The part of the tail at the prime `𝔭` of `F`, in the coordinates at the rational prime `p`:
the residue classes modulo `p^N` of the elements of `𝔭^L 𝔫₀`. -/
def tailP (𝔭 : PrimeF K) (p : ℕ) [Fact p.Prime] (L N : ℕ) : Set (NHatP K 𝔞 p) :=
  {z | ∃ ν₀ : N0 K 𝔞, MemPow K 𝔞 𝔭 L (ν₀ : K.F) ∧
    ∀ i, PadicInt.toZModPow N (z i) = PadicInt.toZModPow N (diagNP K 𝔞 p ν₀ i)}

theorem isOpen_tailP (𝔭 : PrimeF K) (p : ℕ) [Fact p.Prime] (L N : ℕ) :
    IsOpen (tailP K 𝔞 𝔭 p L N) := by
  have : tailP K 𝔞 𝔭 p L N = ⋃ ν₀ : {ν₀ : N0 K 𝔞 // MemPow K 𝔞 𝔭 L (ν₀ : K.F)},
      ⋂ i : IdxN K 𝔞, (fun z : NHatP K 𝔞 p => z i) ⁻¹'
        {w | PadicInt.toZModPow N w = PadicInt.toZModPow N (diagNP K 𝔞 p ν₀.1 i)} := by
    ext z
    simp only [tailP, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Subtype.exists, exists_prop]
  rw [this]
  refine isOpen_iUnion fun ν₀ => isOpen_iInter_of_finite fun i => ?_
  exact ((isClopen_toZModPow N _).2).preimage (continuous_apply i)

theorem tailP_disjoint_aux {𝔭 : PrimeF K} {p : ℕ} [Fact p.Prime] (hp : (p : 𝓞 K.F) ∈ 𝔭.asIdeal)
    {L N : ℕ} (hLN : L ≤ N) (x : ℕ → N0 K 𝔞)
    (hx : ∀ j, MemPow K 𝔞 𝔭 j (x j : K.F) ∧ ¬ MemPow K 𝔞 𝔭 (j + 1) (x j : K.F))
    {i j : ℕ} (hij : i < j) (hiL : i < L) (z : NHatP K 𝔞 p)
    (hzi : diagNP K 𝔞 p (x i) + z ∈ tailP K 𝔞 𝔭 p L N)
    (hzj : diagNP K 𝔞 p (x j) + z ∈ tailP K 𝔞 𝔭 p L N) : False := by
  obtain ⟨ν, hν, hνz⟩ := hzi
  obtain ⟨ν', hν', hν'z⟩ := hzj
  set w : N0 K 𝔞 := x i - x j - ν + ν' with hw
  have hdvd : ∀ k, ((p ^ N : ℕ) : ℤ) ∣ (basisN K 𝔞).repr w k := by
    intro k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := hνz k
    have h2 := hν'z k
    simp only [Pi.add_apply, map_add] at h1 h2
    have h3 : PadicInt.toZModPow N (diagNP K 𝔞 p w k) = 0 := by
      rw [hw, diagNP_add, diagNP_sub, diagNP_sub]
      simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]
      rw [← h1, ← h2]; ring
    have h4 : PadicInt.toZModPow N (diagNP K 𝔞 p w k) =
        (((basisN K 𝔞).repr w k : ℤ) : ZMod (p ^ N)) := by
      show PadicInt.toZModPow N ((((basisN K 𝔞).repr w k : ℤ) : ℤ_[p])) = _
      rw [map_intCast]
    rw [← h4, h3]
  obtain ⟨w', hw'⟩ := exists_eq_nsmul_of_dvd K 𝔞 (p ^ N) w hdvd
  have h5 : MemPow K 𝔞 𝔭 L (w : K.F) := by
    rw [hw']; exact memPow_anti K 𝔞 hLN (memPow_nsmul K 𝔞 hp N w')
  have h6 : MemPow K 𝔞 𝔭 L ((x i : K.F) - (x j : K.F)) := by
    have := memPow_sub K 𝔞 (memPow_add K 𝔞 h5 hν) hν'
    have e : (w : K.F) + (ν : K.F) - (ν' : K.F) = (x i : K.F) - (x j : K.F) := by
      rw [hw]; push_cast; ring
    rwa [e] at this
  have h7 : MemPow K 𝔞 𝔭 (i + 1) ((x i : K.F) - (x j : K.F)) := memPow_anti K 𝔞 (by omega) h6
  have h8 : MemPow K 𝔞 𝔭 (i + 1) (x j : K.F) := memPow_anti K 𝔞 (by omega) (hx j).1
  have h9 := memPow_add K 𝔞 h7 h8
  rw [sub_add_cancel] at h9
  exact (hx i).2 h9

/-- `𝗇(𝒵_L) → 0`: the measure of the tail, from the positivity of the Haar measure of the local
norm sets. (The paper has `𝗇_M(𝒵_L) ≤ 2 ∑_v q_v^{-L}`; here the bound is `C/L`, from the `L`
disjoint translates of `𝔭^L 𝔫₀` by elements of exact valuation `0, 1, …, L - 1`.) -/
theorem tailMeasure_of_rangePos (h : RangePos K 𝔞) : TailMeasure K 𝔞 := by
  intro h𝔞 M hM ε hε
  have hfinV := finite_divM K hM
  have hp₀ : ∀ 𝔭 : PrimeF K, DivM K M 𝔭 →
      ∃ p : Nat.Primes, (p : ℕ) ∣ M ∧ ((p : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal :=
    fun 𝔭 h𝔭 => exists_prime_of_divM K hM h𝔭
  choose! p₀ hp₀M hp₀𝔭 using hp₀
  set C : ℝ≥0∞ := ∑ 𝔭 ∈ hfinV.toFinset,
    (haarNP K 𝔞 (p₀ 𝔭) (Set.range (normHatP K 𝔞 (p₀ 𝔭))))⁻¹ with hC
  have hCtop : C ≠ ⊤ := ENNReal.sum_ne_top.2 (fun 𝔭 _ => ENNReal.inv_ne_top.2 (h (p₀ 𝔭)))
  obtain ⟨L, hL⟩ := exists_nat_ge ((C.toReal + 1) / ε)
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hCL : C * (L : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal ε := by
    have hne : C * (L : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top hCtop (ENNReal.inv_ne_top.2 (by exact_mod_cast hLpos.ne'))
    rw [ENNReal.le_ofReal_iff_toReal_le hne hε.le, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [div_le_iff₀ hε] at hL
    rw [← div_eq_mul_inv, div_le_iff₀ hLpos]
    nlinarith
  refine ⟨L, fun N hN => ?_⟩
  choose x hx using fun (𝔭 : PrimeF K) (j : ℕ) => exists_memPow_not_succ K 𝔞 h𝔞 𝔭 j
  -- the tail is covered by the parts at the primes `𝔭 ∣ M`
  have hcover : tailHat K 𝔞 M L N ⊆ ⋃ 𝔭 ∈ hfinV.toFinset,
      {δ : NHat K 𝔞 | δ (p₀ 𝔭) ∈ tailP K 𝔞 𝔭 (p₀ 𝔭) L N} := by
    intro δ hδ
    obtain ⟨ν₀, hν₀⟩ := exists_diagN_mem_gridN K 𝔞 hM N δ
    have hnt := hδ ν₀ hν₀
    unfold NonTail at hnt
    push Not at hnt
    obtain ⟨𝔭, h𝔭, hmem⟩ := hnt
    refine Set.mem_iUnion₂.2 ⟨𝔭, hfinV.mem_toFinset.2 h𝔭, ν₀, hmem, fun i => ?_⟩
    exact ((mem_gridN K 𝔞).1 hν₀ (p₀ 𝔭) (hp₀M 𝔭 h𝔭) i).symm
  have hpart : ∀ 𝔭 ∈ hfinV.toFinset,
      sn K 𝔞 {δ : NHat K 𝔞 | δ (p₀ 𝔭) ∈ tailP K 𝔞 𝔭 (p₀ 𝔭) L N} ≤
        (haarNP K 𝔞 (p₀ 𝔭) (Set.range (normHatP K 𝔞 (p₀ 𝔭))))⁻¹ * (L : ℝ≥0∞)⁻¹ := by
    intro 𝔭 h𝔭
    have h𝔭' := hfinV.mem_toFinset.1 h𝔭
    have hmeas : MeasurableSet (tailP K 𝔞 𝔭 (p₀ 𝔭) L N) :=
      (isOpen_tailP K 𝔞 𝔭 (p₀ 𝔭) L N).measurableSet
    rw [sn_preimage_eval K 𝔞 (p₀ 𝔭) hmeas]
    refine (snP_le K 𝔞 (p₀ 𝔭) (h (p₀ 𝔭)) hmeas).trans ?_
    gcongr
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    refine haarNP_le_inv K 𝔞 (p₀ 𝔭) hmeas L (fun j => diagNP K 𝔞 (p₀ 𝔭) (x 𝔭 j)) ?_
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact tailP_disjoint_aux K 𝔞 (hp₀𝔭 𝔭 h𝔭') hN (x 𝔭) (hx 𝔭) hlt hi z hzi hzj
    · exact tailP_disjoint_aux K 𝔞 (hp₀𝔭 𝔭 h𝔭') hN (x 𝔭) (hx 𝔭) hlt hj z hzj hzi
  calc sn K 𝔞 (tailHat K 𝔞 M L N)
      ≤ sn K 𝔞 (⋃ 𝔭 ∈ hfinV.toFinset,
          {δ : NHat K 𝔞 | δ (p₀ 𝔭) ∈ tailP K 𝔞 𝔭 (p₀ 𝔭) L N}) := measure_mono hcover
    _ ≤ ∑ 𝔭 ∈ hfinV.toFinset,
          sn K 𝔞 {δ : NHat K 𝔞 | δ (p₀ 𝔭) ∈ tailP K 𝔞 𝔭 (p₀ 𝔭) L N} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ 𝔭 ∈ hfinV.toFinset,
          (haarNP K 𝔞 (p₀ 𝔭) (Set.range (normHatP K 𝔞 (p₀ 𝔭))))⁻¹ * (L : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum hpart
    _ = C * (L : ℝ≥0∞)⁻¹ := by rw [hC, Finset.sum_mul]
    _ ≤ ENNReal.ofReal ε := hCL

/-! ## 5. Positivity from Lemma `nc:lem:localnorms` -/

theorem localDensity_pos (𝔭 : PrimeF K) : 0 < localDensity K 𝔭 := by
  unfold localDensity
  split
  · exact one_pos
  · have h : 0 < (qv K 𝔭 : ℝ) := by
      have : qv K 𝔭 ≠ 0 := by
        unfold qv
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact 𝔭.ne_bot
      exact_mod_cast Nat.pos_of_ne_zero this
    positivity
  · norm_num

theorem densityM_pos (M : ℕ) : 0 < densityM K M := by
  unfold densityM
  refine finprod_induction (p := fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) fun 𝔭 => ?_
  exact finprod_induction (p := fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos)
    fun _ => localDensity_pos K 𝔭

/-- `RangePos` from the measures of Lemma `nc:lem:localnorms` (`LocalNorms` of
`SettingStatements.lean`). -/
theorem rangePos_of_localNorms (h : LocalNorms K 𝔞) : RangePos K 𝔞 := by
  intro p
  rw [h p]
  exact (ENNReal.ofReal_pos.2 (densityM_pos K p)).ne'

/-! ## 6. The measure of a cell (Lemma `nc:lem:cellmeasure` in the model) -/

/-- The residue class of `z₀` modulo `p^N 𝔫_{0,p}`. -/
def ballP (p : ℕ) [Fact p.Prime] (N : ℕ) (z₀ : NHatP K 𝔞 p) : Set (NHatP K 𝔞 p) :=
  {z | ∀ i, PadicInt.toZModPow N (z i) = PadicInt.toZModPow N (z₀ i)}

theorem isClopen_ballP (p : ℕ) [Fact p.Prime] (N : ℕ) (z₀ : NHatP K 𝔞 p) :
    IsClopen (ballP K 𝔞 p N z₀) := by
  have : ballP K 𝔞 p N z₀ = ⋂ i : IdxN K 𝔞, (fun z : NHatP K 𝔞 p => z i) ⁻¹'
      {w | PadicInt.toZModPow N w = PadicInt.toZModPow N (z₀ i)} := by
    ext z; simp [ballP]
  rw [this]
  exact isClopen_iInter_of_finite fun i => (isClopen_toZModPow N _).preimage (continuous_apply i)

/-- The Haar measure of a residue class modulo `p^N` in `𝔫_{0,p} = ℤ_p^g` is `p^{-Ng}`. -/
theorem haarNP_ballP (p : ℕ) [Fact p.Prime] (N : ℕ) (z₀ : NHatP K 𝔞 p) :
    haarNP K 𝔞 p (ballP K 𝔞 p N z₀) =
      (((p ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hne : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let c : NHatP K 𝔞 p → (IdxN K 𝔞 → ZMod (p ^ N)) := fun z i => PadicInt.toZModPow N (z i)
  have hsurj : Function.Surjective c := by
    intro t
    choose w hw using fun i => ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) N) (t i)
    exact ⟨w, funext hw⟩
  choose r hr using hsurj
  have hball : ∀ z : NHatP K 𝔞 p, ballP K 𝔞 p N z = c ⁻¹' {c z} := by
    intro z; ext y; simp [ballP, c, funext_iff]
  -- all residue classes have the same measure
  have hsame : ∀ z : NHatP K 𝔞 p,
      haarNP K 𝔞 p (ballP K 𝔞 p N z) = haarNP K 𝔞 p (ballP K 𝔞 p N 0) := by
    intro z
    have : ballP K 𝔞 p N 0 = (fun y => z + y) ⁻¹' ballP K 𝔞 p N z := by
      ext y
      simp only [ballP, Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, Pi.zero_apply, map_add,
        map_zero]
      constructor
      · intro h i; rw [h i, add_zero]
      · intro h i; exact add_left_cancel (a := PadicInt.toZModPow N (z i)) (by rw [h i, add_zero])
    rw [this, measure_preimage_add]
  have hunion : (Set.univ : Set (NHatP K 𝔞 p)) = ⋃ t : IdxN K 𝔞 → ZMod (p ^ N), c ⁻¹' {t} := by
    ext z; simp
  have hmeas : ∀ t : IdxN K 𝔞 → ZMod (p ^ N), MeasurableSet (c ⁻¹' {t}) := by
    intro t
    rw [← hr t, ← hball]
    exact (isClopen_ballP K 𝔞 p N _).2.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun t : IdxN K 𝔞 → ZMod (p ^ N) => c ⁻¹' {t}) := by
    intro t t' htt'
    show Disjoint (c ⁻¹' {t}) (c ⁻¹' {t'})
    rw [Set.disjoint_left]
    intro z hz hz'
    exact htt' (hz.symm.trans hz')
  have h1 : (1 : ℝ≥0∞) = ∑ t : IdxN K 𝔞 → ZMod (p ^ N), haarNP K 𝔞 p (c ⁻¹' {t}) := by
    rw [← haarNP_univ K 𝔞 p, hunion, measure_iUnion hdisj hmeas, tsum_fintype]
  have h2 : ∀ t : IdxN K 𝔞 → ZMod (p ^ N),
      haarNP K 𝔞 p (c ⁻¹' {t}) = haarNP K 𝔞 p (ballP K 𝔞 p N 0) := by
    intro t; rw [← hr t, ← hball, hsame]
  rw [Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, ZMod.card] at h1
  rw [hsame z₀]
  have hcard : (((p ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ hne.out
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1.symm)

/-- The primes dividing `M`, as a finite set. -/
def primesOf {M : ℕ} (hM : 1 ≤ M) : Finset Nat.Primes :=
  (Set.finite_coe_iff.1 (finite_primesDvd hM) : {p : Nat.Primes | (p : ℕ) ∣ M}.Finite).toFinset

theorem mem_primesOf {M : ℕ} (hM : 1 ≤ M) {p : Nat.Primes} : p ∈ primesOf hM ↔ (p : ℕ) ∣ M := by
  unfold primesOf; simp

/-- A cell is a product over the primes dividing `M` of residue classes. -/
theorem cellOf_eq_pi {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (ν₀ : n0 K 𝔞) :
    cellOf K 𝔞 M N ν₀ = Set.pi (primesOf hM : Set Nat.Primes)
      (fun p => ballP K 𝔞 p N (diagNP K 𝔞 p ν₀)) := by
  ext δ
  rw [mem_gridN]
  simp only [Set.mem_pi, Finset.mem_coe, mem_primesOf, ballP, Set.mem_ofPred_eq]
  rfl

/-- **The measure of a cell** is the product of the local measures. -/
theorem sn_cellOf {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (ν₀ : n0 K 𝔞) :
    sn K 𝔞 (cellOf K 𝔞 M N ν₀) =
      ∏ p ∈ primesOf hM, snP K 𝔞 p (ballP K 𝔞 p N (diagNP K 𝔞 p ν₀)) := by
  rw [cellOf_eq_pi K 𝔞 hM]
  unfold sn
  exact Measure.infinitePi_pi _ (fun p _ => (isClopen_ballP K 𝔞 p N _).2.measurableSet)

/-- **(P) The local norm sets are locally constant away from the tail** (Lemma
`nc:lem:localnorms`, the description of `N(𝔞_v) ∖ {0}`, and the first sentence of Lemma
`nc:lem:cellmeasure`: at an inert `v` the set is given by the parity of the valuation, at a
ramified `v` by `η_v`, which is constant on `δ (1 + 𝔭_v^{f_v})`): for `ν₀ ∈ 𝔫₀` with
`v(ν₀) < v(𝔫₀) + L` at all `v ∣ M` and `N ≥ N₀(M, L)`, a `δ_p ≡ ν₀` modulo `p^N 𝔫_{0,p}` is in
`N(𝔞_p)` if and only if `ν₀` is. -/
def NormLocallyConstant : Prop :=
  ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    ∀ p : Nat.Primes, (p : ℕ) ∣ M → ∀ z ∈ ballP K 𝔞 p N (diagNP K 𝔞 p ν₀),
      (z ∈ Set.range (normHatP K 𝔞 p) ↔ diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p))

/-- **Lemma `nc:lem:cellmeasure`** in the model: if the local norm sets are constant on the cell
of `ν₀`, the measure of the cell is `∏_{p ∣ M} p^{-Ng} / Haar(N(𝔞_p))` if `ν₀` is a local norm at
every `p ∣ M`, and `0` otherwise. (In the paper's notation `p^{-Ng} = ∏_{v ∣ p} q_v^{-(a_v+k_v)}`
and `Haar(N(𝔞_p)) = ∏_{v ∣ p}` of `1`, `q_v/(q_v+1)`, `1/2`, so that this is
`d_a 2^{|Ram ∩ V|}/|G'|` or `0`.) -/
theorem cellMeasure (hpos : RangePos K 𝔞) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (ν₀ : n0 K 𝔞)
    (hpure : ∀ p : Nat.Primes, (p : ℕ) ∣ M → ∀ z ∈ ballP K 𝔞 p N (diagNP K 𝔞 p ν₀),
      (z ∈ Set.range (normHatP K 𝔞 p) ↔ diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p))) :
    sn K 𝔞 (cellOf K 𝔞 M N ν₀) =
      if ∀ p : Nat.Primes, (p : ℕ) ∣ M → diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p) then
        ∏ p ∈ primesOf hM, (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ *
          ((((p : ℕ) ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  rw [sn_cellOf K 𝔞 hM]
  split_ifs with hloc
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := (mem_primesOf hM).1 hp
    rw [snP_apply K 𝔞 p (hpos p) (isClopen_ballP K 𝔞 p N _).2.measurableSet]
    have : ballP K 𝔞 p N (diagNP K 𝔞 p ν₀) ∩ Set.range (normHatP K 𝔞 p) =
        ballP K 𝔞 p N (diagNP K 𝔞 p ν₀) :=
      Set.inter_eq_left.2 fun z hz => (hpure p hp' z hz).2 (hloc p hp')
    rw [this, haarNP_ballP]
  · push Not at hloc
    obtain ⟨p, hp, hnot⟩ := hloc
    refine Finset.prod_eq_zero ((mem_primesOf hM).2 hp) ?_
    rw [snP_apply K 𝔞 p (hpos p) (isClopen_ballP K 𝔞 p N _).2.measurableSet]
    have : ballP K 𝔞 p N (diagNP K 𝔞 p ν₀) ∩ Set.range (normHatP K 𝔞 p) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz, hz'⟩
      exact hnot ((hpure p hp z hz).1 hz')
    rw [this, measure_empty, mul_zero]

end
end EQS
end PartIV
end ArithmeticRigidity

/-
# Part IV, Section `nc:sec:EQ`: Step 1 of the proof of Theorem `nc:thm:EQ` (reduction to cells)

Paper: `hexagon/part4.tex`, lines 1070 to 1085 (local cells), 1103 to 1111 (Proposition
`nc:prop:onecell`), 1227 to 1248 (Step 1). See the header of `EQSIdeal.lean` for the package.

## The bridge to the model `𝔫_{0,p} = ℤ_p^g`

The paper's local cell `C(a, c)` (valuations `a_v` at the primes `v ∣ M` of `F`, unit part in a
class `c_v` modulo `1 + 𝔭_v^{k_v}`) meets `𝔫₀` in a residue class `ν₀ + ∏_v 𝔭_v^{a_v + k_v} 𝔫₀`.
Here the cells are the residue classes `ν₀ + m^N 𝔫₀`, `m = ∏_{p ∣ M} p`: the closure of such a
class in the model is the grid cell `gridN M N (diagN ν₀)` of `EQLemmaT.lean` (`cellOf`), compact,
open and of level `M`; and if `v(ν₀) = a_v + v(𝔫₀)` with `a_v < L ≤ N` it is the paper's
`C(a, c)` with `k_v = N e_v - a_v ≥ 1` (`e_v = v(m)`, `c_v` the class of the unit part of `ν₀`).
The tail `𝒵_L` is described through `𝔫₀`: `ν ∈ 𝔭_v^L 𝔫₀` for some `v ∣ M` (`MemPow`, `NonTail`,
`tailHat`). No completion `F_v` is used.

## Proved

`eqDil_of_cells : OneCell K 𝔞 → TailMeasure K 𝔞 → EQDil K 𝔞 (normK K)` (the reduction of a compact
open `Ω` to cells and the summation over cells), and `step1_of_cells`.

## (P)

* `OneCell K 𝔞`: Proposition `nc:prop:onecell`.
* `TailMeasure K 𝔞`: `𝗇(𝒵_L) → 0` (proved in `EQSMeasure.lean` from the positivity of the Haar
  measure of `N(𝔞_p)`).

## ISSUES

1. Paper, Step 1 (lines 1238 to 1247): the estimate for the number of norms in the tail `𝒵_L`
   (through Lemma `nc:lem:dirichlet`(a), `nc:eq:group` and Lemma `nc:lem:G0`(c), with the factor
   `q_v^{-L/2}`) is not needed. Here the upper bound for `Ω` comes from the lower bounds for `Ω`
   and for its complement (both sums of Proposition `nc:prop:onecell` over the cells with
   `a_v < L`) and the count of all norms in `λ𝒟` (the proposition for `M = 1`). Only
   `𝗇(𝒵_L) → 0` is used. The paper's argument is correct as written; this is a shortcut.
2. `TailMeasure` is false for `𝔞 = 0` (then `𝔫₀ = 0` and every point is in the tail), so it
   carries the hypothesis `𝔞 ≠ 0`; `nc:eq:EQdil` is trivial for `𝔞 = 0`.
-/
import ArithmeticRigidity.PartIV.EQSStep2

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

/-! ## 1. Local cells as residue classes of `𝔫₀` -/

/-- `v ∣ M`: the prime `𝔭` of `F` divides the integer `M`. -/
def DivM (M : ℕ) (𝔭 : PrimeF K) : Prop := (M : 𝓞 K.F) ∈ 𝔭.asIdeal

/-- `ν ∈ 𝔭^j 𝔫₀`, that is, `v_𝔭(ν) ≥ j + v_𝔭(𝔫₀)`, or `𝔭^j ∣ 𝔪_ν`. -/
def MemPow (𝔭 : PrimeF K) (j : ℕ) (ν : K.F) : Prop :=
  ν ∈ ((𝔭.asIdeal ^ j : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞

/-- `ν` is not in the tail `𝒵_L`: `v(ν) < v(𝔫₀) + L` for every `v ∣ M`. -/
def NonTail (M L : ℕ) (ν : K.F) : Prop := ∀ 𝔭 : PrimeF K, DivM K M 𝔭 → ¬ MemPow K 𝔞 𝔭 L ν

/-- The cell of level `N` of `ν₀ ∈ 𝔫₀` at the primes dividing `M`: the compact open set of the
`δ ∈ 𝔫̂₀` with `δ_p ≡ ν₀` modulo `p^N 𝔫_{0,p}` for all `p ∣ M`. Its trace on `𝔫₀` is the residue
class `ν₀ + m^N 𝔫₀`, `m = ∏_{p ∣ M} p`. -/
abbrev cellOf (M N : ℕ) (ν₀ : n0 K 𝔞) : Set (NHat K 𝔞) := gridN K 𝔞 M N (diagN K 𝔞 ν₀)

/-- The tail `𝒵_L` at level `N`: the union of the cells of level `N` that contain no element
of `𝔫₀` outside the tail. -/
def tailHat (M L N : ℕ) : Set (NHat K 𝔞) :=
  {δ | ∀ ν₀ : n0 K 𝔞, diagN K 𝔞 ν₀ ∈ gridN K 𝔞 M N δ → ¬ NonTail K 𝔞 M L (ν₀ : K.F)}

/-- **(P) Proposition `nc:prop:onecell`** (one local cell, one cell, dilation), for the local
cells `C(a, c)` with `a_v < L` and `k_v = N e_v - a_v` (`e_v` the valuation of `∏_{p ∣ M} p` at
`v`): there is `N₀` (in the paper: `N₀ = L + max f_v`) such that for `N ≥ N₀`, every
`ν₀ ∈ 𝔫₀` outside the tail `𝒵_L` and every cell `𝒟`,
`#{ν ∈ N(K^×) ∩ 𝔫₀ ∩ λ𝒟 : ν ≡ ν₀ mod m^N 𝔫₀} = (𝗇(C) Leb(𝒟) + o(1)) (β_K/covol 𝔫₀) 𝒶(λ^g)`,
`C` the cell of `ν₀`. For `M = 1` this is the count of all norms in `λ𝒟`. -/
def OneCell : Prop :=
  ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      |((dilSet K 𝔞 (normK K) x 𝒟 (cellOf K 𝔞 M N ν₀)).ncard : ℝ) -
        (sn K 𝔞 (cellOf K 𝔞 M N ν₀)).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) * sa x|
        ≤ ε * sa x

/-- **(P) The measure of the tail** (Step 1 of the proof of Theorem `nc:thm:EQ`:
`𝗇_M(𝒵_L) ≤ 2 ∑_v q_v^{-L}`; from Lemma `nc:lem:localnorms`): `𝗇(𝒵_L) → 0` as `L → ∞`. -/
def TailMeasure : Prop :=
  𝔞 ≠ 0 → ∀ M : ℕ, 1 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ N ≥ L,
    sn K 𝔞 (tailHat K 𝔞 M L N) ≤ ENNReal.ofReal ε

/-! ## 2. Grid cells -/

theorem mem_gridN_self (M N : ℕ) (δ : NHat K 𝔞) : δ ∈ gridN K 𝔞 M N δ := rfl

theorem gridN_eq_of_mem {M N : ℕ} {δ δ' : NHat K 𝔞} (h : δ' ∈ gridN K 𝔞 M N δ) :
    gridN K 𝔞 M N δ' = gridN K 𝔞 M N δ := by
  ext δ''
  show codeN K 𝔞 M N δ'' = codeN K 𝔞 M N δ' ↔ codeN K 𝔞 M N δ'' = codeN K 𝔞 M N δ
  have h' : codeN K 𝔞 M N δ' = codeN K 𝔞 M N δ := h
  rw [h']

theorem measurableSet_gridN {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (δ : NHat K 𝔞) :
    MeasurableSet (gridN K 𝔞 M N δ) := (isClopen_gridN K 𝔞 hM N δ).2.measurableSet

theorem gridN_one (N : ℕ) (δ : NHat K 𝔞) : gridN K 𝔞 1 N δ = Set.univ := by
  ext δ'
  simp only [Set.mem_univ, iff_true]
  rw [mem_gridN]
  intro p hp
  exact absurd (Nat.dvd_one.1 hp) p.2.ne_one

theorem nonTail_one (L : ℕ) (ν : K.F) : NonTail K 𝔞 1 L ν := by
  intro 𝔭 h𝔭
  exfalso
  have : (1 : 𝓞 K.F) ∈ 𝔭.asIdeal := by
    have h : ((1 : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal := h𝔭
    simpa using h
  exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- A cell of level `N` is in the tail or contains an element of `𝔫₀` outside the tail. -/
theorem gridN_subset_tailHat {M L N : ℕ} {δ : NHat K 𝔞} (h : δ ∈ tailHat K 𝔞 M L N) :
    gridN K 𝔞 M N δ ⊆ tailHat K 𝔞 M L N := by
  intro δ' hδ' ν₀ hν₀
  rw [gridN_eq_of_mem K 𝔞 hδ'] at hν₀
  exact h ν₀ hν₀

/-- Inside an open set of level `M`, the cells around a point are eventually contained in it. -/
theorem eventually_gridN_subset {M : ℕ} (hM : 1 ≤ M) {Ω : Set (NHat K 𝔞)} (hopen : IsOpen Ω)
    (hlev : LevelSetN K 𝔞 M Ω) {δ : NHat K 𝔞} (hδ : δ ∈ Ω) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, gridN K 𝔞 M n δ ⊆ Ω := by
  have hlev' : LevelSet K 𝔞 M ((Set.univ : Set (mixedSpace K.F)) ×ˢ Ω) := by
    intro t δ₁ δ₂ h
    simp only [Set.mem_prod, Set.mem_univ, true_and]
    exact hlev δ₁ δ₂ h
  obtain ⟨n₀, hn₀⟩ := eventually_piece_subset K 𝔞 hM (isOpen_univ.prod hopen) hlev'
    (x := ((0 : mixedSpace K.F), δ)) ⟨trivial, hδ⟩
  refine ⟨n₀, fun n hn δ' hδ' => ?_⟩
  have := hn₀ n hn (show ((0 : mixedSpace K.F), δ') ∈ _ from ⟨rfl, hδ'⟩)
  exact this.2

/-! ## 3. Counting in disjoint pieces -/

theorem dilSet_mono_right (𝒩 : Set K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F))
    {Ω Ω' : Set (NHat K 𝔞)} (h : Ω ⊆ Ω') : dilSet K 𝔞 𝒩 x 𝒟 Ω ⊆ dilSet K 𝔞 𝒩 x 𝒟 Ω' := by
  rintro ν ⟨h1, ν', h2, h3, h4⟩
  exact ⟨h1, ν', h2, h3, h h4⟩

theorem dilSet_disjoint (𝒩 : Set K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F))
    {Ω Ω' : Set (NHat K 𝔞)} (h : Disjoint Ω Ω') :
    Disjoint (dilSet K 𝔞 𝒩 x 𝒟 Ω) (dilSet K 𝔞 𝒩 x 𝒟 Ω') := by
  rw [Set.disjoint_left]
  rintro ν ⟨-, ν', h2, -, h4⟩ ⟨-, ν'', h2', -, h4'⟩
  have : ν' = ν'' := Subtype.ext (h2.trans h2'.symm)
  subst this
  exact Set.disjoint_left.1 h h4 h4'

theorem dilSet_union_compl (𝒩 : Set K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F))
    (Ω : Set (NHat K 𝔞)) :
    dilSet K 𝔞 𝒩 x 𝒟 Ω ∪ dilSet K 𝔞 𝒩 x 𝒟 Ωᶜ = dilSet K 𝔞 𝒩 x 𝒟 Set.univ := by
  ext ν
  constructor
  · rintro (⟨h1, ν', h2, h3, -⟩ | ⟨h1, ν', h2, h3, -⟩) <;> exact ⟨h1, ν', h2, h3, trivial⟩
  · rintro ⟨h1, ν', h2, h3, -⟩
    by_cases h : diagN K 𝔞 ν' ∈ Ω
    · exact Or.inl ⟨h1, ν', h2, h3, h⟩
    · exact Or.inr ⟨h1, ν', h2, h3, h⟩

/-! ## 4. The reduction of `Ω` to local cells and the summation over cells -/

/-- `0 ∈ 𝔫₀`. -/
def zeroN : n0 K 𝔞 := ⟨0, Submodule.zero_mem (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)⟩

theorem isProb_sn : IsProbabilityMeasure (sn K 𝔞) := by unfold sn; infer_instance

/-- The lower bound of `nc:eq:EQdil`: the cells of level `N` inside `Ω` that are not in the tail
carry almost all of `𝗇(Ω)`, and Proposition `nc:prop:onecell` is applied to each. -/
theorem lower_of_cells (h1 : OneCell K 𝔞) (h2 : TailMeasure K 𝔞) (h𝔞 : 𝔞 ≠ 0) {M : ℕ}
    (hM : 1 ≤ M)
    {Ω : Set (NHat K 𝔞)} (hΩ : IsClopen Ω) (hlev : LevelSetN K 𝔞 M Ω)
    {𝒟 : Set (mixedSpace K.F)} (h𝒟 : IsCell K 𝒟) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (sn K 𝔞 Ω).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) * sa x - ε * sa x ≤
        ((dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard : ℝ) := by
  have hprob := isProb_sn K 𝔞
  set c : ℝ := (volume 𝒟).toReal * (betaK K / covolN K 𝔞) with hc
  set ε₁ : ℝ := ε / (3 * (|c| + 1)) with hε₁
  have hcpos : 0 < |c| + 1 := by positivity
  have hε₁pos : 0 < ε₁ := by positivity
  obtain ⟨L, hL⟩ := h2 h𝔞 M hM ε₁ hε₁pos
  obtain ⟨N₀, hN₀⟩ := h1 M L hM
  -- the points whose cells of level `≥ n` lie in `Ω`
  let U : ℕ → Set (NHat K 𝔞) := fun n => {δ | δ ∈ Ω ∧ ∀ m ≥ n, gridN K 𝔞 M m δ ⊆ Ω}
  have hUmono : Monotone U := fun n n' h δ hδ => ⟨hδ.1, fun m hm => hδ.2 m (h.trans hm)⟩
  have hUunion : ⋃ n, U n = Ω := by
    ext δ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hδ⟩; exact hδ.1
    · intro hδ
      obtain ⟨n₀, hn₀⟩ := eventually_gridN_subset K 𝔞 hM hΩ.2 hlev hδ
      exact ⟨n₀, hδ, hn₀⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := sn K 𝔞) hUmono
  rw [hUunion] at hlim
  have hlim' : Tendsto (fun n => (sn K 𝔞 (U n)).toReal) atTop (𝓝 (sn K 𝔞 Ω).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  set a : ℝ := (sn K 𝔞 Ω).toReal - ε₁ with ha
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hlim'.eventually (lt_mem_nhds (by linarith :
    a < (sn K 𝔞 Ω).toReal)))
  set n : ℕ := max n₁ (max N₀ L) with hn
  have hna : a < (sn K 𝔞 (U n)).toReal := hn₁ n (le_max_left _ _)
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnL : L ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  -- the cells of level `n` that meet `U n`
  have := finite_primesDvd hM
  let code : NHat K 𝔞 → _ := codeN K 𝔞 M n
  let J : Set _ := code '' U n
  have hJc : J.Countable := Set.to_countable J
  have := hJc.to_subtype
  have hrep : ∀ j : J, ∃ y, y ∈ U n ∧ code y = j.1 := fun j => j.2
  choose y hyU hyj using hrep
  have hB : ∀ j : J, code ⁻¹' {j.1} = gridN K 𝔞 M n (y j) := by
    intro j; rw [← hyj j]; rfl
  have hBsub : ∀ j : J, gridN K 𝔞 M n (y j) ⊆ Ω := fun j => (hyU j).2 n le_rfl
  have hBdisj : ∀ i j : J, i ≠ j → Disjoint (gridN K 𝔞 M n (y i)) (gridN K 𝔞 M n (y j)) := by
    intro i j hij
    rw [← hB, ← hB, Set.disjoint_left]
    intro z hz hz'
    exact hij (Subtype.ext (hz.symm.trans hz'))
  have hBmeas : ∀ j : J, MeasurableSet (gridN K 𝔞 M n (y j)) := fun j =>
    measurableSet_gridN K 𝔞 hM n _
  let m : J → ℝ := fun j => (sn K 𝔞 (gridN K 𝔞 M n (y j))).toReal
  have hm0 : ∀ j, 0 ≤ m j := fun j => ENNReal.toReal_nonneg
  -- measure of a finite union of cells
  have hunion : ∀ t : Finset J, ∑ j ∈ t, m j = (sn K 𝔞 (⋃ j ∈ t, gridN K 𝔞 M n (y j))).toReal := by
    intro t
    rw [measure_biUnion_finset (fun i _ j _ hij => hBdisj i j hij) (fun j _ => hBmeas j),
      ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  -- finitely many cells carry almost all of `𝗇(U n)`
  have hs : ∃ s : Finset J, a < ∑ j ∈ s, m j := by
    by_cases ha0 : a < 0
    · exact ⟨∅, by simpa using ha0⟩
    · have ha0' : 0 ≤ a := not_lt.1 ha0
      have h1 : ENNReal.ofReal a < sn K 𝔞 (U n) :=
        (ENNReal.ofReal_lt_iff_lt_toReal ha0' (measure_ne_top _ _)).2 hna
      have hsub : U n ⊆ ⋃ j : J, code ⁻¹' {j.1} := fun δ hδ =>
        Set.mem_iUnion.2 ⟨⟨code δ, δ, hδ, rfl⟩, rfl⟩
      have hle : sn K 𝔞 (U n) ≤ ∑' j : J, sn K 𝔞 (code ⁻¹' {j.1}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
      have h2 := lt_of_lt_of_le h1 hle
      rw [tsum_eq_iSup_sum, lt_iSup_iff] at h2
      obtain ⟨s, hs⟩ := h2
      refine ⟨s, ?_⟩
      simp only [hB] at hs
      have hfin : ∑ j ∈ s, sn K 𝔞 (gridN K 𝔞 M n (y j)) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 (fun j _ => measure_ne_top _ _)
      have := (ENNReal.ofReal_lt_iff_lt_toReal ha0' hfin).1 hs
      rwa [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)] at this
  obtain ⟨s, hs⟩ := hs
  -- cells in the tail and good cells
  let P : J → Prop := fun j => y j ∈ tailHat K 𝔞 M L n
  set sb : Finset J := s.filter P with hsb
  set sg : Finset J := s.filter (fun j => ¬ P j) with hsg
  have hsplit : ∑ j ∈ sg, m j + ∑ j ∈ sb, m j = ∑ j ∈ s, m j := by
    rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not s P m
  have hbad : ∑ j ∈ sb, m j ≤ ε₁ := by
    rw [hunion]
    have hsubT : (⋃ j ∈ sb, gridN K 𝔞 M n (y j)) ⊆ tailHat K 𝔞 M L n := by
      refine Set.iUnion₂_subset fun j hj => ?_
      exact gridN_subset_tailHat K 𝔞 (Finset.mem_filter.1 hj).2
    have := (measure_mono hsubT).trans (hL n hnL)
    exact ENNReal.toReal_le_of_le_ofReal hε₁pos.le this
  have hgood_le : ∑ j ∈ sg, m j ≤ (sn K 𝔞 Ω).toReal := by
    rw [hunion]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.iUnion₂_subset fun j _ => hBsub j))
  have hgood_ge : (sn K 𝔞 Ω).toReal - 2 * ε₁ ≤ ∑ j ∈ sg, m j := by linarith
  -- a point of `𝔫₀` outside the tail in every good cell
  have hν : ∀ j : J, ∃ ν₀ : n0 K 𝔞, ¬ P j →
      diagN K 𝔞 ν₀ ∈ gridN K 𝔞 M n (y j) ∧ NonTail K 𝔞 M L (ν₀ : K.F) := by
    intro j
    by_cases hj : P j
    · exact ⟨zeroN K 𝔞, fun h => absurd hj h⟩
    · have hj' : ¬ ∀ ν₀ : n0 K 𝔞, diagN K 𝔞 ν₀ ∈ gridN K 𝔞 M n (y j) →
          ¬ NonTail K 𝔞 M L (ν₀ : K.F) := hj
      push Not at hj'
      obtain ⟨ν₀, h1, h2⟩ := hj'
      exact ⟨ν₀, fun _ => ⟨h1, h2⟩⟩
  choose ν₀ hν₀ using hν
  set ε₂ : ℝ := ε / (3 * (s.card + 1)) with hε₂
  have hε₂pos : 0 < ε₂ := by positivity
  have hall : ∀ j : J, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ¬ P j →
      m j * c * sa x - ε₂ * sa x ≤
        ((dilSet K 𝔞 (normK K) x 𝒟 (gridN K 𝔞 M n (y j))).ncard : ℝ) := by
    intro j
    by_cases hj : P j
    · exact ⟨0, fun x _ h => absurd hj h⟩
    · obtain ⟨hmem, hnt⟩ := hν₀ j hj
      obtain ⟨x₀, hx₀⟩ := hN₀ n hnN₀ (ν₀ j) hnt 𝒟 h𝒟 ε₂ hε₂pos
      refine ⟨x₀, fun x hx _ => ?_⟩
      have h := (abs_le.1 (hx₀ x hx)).1
      have hcell : cellOf K 𝔞 M n (ν₀ j) = gridN K 𝔞 M n (y j) := gridN_eq_of_mem K 𝔞 hmem
      rw [hcell] at h
      have e : m j * c * sa x = (sn K 𝔞 (gridN K 𝔞 M n (y j))).toReal * (volume 𝒟).toReal *
          (betaK K / covolN K 𝔞) * sa x := by
        simp only [m, hc]; ring
      rw [e]
      linarith
  choose x₀ hx₀ using hall
  refine ⟨max 1 (∑ j ∈ s, |x₀ j|), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
  have hsa : 0 ≤ sa x := sa_nonneg hx0.le
  have hfin : (dilSet K 𝔞 (normK K) x 𝒟 Ω).Finite :=
    dilSet_finite K 𝔞 _ hx0 Ω (isCell_placeBounded K h𝒟)
  have hsum : ∑ j ∈ sg, (dilSet K 𝔞 (normK K) x 𝒟 (gridN K 𝔞 M n (y j))).ncard
      ≤ (dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard :=
    sum_ncard_le sg _ _ hfin (fun j _ => dilSet_mono_right K 𝔞 _ x 𝒟 (hBsub j))
      (fun i _ j _ hij => dilSet_disjoint K 𝔞 _ x 𝒟 (hBdisj i j hij))
  have hsum' : (∑ j ∈ sg, ((dilSet K 𝔞 (normK K) x 𝒟 (gridN K 𝔞 M n (y j))).ncard : ℝ))
      ≤ ((dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard : ℝ) := by exact_mod_cast hsum
  refine le_trans ?_ hsum'
  have hlow : ∑ j ∈ sg, (m j * c * sa x - ε₂ * sa x) ≤ ∑ j ∈ sg,
      ((dilSet K 𝔞 (normK K) x 𝒟 (gridN K 𝔞 M n (y j))).ncard : ℝ) := by
    refine Finset.sum_le_sum fun j hj => hx₀ j x ?_ (Finset.mem_filter.1 hj).2
    refine le_trans ?_ ((le_max_right _ _).trans hx)
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |x₀ j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_filter.1 hj).1)
  refine le_trans ?_ hlow
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hcard : (sg.card : ℝ) * ε₂ ≤ ε / 3 := by
    have h1 : (sg.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le s _
    have h2 : (s.card : ℝ) * ε₂ ≤ ε / 3 := by
      have h3 : (s.card : ℝ) / (s.card + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have e : (s.card : ℝ) * ε₂ = ε / 3 * ((s.card : ℝ) / (s.card + 1)) := by
        rw [hε₂]; field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) h3
    exact (mul_le_mul_of_nonneg_right h1 hε₂pos.le).trans h2
  have hcε : |c| * (2 * ε₁) ≤ 2 * ε / 3 := by
    rw [hε₁]
    have : |c| * (2 * (ε / (3 * (|c| + 1)))) = (2 * ε / 3) * (|c| / (|c| + 1)) := by
      field_simp
    rw [this]
    have h1 : |c| / (|c| + 1) ≤ 1 := by
      rw [div_le_one hcpos]; linarith
    exact mul_le_of_le_one_right (by positivity) h1
  have hdiff : (sn K 𝔞 Ω).toReal * c - |c| * (2 * ε₁) ≤ (∑ j ∈ sg, m j) * c := by
    have h1 : |(∑ j ∈ sg, m j) - (sn K 𝔞 Ω).toReal| ≤ 2 * ε₁ := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |((∑ j ∈ sg, m j) - (sn K 𝔞 Ω).toReal) * c| ≤ |c| * (2 * ε₁) := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    have h3 := (abs_le.1 h2).1
    linarith
  have e1 : (sn K 𝔞 Ω).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) * sa x
      = (sn K 𝔞 Ω).toReal * c * sa x := by rw [hc]; ring
  rw [e1]
  have h4 : ((sn K 𝔞 Ω).toReal * c - 2 * ε / 3) * sa x ≤ (∑ j ∈ sg, m j) * c * sa x :=
    mul_le_mul_of_nonneg_right (by linarith) hsa
  have h5 : (sg.card : ℝ) * (ε₂ * sa x) ≤ ε / 3 * sa x := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcard hsa
  linarith

/-- For `𝔞 = 0` the ideal `𝔫₀` is zero. -/
theorem n0_zero_eq (ν : K.F) (hν : ν ∈ n0 K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)) :
    ν = 0 := by
  have h := incl_n0_mem K 0 ν hν
  rw [zero_mul] at h
  have h0 : incl K ν = 0 := (FractionalIdeal.mem_zero_iff _).1 h
  exact (map_eq_zero (incl K)).1 h0

theorem zero_notMem_normK : (0 : K.F) ∉ normK K := by
  rintro ⟨z, hz, h⟩
  exact hz ((relNorm_eq_zero K).1 h)

/-- **Step 1 of the proof of Theorem `nc:thm:EQ`**: `nc:eq:EQdil` for `N(K^×) ∩ 𝔫₀` from
Proposition `nc:prop:onecell` (P) and the measure of the tail (P). The upper bound is obtained
from the lower bound for the complement of `Ω` and the count of all norms in `λ𝒟` (the
proposition for `M = 1`). -/
theorem eqDil_of_cells (h1 : OneCell K 𝔞) (h2 : TailMeasure K 𝔞) : EQDil K 𝔞 (normK K) := by
  intro M Ω 𝒟 hM hΩ hlev h𝒟 ε hε
  by_cases h𝔞 : 𝔞 = 0
  · -- the degenerate case: no norms, and `covol 𝔫₀ = 0`
    subst h𝔞
    refine ⟨1, fun x hx => ?_⟩
    have hempty : dilSet K 0 (normK K) x 𝒟 Ω = ∅ := by
      ext ν
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hN, ν', rfl, -, -⟩
      exact zero_notMem_normK K (n0_zero_eq K _ ν'.2 ▸ hN)
    have hcov : covolN K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) = 0 := by
      unfold covolN; simp
    rw [hempty, Set.ncard_empty, hcov, div_zero, mul_zero, zero_mul, Nat.cast_zero, sub_zero,
      abs_zero]
    exact mul_nonneg hε.le (sa_nonneg (by linarith))
  have hprob := isProb_sn K 𝔞
  have hlevc : LevelSetN K 𝔞 M Ωᶜ := fun δ δ' h => not_congr (hlev δ δ' h)
  obtain ⟨xa, hxa⟩ := lower_of_cells K 𝔞 h1 h2 h𝔞 hM hΩ hlev h𝒟 (by positivity : 0 < ε / 3)
  obtain ⟨xb, hxb⟩ := lower_of_cells K 𝔞 h1 h2 h𝔞 hM hΩ.compl hlevc h𝒟 (by positivity : 0 < ε / 3)
  obtain ⟨N₀, hN₀⟩ := h1 1 0 le_rfl
  obtain ⟨xc, hxc⟩ := hN₀ N₀ le_rfl (zeroN K 𝔞) (nonTail_one K 𝔞 0 _) 𝒟 h𝒟 (ε / 3)
    (by positivity)
  refine ⟨max 1 (max xa (max xb xc)), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
  have hxa' := hxa x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hxb' := hxb x ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hx)))
  have hxc' := hxc x ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hx)))
  rw [show cellOf K 𝔞 1 N₀ (zeroN K 𝔞) = Set.univ from gridN_one K 𝔞 N₀ _, measure_univ,
    ENNReal.toReal_one, one_mul] at hxc'
  have hsa : 0 ≤ sa x := sa_nonneg hx0.le
  have hb := isCell_placeBounded K h𝒟
  have hfin : ∀ Ω' : Set (NHat K 𝔞), (dilSet K 𝔞 (normK K) x 𝒟 Ω').Finite := fun Ω' =>
    dilSet_finite K 𝔞 _ hx0 Ω' hb
  have hadd : (dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard + (dilSet K 𝔞 (normK K) x 𝒟 Ωᶜ).ncard
      = (dilSet K 𝔞 (normK K) x 𝒟 Set.univ).ncard := by
    rw [← dilSet_union_compl K 𝔞 (normK K) x 𝒟 Ω]
    exact (Set.ncard_union_eq (dilSet_disjoint K 𝔞 _ x 𝒟 disjoint_compl_right) (hfin _)
      (hfin _)).symm
  have hadd' : ((dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard : ℝ) +
      ((dilSet K 𝔞 (normK K) x 𝒟 Ωᶜ).ncard : ℝ)
      = ((dilSet K 𝔞 (normK K) x 𝒟 Set.univ).ncard : ℝ) := by exact_mod_cast hadd
  have hcompl : (sn K 𝔞 Ωᶜ).toReal = 1 - (sn K 𝔞 Ω).toReal := by
    have := measure_add_measure_compl (μ := sn K 𝔞) hΩ.2.measurableSet
    rw [measure_univ] at this
    have h' := congrArg ENNReal.toReal this
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h'
    linarith
  rw [hcompl] at hxb'
  have hup := (abs_le.1 hxc').2
  rw [abs_le]
  constructor <;> linarith

/-- `EQ.Step1` from Proposition `nc:prop:onecell` and the measure of the tail. -/
theorem step1_of_cells (h1 : EQLiterature K → OneCell K 𝔞) (h2 : EQLiterature K → TailMeasure K 𝔞) :
    EQ.Step1 K 𝔞 :=
  fun hL => eqDil_of_cells K 𝔞 (h1 hL) (h2 hL)

end
end EQS
end PartIV
end ArithmeticRigidity

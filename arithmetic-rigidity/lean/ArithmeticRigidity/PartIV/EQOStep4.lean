/-
# Part IV, Proposition `nc:prop:onecell`: Steps 1 and 4 of the proof (the main terms, the constant)

Paper: `hexagon/part4.tex`, lines 1103 to 1165. See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`): `oneCell_of_steps`, Proposition
`nc:prop:onecell` in the form `EQS.OneCell K 𝔞` from

* `HasseA K 𝔞` (Lemma `nc:lem:hasse`(a)),
* `EtaMul K`, `LocConst K 𝔞`, `EtaRamSurj K` (properties of the symbols `η_v`, `v ∈ Ram`: (N)),
* `RamCount K` (`Ram` is finite, with `r` elements),
* `TwistNegligible K 𝔞` (Step 2 of the proof), `UntwistedCountU K 𝔞` (Step 3 of the proof),
* `CellMeasureEq K 𝔞` (Lemma `nc:lem:cellmeasure`).

This is Step 1 (`indicator_cong`, `count_eq`), the identification of the pairs `(φ, J)` with a
main term (`aligned_exists_unique`, `not_aligned_both`), their values `κ_J Y_a` (`twist_aligned`,
`twist_coaligned`), the sum `2^{|Ram ∩ V|} 1[η_v = 1 on the cell]` (`sum_coef`) and the
constant `2^{-r} 2^{1[r ≥ 1]} (1 + 1[r = 0]) b_K/ρ_F = β_K` (`const_eq`) of Step 4.
-/
import ArithmeticRigidity.PartIV.EQOBasic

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

/-! ## 1. The sums `Σ(φ η_J)` and `Y_a` -/

/-- `𝔫₀ ∩ λ𝒟 ∩ {ν : 𝔪_ν ∈ S}` (`λ^g = x`). -/
def baseSet (x : ℝ) (𝒟 : Set (mixedSpace K.F)) : Set K.F :=
  dilSet K 𝔞 (withIdeal K 𝔞 (SNorm K)) x 𝒟 Set.univ

/-- `Σ(φ η_J) = ∑_{ν ∈ 𝔫₀ ∩ λ𝒟, 𝔪_ν ∈ S_a} φ̄(c) φ(ν) η_J(ν)` (`nc:eq:countchar`), in the form
`∑ φ(g(ν)) η_J(ν)` over the `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ S` and `ν ∈ 𝒪_F ν₀ + Λ` (`φ(g(ν)) = 0`
unless `v(ν) = v(ν₀)` for all `v ∈ V`). -/
def twist (M N : ℕ) (ν₀ : K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F))
    (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) (J : Finset (PrimeF K)) : ℂ :=
  ∑ᶠ ν ∈ {ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν}, φ (gOf K 𝔞 M N ν₀ ν) * etaJ K J ν

/-- `ν ≡ u ν₀` modulo `Λ` for some `u ∈ 𝒪_F` that is a unit modulo `𝔮'`: for `ν ∈ 𝔫₀`, `ν₀` outside
the tail and `N ≥ L`, this says `v(ν) = v(ν₀)` for all `v ∈ V` (`𝔪_ν ∈ S_a` if `𝔪_ν ∈ S`). -/
def UnitRep (M N : ℕ) (ν₀ ν : K.F) : Prop :=
  ∃ u : 𝓞 K.F, IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u) ∧ ν - u • ν₀ ∈ lamSet K 𝔞 M N

/-- `Y_a = #{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a}` (Step 3), `a` the valuations of `ν₀`. -/
def Ycount (M N : ℕ) (ν₀ : K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F)) : ℕ :=
  ({ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ UnitRep K 𝔞 M N ν₀ ν}).ncard

/-- The pair `(φ, J)` gives an unramified local character `φ η_J`: `J ⊆ Ram ∩ V` and `φ = φ_J`,
the character of `G'` that is `η_J` on the units. -/
def Aligned (M N : ℕ) (ν₀ : K.F) (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) (J : Finset (PrimeF K)) : Prop :=
  (J : Set (PrimeF K)) ⊆ RamV K M ∧
    ∀ u : 𝓞 K.F, IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u) →
      φ (Ideal.Quotient.mk _ u) = etaJ K J (u : K.F)

/-! ## 2. The constants -/

/-- `v(𝔪_ν) = v(ν) - v(𝔫₀)` for `ν ∈ 𝔫₀ ∖ {0}`: the largest `j` with `ν ∈ 𝔭_v^j 𝔫₀`. -/
def valAt (v : PrimeF K) (ν : K.F) : ℕ := sSup {j | MemPow K 𝔞 v j ν}

/-- `d_v(j)`: `q_v^{-j}(1 - q_v⁻¹)` if `v` is split or ramified, `q_v^{-j}(1 - q_v⁻²)` if `v` is
inert and `j` even, `0` if `v` is inert and `j` odd. -/
def dLoc (v : PrimeF K) (j : ℕ) : ℝ :=
  if IsSplitPrime K v ∨ IsRamPrime K v then ((qv K v : ℝ) ^ j)⁻¹ * (1 - (qv K v : ℝ)⁻¹)
  else if Even j then ((qv K v : ℝ) ^ j)⁻¹ * (1 - ((qv K v : ℝ) ^ 2)⁻¹) else 0

/-- `d_a = ∏_{v ∈ V} d_v(a_v)`, `V` the primes of `F` dividing `M`, `a_v = v(𝔪_{ν₀})`. -/
def dA (M : ℕ) (ν₀ : K.F) : ℝ := ∏ᶠ (v : PrimeF K) (_ : DivM K M v), dLoc K v (valAt K 𝔞 v ν₀)

/-- `b_K/ρ_F = √(L(1,χ) E/(π ρ_F))` (`b_K = √(ρ_F L(1,χ) E/π)`), so that `β_K = 2^{1-r} b_K/ρ_F`. -/
def bRho : ℝ := Real.sqrt (LOneChi K * eulerE K / (Real.pi * residueF K))

theorem betaK_eq : betaK K = (2 : ℝ) ^ (1 - (numRam K : ℤ)) * bRho K := rfl

/-! ## 3. The hypotheses -/

/-- **(P) Lemma `nc:lem:hasse`(a)**: for `ν ∈ 𝔫₀ ∖ {0}` positive at every Euclidean place,
`ν ∈ N(K^×)` if and only if `𝔪_ν ∈ S` and `η_v(ν) = 1` for all `v ∈ Ram`; and if `𝔪_ν ∈ S` then
`η_Ram(ν) = 1` (the number of `v ∈ Ram` with `η_v(ν) = -1` is even). -/
def HasseA : Prop :=
  ∀ ν : K.F, ν ∈ n0 K 𝔞 → ν ≠ 0 → (∀ ρ : InfinitePlace K.F, IsNormAtInf K ρ ν) →
    (ν ∈ normK K ↔ ν ∈ withIdeal K 𝔞 (SNorm K) ∧
      ∀ v : PrimeF K, IsRamPrime K v → IsLocalNorm K v (ν : v.adicCompletion K.F)) ∧
    (ν ∈ withIdeal K 𝔞 (SNorm K) →
      Even ({v : PrimeF K | IsRamPrime K v ∧ ¬ IsLocalNorm K v (ν : v.adicCompletion K.F)}).ncard)

/-- **(N)**: `η_v` is multiplicative on `F^×` for `v ∈ Ram` (from `LocalSymbols`:
`etaMul_of_localSymbols`). -/
def EtaMul : Prop :=
  ∀ v : PrimeF K, IsRamPrime K v → ∀ a b : K.F, a ≠ 0 → b ≠ 0 →
    eta K v (a * b) = eta K v a * eta K v b

/-- **(P) `η_v` is constant on the local cell** (Lemma `nc:lem:cellmeasure`, first sentence: "if `v`
is ramified, `η_v` is constant on the local cell because `k_v ≥ f_v`"; from (N), `η_v = 1` on
`1 + 𝔭_v^{f_v}`): for `N ≥ N₀(M, L)` (the paper: `N₀ = L + max f_v`), `ν₀ ∈ 𝔫₀` outside the tail
`𝒵_L` and `v ∈ Ram ∩ V`: `ν₀ ∉ Λ` (so `𝔮' ≠ (1)`), and if `ν ≡ u ν₀` modulo `Λ` with `u` a unit
modulo `𝔮'` (then `ν/(u ν₀) ∈ 1 + 𝔭_v^{k_v}`, `k_v = N e_v - a_v ≥ f_v`) then
`η_v(ν) = η_v(u) η_v(ν₀)`. -/
def LocConst : Prop :=
  ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    ∀ v : PrimeF K, v ∈ RamV K M → (ν₀ : K.F) ∉ lamSet K 𝔞 M N ∧
      ∀ (u : 𝓞 K.F) (ν : K.F), IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u) →
        ν - u • (ν₀ : K.F) ∈ lamSet K 𝔞 M N → eta K v ν = eta K v (u : K.F) * eta K v (ν₀ : K.F)

/-- **(P) `η_Ram` is not trivial on the units at a finite set of primes** (used in Step 4: "for
`r ≥ 1` the two families of pairs `(φ, J)` are disjoint", since `η_v` is ramified for `v ∈ Ram`;
from (N), a unit of `𝒪_v` that is not a norm, and the Chinese remainder theorem): if `Ram ≠ ∅`
then for every nonzero ideal `𝔠` of `𝒪_F` there is `u ∈ 𝒪_F` prime to `𝔠` with `η_Ram(u) = -1`. -/
def EtaRamSurj : Prop :=
  ∀ 𝔠 : Ideal (𝓞 K.F), 𝔠 ≠ ⊥ → ∀ Rf : Finset (PrimeF K), (Rf : Set (PrimeF K)) = Ram K →
    Rf.Nonempty → ∃ u : 𝓞 K.F, IsUnit (Ideal.Quotient.mk 𝔠 u) ∧ etaJ K Rf (u : K.F) = -1

/-- **(P) `Ram` is finite and has `r` elements** (`r = numRam K` counts the ramified primes of
`K`; a ramified prime of `F` has exactly one prime of `K` above it). -/
def RamCount : Prop := (Ram K).Finite ∧ (Ram K).ncard = numRam K

/-- **(P) Step 2 of the proof of Proposition `nc:prop:onecell`**: if neither `α = φ η_J` nor
`α η_Ram = φ η_{Ram ∖ J}` is unramified, then `Σ(α) = o(λ^g/√(log λ))`. (From Lemmas
`nc:lem:char`, `nc:lem:dirichlet`(b), `nc:lem:weak`(ii), `nc:lem:G0`.) -/
def TwistNegligible : Prop :=
  ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 →
    ∀ (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) (J J' : Finset (PrimeF K)), Disjoint J J' →
      ((J ∪ J' : Finset (PrimeF K)) : Set (PrimeF K)) = Ram K →
      ¬ Aligned K 𝔞 M N ν₀ φ J → ¬ Aligned K 𝔞 M N ν₀ φ J' →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ‖twist K 𝔞 M N ν₀ x 𝒟 φ J‖ ≤ ε * sa x

/-- **(P) Step 3 of the proof of Proposition `nc:prop:onecell`** (the untwisted count):
`Y_a = (d_a (b_K/ρ_F)(1 + 1[r = 0]) Leb(𝒟) + o(1)) λ^g/(covol(𝔫₀) √(g log λ))`. (From Lemmas
`nc:lem:dirichlet`(a), (c), `nc:lem:weak`(i), (iii), `nc:lem:G0`.) The set `S_a` in the form
`UnitRep`, which for `ν ∈ 𝔫₀` forces `v(ν) = v(ν₀)` at all `v ∈ V` (`unitRep_memPow_iff` in `EQOLocal.lean`). -/
def UntwistedCountU : Prop :=
  ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      |(Ycount K 𝔞 M N ν₀ x 𝒟 : ℝ) - dA K 𝔞 M ν₀ * bRho K * (if Ram K = ∅ then 2 else 1) *
        (volume 𝒟).toReal / covolN K 𝔞 * sa x| ≤ ε * sa x

/-- **(P) Lemma `nc:lem:cellmeasure`**: `𝗇_M(C(a, c)) = d_a 2^{|Ram ∩ V|}/|G'|` if `η_v = 1` on the
cell for all `v ∈ Ram ∩ V`, and `0` otherwise; for the cell of `ν₀` outside the tail, of level
`N ≥ N₀`, with `|G'| = |(𝒪_F/𝔮')^×|`; for `𝔞 ≠ 0`. -/
def CellMeasureEq : Prop :=
  𝔞 ≠ 0 → ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    (sn K 𝔞 (cellOf K 𝔞 M N ν₀)).toReal =
      dA K 𝔞 M ν₀ * 2 ^ (RamV K M).ncard / (Nat.card (RQ K 𝔞 M N ν₀)ˣ : ℝ) *
        (if ∀ v ∈ RamV K M, IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F) then 1 else 0)

/-! ## 4. The elements of `𝔫₀ ∩ λ𝒟` -/

theorem baseSet_finite {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)} (h𝒟 : IsCell K 𝒟) :
    (baseSet K 𝔞 x 𝒟).Finite :=
  dilSet_finite K 𝔞 _ hx _ (isCell_placeBounded K h𝒟)

/-- An element of a dilated cell is nonzero and positive at the Euclidean places. -/
theorem cell_facts {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)} (h𝒟 : IsCell K 𝒟) {ν : K.F}
    (h : dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν) ∈ 𝒟) :
    ν ≠ 0 ∧ ∀ ρ : InfinitePlace K.F, IsNormAtInf K ρ ν := by
  obtain ⟨I, P, hI, hP, rfl⟩ := h𝒟
  have hl := EQ.lam_pos K hx
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun ρ hρ => ?_⟩
  · rintro rfl
    obtain ⟨ρ⟩ := (inferInstance : Nonempty (InfinitePlace K.F))
    by_cases hρ : IsReal ρ
    · have h3 := h1 ⟨ρ, hρ⟩
      have h4 : (dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F (0 : K.F))).1 ⟨ρ, hρ⟩ = 0 := by
        show (mixedEmbedding K.F (0 : K.F)).1 ⟨ρ, hρ⟩ / EQ.lam K x = 0
        rw [map_zero]; simp
      rw [h4] at h3
      rcases (hI ⟨ρ, hρ⟩).2.2 with h5 | h5
      · exact lt_irrefl (0 : ℝ) (Set.mem_Ioi.1 (h5 h3))
      · exact lt_irrefl (0 : ℝ) (Set.mem_Iio.1 (h5.2 h3))
    · have hρ' : IsComplex ρ := not_isReal_iff_isComplex.1 hρ
      have h3 := h2 ⟨ρ, hρ'⟩
      have h4 : (dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F (0 : K.F))).2 ⟨ρ, hρ'⟩ = 0 := by
        show (mixedEmbedding K.F (0 : K.F)).2 ⟨ρ, hρ'⟩ / ((EQ.lam K x : ℝ) : ℂ) = 0
        rw [map_zero]; simp
      rw [h4] at h3
      obtain ⟨r₁, r₂, α₁, α₂, hr, -, -, -, hPρ⟩ := hP ⟨ρ, hρ'⟩
      rw [hPρ] at h3
      have := h3.1
      rw [norm_zero] at this
      exact absurd this (not_lt.2 hr)
  · have h3 := h1 ⟨ρ, hρ.1⟩
    have h4 : (dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν)).1 ⟨ρ, hρ.1⟩ =
        (mixedEmbedding K.F ν).1 ⟨ρ, hρ.1⟩ / EQ.lam K x := rfl
    rw [h4] at h3
    rcases (hI ⟨ρ, hρ.1⟩).2.2 with h5 | h5
    · have h6 : 0 < (mixedEmbedding K.F ν).1 ⟨ρ, hρ.1⟩ / EQ.lam K x := h5 h3
      exact (div_pos_iff_of_pos_right hl).1 h6
    · exact absurd h5.1 hρ.2

theorem mem_baseSet {x : ℝ} {𝒟 : Set (mixedSpace K.F)} {ν : K.F} :
    ν ∈ baseSet K 𝔞 x 𝒟 ↔ ν ∈ withIdeal K 𝔞 (SNorm K) ∧ ν ∈ n0 K 𝔞 ∧
      dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν) ∈ 𝒟 := by
  constructor
  · rintro ⟨h1, ν', rfl, h3, -⟩
    exact ⟨h1, ν'.2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨ν, h2⟩, rfl, h3, trivial⟩

/-- The set counted in `OneCell` is the set of the `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ S` that are norms
and congruent to `ν₀` modulo `Λ`. -/
theorem dilSet_eq {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)} (h𝒟 : IsCell K 𝒟) (M N : ℕ)
    (ν₀ : n0 K 𝔞) :
    dilSet K 𝔞 (normK K) x 𝒟 (cellOf K 𝔞 M N ν₀) =
      {ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ ν ∈ normK K ∧ ν - (ν₀ : K.F) ∈ lamSet K 𝔞 M N} := by
  ext ν
  constructor
  · rintro ⟨h1, ν', rfl, h3, h4⟩
    have hne := (cell_facts K hx h𝒟 h3).1
    have h𝔞 : 𝔞 ≠ 0 := by
      rintro rfl
      exact hne (n0_zero_eq K _ ν'.2)
    obtain ⟨𝔪, h𝔪⟩ := exists_mIdeal K 𝔞 h𝔞 ν'.2
    refine ⟨(mem_baseSet K 𝔞).2 ⟨⟨𝔪, mem_SNorm_of_norm K 𝔞 h𝔞 h𝔪 h1, h𝔪⟩, ν'.2, h3⟩, h1, ?_⟩
    exact (mem_cellOf_iff_lamSet K 𝔞 M N ν' ν₀).1 h4
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨-, h4, h5⟩ := (mem_baseSet K 𝔞).1 h1
    exact ⟨h2, ⟨ν, h4⟩, rfl, h5, (mem_cellOf_iff_lamSet K 𝔞 M N ⟨ν, h4⟩ ν₀).2 h3⟩

/-- For `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ S`: `1[ν ∈ N(K^×)] = 2^{-r} ∑_{J ⊆ Ram} η_J(ν)`
(Lemma `nc:lem:hasse`(a)). -/
theorem indicator_norm (hH : HasseA K 𝔞) {Rf : Finset (PrimeF K)}
    (hRf : (Rf : Set (PrimeF K)) = Ram K) {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (h𝒟 : IsCell K 𝒟) {ν : K.F} (hν : ν ∈ baseSet K 𝔞 x 𝒟) :
    (if ν ∈ normK K then (1 : ℂ) else 0) =
      ((2 : ℂ) ^ Rf.card)⁻¹ * ∑ J ∈ Rf.powerset, etaJ K J ν := by
  obtain ⟨h1, h2, h3⟩ := (mem_baseSet K 𝔞).1 hν
  obtain ⟨hne, hpos⟩ := cell_facts K hx h𝒟 h3
  have hA := (hH ν h2 hne hpos).1
  have hiff : ν ∈ normK K ↔ ∀ v ∈ Rf, IsLocalNorm K v (ν : v.adicCompletion K.F) := by
    rw [hA]
    constructor
    · intro h v hv
      exact h.2 v (by have : v ∈ (Rf : Set (PrimeF K)) := hv; rwa [hRf] at this)
    · intro h
      exact ⟨h1, fun v hv => h v (by
        have : v ∈ (Rf : Set (PrimeF K)) := by rw [hRf]; exact hv
        exact this)⟩
  rw [sum_etaJ_powerset]
  have h2ne : ((2 : ℂ) ^ Rf.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hn : ν ∈ normK K
  · rw [if_pos hn, if_pos (hiff.1 hn), inv_mul_cancel₀ h2ne]
  · rw [if_neg hn, if_neg (fun h => hn (hiff.2 h)), mul_zero]

/-- `η_Ram(ν) = 1` for `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ S` (Lemma `nc:lem:hasse`(a)). -/
theorem etaJ_ram_eq_one (hH : HasseA K 𝔞) {Rf : Finset (PrimeF K)}
    (hRf : (Rf : Set (PrimeF K)) = Ram K) {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (h𝒟 : IsCell K 𝒟) {ν : K.F} (hν : ν ∈ baseSet K 𝔞 x 𝒟) : etaJ K Rf ν = 1 := by
  obtain ⟨h1, h2, h3⟩ := (mem_baseSet K 𝔞).1 hν
  obtain ⟨hne, hpos⟩ := cell_facts K hx h𝒟 h3
  have hE := (hH ν h2 hne hpos).2 h1
  have hset : {v : PrimeF K | IsRamPrime K v ∧ ¬ IsLocalNorm K v (ν : v.adicCompletion K.F)} =
      ((Rf.filter fun v => ¬ IsLocalNorm K v (ν : v.adicCompletion K.F) : Finset (PrimeF K)) :
        Set (PrimeF K)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    have : v ∈ Rf ↔ IsRamPrime K v := by
      have h : v ∈ (Rf : Set (PrimeF K)) ↔ v ∈ Ram K := by rw [hRf]
      exact h
    rw [this]
  rw [hset, Set.ncard_coe_finset] at hE
  unfold etaJ eta
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  exact hE.neg_one_pow

/-! ## 5. The pairs `(φ, J)` with a main term -/

section Pairs

variable {K 𝔞}
variable {M N : ℕ} {ν₀ : K.F}

/-- `η_v` is constant on the cell of `ν₀`, for `v ∈ Ram ∩ V` (the conclusion of `LocConst`). -/
def LC (M N : ℕ) (ν₀ : K.F) : Prop :=
  ∀ v : PrimeF K, v ∈ RamV K M → ν₀ ∉ lamSet K 𝔞 M N ∧
    ∀ (u : 𝓞 K.F) (ν : K.F), IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u) →
      ν - u • ν₀ ∈ lamSet K 𝔞 M N → eta K v ν = eta K v (u : K.F) * eta K v ν₀

theorem unitRep_iff {ν : K.F} :
    UnitRep K 𝔞 M N ν₀ ν ↔ Rep K 𝔞 M N ν₀ ν ∧ IsUnit (gOf K 𝔞 M N ν₀ ν) := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, h⟩, by rwa [gOf_eq K 𝔞 h]⟩
  · rintro ⟨⟨u, h⟩, hg⟩
    exact ⟨u, by rwa [gOf_eq K 𝔞 h] at hg, h⟩

theorem etaJ_cell (hLC : LC (𝔞 := 𝔞) M N ν₀) {J : Finset (PrimeF K)}
    (hJ : (J : Set (PrimeF K)) ⊆ RamV K M) {u : 𝓞 K.F} {ν : K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u)) (h : ν - u • ν₀ ∈ lamSet K 𝔞 M N) :
    etaJ K J ν = etaJ K J (u : K.F) * etaJ K J ν₀ := by
  unfold etaJ
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v hv => (hLC v (hJ hv)).2 u ν hu h

/-- A unit modulo `𝔮'` is nonzero, if `ν₀ ∉ Λ`. -/
theorem unit_ne_zero (h0 : ν₀ ∉ lamSet K 𝔞 M N) {u : 𝓞 K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u)) : (u : K.F) ≠ 0 := by
  intro h
  have hu0 : u = 0 := by exact_mod_cast h
  rw [hu0, map_zero, isUnit_zero_iff] at hu
  have h1 : (1 : 𝓞 K.F) ∈ qIdeal K 𝔞 M N ν₀ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact hu.symm
  rw [mem_qIdeal, one_smul] at h1
  exact h0 h1

/-- `η_v(u)` depends only on the class of `u` modulo `𝔮'`, for `v ∈ Ram ∩ V` and units `u`. -/
theorem eta_congr (hLC : LC (𝔞 := 𝔞) M N ν₀) {v : PrimeF K} (hv : v ∈ RamV K M) {u u' : 𝓞 K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u))
    (h : Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u = Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u') :
    eta K v (u : K.F) = eta K v (u' : K.F) := by
  have hu' : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u') := h ▸ hu
  have h1 : u' • ν₀ - u • ν₀ ∈ lamSet K 𝔞 M N := by
    rw [← sub_smul]
    exact mem_qIdeal K 𝔞 |>.1 (Ideal.Quotient.eq.1 h.symm)
  have h2 : u' • ν₀ - u' • ν₀ ∈ lamSet K 𝔞 M N := by rw [sub_self]; exact zero_mem _
  have e1 := (hLC v hv).2 u (u' • ν₀) hu h1
  have e2 := (hLC v hv).2 u' (u' • ν₀) hu' h2
  rw [e1] at e2
  exact mul_right_cancel₀ (eta_ne_zero K v ν₀) e2

theorem etaJ_congr (hLC : LC (𝔞 := 𝔞) M N ν₀) {J : Finset (PrimeF K)}
    (hJ : (J : Set (PrimeF K)) ⊆ RamV K M) {u u' : 𝓞 K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u))
    (h : Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u = Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u') :
    etaJ K J (u : K.F) = etaJ K J (u' : K.F) :=
  Finset.prod_congr rfl fun v hv => eta_congr hLC (hJ hv) hu h

/-- The value of one term of `Σ(φ_J η_J)`: `φ_J(g(ν)) η_J(ν) = η_J(ν₀)` if `v(ν) = v(ν₀)` on `V`,
and `0` otherwise (`κ_J` of Step 4, relative to `ν₀`). -/
theorem term_aligned (hLC : LC (𝔞 := 𝔞) M N ν₀) {φ : MulChar (RQ K 𝔞 M N ν₀) ℂ}
    {J : Finset (PrimeF K)} (hA : Aligned K 𝔞 M N ν₀ φ J) {ν : K.F} (hR : Rep K 𝔞 M N ν₀ ν) :
    φ (gOf K 𝔞 M N ν₀ ν) * etaJ K J ν = if UnitRep K 𝔞 M N ν₀ ν then etaJ K J ν₀ else 0 := by
  obtain ⟨u, hu⟩ := hR
  rw [gOf_eq K 𝔞 hu]
  by_cases hunit : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u)
  · rw [if_pos ⟨u, hunit, hu⟩, hA.2 u hunit, etaJ_cell hLC hA.1 hunit hu, ← mul_assoc,
      etaJ_mul_self, one_mul]
  · rw [MulChar.map_nonunit _ hunit, zero_mul, if_neg]
    rintro ⟨u', hu', h'⟩
    have := gOf_eq K 𝔞 hu
    rw [gOf_eq K 𝔞 h'] at this
    exact hunit (this ▸ hu')

/-- For `J ⊆ Ram ∩ V` there is exactly one character `φ = φ_J` of `G'` with `φ η_J` unramified
("it exists because `k_v ≥ f_v`"). -/
theorem aligned_exists_unique (hMul : EtaMul K) (hLC : LC (𝔞 := 𝔞) M N ν₀) {J : Finset (PrimeF K)}
    (hJ : (J : Set (PrimeF K)) ⊆ RamV K M) : ∃! φ : MulChar (RQ K 𝔞 M N ν₀) ℂ,
      Aligned K 𝔞 M N ν₀ φ J := by
  have hmk : ∀ g : RQ K 𝔞 M N ν₀, Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) (Quotient.out g) = g :=
    fun g => Ideal.Quotient.mk_out g
  have hunit : ∀ g : (RQ K 𝔞 M N ν₀)ˣ,
      IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) (Quotient.out (g : RQ K 𝔞 M N ν₀))) := by
    intro g; rw [hmk]; exact g.isUnit
  have hne : ∀ a : K.F, etaJ K J a ≠ 0 := fun a h => by
    have := etaJ_mul_self K J a; rw [h, mul_zero] at this; exact zero_ne_one this
  have hmul : ∀ u u' : 𝓞 K.F, IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u) →
      IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u') →
      etaJ K J ((u * u' : 𝓞 K.F) : K.F) = etaJ K J (u : K.F) * etaJ K J (u' : K.F) := by
    intro u u' hu hu'
    unfold etaJ
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have h0 := (hLC v (hJ hv)).1
    have := hMul v (hJ hv).1 (u : K.F) (u' : K.F) (unit_ne_zero h0 hu) (unit_ne_zero h0 hu')
    rw [← this]; push_cast; rfl
  have hone : etaJ K J ((1 : 𝓞 K.F) : K.F) = 1 := by
    have h1 := hmul 1 1 (by rw [map_one]; exact isUnit_one) (by rw [map_one]; exact isUnit_one)
    rw [mul_one] at h1
    have h2 := etaJ_mul_self K J ((1 : 𝓞 K.F) : K.F)
    rw [← h1] at h2; exact h2
  let f : (RQ K 𝔞 M N ν₀)ˣ →* ℂˣ :=
    { toFun := fun g => Units.mk0 (etaJ K J ((Quotient.out (g : RQ K 𝔞 M N ν₀) : 𝓞 K.F) : K.F))
        (hne _)
      map_one' := by
        apply Units.ext
        show etaJ K J ((Quotient.out ((1 : (RQ K 𝔞 M N ν₀)ˣ) : RQ K 𝔞 M N ν₀) : 𝓞 K.F) : K.F) = 1
        rw [etaJ_congr hLC hJ (hunit 1) (u' := 1) (by rw [hmk, map_one]; rfl), hone]
      map_mul' := by
        intro g g'
        apply Units.ext
        show etaJ K J ((Quotient.out ((g * g' : (RQ K 𝔞 M N ν₀)ˣ) : RQ K 𝔞 M N ν₀) : 𝓞 K.F) : K.F) =
          etaJ K J ((Quotient.out (g : RQ K 𝔞 M N ν₀) : 𝓞 K.F) : K.F) *
            etaJ K J ((Quotient.out (g' : RQ K 𝔞 M N ν₀) : 𝓞 K.F) : K.F)
        rw [← hmul _ _ (hunit g) (hunit g')]
        exact etaJ_congr hLC hJ (hunit (g * g')) (by rw [hmk, map_mul, hmk, hmk]; rfl) }
  refine ⟨MulChar.ofUnitHom f, ⟨hJ, fun u hu => ?_⟩, fun φ' hφ' => ?_⟩
  · have h1 : Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u = (hu.unit : RQ K 𝔞 M N ν₀) := hu.unit_spec.symm
    rw [h1, MulChar.ofUnitHom_coe]
    show etaJ K J ((Quotient.out (hu.unit : RQ K 𝔞 M N ν₀) : 𝓞 K.F) : K.F) = _
    exact etaJ_congr hLC hJ (hunit hu.unit) (by rw [hmk]; exact hu.unit_spec)
  · refine MulChar.ext fun g => ?_
    rw [MulChar.ofUnitHom_coe]
    have h2 := hφ'.2 (Quotient.out (g : RQ K 𝔞 M N ν₀)) (hunit g)
    rw [hmk] at h2
    rw [h2]; rfl

/-- For `r ≥ 1` the two families of pairs `(φ, J)` are disjoint: `φ η_J` and `φ η_{Ram ∖ J}`
are not both unramified. -/
theorem not_aligned_both (hS : EtaRamSurj K) (hq : qIdeal K 𝔞 M N ν₀ ≠ ⊥) {Rf : Finset (PrimeF K)}
    (hRf : (Rf : Set (PrimeF K)) = Ram K) (hne : Rf.Nonempty) {J J' : Finset (PrimeF K)}
    (hd : Disjoint J J') (hJ : J ∪ J' = Rf) {φ : MulChar (RQ K 𝔞 M N ν₀) ℂ}
    (h1 : Aligned K 𝔞 M N ν₀ φ J) (h2 : Aligned K 𝔞 M N ν₀ φ J') : False := by
  obtain ⟨u, hu, hη⟩ := hS _ hq Rf hRf hne
  have e1 := h1.2 u hu
  have e2 := h2.2 u hu
  rw [← hJ, etaJ_union K hd, ← e1, ← e2, e1, etaJ_mul_self] at hη
  norm_num at hη

end Pairs

/-! ## 6. The sums over `ν` -/

theorem finsum_mem_ite_const {α : Type*} {s : Set α} (hs : s.Finite) (P : α → Prop) (c : ℂ) :
    ∑ᶠ a ∈ s, (if P a then c else 0) = c * (({a | a ∈ s ∧ P a}).ncard : ℂ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a; simp

theorem finsum_mem_and {α : Type*} {s : Set α} (hs : s.Finite) (P : α → Prop) (f : α → ℂ) :
    ∑ᶠ a ∈ {a | a ∈ s ∧ P a}, f a = ∑ a ∈ hs.toFinset, if P a then f a else 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum f (hs.subset (Set.sep_subset s P)),
    ← Finset.sum_filter]
  congr 1
  ext a; simp

section Sums

variable {K 𝔞}
variable {M N : ℕ} {ν₀ : K.F} {x : ℝ} {𝒟 : Set (mixedSpace K.F)}

/-- `Σ(φ_J η_J) = κ_J Y_a` (Step 4), in the form `η_J(ν₀) Y_a`. -/
theorem twist_aligned (hx : 0 < x) (h𝒟 : IsCell K 𝒟) (hLC : LC (𝔞 := 𝔞) M N ν₀)
    {φ : MulChar (RQ K 𝔞 M N ν₀) ℂ} {J : Finset (PrimeF K)} (hA : Aligned K 𝔞 M N ν₀ φ J) :
    twist K 𝔞 M N ν₀ x 𝒟 φ J = etaJ K J ν₀ * (Ycount K 𝔞 M N ν₀ x 𝒟 : ℂ) := by
  have hfin : ({ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν}).Finite :=
    (baseSet_finite K 𝔞 hx h𝒟).subset (Set.sep_subset _ _)
  unfold twist Ycount
  rw [finsum_mem_congr rfl (fun ν (hν : ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν) =>
    term_aligned hLC hA hν.2), finsum_mem_ite_const hfin]
  congr 3
  ext ν
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, (unitRep_iff.1 h3).1⟩, h3⟩

/-- `Σ(φ_{J'} η_J) = Σ(φ_{J'} η_{J'}) = κ_{J'} Y_a` for `J' = Ram ∖ J` (Step 4, by `nc:eq:Jswap`). -/
theorem twist_coaligned (hH : HasseA K 𝔞) (hx : 0 < x) (h𝒟 : IsCell K 𝒟)
    (hLC : LC (𝔞 := 𝔞) M N ν₀) {Rf : Finset (PrimeF K)} (hRf : (Rf : Set (PrimeF K)) = Ram K)
    {J J' : Finset (PrimeF K)} (hd : Disjoint J J') (hJ : J ∪ J' = Rf)
    {φ : MulChar (RQ K 𝔞 M N ν₀) ℂ} (hA : Aligned K 𝔞 M N ν₀ φ J') :
    twist K 𝔞 M N ν₀ x 𝒟 φ J = etaJ K J' ν₀ * (Ycount K 𝔞 M N ν₀ x 𝒟 : ℂ) := by
  rw [← twist_aligned hx h𝒟 hLC hA]
  unfold twist
  refine finsum_mem_congr rfl fun ν (hν : ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν) => ?_
  have h1 := etaJ_ram_eq_one K 𝔞 hH hRf hx h𝒟 hν.1
  rw [← hJ, etaJ_union K hd] at h1
  have h2 : etaJ K J ν = etaJ K J' ν := by
    calc etaJ K J ν = etaJ K J ν * (etaJ K J' ν * etaJ K J' ν) := by
          rw [etaJ_mul_self, mul_one]
      _ = etaJ K J ν * etaJ K J' ν * etaJ K J' ν := by ring
      _ = etaJ K J' ν := by rw [h1, one_mul]
  rw [h2]

/-- `nc:eq:countchar`: the count of the proposition is
`2^{-r} |G'|⁻¹ ∑_{J ⊆ Ram} ∑_φ Σ(φ η_J)`. -/
theorem count_eq (hH : HasseA K 𝔞) {Rf : Finset (PrimeF K)}
    (hRf : (Rf : Set (PrimeF K)) = Ram K) (hx : 0 < x) (h𝒟 : IsCell K 𝒟) (ν₁ : n0 K 𝔞)
    [Finite (RQ K 𝔞 M N (ν₁ : K.F))] [Fintype (MulChar (RQ K 𝔞 M N (ν₁ : K.F)) ℂ)] :
    ((dilSet K 𝔞 (normK K) x 𝒟 (cellOf K 𝔞 M N ν₁)).ncard : ℂ) =
      ((2 : ℂ) ^ Rf.card)⁻¹ * (Nat.card (RQ K 𝔞 M N (ν₁ : K.F))ˣ : ℂ)⁻¹ *
        ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₁ : K.F)) ℂ,
          twist K 𝔞 M N (ν₁ : K.F) x 𝒟 φ J := by
  have hfin := baseSet_finite K 𝔞 hx h𝒟
  have h1 : ((dilSet K 𝔞 (normK K) x 𝒟 (cellOf K 𝔞 M N ν₁)).ncard : ℂ) =
      ∑ ν ∈ hfin.toFinset, (if ν ∈ normK K then (1 : ℂ) else 0) *
        (if ν - (ν₁ : K.F) ∈ lamSet K 𝔞 M N then (1 : ℂ) else 0) := by
    rw [dilSet_eq K 𝔞 hx h𝒟]
    have := finsum_mem_ite_const hfin
      (fun ν => ν ∈ normK K ∧ ν - (ν₁ : K.F) ∈ lamSet K 𝔞 M N) 1
    rw [one_mul] at this
    rw [← this, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases ha : ν ∈ normK K <;> by_cases hb : ν - (ν₁ : K.F) ∈ lamSet K 𝔞 M N <;> simp [ha, hb]
  rw [h1]
  have h2 : ∀ (J : Finset (PrimeF K)) (φ : MulChar (RQ K 𝔞 M N (ν₁ : K.F)) ℂ),
      twist K 𝔞 M N (ν₁ : K.F) x 𝒟 φ J = ∑ ν ∈ hfin.toFinset,
        if Rep K 𝔞 M N (ν₁ : K.F) ν then φ (gOf K 𝔞 M N (ν₁ : K.F) ν) * etaJ K J ν else 0 :=
    fun J φ => finsum_mem_and hfin _ _
  simp only [h2]
  rw [Finset.sum_congr rfl fun J _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' : ν ∈ baseSet K 𝔞 x 𝒟 := hfin.mem_toFinset.1 hν
  rw [indicator_norm K 𝔞 hH hRf hx h𝒟 hν', indicator_cong K 𝔞 M N (ν₁ : K.F) ν]
  by_cases hR : Rep K 𝔞 M N (ν₁ : K.F) ν
  · simp only [if_pos hR, one_mul]
    have h3 : ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₁ : K.F)) ℂ,
        φ (gOf K 𝔞 M N (ν₁ : K.F) ν) * etaJ K J ν =
        (∑ J ∈ Rf.powerset, etaJ K J ν) *
          ∑ φ : MulChar (RQ K 𝔞 M N (ν₁ : K.F)) ℂ, φ (gOf K 𝔞 M N (ν₁ : K.F) ν) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun φ _ => mul_comm _ _
    rw [h3]
    ring
  · simp only [if_neg hR, zero_mul, mul_zero, Finset.sum_const_zero]

end Sums

/-! ## 7. Step 4: the main terms -/

section Main

variable {K 𝔞}
variable {M N : ℕ} {ν₀ : K.F} {𝒟 : Set (mixedSpace K.F)}

/-- The coefficient of `Y_a` in `Σ(φ η_J)`: `κ_J` if `φ η_J` is unramified, plus `κ_{Ram ∖ J}` if
`r ≥ 1` and `φ η_{Ram ∖ J}` is unramified. -/
def coef (M N : ℕ) (ν₀ : K.F) (Rf : Finset (PrimeF K)) (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ)
    (J : Finset (PrimeF K)) : ℂ :=
  (if Aligned K 𝔞 M N ν₀ φ J then etaJ K J ν₀ else 0) +
    (if Rf.Nonempty ∧ Aligned K 𝔞 M N ν₀ φ (Rf \ J) then etaJ K (Rf \ J) ν₀ else 0)

/-- Every `Σ(φ η_J)` is `coef · Y_a + o(λ^g/√log λ)`: exactly for the pairs with a main term
(Step 4), by Step 2 for the others. -/
theorem twist_main (hH : HasseA K 𝔞) (hS : EtaRamSurj K) (hq : qIdeal K 𝔞 M N ν₀ ≠ ⊥)
    (hLC : LC (𝔞 := 𝔞) M N ν₀) {Rf : Finset (PrimeF K)} (hRf : (Rf : Set (PrimeF K)) = Ram K)
    (h𝒟 : IsCell K 𝒟)
    (h2 : ∀ (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) (J J' : Finset (PrimeF K)), Disjoint J J' →
      ((J ∪ J' : Finset (PrimeF K)) : Set (PrimeF K)) = Ram K →
      ¬ Aligned K 𝔞 M N ν₀ φ J → ¬ Aligned K 𝔞 M N ν₀ φ J' →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ‖twist K 𝔞 M N ν₀ x 𝒟 φ J‖ ≤ ε * sa x)
    (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) {J : Finset (PrimeF K)} (hJ : J ⊆ Rf) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ‖twist K 𝔞 M N ν₀ x 𝒟 φ J - coef M N ν₀ Rf φ J * (Ycount K 𝔞 M N ν₀ x 𝒟 : ℂ)‖ ≤ ε * sa x := by
  have hd : Disjoint J (Rf \ J) := Finset.disjoint_sdiff
  have hu : J ∪ (Rf \ J) = Rf := Finset.union_sdiff_of_subset hJ
  have hzero : ∀ x : ℝ, 1 ≤ x → (0 : ℝ) ≤ ε * sa x := fun x hx =>
    mul_nonneg hε.le (sa_nonneg (by linarith))
  by_cases h1 : Aligned K 𝔞 M N ν₀ φ J
  · have hc : coef M N ν₀ Rf φ J = etaJ K J ν₀ := by
      unfold coef
      rw [if_pos h1, if_neg, add_zero]
      rintro ⟨hne, h1'⟩
      exact not_aligned_both hS hq hRf hne hd hu h1 h1'
    refine ⟨1, fun x hx => ?_⟩
    rw [hc, twist_aligned (by linarith) h𝒟 hLC h1, sub_self, norm_zero]
    exact hzero x hx
  · by_cases h1' : Aligned K 𝔞 M N ν₀ φ (Rf \ J)
    · have hne : Rf.Nonempty := by
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        have hJ0 : J = ∅ := Finset.subset_empty.1 (hcon ▸ hJ)
        rw [hcon, hJ0, Finset.sdiff_empty] at h1'
        rw [hJ0] at h1
        exact h1 h1'
      have hc : coef M N ν₀ Rf φ J = etaJ K (Rf \ J) ν₀ := by
        unfold coef
        rw [if_neg h1, if_pos ⟨hne, h1'⟩, zero_add]
      refine ⟨1, fun x hx => ?_⟩
      rw [hc, twist_coaligned hH (by linarith) h𝒟 hLC hRf hd hu h1', sub_self, norm_zero]
      exact hzero x hx
    · have hc : coef M N ν₀ Rf φ J = 0 := by
        unfold coef
        rw [if_neg h1, if_neg (fun h => h1' h.2), add_zero]
      obtain ⟨x₀, hx₀⟩ := h2 φ J (Rf \ J) hd (by rw [hu]; exact hRf) h1 h1' ε hε
      refine ⟨x₀, fun x hx => ?_⟩
      rw [hc, zero_mul, sub_zero]
      exact hx₀ x hx

/-- The sum of the coefficients: `2^{1[r ≥ 1]} ∑_{J ⊆ Ram ∩ V} η_J(ν₀) =
2^{1[r ≥ 1]} 2^{|Ram ∩ V|} 1[η_v(ν₀) = 1 for all v ∈ Ram ∩ V]`. -/
theorem sum_coef (hMul : EtaMul K) (hLC : LC (𝔞 := 𝔞) M N ν₀) {Rf RVf : Finset (PrimeF K)}
    (hRV : (RVf : Set (PrimeF K)) = RamV K M) (hsub : RVf ⊆ Rf)
    [Fintype (MulChar (RQ K 𝔞 M N ν₀) ℂ)] :
    ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N ν₀) ℂ, coef M N ν₀ Rf φ J =
      (if Rf.Nonempty then (2 : ℂ) else 1) *
        (if ∀ v ∈ RVf, IsLocalNorm K v (ν₀ : v.adicCompletion K.F) then (2 : ℂ) ^ RVf.card
          else 0) := by
  have ha : ∀ J : Finset (PrimeF K), ∑ φ : MulChar (RQ K 𝔞 M N ν₀) ℂ,
      (if Aligned K 𝔞 M N ν₀ φ J then etaJ K J ν₀ else 0) =
      if J ⊆ RVf then etaJ K J ν₀ else 0 := by
    intro J
    by_cases hJ : J ⊆ RVf
    · have hJ' : (J : Set (PrimeF K)) ⊆ RamV K M := by
        rw [← hRV]; exact Finset.coe_subset.2 hJ
      obtain ⟨φ₀, h₀, huniq⟩ := aligned_exists_unique hMul hLC hJ'
      rw [if_pos hJ, Finset.sum_eq_single φ₀ (fun φ _ hne => if_neg fun h => hne (huniq φ h))
        (fun h => absurd (Finset.mem_univ _) h), if_pos h₀]
    · rw [if_neg hJ]
      refine Finset.sum_eq_zero fun φ _ => if_neg fun h => hJ ?_
      have := h.1
      rw [← hRV] at this
      exact Finset.coe_subset.1 this
  have hS1 : ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N ν₀) ℂ,
      (if Aligned K 𝔞 M N ν₀ φ J then etaJ K J ν₀ else 0) =
      if ∀ v ∈ RVf, IsLocalNorm K v (ν₀ : v.adicCompletion K.F) then (2 : ℂ) ^ RVf.card
        else 0 := by
    rw [Finset.sum_congr rfl fun J _ => ha J, ← Finset.sum_filter, ← sum_etaJ_powerset]
    congr 1
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hsub, h⟩⟩
  have hS2 : ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N ν₀) ℂ,
      (if Rf.Nonempty ∧ Aligned K 𝔞 M N ν₀ φ (Rf \ J) then etaJ K (Rf \ J) ν₀ else 0) =
      if Rf.Nonempty then ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N ν₀) ℂ,
        (if Aligned K 𝔞 M N ν₀ φ J then etaJ K J ν₀ else 0) else 0 := by
    by_cases hne : Rf.Nonempty
    · simp only [hne, true_and, if_true]
      refine Finset.sum_nbij' (fun J => Rf \ J) (fun J => Rf \ J) ?_ ?_ ?_ ?_ ?_
      · intro J _; exact Finset.mem_powerset.2 Finset.sdiff_subset
      · intro J _; exact Finset.mem_powerset.2 Finset.sdiff_subset
      · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ)
      · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ)
      · intro J _; rfl
    · simp only [hne, false_and, if_false, Finset.sum_const_zero]
  unfold coef
  simp only [Finset.sum_add_distrib]
  rw [hS2, hS1]
  by_cases hne : Rf.Nonempty
  · simp only [if_pos hne]; ring
  · simp only [if_neg hne]; ring

end Main

/-! ## 8. Proposition `nc:prop:onecell` from Steps 2 and 3 -/

/-- `2^{-r} 2^{1[r ≥ 1]} (1 + 1[r = 0]) b_K/ρ_F = 2^{1-r} b_K/ρ_F = β_K` (the last line of the proof
of Proposition `nc:prop:onecell`), with Lemma `nc:lem:cellmeasure` for the measure of the cell. -/
theorem const_eq (r c : ℕ) (hr : numRam K = r) (dA' G vol cov ind : ℝ) (e : Prop) (hG : G ≠ 0)
    (he : e ↔ r = 0) :
    (dA' * 2 ^ c / G * ind) * vol * (betaK K / cov) =
      ((2 : ℝ) ^ r)⁻¹ * G⁻¹ * ((if ¬ e then (2 : ℝ) else 1) * (ind * 2 ^ c)) *
        (dA' * bRho K * (if e then 2 else 1) * vol / cov) := by
  rw [betaK_eq, hr, zpow_sub₀ (two_ne_zero), zpow_one, zpow_natCast]
  have h2 : (if ¬ e then (2 : ℝ) else 1) * (if e then 2 else 1) = 2 := by
    by_cases h : e <;> simp [h]
  have h3 : ((2 : ℝ) ^ r)⁻¹ * G⁻¹ * ((if ¬ e then (2 : ℝ) else 1) * (ind * 2 ^ c)) *
        (dA' * bRho K * (if e then 2 else 1) * vol / cov) =
      ((2 : ℝ) ^ r)⁻¹ * G⁻¹ * (((if ¬ e then (2 : ℝ) else 1) * (if e then 2 else 1)) *
        (ind * 2 ^ c)) * (dA' * bRho K * vol / cov) := by ring
  rw [h3, h2]
  simp only [div_eq_mul_inv]
  ring

theorem half_bound {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) : a * (ε / (2 * (a + 1))) ≤ ε / 2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg ha hε]

/-- Proposition `nc:prop:onecell` for `𝔞 = 0` (`𝔫₀ = 0`; both sides are `0`). -/
theorem oneCell_zero (h𝔞 : 𝔞 = 0) : OneCell K 𝔞 := by
  subst h𝔞
  intro M L _
  refine ⟨0, fun N _ ν₀ _ 𝒟 h𝒟 ε hε => ⟨1, fun x hx => ?_⟩⟩
  have hx0 : 0 < x := by linarith
  have hset : dilSet K 0 (normK K) x 𝒟 (cellOf K 0 M N ν₀) = ∅ := by
    ext ν
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, ν', rfl, hd, -⟩
    exact (cell_facts K hx0 h𝒟 hd).1 (n0_zero_eq K _ ν'.2)
  have hc : covolN K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) = 0 := by
    unfold covolN; simp
  rw [hset, Set.ncard_empty, hc, div_zero, mul_zero, zero_mul, Nat.cast_zero, sub_zero, abs_zero]
  have hsa : 0 ≤ sa x := by
    unfold sa
    exact div_nonneg hx0.le (Real.sqrt_nonneg _)
  exact mul_nonneg hε.le hsa

/-- **Proposition `nc:prop:onecell`** from Steps 2 and 3 of its proof, Lemmas `nc:lem:hasse`(a)
and `nc:lem:cellmeasure` and the properties of the symbols `η_v`, `v ∈ Ram`: Steps 1 and 4. -/
theorem oneCell_of_steps (hH : HasseA K 𝔞) (hMul : EtaMul K) (hLCh : LocConst K 𝔞)
    (hS : EtaRamSurj K) (hR : RamCount K) (h2 : TwistNegligible K 𝔞) (h3 : UntwistedCountU K 𝔞)
    (hm : CellMeasureEq K 𝔞) : OneCell K 𝔞 := by
  by_cases h𝔞 : 𝔞 = 0
  · exact oneCell_zero K 𝔞 h𝔞
  replace hm := hm h𝔞
  intro M L hM
  obtain ⟨N1, hN1⟩ := hLCh M L hM
  obtain ⟨N2, hN2⟩ := h2 M L hM
  obtain ⟨N3, hN3⟩ := h3 M L hM
  obtain ⟨N4, hN4⟩ := hm M L hM
  refine ⟨max (max N1 N2) (max N3 N4), fun N hN ν₀ hν₀ 𝒟 h𝒟 ε hε => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4' : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hLC : LC (𝔞 := 𝔞) M N (ν₀ : K.F) := hN1 N hN1' ν₀ hν₀
  have h2' := hN2 N hN2' ν₀ hν₀ 𝒟 h𝒟
  have h3' := hN3 N hN3' ν₀ hν₀ 𝒟 h𝒟
  have h4' := hN4 N hN4' ν₀ hν₀
  set Rf := hR.1.toFinset with hRfdef
  have hRf : (Rf : Set (PrimeF K)) = Ram K := hR.1.coe_toFinset
  have hRVfin : (RamV K M).Finite := hR.1.subset (show RamV K M ⊆ Ram K from fun v hv => hv.1)
  set RVf := hRVfin.toFinset with hRVfdef
  have hRV : (RVf : Set (PrimeF K)) = RamV K M := hRVfin.coe_toFinset
  have hsub : RVf ⊆ Rf := by
    intro v hv
    have h1 : v ∈ RamV K M := hRVfin.mem_toFinset.1 hv
    exact hR.1.mem_toFinset.2 h1.1
  haveI : Finite (RQ K 𝔞 M N (ν₀ : K.F)) := finite_RQ K 𝔞 hM N ν₀.2
  letI : Fintype (MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ) := Fintype.ofFinite _
  have hq := qIdeal_ne_bot K 𝔞 hM N ν₀.2
  -- every pair `(φ, J)`
  have hmain : ∀ (J : Finset (PrimeF K)) (φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ) (ε₁ : ℝ),
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → J ∈ Rf.powerset → 0 < ε₁ →
        ‖twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
          coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ)‖ ≤ ε₁ * sa x := by
    intro J φ ε₁
    by_cases hJ : J ∈ Rf.powerset
    · by_cases hε₁ : 0 < ε₁
      · obtain ⟨x₀, hx₀⟩ := twist_main hH hS hq hLC hRf h𝒟 h2' φ (Finset.mem_powerset.1 hJ) hε₁
        exact ⟨x₀, fun x hx _ _ => hx₀ x hx⟩
      · exact ⟨0, fun _ _ _ h => absurd h hε₁⟩
    · exact ⟨0, fun _ _ h _ => absurd h hJ⟩
  choose X hX using hmain
  -- the constants
  set CR : ℝ := (if ¬ (Ram K = ∅) then (2 : ℝ) else 1) *
    ((if ∀ v ∈ RamV K M, IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F) then (1 : ℝ) else 0) *
      2 ^ RVf.card) with hCR
  have hne_iff : Rf.Nonempty ↔ ¬ (Ram K = ∅) := by
    rw [← hRf, Finset.coe_eq_empty, Finset.nonempty_iff_ne_empty]
  have hall_iff : (∀ v ∈ RVf, IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)) ↔
      ∀ v ∈ RamV K M, IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F) :=
    forall_congr' fun v => by rw [hRVfin.mem_toFinset]
  have hCtot : ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
      coef M N (ν₀ : K.F) Rf φ J = ((CR : ℝ) : ℂ) := by
    rw [sum_coef hMul hLC hRV hsub, hCR]
    by_cases ha : Rf.Nonempty <;>
      by_cases hb : ∀ v ∈ RVf, IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)
    · rw [if_pos ha, if_pos hb, if_pos (hne_iff.1 ha), if_pos (hall_iff.1 hb)]; push_cast; ring
    · rw [if_pos ha, if_neg hb, if_pos (hne_iff.1 ha), if_neg (fun h => hb (hall_iff.2 h))]
      push_cast; ring
    · rw [if_neg ha, if_pos hb, if_neg (fun h => ha (hne_iff.2 h)), if_pos (hall_iff.1 hb)]
      push_cast; ring
    · rw [if_neg ha, if_neg hb, if_neg (fun h => ha (hne_iff.2 h)),
        if_neg (fun h => hb (hall_iff.2 h))]
      push_cast; ring
  set G : ℝ := (Nat.card (RQ K 𝔞 M N (ν₀ : K.F))ˣ : ℝ) with hG
  have hGpos : (1 : ℝ) ≤ G := by
    have := card_units_pos (RQ K 𝔞 M N (ν₀ : K.F))
    rw [hG]; exact_mod_cast this
  set npairs : ℝ := (Rf.powerset.card : ℝ) * (Fintype.card (MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ) : ℝ)
    with hnp
  have hnp0 : 0 ≤ npairs := by positivity
  set ε₁ : ℝ := ε / (2 * (npairs + 1)) with hε₁def
  set ε₂ : ℝ := ε / (2 * (|CR| + 1)) with hε₂def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨x3, hx3⟩ := h3' ε₂ hε₂
  set S : ℝ := ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ, |X J φ ε₁| with hSdef
  refine ⟨max (max x3 1) S, fun x hx => ?_⟩
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxS : S ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hsa : 0 ≤ sa x := sa_nonneg hxpos.le
  have hpair : ∀ J ∈ Rf.powerset, ∀ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
      ‖twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
        coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ)‖ ≤ ε₁ * sa x := by
    intro J hJ φ
    refine hX J φ ε₁ x ?_ hJ hε₁
    have h1 : |X J φ ε₁| ≤ ∑ φ' : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ, |X J φ' ε₁| :=
      Finset.single_le_sum (f := fun φ' => |X J φ' ε₁|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ φ)
    have h2 : (∑ φ' : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ, |X J φ' ε₁|) ≤ S :=
      Finset.single_le_sum
        (f := fun J' => ∑ φ' : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ, |X J' φ' ε₁|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hJ
    linarith [le_abs_self (X J φ ε₁)]
  have hcount := count_eq (M := M) (N := N) hH hRf hxpos h𝒟 ν₀
  set Cr : ℝ := ((dilSet K 𝔞 (normK K) x 𝒟 (cellOf K 𝔞 M N ν₀)).ncard : ℝ) with hCr
  set Yr : ℝ := (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℝ) with hYr
  set aR : ℝ := ((2 : ℝ) ^ Rf.card)⁻¹ with haR
  have haR0 : 0 ≤ aR := by positivity
  have haR1 : aR ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hG0 : 0 ≤ G⁻¹ := by positivity
  have hG1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hGpos
  -- the count against `a b C Y`
  have key1 : |Cr - aR * G⁻¹ * (CR * Yr)| ≤ npairs * ε₁ * sa x := by
    have e1 : ((Cr - aR * G⁻¹ * (CR * Yr) : ℝ) : ℂ) =
        ((2 : ℂ) ^ Rf.card)⁻¹ * (Nat.card (RQ K 𝔞 M N (ν₀ : K.F))ˣ : ℂ)⁻¹ *
          ∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
            (twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
              coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hCtot, mul_sub, ← hcount, hCr, hYr, haR, hG]
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e1, norm_mul, norm_mul]
    have n1 : ‖((2 : ℂ) ^ Rf.card)⁻¹‖ = aR := by
      rw [norm_inv, norm_pow, Complex.norm_ofNat]
    have n2 : ‖(Nat.card (RQ K 𝔞 M N (ν₀ : K.F))ˣ : ℂ)⁻¹‖ = G⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [n1, n2]
    have n3 : ‖∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
        (twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
          coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ))‖ ≤
        npairs * ε₁ * sa x := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ J ∈ Rf.powerset, ‖∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
          (twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
            coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ))‖ ≤
          (Fintype.card (MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ) : ℝ) * (ε₁ * sa x) := by
        intro J hJ
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun φ _ => hpair J hJ φ).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hnp]
      exact le_of_eq (by ring)
    calc aR * G⁻¹ * ‖∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
          (twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
            coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ))‖
        ≤ 1 * 1 * (npairs * ε₁ * sa x) := by
          have := norm_nonneg (∑ J ∈ Rf.powerset, ∑ φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ,
            (twist K 𝔞 M N (ν₀ : K.F) x 𝒟 φ J -
              coef M N (ν₀ : K.F) Rf φ J * (Ycount K 𝔞 M N (ν₀ : K.F) x 𝒟 : ℂ)))
          gcongr
      _ = npairs * ε₁ * sa x := by ring
  -- the constant
  have hr : numRam K = Rf.card := by
    rw [← hR.2]; exact Set.ncard_eq_toFinset_card (Ram K) hR.1
  have hc : (RamV K M).ncard = RVf.card := Set.ncard_eq_toFinset_card (RamV K M) hRVfin
  have he : Ram K = ∅ ↔ Rf.card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.coe_eq_empty, hRf]
  set yinf : ℝ := dA K 𝔞 M ν₀ * bRho K * (if Ram K = ∅ then 2 else 1) * (volume 𝒟).toReal /
    covolN K 𝔞 with hy
  have hT : (sn K 𝔞 (cellOf K 𝔞 M N ν₀)).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) =
      aR * G⁻¹ * CR * yinf := by
    rw [h4', hc, hCR, hy, haR]
    exact const_eq K Rf.card RVf.card hr _ G _ _ _ (Ram K = ∅) (by linarith) he
  have key2 : |Yr - yinf * sa x| ≤ ε₂ * sa x := hx3 x hx3'
  rw [hT]
  have e3 : Cr - aR * G⁻¹ * CR * yinf * sa x =
      (Cr - aR * G⁻¹ * (CR * Yr)) + aR * G⁻¹ * CR * (Yr - yinf * sa x) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have b2 : |aR * G⁻¹ * CR * (Yr - yinf * sa x)| ≤ |CR| * (ε₂ * sa x) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg haR0, abs_of_nonneg hG0]
    calc aR * G⁻¹ * |CR| * |Yr - yinf * sa x| ≤ 1 * 1 * |CR| * (ε₂ * sa x) := by gcongr
      _ = |CR| * (ε₂ * sa x) := by ring
  have b3 : npairs * ε₁ ≤ ε / 2 := half_bound hnp0 hε.le
  have b4 : |CR| * ε₂ ≤ ε / 2 := half_bound (abs_nonneg CR) hε.le
  calc |Cr - aR * G⁻¹ * (CR * Yr)| + |aR * G⁻¹ * CR * (Yr - yinf * sa x)|
      ≤ npairs * ε₁ * sa x + |CR| * (ε₂ * sa x) := add_le_add key1 b2
    _ = (npairs * ε₁ + |CR| * ε₂) * sa x := by ring
    _ ≤ (ε / 2 + ε / 2) * sa x := by gcongr
    _ = ε * sa x := by ring

end
end EQO
end PartIV
end ArithmeticRigidity

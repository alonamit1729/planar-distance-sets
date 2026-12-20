/-
# Part IV, Section `nc:sec:EQ`, Proposition `nc:prop:onecell`: definitions, character sums

Paper: `hexagon/part4.tex`, lines 733 to 1165. See the header of `EQOChain.lean` for the package
(`ArithmeticRigidity/PartIV/EQO*.lean`, namespace `PartIV.EQO`), its hypotheses and ISSUES.

This file: the symbols `η_v` as functions on `F` (`eta`, `etaJ`), the lattice `Λ = ⋂_{p ∣ M} p^N 𝔫₀`
(`lamSet`), the conductor ideal `𝔮' = (Λ : ν₀)` (`qIdeal`), the class `g(ν)` of `ν/ν₀` in
`𝒪_F/𝔮'` (`gOf`), finite character orthogonality (`sum_mulChar_eq`) and Step 1 of the proof of
the proposition for the congruence condition (`indicator_cong`):
`1[ν ≡ ν₀ mod Λ] = 1[ν ∈ 𝒪_F ν₀ + Λ] |G'|⁻¹ ∑_φ φ(g(ν))`.

## The local cell without completions

The paper's local cell `C(a, c)` fixes the valuations `a_v` and the class `c_v` of the unit part
modulo `1 + 𝔭_v^{k_v}`, `v ∈ V`, and uses characters `φ` of `G' = ∏_v 𝒪_v^×/(1 + 𝔭_v^{k_v})`. Here
the cell is the residue class `ν₀ + Λ` (`EQS.mem_cellOf_iff`); `𝔮' = {u ∈ 𝒪_F : u ν₀ ∈ Λ}`, which
is `∏_v 𝔭_v^{N e_v - a_v} = ∏_v 𝔭_v^{k_v}` when `a_v = v(ν₀) - v(𝔫₀) ≤ N e_v`; `G' = (𝒪_F/𝔮')^×`;
and for `ν ∈ 𝒪_F ν₀ + Λ` the class `g(ν) ∈ 𝒪_F/𝔮'` is the class of any `u` with `ν ≡ u ν₀` modulo
`Λ`; it is the class of `ν/ν₀`, so `φ(g(ν))` is the paper's `φ̄(c) φ(ν)` (`c` the class of `ν₀`).
The `ν ∈ 𝔫₀` with `g(ν)` a unit are those with `v(ν) = v(ν₀)` for all `v ∈ V`.
-/
import ArithmeticRigidity.PartIV.EQSFinal
import Mathlib.NumberTheory.MulChar.Duality

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## 1. Finite character orthogonality -/

section Chars

variable (R : Type*) [CommRing R] [Finite R]

instance : Finite (MulChar R ℂ) := MulChar.finite

/-- **Orthogonality of characters** of the unit group of a finite commutative ring: for `a ≠ 1`,
`∑_φ φ(a) = 0`. -/
theorem sum_mulChar_eq_zero [Fintype (MulChar R ℂ)] {a : R} (ha : a ≠ 1) :
    ∑ φ : MulChar R ℂ, φ a = 0 := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' ↦ rfl

/-- `∑_φ φ(a) = |R^×| 1[a = 1]`. -/
theorem sum_mulChar_eq [Fintype (MulChar R ℂ)] (a : R) :
    ∑ φ : MulChar R ℂ, φ a = if a = 1 then (Nat.card Rˣ : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ]
  · exact sum_mulChar_eq_zero R ha

theorem card_units_pos : 0 < Nat.card Rˣ := Nat.card_pos

end Chars

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 2. The symbols `η_v` on `F` -/

/-- `Ram`, the set of the primes of `F` that ramify in `K`. -/
def Ram : Set (PrimeF K) := {v | IsRamPrime K v}

/-- `Ram ∩ V`, `V` the set of the primes of `F` dividing `M`. -/
def RamV (M : ℕ) : Set (PrimeF K) := {v | IsRamPrime K v ∧ DivM K M v}

/-- `η_v(a) ∈ {1, -1}` for `a ∈ F`: `1` if `a` is a norm from `K ⊗_F F_v`. -/
def eta (v : PrimeF K) (a : K.F) : ℂ :=
  if IsLocalNorm K v (a : v.adicCompletion K.F) then 1 else -1

/-- `η_J = ∏_{v ∈ J} η_v`. -/
def etaJ (J : Finset (PrimeF K)) (a : K.F) : ℂ := ∏ v ∈ J, eta K v a

theorem eta_mul_self (v : PrimeF K) (a : K.F) : eta K v a * eta K v a = 1 := by
  unfold eta; split_ifs <;> norm_num

theorem eta_ne_zero (v : PrimeF K) (a : K.F) : eta K v a ≠ 0 := by
  unfold eta; split_ifs <;> norm_num

theorem norm_eta (v : PrimeF K) (a : K.F) : ‖eta K v a‖ = 1 := by
  unfold eta; split_ifs <;> simp

theorem etaJ_mul_self (J : Finset (PrimeF K)) (a : K.F) : etaJ K J a * etaJ K J a = 1 := by
  unfold etaJ
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => eta_mul_self K v a

theorem norm_etaJ (J : Finset (PrimeF K)) (a : K.F) : ‖etaJ K J a‖ = 1 := by
  unfold etaJ
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => norm_eta K v a

theorem etaJ_union {J J' : Finset (PrimeF K)} (h : Disjoint J J') (a : K.F) :
    etaJ K (J ∪ J') a = etaJ K J a * etaJ K J' a := Finset.prod_union h

/-- `2^{-|J|} ∑_{J' ⊆ J} η_{J'}(a) = 1[η_v(a) = 1 for all v ∈ J]`. -/
theorem sum_etaJ_powerset (J : Finset (PrimeF K)) (a : K.F) :
    ∑ J' ∈ J.powerset, etaJ K J' a =
      if ∀ v ∈ J, IsLocalNorm K v (a : v.adicCompletion K.F) then (2 : ℂ) ^ J.card else 0 := by
  unfold etaJ
  rw [← Finset.prod_one_add]
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℂ)) (fun v hv => by
      unfold eta; rw [if_pos (h v hv)]; norm_num), Finset.prod_const]
  · push Not at h
    obtain ⟨v, hv, hn⟩ := h
    refine Finset.prod_eq_zero hv ?_
    unfold eta; rw [if_neg hn]; norm_num

/-! ## 3. The lattice `Λ`, the ideal `𝔮'`, the class `g(ν)` -/

/-- `Λ = ⋂_{p ∣ M} p^N 𝔫₀` (`= m^N 𝔫₀`, `m = ∏_{p ∣ M} p`), a submodule of `F` over `𝒪_F`. -/
def lamSet (M N : ℕ) : Submodule (𝓞 K.F) K.F where
  carrier := {w | ∀ p : Nat.Primes, (p : ℕ) ∣ M →
    ∃ w' ∈ (n0 K 𝔞 : Submodule (𝓞 K.F) K.F), w = ((p : ℕ) ^ N : ℕ) • w'}
  add_mem' := by
    intro a b ha hb p hp
    obtain ⟨a', ha', rfl⟩ := ha p hp
    obtain ⟨b', hb', rfl⟩ := hb p hp
    exact ⟨a' + b', add_mem ha' hb', (smul_add _ _ _).symm⟩
  zero_mem' := fun p _ => ⟨0, zero_mem _, (smul_zero _).symm⟩
  smul_mem' := by
    intro c a ha p hp
    obtain ⟨a', ha', rfl⟩ := ha p hp
    exact ⟨c • a', Submodule.smul_mem _ c ha', smul_comm _ _ _⟩

theorem mem_lamSet {M N : ℕ} {w : K.F} : w ∈ lamSet K 𝔞 M N ↔ ∀ p : Nat.Primes, (p : ℕ) ∣ M →
    ∃ w' ∈ (n0 K 𝔞 : Submodule (𝓞 K.F) K.F), w = ((p : ℕ) ^ N : ℕ) • w' := Iff.rfl

/-- The cell of `ν₀` is the residue class `ν₀ + Λ`. -/
theorem mem_cellOf_iff_lamSet (M N : ℕ) (ν ν₀ : N0 K 𝔞) :
    diagN K 𝔞 ν ∈ cellOf K 𝔞 M N ν₀ ↔ (ν : K.F) - (ν₀ : K.F) ∈ lamSet K 𝔞 M N := by
  rw [mem_cellOf_iff, mem_lamSet]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(w : K.F), w.2, ?_⟩
    have := congrArg (fun z : N0 K 𝔞 => (z : K.F)) hw
    simpa using this
  · rintro ⟨w', hw', h⟩
    refine ⟨⟨w', hw'⟩, Subtype.ext ?_⟩
    simpa using h

/-- `𝔮' = (Λ : ν₀) = {u ∈ 𝒪_F : u ν₀ ∈ Λ}`. -/
def qIdeal (M N : ℕ) (ν₀ : K.F) : Ideal (𝓞 K.F) :=
  (lamSet K 𝔞 M N).comap (LinearMap.toSpanSingleton (𝓞 K.F) K.F ν₀)

theorem mem_qIdeal {M N : ℕ} {ν₀ : K.F} {u : 𝓞 K.F} :
    u ∈ qIdeal K 𝔞 M N ν₀ ↔ u • ν₀ ∈ lamSet K 𝔞 M N := Iff.rfl

/-- `M^N ∈ 𝔮'` for `ν₀ ∈ 𝔫₀`. -/
theorem pow_mem_qIdeal (M N : ℕ) {ν₀ : K.F} (hν₀ : ν₀ ∈ (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) :
    ((M ^ N : ℕ) : 𝓞 K.F) ∈ qIdeal K 𝔞 M N ν₀ := by
  rw [mem_qIdeal, mem_lamSet]
  intro p hp
  obtain ⟨c, hc⟩ := hp
  refine ⟨((c ^ N : ℕ) : 𝓞 K.F) • ν₀, Submodule.smul_mem _ _ hν₀, ?_⟩
  rw [hc, mul_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, mul_smul]

theorem qIdeal_ne_bot {M : ℕ} (hM : 1 ≤ M) (N : ℕ) {ν₀ : K.F}
    (hν₀ : ν₀ ∈ (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : qIdeal K 𝔞 M N ν₀ ≠ ⊥ := by
  intro h
  have h1 := pow_mem_qIdeal K 𝔞 M N hν₀
  rw [h, Ideal.mem_bot] at h1
  have : (M ^ N : ℕ) = 0 := by exact_mod_cast h1
  exact absurd this (pow_ne_zero _ (by omega))

/-- `𝒪_F/𝔮'`. -/
abbrev RQ (M N : ℕ) (ν₀ : K.F) : Type := 𝓞 K.F ⧸ qIdeal K 𝔞 M N ν₀

theorem finite_RQ {M : ℕ} (hM : 1 ≤ M) (N : ℕ) {ν₀ : K.F}
    (hν₀ : ν₀ ∈ (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : Finite (RQ K 𝔞 M N ν₀) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (qIdeal_ne_bot K 𝔞 hM N hν₀)

/-- `ν ∈ 𝒪_F ν₀ + Λ`. -/
def Rep (M N : ℕ) (ν₀ ν : K.F) : Prop := ∃ u : 𝓞 K.F, ν - u • ν₀ ∈ lamSet K 𝔞 M N

/-- `g(ν) ∈ 𝒪_F/𝔮'`: the class of `u` if `ν ≡ u ν₀` modulo `Λ` (the class of `ν/ν₀`). -/
def gOf (M N : ℕ) (ν₀ ν : K.F) : RQ K 𝔞 M N ν₀ :=
  if h : Rep K 𝔞 M N ν₀ ν then Ideal.Quotient.mk _ h.choose else 0

theorem gOf_eq {M N : ℕ} {ν₀ ν : K.F} {u : 𝓞 K.F} (h : ν - u • ν₀ ∈ lamSet K 𝔞 M N) :
    gOf K 𝔞 M N ν₀ ν = Ideal.Quotient.mk _ u := by
  have hR : Rep K 𝔞 M N ν₀ ν := ⟨u, h⟩
  unfold gOf
  rw [dif_pos hR, Ideal.Quotient.eq, mem_qIdeal]
  have h2 := Submodule.sub_mem _ h hR.choose_spec
  have h3 : ν - u • ν₀ - (ν - hR.choose • ν₀) = (hR.choose - u) • ν₀ := by
    rw [sub_smul]; ring
  rwa [h3] at h2

/-- `ν ≡ ν₀` modulo `Λ` if and only if `ν ∈ 𝒪_F ν₀ + Λ` and `g(ν) = 1`. -/
theorem cong_iff (M N : ℕ) (ν₀ ν : K.F) :
    ν - ν₀ ∈ lamSet K 𝔞 M N ↔ Rep K 𝔞 M N ν₀ ν ∧ gOf K 𝔞 M N ν₀ ν = 1 := by
  constructor
  · intro h
    have h1 : ν - (1 : 𝓞 K.F) • ν₀ ∈ lamSet K 𝔞 M N := by rwa [one_smul]
    exact ⟨⟨1, h1⟩, by rw [gOf_eq K 𝔞 h1, map_one]⟩
  · rintro ⟨⟨u, hu⟩, hg⟩
    rw [gOf_eq K 𝔞 hu, ← map_one (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀)), Ideal.Quotient.eq,
      mem_qIdeal] at hg
    have h2 := Submodule.add_mem _ hu hg
    have h3 : ν - u • ν₀ + (u - 1) • ν₀ = ν - ν₀ := by rw [sub_smul, one_smul]; ring
    rwa [h3] at h2

/-- **Step 1 of the proof of Proposition `nc:prop:onecell`** for the congruence condition:
`1[ν ≡ ν₀ mod Λ] = 1[ν ∈ 𝒪_F ν₀ + Λ] |G'|⁻¹ ∑_φ φ(g(ν))`, `G' = (𝒪_F/𝔮')^×`. -/
theorem indicator_cong (M N : ℕ) (ν₀ ν : K.F) [Finite (RQ K 𝔞 M N ν₀)]
    [Fintype (MulChar (RQ K 𝔞 M N ν₀) ℂ)] :
    (if ν - ν₀ ∈ lamSet K 𝔞 M N then (1 : ℂ) else 0) =
      (if Rep K 𝔞 M N ν₀ ν then (1 : ℂ) else 0) * ((Nat.card (RQ K 𝔞 M N ν₀)ˣ : ℂ)⁻¹ *
        ∑ φ : MulChar (RQ K 𝔞 M N ν₀) ℂ, φ (gOf K 𝔞 M N ν₀ ν)) := by
  have hc : (Nat.card (RQ K 𝔞 M N ν₀)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast (card_units_pos (RQ K 𝔞 M N ν₀)).ne'
  rw [sum_mulChar_eq]
  by_cases hR : Rep K 𝔞 M N ν₀ ν
  · by_cases hg : gOf K 𝔞 M N ν₀ ν = 1
    · rw [if_pos ((cong_iff K 𝔞 M N ν₀ ν).2 ⟨hR, hg⟩), if_pos hR, if_pos hg, inv_mul_cancel₀ hc,
        mul_one]
    · rw [if_neg (fun h => hg ((cong_iff K 𝔞 M N ν₀ ν).1 h).2), if_neg hg, mul_zero, mul_zero]
  · rw [if_neg (fun h => hR ((cong_iff K 𝔞 M N ν₀ ν).1 h).1), if_neg hR, zero_mul]

end
end EQO
end PartIV
end ArithmeticRigidity

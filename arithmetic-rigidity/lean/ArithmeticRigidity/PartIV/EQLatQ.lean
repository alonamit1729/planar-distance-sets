/-
# Part IV, Lemma `nc:lem:cellmeasure`: the conductor `𝔮'` and `|G'|` (`EQL.QIdealCard`)

Part of the package `EQLat*` (see `EQLatMeasure.lean`). Paper: `hexagon/part4.tex`, the paragraph
before Lemma `nc:lem:cellmeasure` (`𝔮' = ∏_v 𝔭_v^{k_v}`, `k_v = N e_v - a_v`, `G' = (𝒪_F/𝔮')^×`).

## Proved (no hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `colon_mul_sup`: `(J : I)(I + J) = J` in a Dedekind domain.
* `exists_mIdeal`, `memPow_iff`, `mem_qIdeal_iff`: with `𝔪 = ν₀ 𝔫₀⁻¹`, `ν₀ ∈ 𝔭^j 𝔫₀ ⟺ 𝔪 ⊆ 𝔭^j`, and
  `𝔮' = ((m^N) : 𝔪)`, `m^N = ∏_{p ∣ M} p^N` (`le_span_mN`).
* `absNorm_qIdeal`: `N𝔮' · ∏_{v ∣ M} q_v^{a_v} = (m^N)^g` for `ν₀` outside the tail and `N ≥ L`
  (`𝔮' · (𝔪 + (m^N)) = (m^N)` and `𝔪 + (m^N) = ∏_{v ∣ M} 𝔭_v^{a_v}`).
* `qIdealCard : 𝔞 ≠ 0 → QIdealCard K 𝔞`: `|G'| = (m^N)^g ∏_{v ∣ M} q_v^{-a_v}(1 - q_v⁻¹)`
  (with `EQLatPhi.lean` and `EQO.qIdeal_le`).
* `cellMeasureEq_of_local : (𝔞 ≠ 0 → NormDensityGe K 𝔞) → (𝔞 ≠ 0 → NormIffEta K 𝔞) →
  EQO.CellMeasureEq K 𝔞`.
-/
import ArithmeticRigidity.PartIV.EQLatMeasure
import ArithmeticRigidity.PartIV.EQLatPhi
import ArithmeticRigidity.PartIV.EQLatCount

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

open PartIII EQ EQS EQO

noncomputable section

/-! ## 1. The colon ideal in a Dedekind domain -/

/-- `(J : I) · (I + J) = J` in a Dedekind domain, for `J ≠ 0`. -/
theorem colon_mul_sup {R : Type*} [CommRing R] [IsDedekindDomain R] {I J A : Ideal R}
    (hJ : J ≠ ⊥) (hA : ∀ u, u ∈ A ↔ Ideal.span {u} * I ≤ J) : A * (I ⊔ J) = J := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = I ⊔ J := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : G ≠ ⊥ := fun h => hJ (le_bot_iff.1 (h ▸ hGdef ▸ le_sup_right))
  obtain ⟨I', hI'⟩ : G ∣ I := Ideal.dvd_iff_le.2 (hGdef ▸ le_sup_left)
  obtain ⟨J', hJ'⟩ : G ∣ J := Ideal.dvd_iff_le.2 (hGdef ▸ le_sup_right)
  have hcop : I' ⊔ J' = ⊤ := by
    have h1 : G * (I' ⊔ J') = G * 1 := by
      rw [Ideal.mul_sup, ← hI', ← hJ', mul_one, hGdef]
    rw [← Ideal.one_eq_top]
    exact mul_left_cancel₀ hG h1
  have hAJ : A = J' := by
    ext u
    rw [hA u, hI', hJ']
    constructor
    · intro h
      have h1 : G * J' ∣ G * (Ideal.span {u} * I') := by
        rw [Ideal.dvd_iff_le, ← mul_assoc, mul_comm G, mul_assoc]
        exact h
      have h2 : Ideal.span {u} * I' ≤ J' := Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left hG).1 h1)
      have h3 : Ideal.span {u} ≤ J' := by
        calc Ideal.span {u} = Ideal.span {u} * (I' ⊔ J') := by rw [hcop, Ideal.mul_top]
          _ = Ideal.span {u} * I' ⊔ Ideal.span {u} * J' := Ideal.mul_sup _ _ _
          _ ≤ J' := sup_le h2 Ideal.mul_le_right
      exact h3 (Ideal.mem_span_singleton_self u)
    · intro hu
      have h3 : Ideal.span {u} ≤ J' := (Ideal.span_singleton_le_iff_mem _).2 hu
      rw [← mul_assoc, mul_comm _ G, mul_assoc]
      exact Ideal.mul_mono_right ((Ideal.mul_mono_left h3).trans Ideal.mul_le_left)
  rw [hAJ, mul_comm, ← hJ']

/-! ## 2. The ideal `𝔪_{ν₀}` and the conductor `𝔮'` -/

section Proj

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

theorem coe_mul_n0_le_iff (h𝔞 : 𝔞 ≠ 0) {A B : Ideal (𝓞 K.F)} :
    (A : FIF K) * n0 K 𝔞 ≤ (B : FIF K) * n0 K 𝔞 ↔ A ≤ B := by
  have hn := EQS.n0_ne_zero K 𝔞 h𝔞
  rw [← FractionalIdeal.coeIdeal_le_coeIdeal K.F]
  constructor
  · intro h
    have := mul_le_mul_left h (n0 K 𝔞)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hn] using this
  · intro h
    exact mul_le_mul_left h _

/-- The integral ideal `𝔪_{ν₀} = ν₀ 𝔫₀⁻¹`. -/
theorem exists_mIdeal (h𝔞 : 𝔞 ≠ 0) {ν₀ : K.F} (hν₀ : ν₀ ∈ n0 K 𝔞) :
    ∃ Im : Ideal (𝓞 K.F),
      (Im : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν₀ := by
  have hn := EQS.n0_ne_zero K 𝔞 h𝔞
  have h1 : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν₀ * (n0 K 𝔞)⁻¹ ≤ 1 := by
    have := mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.2 hν₀) (n0 K 𝔞)⁻¹
    simpa [mul_inv_cancel₀ hn] using this
  obtain ⟨Im, hIm⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 h1
  exact ⟨Im, by rw [hIm, mul_assoc, inv_mul_cancel₀ hn, mul_one]⟩

variable {ν₀ : K.F} {Im : Ideal (𝓞 K.F)}

theorem memPow_iff (h𝔞 : 𝔞 ≠ 0)
    (hIm : (Im : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν₀)
    (v : PrimeF K) (j : ℕ) : MemPow K 𝔞 v j ν₀ ↔ Im ≤ v.asIdeal ^ j := by
  unfold MemPow
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← hIm, coe_mul_n0_le_iff h𝔞]

theorem mem_qIdeal_iff (h𝔞 : 𝔞 ≠ 0)
    (hIm : (Im : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν₀)
    (M N : ℕ) (u : 𝓞 K.F) :
    u ∈ qIdeal K 𝔞 M N ν₀ ↔ ∀ p : Nat.Primes, (p : ℕ) ∣ M →
      Ideal.span {u} * Im ≤ Ideal.span {(((p : ℕ) ^ N : ℕ) : 𝓞 K.F)} := by
  rw [mem_qIdeal, mem_lamSet]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [← coe_mul_n0_le_iff h𝔞, FractionalIdeal.coeIdeal_mul, mul_assoc, hIm,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
    ← map_mul, FractionalIdeal.spanSingleton_le_iff_mem,
    FractionalIdeal.mem_singleton_mul]
  simp only [Algebra.smul_def, map_natCast]
  rfl

/-! ## 3. `∏_{p ∣ M} p^N` -/

/-- `m^N = ∏_{p ∣ M} p^N`. -/
def mN {M : ℕ} (hM : 1 ≤ M) (N : ℕ) : ℕ := ∏ p ∈ primesOf hM, (p : ℕ) ^ N

theorem mN_pos {M : ℕ} (hM : 1 ≤ M) (N : ℕ) : 0 < mN hM N :=
  Finset.prod_pos fun p _ => pow_pos p.2.pos N

variable (K) in
theorem le_span_mN {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (X : Ideal (𝓞 K.F)) :
    (∀ p : Nat.Primes, (p : ℕ) ∣ M → X ≤ Ideal.span {(((p : ℕ) ^ N : ℕ) : 𝓞 K.F)}) ↔
      X ≤ Ideal.span {((mN hM N : ℕ) : 𝓞 K.F)} := by
  have hcop : Set.Pairwise (↑(primesOf hM) : Set Nat.Primes)
      (Function.onFun IsCoprime fun p : Nat.Primes => (((p : ℕ) ^ N : ℕ) : 𝓞 K.F)) := by
    intro p _ q _ hpq
    have h1 : Nat.Coprime ((p : ℕ) ^ N) ((q : ℕ) ^ N) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes p.2 q.2).2 fun h => hpq (Subtype.ext h))
    have h2 := (Nat.isCoprime_iff_coprime.2 h1).map (Int.castRingHom (𝓞 K.F))
    simpa [Function.onFun] using h2
  have h := Ideal.finset_inf_span_singleton (primesOf hM)
    (fun p : Nat.Primes => (((p : ℕ) ^ N : ℕ) : 𝓞 K.F)) hcop
  have h' : (∏ p ∈ primesOf hM, (((p : ℕ) ^ N : ℕ) : 𝓞 K.F)) = ((mN hM N : ℕ) : 𝓞 K.F) := by
    unfold mN; push_cast; rfl
  rw [← h', ← h, Finset.le_inf_iff]
  exact forall_congr' fun p => by rw [mem_primesOf]

theorem natCast_pow_mem {M : ℕ} (hM : 1 ≤ M) (N : ℕ) {v : PrimeF K} (hv : DivM K M v) :
    ((mN hM N : ℕ) : 𝓞 K.F) ∈ v.asIdeal ^ N := by
  have hM0 : M ≠ 0 := by omega
  obtain ⟨p, hp, hpv⟩ := (Adl.natCast_mem_prime_iff K v hM0).1 hv
  have hpM : p ∈ primesOf hM := (mem_primesOf hM).2 ((Adl.mem_primesDvd hM0 p).1 hp)
  obtain ⟨c, hc⟩ : (p : ℕ) ^ N ∣ mN hM N := Finset.dvd_prod_of_mem (fun p : Nat.Primes => (p : ℕ) ^ N) hpM
  rw [hc]
  push_cast
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpv N)

theorem divM_of_mN_mem {M : ℕ} (hM : 1 ≤ M) (N : ℕ) {v : PrimeF K}
    (h : ((mN hM N : ℕ) : 𝓞 K.F) ∈ v.asIdeal) : DivM K M v := by
  unfold mN at h
  rw [Nat.cast_prod] at h
  have hvp := v.isPrime
  obtain ⟨p, hp, hpv⟩ := Ideal.IsPrime.prod_mem_iff.1 h
  rw [Nat.cast_pow] at hpv
  have hpv' := v.isPrime.mem_of_pow_mem N hpv
  obtain ⟨t, ht⟩ := (mem_primesOf hM).1 hp
  show (M : 𝓞 K.F) ∈ v.asIdeal
  rw [ht]; push_cast
  exact Ideal.mul_mem_right _ _ hpv'

/-! ## 4. The norm of `𝔮'` -/

/-- **`N𝔮' · ∏_{v ∣ M} q_v^{a_v} = (∏_{p ∣ M} p^N)^g`** (`𝔮' = ∏_v 𝔭_v^{k_v}`, `k_v = N e_v - a_v`). -/
theorem absNorm_qIdeal (h𝔞 : 𝔞 ≠ 0) {M L N : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (ν₀ : n0 K 𝔞)
    (hnt : NonTail K 𝔞 M L (ν₀ : K.F)) :
    (Ideal.absNorm (qIdeal K 𝔞 M N ν₀) : ℝ) *
      ∏ v ∈ (finite_divM K hM).toFinset, (qv K v : ℝ) ^ valAt K 𝔞 v ν₀ =
      ((mN hM N : ℕ) : ℝ) ^ Module.finrank ℤ (𝓞 K.F) := by
  obtain ⟨Im, hIm⟩ := exists_mIdeal h𝔞 ν₀.2
  set J : Ideal (𝓞 K.F) := Ideal.span {((mN hM N : ℕ) : 𝓞 K.F)} with hJdef
  have hm0 : ((mN hM N : ℕ) : 𝓞 K.F) ≠ 0 := by exact_mod_cast (mN_pos hM N).ne'
  have hJ : J ≠ ⊥ := by rw [hJdef, Ne, Ideal.span_singleton_eq_bot]; exact hm0
  have hA : ∀ u, u ∈ qIdeal K 𝔞 M N ν₀ ↔ Ideal.span {u} * Im ≤ J := fun u =>
    (mem_qIdeal_iff h𝔞 hIm M N u).trans (le_span_mN K hM N _)
  have hcolon := colon_mul_sup hJ hA
  set G : Ideal (𝓞 K.F) := Im ⊔ J with hGdef
  have hG : G ≠ ⊥ := fun h => hJ (le_bot_iff.1 (h ▸ (le_sup_right : J ≤ Im ⊔ J)))
  have hmemV : ∀ v : PrimeF K, v ∈ (finite_divM K hM).toFinset ↔ DivM K M v := fun v => by
    rw [Set.Finite.mem_toFinset]; rfl
  -- multiplicities of `G`
  have hmult : ∀ v ∈ (finite_divM K hM).toFinset,
      multiplicity v.asIdeal G = valAt K 𝔞 v ν₀ := by
    intro v hv
    have hv' := (hmemV v).1 hv
    obtain ⟨h1, h2⟩ := valAt_spec ν₀.2 (hnt v hv')
    have hlt : valAt K 𝔞 v ν₀ < L := by
      by_contra hge
      exact hnt v hv' (memPow_anti K 𝔞 (not_lt.1 hge) h1)
    rw [memPow_iff h𝔞 hIm] at h1 h2
    have hJv : J ≤ v.asIdeal ^ valAt K 𝔞 v ν₀ := by
      rw [hJdef, Ideal.span_singleton_le_iff_mem]
      exact Ideal.pow_le_pow_right (by omega) (natCast_pow_mem hM N hv')
    refine multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_iff_le.2 (sup_le h1 hJv)) ?_
    intro h
    exact h2 (le_sup_left.trans (Ideal.dvd_iff_le.1 h))
  have hsub : (Ideal.finite_factors hG).toFinset ⊆ (finite_divM K hM).toFinset := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    rw [hmemV]
    refine divM_of_mN_mem hM N ?_
    exact (Ideal.dvd_iff_le.1 hv) ((le_sup_right : J ≤ Im ⊔ J) (Ideal.mem_span_singleton_self _))
  have hGnorm : (Ideal.absNorm G : ℝ) =
      ∏ v ∈ (finite_divM K hM).toFinset, (qv K v : ℝ) ^ valAt K 𝔞 v ν₀ := by
    conv_lhs => rw [ideal_eq_prod K.F hG]
    rw [map_prod, Nat.cast_prod]
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [map_pow, Nat.cast_pow, hmult v (hsub hv)]; rfl
    · intro v hv hnv
      rw [Set.Finite.mem_toFinset] at hnv
      rw [← hmult v hv, multiplicity_eq_zero_of_not_dvd hnv, pow_zero]
  have hJnorm : (Ideal.absNorm J : ℝ) = ((mN hM N : ℕ) : ℝ) ^ Module.finrank ℤ (𝓞 K.F) := by
    rw [hJdef, Ideal.absNorm_span_singleton]
    have h2 : Algebra.norm ℤ ((mN hM N : ℕ) : 𝓞 K.F) =
        ((mN hM N : ℕ) : ℤ) ^ Module.finrank ℤ (𝓞 K.F) := by
      have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K.F) ((mN hM N : ℕ) : ℤ)
      simpa using this
    rw [h2, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast; rfl
  rw [← hGnorm, ← hJnorm, ← Nat.cast_mul, ← map_mul, hcolon]

/-! ## 5. `|G'|` -/

/-- **`|G'| = ∏_{v ∣ M} q_v^{k_v}(1 - q_v⁻¹)`** (`QIdealCard`). -/
theorem qIdealCard (h𝔞 : 𝔞 ≠ 0) : QIdealCard K 𝔞 := by
  intro M L hM N hN ν₀ hnt
  have hM0 : M ≠ 0 := by omega
  have hq : qIdeal K 𝔞 M N ν₀ ≠ ⊥ := qIdeal_ne_bot K 𝔞 hM N ν₀.2
  have hset : {v : PrimeF K | qIdeal K 𝔞 M N ν₀ ≤ v.asIdeal} = {v | DivM K M v} := by
    ext v
    constructor
    · intro h
      have h1 := h (pow_mem_qIdeal K 𝔞 M N ν₀.2)
      rw [Nat.cast_pow] at h1
      exact v.isPrime.mem_of_pow_mem N h1
    · intro hv
      obtain ⟨p, hp, hpv⟩ := (Adl.natCast_mem_prime_iff K v hM0).1 hv
      exact qIdeal_le hN ((Adl.mem_primesDvd hM0 p).1 hp) hpv ν₀.2 (hnt v hv)
  have hphi := card_units_quotient K.F hq
  have hfin1 : (∏ᶠ (v : PrimeF K) (_ : qIdeal K 𝔞 M N ν₀ ≤ v.asIdeal),
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹)) =
      ∏ v ∈ (finite_divM K hM).toFinset, (1 - (qv K v : ℝ)⁻¹) := by
    show (∏ᶠ (v : PrimeF K) (_ : v ∈ {v : PrimeF K | qIdeal K 𝔞 M N ν₀ ≤ v.asIdeal}),
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹)) = _
    rw [hset]
    exact finprod_mem_eq_finite_toFinset_prod _ (finite_divM K hM)
  have hfin2 : (∏ᶠ (v : PrimeF K) (_ : DivM K M v),
      ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹)) =
      ∏ v ∈ (finite_divM K hM).toFinset,
        ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹) :=
    finprod_mem_eq_finite_toFinset_prod (s := {v : PrimeF K | DivM K M v}) _ (finite_divM K hM)
  have hnorm := absNorm_qIdeal h𝔞 hM hN ν₀ hnt
  have hg : Fintype.card (IdxN K 𝔞) = Module.finrank ℤ (𝓞 K.F) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]
    exact fractionalIdeal_rank K.F (n0U K 𝔞 h𝔞)
  have hP : (∏ p ∈ primesOf hM, ((((p : ℕ) ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ)) =
      ((mN hM N : ℕ) : ℝ) ^ Module.finrank ℤ (𝓞 K.F) := by
    unfold mN
    push_cast
    rw [Finset.prod_pow, hg]
  have hne : (∏ v ∈ (finite_divM K hM).toFinset, (qv K v : ℝ) ^ valAt K 𝔞 v ν₀) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
    have := qv_two_le v
    positivity
  show (Nat.card (𝓞 K.F ⧸ qIdeal K 𝔞 M N ν₀)ˣ : ℝ) = _
  rw [hphi, hfin1, hfin2, hP, ← hnorm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  field_simp

/-- **Lemma `nc:lem:cellmeasure`** (`EQO.CellMeasureEq`) from the two halves of Lemma
`nc:lem:localnorms` that are not proved: the lower bound for the measure of `N(𝔞_p)`, and the
description of `N(𝔞_p) ∩ 𝔫₀` by the symbols `η_v` and the parity of the valuations. -/
theorem cellMeasureEq_of_local (hGe : 𝔞 ≠ 0 → NormDensityGe K 𝔞)
    (hEta : 𝔞 ≠ 0 → NormIffEta K 𝔞) : CellMeasureEq K 𝔞 :=
  cellMeasureEq_of hGe hEta qIdealCard

end Proj

end

end EQL
end PartIV
end ArithmeticRigidity

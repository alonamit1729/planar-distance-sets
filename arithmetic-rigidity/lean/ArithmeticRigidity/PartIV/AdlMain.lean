/-
# Part IV, Theorem `nc:thm:NKinf`: the adelic step `NKinfAdelicStep` from local statements

## Results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `densityM_eq_prod`: `densityM K M = ∏_{p ∣ M} densityM K p` (each prime of `F` lies over one
  rational prime); `densityM_nonneg`.
* `NormDensityLe K 𝔞`: `Haar(N(𝔞_p)) ≤ ∏_{v ∣ p} d_v` for every rational prime `p` (the upper
  half of `LocalNorms K 𝔞` of `SettingStatements.lean`, Lemma `nc:lem:localnorms`).
* **`normKneserInf_of_local`**: for `𝔞 ≠ 0`,
  `NormSetOpen K 𝔞 → RegularAE K 𝔞 → NormDensityLe K 𝔞 → NKinfFiniteLevel K → NormKneserInf K 𝔞`.
* **`nkinfAdelicStep_of_local`**: `... → NKinfAdelicStep K 𝔞`; `nkinfAdelicStep_of_localNorms`
  (with `LocalNorms`), `normKneserInf_of_level` (from `NormKneserLevel K`).

`NormSetOpen` and `RegularAE` are theorems of `LocRegular.lean`; see `AdlFinal.lean`.
`NormDensityLe` is reduced to a finite-level count in `AdlCount.lean`.
-/
import ArithmeticRigidity.PartIV.AdlMaps

open MeasureTheory Set NumberField
open scoped ENNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Adl

open PartIII PartII.NormKneser PartII.Fibres Arch

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## The density of a level is the product over the rational primes -/

theorem localDensity_nonneg (𝔭 : PrimeF K) : 0 ≤ localDensity K 𝔭 := by
  unfold localDensity
  split <;> positivity

theorem densityM_nonneg (M : ℕ) : 0 ≤ densityM K M :=
  finprod_nonneg fun 𝔭 => finprod_nonneg fun _ => localDensity_nonneg K 𝔭

theorem natCast_mem_prime_iff (𝔭 : PrimeF K) {M : ℕ} (hM : M ≠ 0) :
    (M : 𝓞 K.F) ∈ 𝔭.asIdeal ↔ ∃ p ∈ primesDvd M, (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal := by
  constructor
  · induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro h
      by_cases h1 : M = 1
      · exfalso
        rw [h1, Nat.cast_one] at h
        exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
      · obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
        have hk0 : k ≠ 0 := fun hk => hM (by rw [hk, mul_zero])
        rw [Nat.cast_mul] at h
        rcases 𝔭.isPrime.mem_or_mem h with h | h
        · exact ⟨⟨p, hp⟩, (mem_primesDvd hM _).2 (Dvd.intro k rfl), h⟩
        · have hlt : k < p * k := by
            have := hp.one_lt
            nlinarith [Nat.pos_of_ne_zero hk0]
          obtain ⟨q, hq, hq'⟩ := ih k hlt hk0 h
          exact ⟨q, (mem_primesDvd hM _).2 (Dvd.dvd.mul_left ((mem_primesDvd hk0 _).1 hq) p), hq'⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨k, hk⟩ := (mem_primesDvd hM p).1 hp
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h

theorem densityM_eq_prod {M : ℕ} (hM : M ≠ 0) :
    densityM K M = ∏ p ∈ primesDvd M, densityM K (p : ℕ) := by
  have hset : {𝔭 : PrimeF K | (M : 𝓞 K.F) ∈ 𝔭.asIdeal} =
      ⋃ p ∈ (primesDvd M : Set Nat.Primes),
        {𝔭 : PrimeF K | (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal} := by
    ext 𝔭
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_coe, exists_prop]
    exact natCast_mem_prime_iff K 𝔭 hM
  have hdisj : (primesDvd M : Set Nat.Primes).PairwiseDisjoint
      fun p => {𝔭 : PrimeF K | (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal} := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    intro 𝔭 hp hq
    have hcop : IsCoprime ((p : ℕ) : ℤ) ((q : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes p.2 q.2).2 fun h => hpq (Subtype.ext h))
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (a : 𝓞 K.F) * (((p : ℕ) : ℕ) : 𝓞 K.F) + (b : 𝓞 K.F) * (((q : ℕ) : ℕ) : 𝓞 K.F) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K.F) hab
    have : (1 : 𝓞 K.F) ∈ 𝔭.asIdeal := by
      rw [← h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hq)
    exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hfin : ∀ p ∈ (primesDvd M : Set Nat.Primes),
      {𝔭 : PrimeF K | (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal}.Finite := by
    intro p _
    have hne : (Ideal.span {(((p : ℕ) : ℕ) : 𝓞 K.F)} : Ideal (𝓞 K.F)) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast p.2.ne_zero
    refine (Ideal.finite_factors hne).subset fun 𝔭 h => ?_
    show 𝔭.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact h
  have h1 : densityM K M = ∏ᶠ 𝔭 ∈ {𝔭 : PrimeF K | (M : 𝓞 K.F) ∈ 𝔭.asIdeal}, localDensity K 𝔭 :=
    rfl
  rw [h1, hset, finprod_mem_biUnion hdisj (Finset.finite_toSet _) hfin, finprod_mem_coe_finset]
  rfl

/-! ## The local hypothesis on the density of the norms -/

/-- **(P), Lemma `nc:lem:localnorms`, upper bound**: the Haar measure of `N(𝔞_p)` in
`𝔫_{0,p}` is at most the product of the local densities `1`, `q_v/(q_v+1)`, `1/2` over
`v ∣ p`. (The lemma gives equality: `LocalNorms` of `SettingStatements.lean`.) -/
def NormDensityLe : Prop :=
  ∀ p : Nat.Primes,
    haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≤ ENNReal.ofReal (densityM K (p : ℕ))

theorem normDensityLe_of_localNorms (h : LocalNorms K 𝔞) : NormDensityLe K 𝔞 :=
  fun p => (h p).le

variable {K 𝔞}

theorem prod_haar_range_le (hD : NormDensityLe K 𝔞) {M : ℕ} (hM : M ≠ 0) :
    ∏ p ∈ primesDvd M, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≤
      ENNReal.ofReal |densityM K M| := by
  rw [abs_of_nonneg (densityM_nonneg K M), densityM_eq_prod K hM,
    ENNReal.ofReal_prod_of_nonneg fun p _ => densityM_nonneg K _]
  exact Finset.prod_le_prod fun p _ => hD p

/-! ## Theorem `nc:thm:NKinf` -/

/-- **Theorem `nc:thm:NKinf`** (norm Kneser inequality with places of all kinds, for the set
of all infinite places) for `𝔞 ≠ 0`, from the finite levels (`NKinfFiniteLevel`, that is
`cm:thm:NK` and the two-set inequalities) and three local statements at the rational
primes: `N(𝔞_p)` minus the points with a zero component is open (`NormSetOpen`), its complement
is a `𝗇_p`-null set (`RegularAE`), and the Haar measure of `N(𝔞_p)` is at most the product of
the local densities (`NormDensityLe`). -/
theorem normKneserInf_of_local (h𝔞 : 𝔞 ≠ 0) (hO : FibP.NormSetOpen K 𝔞)
    (hR : FibN.RegularAE K 𝔞) (hD : NormDensityLe K 𝔞) (hNK : NKinfFiniteLevel K) :
    NormKneserInf K 𝔞 := by
  intro M X hM1 hX hne hlev
  have hM : M ≠ 0 := by omega
  exact normKneserInf_at hM (fun n => (nonempty_levelMaps h𝔞 hM (n + 1)).some) hO hR
    (prod_haar_range_le hD hM) hNK X hX hne hlev

/-- **The adelic step `NKinfAdelicStep`** of `ArchNKinf.lean`, from the three local
statements. -/
theorem nkinfAdelicStep_of_local (h𝔞 : 𝔞 ≠ 0) (hO : FibP.NormSetOpen K 𝔞)
    (hR : FibN.RegularAE K 𝔞) (hD : NormDensityLe K 𝔞) : NKinfAdelicStep K 𝔞 :=
  fun hNK => normKneserInf_of_local h𝔞 hO hR hD hNK

/-- The same with `LocalNorms` (`nc:lem:localnorms`, measures) of `SettingStatements.lean`. -/
theorem nkinfAdelicStep_of_localNorms (h𝔞 : 𝔞 ≠ 0) (hO : FibP.NormSetOpen K 𝔞)
    (hR : FibN.RegularAE K 𝔞) (hL : LocalNorms K 𝔞) : NKinfAdelicStep K 𝔞 :=
  nkinfAdelicStep_of_local h𝔞 hO hR (normDensityLe_of_localNorms K 𝔞 hL)

/-- Theorem `nc:thm:NKinf` from Theorem `cm:thm:NK` (level by level) and the local statements. -/
theorem normKneserInf_of_level (h𝔞 : 𝔞 ≠ 0) (hO : FibP.NormSetOpen K 𝔞)
    (hR : FibN.RegularAE K 𝔞) (hD : NormDensityLe K 𝔞) (hNK : NormKneserLevel K) :
    NormKneserInf K 𝔞 :=
  normKneserInf_of_local h𝔞 hO hR hD (nkinfFiniteLevel K hNK)

end

end Adl
end PartIV
end ArithmeticRigidity

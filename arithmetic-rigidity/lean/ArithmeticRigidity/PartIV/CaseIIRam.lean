/-
# Part IV, Lemma `nc:lem:R`, case (II), item 7: the Ramanujan-type sum

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, item 6 ("The Ramanujan-type sum");
`part3.tex`, proof of Lemma `cm:lem:R`, "The Ramanujan-type sum":
`c_ℛ(ψ) = M^{2g} ∑_{𝔡 ∣ 𝔔, 𝔣 ∣ 𝔡} μ(𝔡)/N𝔡` vanishes unless `𝔣 ∣ 𝔔` and then
`|c_ℛ(ψ)|/|ℛ| = ∏_{𝔓 ∣ 𝔣} (N𝔓 - 1)^{-1} ≤ 2^g N𝔣^{-1/2}`.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`), for a
finite set `𝔓𝔓` of primes of `K` (`𝔔 = ∏ 𝔓𝔓`) and an ideal `𝔣 ≠ 0`:

* `exists_idl_eq_of_le`: a divisor of a product of distinct primes is the product of a subset;
* `ram_eq`: `∑_{S ⊆ 𝔓𝔓, S ⊇ S₀} (-1)^{|S|}/N(∏S) = (-1)^{|S₀|}/N(∏S₀) ∏_{𝔓𝔓 ∖ S₀}(1 - 1/N𝔓)`;
* `prod_inv_sub_one_le`: `∏_{𝔓 ∈ S₀} (N𝔓 - 1)^{-1} ≤ min(1, 2^{m/2} N(∏S₀)^{-1/2})`, `m` the number
  of primes of `K` of norm `2`;
* **`ramanujanSum : RamanujanSum K`**.

The constant is `2^{m/2}`; the paper's `2^g` is the bound `m ≤ 2g = [K:ℚ]`, which is not needed.
-/
import ArithmeticRigidity.PartIV.CaseIIItems

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {K : CField}

/-- `N𝔓` as a real number. -/
def wP (𝔓 : PrimeK K) : ℝ := (Ideal.absNorm 𝔓.asIdeal : ℝ)

theorem two_le_wP (𝔓 : PrimeK K) : 2 ≤ wP 𝔓 := two_le_absNorm 𝔓

theorem absNorm_idl' (S : Finset (PrimeK K)) :
    (Ideal.absNorm (LemR.idl S) : ℝ) = ∏ 𝔓 ∈ S, wP 𝔓 := absNorm_idl S

/-! ## Divisors of a product of distinct primes -/

theorem idl_empty : LemR.idl (∅ : Finset (PrimeK K)) = ⊤ := by
  unfold LemR.idl; rw [Finset.prod_empty, Ideal.one_eq_top]

theorem exists_idl_eq_of_le (S : Finset (PrimeK K)) :
    ∀ 𝔣 : Ideal (𝓞 K.K), LemR.idl S ≤ 𝔣 → ∃ S₀ ⊆ S, 𝔣 = LemR.idl S₀ := by
  induction S using Finset.induction_on with
  | empty =>
    intro 𝔣 h
    rw [idl_empty, top_le_iff] at h
    exact ⟨∅, le_rfl, by rw [h, idl_empty]⟩
  | insert 𝔓 S hS ih =>
    intro 𝔣 h
    rw [idl_insert hS] at h
    by_cases h𝔓 : 𝔣 ≤ 𝔓.asIdeal
    · obtain ⟨𝔣', rfl⟩ := Ideal.dvd_iff_le.2 h𝔓
      have h1 : 𝔓.asIdeal * 𝔣' ∣ 𝔓.asIdeal * LemR.idl S := Ideal.dvd_iff_le.2 h
      have h2 : 𝔣' ∣ LemR.idl S := (mul_dvd_mul_iff_left 𝔓.ne_bot).1 h1
      obtain ⟨S₀, hS₀, rfl⟩ := ih 𝔣' (Ideal.le_of_dvd h2)
      have hn : 𝔓 ∉ S₀ := fun hm => hS (hS₀ hm)
      exact ⟨insert 𝔓 S₀, Finset.insert_subset_insert _ hS₀, (idl_insert hn).symm⟩
    · have hcop : IsCoprime 𝔣 𝔓.asIdeal := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have := 𝔓.isMaximal.eq_of_le hne le_sup_right
        exact h𝔓 (this ▸ le_sup_left)
      have h1 : 𝔣 ∣ LemR.idl S * 𝔓.asIdeal := by
        rw [mul_comm]; exact Ideal.dvd_iff_le.2 h
      have h2 : 𝔣 ∣ LemR.idl S := hcop.dvd_of_dvd_mul_right h1
      obtain ⟨S₀, hS₀, rfl⟩ := ih 𝔣 (Ideal.le_of_dvd h2)
      exact ⟨S₀, hS₀.trans (Finset.subset_insert _ _), rfl⟩

theorem idl_le_idl_iff {S S₀ : Finset (PrimeK K)} : LemR.idl S ≤ LemR.idl S₀ ↔ S₀ ⊆ S := by
  constructor
  · intro h 𝔔 h𝔔
    exact mem_of_idl_le (h.trans (idl_le_of_mem h𝔔))
  · intro h
    exact Ideal.le_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ h)

/-! ## The signed sum -/

theorem sum_powerset_signed (D : Finset (PrimeK K)) :
    ∑ U ∈ D.powerset, (-1 : ℝ) ^ U.card / ∏ 𝔓 ∈ U, wP 𝔓 = ∏ 𝔓 ∈ D, (1 - 1 / wP 𝔓) := by
  have h := Finset.prod_add (fun 𝔓 : PrimeK K => -(1 / wP 𝔓)) (fun _ => (1 : ℝ)) D
  have e : ∏ 𝔓 ∈ D, (1 - 1 / wP 𝔓) = ∏ 𝔓 ∈ D, (-(1 / wP 𝔓) + 1) :=
    Finset.prod_congr rfl fun 𝔓 _ => by ring
  rw [e, h]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_div_distrib,
    Finset.prod_const_one]
  ring

theorem ram_eq {PP S₀ : Finset (PrimeK K)} (h : S₀ ⊆ PP) :
    ∑ S ∈ PP.powerset.filter (fun S => LemR.idl S ≤ LemR.idl S₀),
        (-1 : ℝ) ^ S.card / (Ideal.absNorm (LemR.idl S) : ℝ)
      = (-1 : ℝ) ^ S₀.card / (∏ 𝔓 ∈ S₀, wP 𝔓) * ∏ 𝔓 ∈ PP \ S₀, (1 - 1 / wP 𝔓) := by
  rw [← sum_powerset_signed, Finset.mul_sum]
  refine Finset.sum_bij' (fun S _ => S \ S₀) (fun U _ => S₀ ∪ U) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hS.1 le_rfl
  · intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter, Finset.mem_powerset, idl_le_idl_iff]
    exact ⟨Finset.union_subset h (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · intro S hS
    rw [Finset.mem_filter, idl_le_idl_iff] at hS
    exact Finset.union_sdiff_of_subset hS.2
  · intro U hU
    rw [Finset.mem_powerset] at hU
    refine Finset.union_sdiff_cancel_left ?_
    exact (Finset.disjoint_sdiff.mono_right hU)
  · intro S hS
    rw [Finset.mem_filter, idl_le_idl_iff] at hS
    rw [absNorm_idl', ← Finset.prod_sdiff hS.2, ← Finset.card_sdiff_add_card_eq_card hS.2, pow_add]
    have h1 : ∏ 𝔓 ∈ S \ S₀, wP 𝔓 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun 𝔓 _ => by have := two_le_wP 𝔓; linarith
    have h2 : ∏ 𝔓 ∈ S₀, wP 𝔓 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun 𝔓 _ => by have := two_le_wP 𝔓; linarith
    field_simp

/-! ## The bound `∏ (N𝔓 - 1)^{-1} ≤ 2^{m/2} N𝔣^{-1/2}` -/

variable (K) in
/-- The primes of `K` of norm `2`. -/
def primesTwo : Finset (PrimeK K) :=
  (Set.Finite.preimage (f := fun 𝔓 : PrimeK K => 𝔓.asIdeal)
    (Function.Injective.injOn fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
    (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K.K) 2)).toFinset

theorem mem_primesTwo {𝔓 : PrimeK K} : 𝔓 ∈ primesTwo K ↔ Ideal.absNorm 𝔓.asIdeal = 2 := by
  unfold primesTwo
  simp

variable (K) in
/-- `2^{m/2}`, `m` the number of primes of `K` of norm `2`. -/
def ramConst : ℝ := Real.sqrt 2 ^ (primesTwo K).card

theorem one_le_ramConst : 1 ≤ ramConst K :=
  one_le_pow₀ (Real.one_le_sqrt.2 (by norm_num))

theorem inv_sub_one_le (𝔓 : PrimeK K) :
    1 / (wP 𝔓 - 1) ≤ (if 𝔓 ∈ primesTwo K then Real.sqrt 2 else 1) / Real.sqrt (wP 𝔓) := by
  have h2 := two_le_wP 𝔓
  have hs : 0 < Real.sqrt (wP 𝔓) := Real.sqrt_pos.2 (by linarith)
  split_ifs with h
  · have : wP 𝔓 = 2 := by
      unfold wP; rw [mem_primesTwo.1 h]; norm_num
    rw [this, div_self (by positivity)]
    norm_num
  · have h3 : (3 : ℝ) ≤ wP 𝔓 := by
      have h4 : Ideal.absNorm 𝔓.asIdeal ≠ 2 := fun h' => h (mem_primesTwo.2 h')
      have h5 : 2 ≤ Ideal.absNorm 𝔓.asIdeal := by
        have := two_le_absNorm 𝔓; exact_mod_cast this
      have : 3 ≤ Ideal.absNorm 𝔓.asIdeal := by omega
      unfold wP
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) hs, one_mul, one_mul, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩

theorem prod_inv_sub_one_le (S₀ : Finset (PrimeK K)) :
    ∏ 𝔓 ∈ S₀, 1 / (wP 𝔓 - 1) ≤ min 1 (ramConst K / Real.sqrt (∏ 𝔓 ∈ S₀, wP 𝔓)) := by
  have hpos : ∀ 𝔓 ∈ S₀, 0 ≤ 1 / (wP 𝔓 - 1) := fun 𝔓 _ => by
    have := two_le_wP 𝔓
    have : 0 < wP 𝔓 - 1 := by linarith
    positivity
  rw [le_min_iff]
  constructor
  · refine Finset.prod_le_one₀ hpos fun 𝔓 _ => ?_
    have := two_le_wP 𝔓
    rw [div_le_one (by linarith)]
    linarith
  · refine (Finset.prod_le_prod₀ hpos fun 𝔓 _ => inv_sub_one_le 𝔓).trans ?_
    rw [Finset.prod_div_distrib]
    have h1 : ∏ 𝔓 ∈ S₀, Real.sqrt (wP 𝔓) = Real.sqrt (∏ 𝔓 ∈ S₀, wP 𝔓) := by
      induction S₀ using Finset.induction_on with
      | empty => simp
      | insert 𝔓 S hS ih =>
        rw [Finset.prod_insert hS, Finset.prod_insert hS,
          Real.sqrt_mul (by have := two_le_wP 𝔓; linarith), ih]
        intro 𝔔 h𝔔
        exact hpos 𝔔 (Finset.mem_insert_of_mem h𝔔)
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    unfold ramConst
    refine pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) ?_
    exact Finset.card_le_card fun 𝔓 h𝔓 => (Finset.mem_filter.1 h𝔓).2

variable (K) in
/-- **Item 7**: the Ramanujan-type sum. -/
theorem ramanujanSum : RamanujanSum K := by
  refine ⟨ramConst K, one_le_ramConst, fun PP 𝔣 h𝔣 => ?_⟩
  have hfac : ∀ 𝔓 ∈ PP, 0 ≤ 1 - 1 / wP 𝔓 := fun 𝔓 _ => by
    have := two_le_wP 𝔓
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hprod : 0 ≤ ∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓) := Finset.prod_nonneg hfac
  have hmin : 0 ≤ min 1 (ramConst K / Real.sqrt (Ideal.absNorm 𝔣 : ℝ)) := by
    have := one_le_ramConst (K := K)
    exact le_min zero_le_one (by positivity)
  by_cases hex : ∃ S ∈ PP.powerset, LemR.idl S ≤ 𝔣
  · obtain ⟨S, hS, hle⟩ := hex
    obtain ⟨S₀, hS₀, rfl⟩ := exists_idl_eq_of_le S 𝔣 hle
    have hS₀PP : S₀ ⊆ PP := hS₀.trans (Finset.mem_powerset.1 hS)
    rw [ram_eq hS₀PP, absNorm_idl']
    have hw0 : ∀ 𝔓 ∈ S₀, 0 < wP 𝔓 := fun 𝔓 _ => by have := two_le_wP 𝔓; linarith
    have hP0 : 0 < ∏ 𝔓 ∈ S₀, wP 𝔓 := Finset.prod_pos hw0
    have hD0 : 0 ≤ ∏ 𝔓 ∈ PP \ S₀, (1 - 1 / wP 𝔓) :=
      Finset.prod_nonneg fun 𝔓 h𝔓 => hfac 𝔓 (Finset.mem_sdiff.1 h𝔓).1
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hP0, abs_of_nonneg hD0]
    have e : 1 / (∏ 𝔓 ∈ S₀, wP 𝔓) * ∏ 𝔓 ∈ PP \ S₀, (1 - 1 / wP 𝔓)
        = (∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓)) * ∏ 𝔓 ∈ S₀, 1 / (wP 𝔓 - 1) := by
      rw [← Finset.prod_sdiff hS₀PP, mul_assoc, ← Finset.prod_mul_distrib]
      have : ∏ 𝔓 ∈ S₀, (1 - 1 / wP 𝔓) * (1 / (wP 𝔓 - 1)) = ∏ 𝔓 ∈ S₀, 1 / wP 𝔓 :=
        Finset.prod_congr rfl fun 𝔓 h𝔓 => by
          have := two_le_wP 𝔓
          have h1 : wP 𝔓 - 1 ≠ 0 := by linarith
          have h2 : wP 𝔓 ≠ 0 := by linarith
          field_simp
      rw [this, Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (prod_inv_sub_one_le S₀) hprod
  · have : PP.powerset.filter (fun S => LemR.idl S ≤ 𝔣) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hle
      exact hex ⟨S, hS, hle⟩
    rw [this, Finset.sum_empty, abs_zero]
    exact mul_nonneg hprod hmin

end

end CaseII
end PartIV
end ArithmeticRigidity

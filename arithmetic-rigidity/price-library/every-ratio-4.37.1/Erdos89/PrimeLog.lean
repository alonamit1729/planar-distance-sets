module

public import Erdos89.IdealCount

@[expose] public section

/-!
# An elementary estimate for sums over prime ideals

Double-count the prime divisors of all integral ideals of norm at most X.
The estimate on a logarithmic block works also with an arbitrary positive
power at each prime.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

theorem primeNZ_inj : Function.Injective (@primeNZ K _ _) := by
  intro p q h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)

theorem card_places_le (B : Finset (Place K)) {X : ℝ} (h : ∀ p ∈ B, primeSize p ≤ X) :
    B.card ≤ (ideals K X).card :=
  card_le_card_of_injOn primeNZ (fun p hp => mem_ideals.mpr (h p hp)) primeNZ_inj.injOn

theorem finite_places (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {p : Place K | primeSize p ≤ X}.Finite :=
  (finite_ideals K X).preimage primeNZ_inj.injOn

def places (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_places K X).toFinset

@[simp] theorem mem_places {X : ℝ} {p : Place K} : p ∈ places K X ↔ primeSize p ≤ X :=
  Set.Finite.mem_toFinset _

theorem sum_log_primes_dvd (I : NZ K) (B : Finset (Place K)) :
    (∑ p ∈ B with p.asIdeal ∣ I.val, Real.log (primeSize p)) ≤ Real.log (sizeI I) := by
  let S := B.filter (fun p => p.asIdeal ∣ I.val)
  have hd : (∏ p ∈ S, p.asIdeal) ∣ I.val :=
    prod_dvd_of_coprime (fun p _ q _ hpq => p.isCoprime_of_ne q hpq)
      (fun _ h => (mem_filter.mp h).2)
  have he := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)
  have hh : (∏ p ∈ S, primeSize p) ≤ sizeI I := by
    rw [map_prod] at he
    unfold primeSize sizeI
    exact_mod_cast he
  rw [← Real.log_prod (fun p _ => (primeSize_pos p).ne')]
  exact Real.log_le_log (prod_pos fun p _ => primeSize_pos p) hh

theorem many_multiples (p : Place K) (X : ℝ) :
    (ideals K (X/primeSize p)).card ≤
      ((ideals K X).filter fun I => p.asIdeal ∣ I.val).card := by
  apply card_le_card_of_injOn (fun J => primeNZ p * J)
  · intro J hJ
    refine mem_filter.mpr ⟨mem_ideals.mpr ?_, dvd_mul_right _ _⟩
    rw [sizeI_mul,sizeI_primeNZ,mul_comm]
    exact (le_div_iff₀ (primeSize_pos p)).mp (mem_ideals.mp hJ)
  · exact fun _ _ _ _ h => mul_left_cancel h

theorem sum_log_div_primeSize (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ B : Finset (Place K),
      (∀ p ∈ B, Real.log (primeSize p) ≤ Y) →
      ∑ p ∈ B, Real.log (primeSize p) / primeSize p ≤ C * Y := by
  obtain ⟨a,b,ha,hb,h⟩ := ideal_bounds K
  have hb' := one_pos.trans_le hb
  refine ⟨b/a, by positivity, ?_⟩
  intro Y hy B hB
  let X := Real.exp Y
  have hx : 0 < X := Real.exp_pos _
  have hx' : 1 ≤ X := Real.one_le_exp_iff.mpr hy
  let T := ideals K X
  have hsum : a * X * (∑ p ∈ B, Real.log (primeSize p) / primeSize p) ≤
      b * X * Y := by
    calc
      _ ≤ ∑ p ∈ B, ∑ I ∈ T, if p.asIdeal ∣ I.val then Real.log (primeSize p) else 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro p hp
        have hp' := (Real.log_le_iff_le_exp (primeSize_pos p)).mp (hB p hp)
        have hct := (h (X/primeSize p) ((one_le_div (primeSize_pos p)).mpr hp')).1.trans
          (Nat.cast_le.mpr (many_multiples p X))
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        convert mul_le_mul_of_nonneg_right hct (Real.log_nonneg (one_lt_primeSize p).le) using 1
        ring
      _ ≤ ∑ _I ∈ T, Y := by
        rw [sum_comm]
        apply sum_le_sum
        intro I hi
        rw [← sum_filter]
        exact (sum_log_primes_dvd I B).trans
          ((Real.log_le_iff_le_exp (sizeI_pos I)).mpr (mem_ideals.mp hi))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h X hx').2 hy
  apply (mul_le_mul_iff_right₀ (mul_pos ha hx)).mp
  exact hsum.trans_eq (by field_simp)

theorem primeSize_le_normQ {e : Place K → ℕ} (p : Place K) (hp : 0 < e p) :
    primeSize p ≤ normQ e p := by
  rw [normQ_eq]
  simpa using pow_le_pow_right₀ (one_lt_primeSize p).le (show 1 ≤ e p from hp)

theorem log_div_power (x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : 0 < m) :
    Real.log (x^m) / x^m ≤ Real.log x / x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hx' : 0 < x := by linarith
  have hn : ((n+1:ℕ):ℝ) ≤ x^n := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx n)
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [Real.log_pow,pow_succ,div_le_div_iff₀ (by positivity) hx',mul_left_comm (Real.log x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (Real.log_nonneg (show 1 ≤ x by linarith))) hx'.le

def weight (e : Place K → ℕ) (p : Place K) : ℝ := 1 / (normQ e p - 1)

theorem weight_pos {e : Place K → ℕ} (he : ∀ p, 0 < e p) (p : Place K) : 0 < weight e p :=
  one_div_pos.mpr (sub_pos.mpr ((one_lt_primeSize p).trans_le (primeSize_le_normQ p (he p))))

theorem mass_bound (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 < M ∧ ∀ (e : Place K → ℕ), (∀ p, 0 < e p) → ∀ B,
      MassBound (fun p => Real.log (normQ e p)) (weight e) B M := by
  obtain ⟨C,hC,h⟩ := sum_log_div_primeSize K
  refine ⟨4*C,by positivity,?_⟩
  intro e he B Y hy S _ hs
  have hb := h Y hy.le S (fun p hp => (Real.log_le_log (primeSize_pos p)
    (primeSize_le_normQ p (he p))).trans (hs p hp).2)
  apply (mul_le_mul_iff_right₀ hy).mp
  calc
    _ ≤ 4 * (∑ p ∈ S, Real.log (primeSize p) / primeSize p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      have hq := (two_le_primeSize p).trans (primeSize_le_normQ p (he p))
      have hl := log_div_power _ (two_le_primeSize p) _ (he p)
      rw [← normQ_eq] at hl
      apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4))
      have htt : weight e p ≤ 2 / normQ e p := by
        rw [weight,div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact (mul_le_mul_of_nonneg_left htt hy.le).trans (by
        rw [← mul_div_assoc,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (normQ_pos e p).le
        linarith [(hs p hp).1])
    _ ≤ 4 * (C * Y) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end Erdos89.Lattice

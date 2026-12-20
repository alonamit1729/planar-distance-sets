/-
# Part IV, Section `nc:sec:EQ`: the sets `S_a` and their Euler products (package `EQE`)

See the header of `EQEFinal.lean`. For a finite set `V` of primes of `F` and exponents `a`:

* `Pa = ∏_{v ∈ V} 𝔭_v^{a_v}`; `mem_Sa_mul`, `Pa_dvd_of_mem`: `S_a = P_a · {𝔫 ∈ S prime to V}` if
  `P_a ∈ S`, and `S_a = ∅` otherwise; `Pa_mem_iff`: `P_a ∈ S` iff `a_v` is even at the inert `v`;
* `sa_euler`: for a completely multiplicative `υ`, `‖υ‖ ≤ 1`, and `Re s > 1`,
  `∑_{𝔫 ∈ S prime to V} υ(𝔫) N𝔫^{-s} = exp(-∑_{𝔭 ∉ V} log(1 - (υ(𝔭) N𝔭^{-s})^{m_𝔭}))`;
* `sa_series`: `∑_{𝔪 ∈ S_a} υ(𝔪) N𝔪^{-s} = [P_a ∈ S] υ(P_a) N P_a^{-s} ∑_{𝔫 ∈ S prime to V} …`.
-/
import ArithmeticRigidity.PartIV.EQED1
import ArithmeticRigidity.PartIV.EQOLemmas

open Filter Topology NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)

/-! ## The structure of `S_a` -/

/-- `P_a = ∏_{v ∈ V} 𝔭_v^{a_v}`. -/
def Pa : Ideal (𝓞 K.F) := ∏ v ∈ V, v.asIdeal ^ a v

theorem Pa_ne_bot : Pa K V a ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot

theorem pow_dvd_iff_count (v : PrimeF K) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) (n : ℕ) :
    v.asIdeal ^ n ∣ I ↔ n ≤ (normalizedFactors I).count v.asIdeal := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ v.ne_bot) hI,
    normalizedFactors_pow, normalizedFactors_irreducible v.prime.irreducible, normalize_eq,
    Multiset.nsmul_singleton, Multiset.le_count_iff_replicate_le]

theorem le_pow_iff_count (v : PrimeF K) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) (n : ℕ) :
    I ≤ v.asIdeal ^ n ↔ n ≤ (normalizedFactors I).count v.asIdeal := by
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_count K v hI]

theorem count_Pa (𝔮 : PrimeF K) :
    (normalizedFactors (Pa K V a)).count 𝔮.asIdeal = if 𝔮 ∈ V then a 𝔮 else 0 := by
  unfold Pa
  induction V using Finset.induction_on with
  | empty => simp
  | insert v V hv ih =>
    have h0 : (∏ x ∈ V, x.asIdeal ^ a x) ≠ ⊥ := Pa_ne_bot K V a
    rw [Finset.prod_insert hv, count_pow_mul K 𝔮 v _ h0, ih]
    by_cases h1 : 𝔮 = v
    · subst h1; simp [hv]
    · by_cases h2 : 𝔮 ∈ V <;> simp [h1, h2]

theorem count_Pa_mul (𝔮 : PrimeF K) {J : Ideal (𝓞 K.F)} (hJ : J ≠ ⊥) :
    (normalizedFactors (Pa K V a * J)).count 𝔮.asIdeal =
      (if 𝔮 ∈ V then a 𝔮 else 0) + (normalizedFactors J).count 𝔮.asIdeal := by
  rw [normalizedFactors_mul (Pa_ne_bot K V a) hJ, Multiset.count_add, count_Pa]

/-- `P_a ∈ S` iff `a_v` is even at the inert primes of `V`. -/
theorem Pa_mem_iff : Pa K V a ∈ SNorm K ↔ ∀ v ∈ V, IsInert K v → Even (a v) := by
  rw [SNorm_eq_SPaper]
  constructor
  · rintro ⟨-, h⟩ v hv hin
    have := h v hin
    rwa [count_Pa, if_pos hv] at this
  · intro h
    refine ⟨Pa_ne_bot K V a, fun 𝔭 hin => ?_⟩
    rw [count_Pa]
    split_ifs with hv
    · exact h 𝔭 hv hin
    · exact Even.zero

theorem Pa_dvd_of_mem {I : Ideal (𝓞 K.F)} (h : I ∈ EQO.Sa K V a) : Pa K V a ∣ I := by
  have hI : I ≠ ⊥ := h.1.1
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (Pa_ne_bot K V a) hI, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors (Pa K V a)
  · have hp := prime_of_normalized_factor q hq
    set v : PrimeF K := ⟨q, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ with hv
    show (normalizedFactors (Pa K V a)).count v.asIdeal ≤ (normalizedFactors I).count v.asIdeal
    rw [count_Pa]
    split_ifs with hvV
    · exact (le_pow_iff_count K v hI _).1 (h.2 v hvV).1
    · exact Nat.zero_le _
  · rw [Multiset.count_eq_zero_of_notMem hq]; exact Nat.zero_le _

theorem mem_Sa_mul (J : Ideal (𝓞 K.F)) :
    Pa K V a * J ∈ EQO.Sa K V a ↔
      Pa K V a ∈ SNorm K ∧ J ∈ SNorm K ∧ ∀ v ∈ V, ¬ J ≤ v.asIdeal := by
  by_cases hJ : J = ⊥
  · subst hJ
    constructor
    · intro h; exact absurd (by simp) h.1.1
    · intro h; exact absurd rfl h.2.1.1
  have hPJ : Pa K V a * J ≠ ⊥ := mul_ne_zero (Pa_ne_bot K V a) hJ
  have hle1 : ∀ v : PrimeF K, J ≤ v.asIdeal ↔ 1 ≤ (normalizedFactors J).count v.asIdeal := by
    intro v
    have := le_pow_iff_count K v hJ 1
    rwa [pow_one] at this
  unfold EQO.Sa
  simp only [Set.mem_ofPred_eq, SNorm_eq_SPaper, SPaper]
  constructor
  · rintro ⟨⟨-, hev⟩, hV⟩
    have hc0 : ∀ v ∈ V, (normalizedFactors J).count v.asIdeal = 0 := by
      intro v hv
      obtain ⟨h1, h2⟩ := hV v hv
      rw [le_pow_iff_count K v hPJ, count_Pa_mul K V a v hJ, if_pos hv] at h1 h2
      omega
    refine ⟨⟨Pa_ne_bot K V a, fun 𝔭 hin => ?_⟩, ⟨hJ, fun 𝔭 hin => ?_⟩, fun v hv => ?_⟩
    · have := hev 𝔭 hin
      rw [count_Pa_mul K V a 𝔭 hJ] at this
      rw [count_Pa]
      split_ifs with hv
      · rwa [if_pos hv, hc0 𝔭 hv, add_zero] at this
      · exact Even.zero
    · have := hev 𝔭 hin
      rw [count_Pa_mul K V a 𝔭 hJ] at this
      by_cases hv : 𝔭 ∈ V
      · rw [hc0 𝔭 hv]; exact Even.zero
      · rwa [if_neg hv, zero_add] at this
    · rw [hle1, hc0 v hv]; norm_num
  · rintro ⟨⟨-, hP⟩, ⟨-, hJe⟩, hV⟩
    refine ⟨⟨hPJ, fun 𝔭 hin => ?_⟩, fun v hv => ?_⟩
    · rw [count_Pa_mul K V a 𝔭 hJ]
      have h1 := hP 𝔭 hin
      rw [count_Pa] at h1
      exact h1.add (hJe 𝔭 hin)
    · have h0 := hV v hv
      rw [hle1] at h0
      rw [le_pow_iff_count K v hPJ, le_pow_iff_count K v hPJ, count_Pa_mul K V a v hJ, if_pos hv]
      omega

/-! ## The Euler product over the ideals of `S` prime to `V` -/

variable (υ : Ideal (𝓞 K.F) → ℂ)

/-- The term at `𝔫` of `∑_{𝔫 ∈ S prime to V} υ(𝔫) N𝔫^{-s}`. -/
def saTerm (s : ℂ) (I : Ideal (𝓞 K.F)) : ℂ :=
  if I ∈ SNorm K ∧ ∀ v ∈ V, ¬ I ≤ v.asIdeal then υ I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0

/-- The Euler parameter at `𝔭`. -/
def saA (s : ℂ) (𝔭 : PrimeF K) : ℂ :=
  if 𝔭 ∈ V then 0 else (υ 𝔭.asIdeal * nP K.F 𝔭 s) ^ mD K 𝔭

variable {υ}

theorem norm_saTerm_le (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) (s : ℂ) (I : Ideal (𝓞 K.F)) :
    ‖saTerm K V υ s I‖ ≤ ((Ideal.absNorm I : ℕ) : ℝ) ^ (-s.re) := by
  unfold saTerm
  split_ifs with h
  · have hI : I ≠ ⊥ := h.1.1
    have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero fun h0 =>
      hI (Ideal.absNorm_eq_zero_iff.1 h0)
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hle I hI)
  · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem norm_saA_le (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ} (hs : 0 ≤ s.re) (𝔭 : PrimeF K) :
    ‖saA K V υ s 𝔭‖ ≤ (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re)) ^ mD K 𝔭 ∧
    ‖saA K V υ s 𝔭‖ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
  have h := norm_neg_nP_pow_le K.F 𝔭 (mD_ne_zero K 𝔭) s hs
  rw [norm_neg] at h
  unfold saA
  split_ifs
  · rw [norm_zero]
    exact ⟨pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _,
      Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
  · have h1 : ‖(υ 𝔭.asIdeal * nP K.F 𝔭 s) ^ mD K 𝔭‖ ≤ ‖(nP K.F 𝔭 s) ^ mD K 𝔭‖ := by
      rw [mul_pow, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hle _ 𝔭.ne_bot))
    exact ⟨h1.trans h.1, h1.trans h.2⟩

theorem upsilon_pow (hmul : ∀ I J : Ideal (𝓞 K.F), I ≠ ⊥ → J ≠ ⊥ → υ (I * J) = υ I * υ J)
    (h1 : υ ⊤ = 1) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) (n : ℕ) : υ (I ^ n) = υ I ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, h1]
  | succ n ih => rw [pow_succ, pow_succ, hmul _ _ (pow_ne_zero _ hI) hI, ih]

/-- **The Euler product over the ideals of `S` prime to `V`**, exponential form. -/
theorem sa_euler (hmul : ∀ I J : Ideal (𝓞 K.F), I ≠ ⊥ → J ≠ ⊥ → υ (I * J) = υ I * υ J)
    (h1 : υ ⊤ = 1) (hle : ∀ I, I ≠ ⊥ → ‖υ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : PrimeF K => Complex.log (1 + -saA K V υ s 𝔭)) ∧
    ∑' I, saTerm K V υ s I = Complex.exp (-∑' 𝔭 : PrimeF K, Complex.log (1 + -saA K V υ s 𝔭)) := by
  refine ideal_euler_exp (saTerm K V υ s)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_saTerm_le K V hle s)
      (EQI.summable_absNorm_rpow K.F hs)) (mD K) (mD_ne_zero K)
    (saA K V υ s) (fun 𝔭 I => ?_) ?_ (fun I hI hF => ?_) ?_ (fun 𝔭 => ?_)
  · unfold saTerm saA
    by_cases h𝔭 : 𝔭 ∈ V
    · rw [if_pos h𝔭, zero_mul, if_neg]
      rintro ⟨-, h⟩
      exact h 𝔭 h𝔭 (Ideal.mul_le_left (I := 𝔭.asIdeal ^ mD K 𝔭) (J := I).trans (Ideal.pow_le_self (mD_ne_zero K 𝔭)))
    · rw [if_neg h𝔭]
      have hiff : (𝔭.asIdeal ^ mD K 𝔭 * I ∈ SNorm K ∧
          ∀ v ∈ V, ¬ 𝔭.asIdeal ^ mD K 𝔭 * I ≤ v.asIdeal) ↔
          (I ∈ SNorm K ∧ ∀ v ∈ V, ¬ I ≤ v.asIdeal) := by
        rw [pow_mul_mem_SNorm_iff]
        refine and_congr_right fun _ => forall₂_congr fun v hv => not_congr ?_
        rw [v.isPrime.mul_le]
        constructor
        · rintro (h | h)
          · have h2 := v.isPrime.le_of_pow_le h
            have : 𝔭 = v := HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le v.isPrime.ne_top h2)
            exact absurd (this ▸ hv) h𝔭
          · exact h
        · exact Or.inr
      by_cases hI : I ∈ SNorm K ∧ ∀ v ∈ V, ¬ I ≤ v.asIdeal
      · have hI0 : I ≠ ⊥ := hI.1.1
        rw [if_pos hI, if_pos (hiff.2 hI), hmul _ _ (pow_ne_zero _ 𝔭.ne_bot) hI0,
          upsilon_pow K hmul h1 𝔭.ne_bot, map_mul, map_pow, Nat.cast_mul,
          Complex.natCast_mul_cpow, cast_pow_cpow, mul_pow]
        unfold nP
        ring
      · rw [if_neg hI, if_neg (fun h => hI (hiff.1 h)), mul_zero]
  · unfold saTerm
    rw [if_pos ⟨by rw [← Ideal.one_eq_top]; exact one_mem_SNorm K,
      fun v _ h => v.isPrime.ne_top (top_le_iff.1 h)⟩, h1, Ideal.absNorm_top]
    simp
  · have hS : I ∈ SNorm K := by
      by_contra h; apply hF; unfold saTerm; rw [if_neg (fun h' => h h'.1)]
    exact exists_pow_dvd_of_mem_SNorm K hS hI
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun 𝔭 => (norm_saA_le K V hle (by linarith) 𝔭).2) (summable_prime_rpow K.F hs)
  · exact lt_of_le_of_lt ((norm_saA_le K V hle (by linarith) 𝔭).2.trans
      (rpow_le_three_quarters K.F 𝔭 (by linarith))) (by norm_num)

/-- **The series of `S_a`**: `∑_{𝔪 ∈ S_a} υ(𝔪) N𝔪^{-s} = [P_a ∈ S] υ(P_a) N P_a^{-s} ∑_{𝔫} …`. -/
theorem sa_series (hmul : ∀ I J : Ideal (𝓞 K.F), I ≠ ⊥ → J ≠ ⊥ → υ (I * J) = υ I * υ J) (s : ℂ) :
    ∑' I : Ideal (𝓞 K.F), (if I ∈ EQO.Sa K V a then υ I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0) =
      (if Pa K V a ∈ SNorm K then
        υ (Pa K V a) * ((Ideal.absNorm (Pa K V a) : ℕ) : ℂ) ^ (-s) else 0) *
        ∑' I, saTerm K V υ s I := by
  have hinj : Function.Injective (fun J : Ideal (𝓞 K.F) => Pa K V a * J) :=
    mul_right_injective₀ (Pa_ne_bot K V a)
  rw [← tsum_mul_left, ← hinj.tsum_eq (f := fun I : Ideal (𝓞 K.F) =>
    if I ∈ EQO.Sa K V a then υ I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) else 0)]
  · refine tsum_congr fun J => ?_
    show (if Pa K V a * J ∈ EQO.Sa K V a then _ else _) = _
    unfold saTerm
    by_cases hP : Pa K V a ∈ SNorm K
    · by_cases hJ : J ∈ SNorm K ∧ ∀ v ∈ V, ¬ J ≤ v.asIdeal
      · rw [if_pos ((mem_Sa_mul K V a J).2 ⟨hP, hJ⟩), if_pos hP, if_pos hJ,
          hmul _ _ (Pa_ne_bot K V a) hJ.1.1, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]
        ring
      · rw [if_neg (fun h => hJ ((mem_Sa_mul K V a J).1 h).2), if_neg hJ, mul_zero]
    · rw [if_neg (fun h => hP ((mem_Sa_mul K V a J).1 h).1), if_neg hP, zero_mul]
  · intro I hI
    have hmem : I ∈ EQO.Sa K V a := by
      by_contra h
      exact hI (if_neg h)
    obtain ⟨J, rfl⟩ := Pa_dvd_of_mem K V a hmem
    exact ⟨J, rfl⟩

end
end EQE
end PartIV
end ArithmeticRigidity

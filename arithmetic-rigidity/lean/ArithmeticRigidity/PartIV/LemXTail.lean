/-
# Part IV, Lemma `nc:lem:X`: the tail `∑_{N𝔭 ≥ P} N𝔭⁻² ≤ 2[F:ℚ]/P` over primes of `F`

`sum_inv_sq_tail`: for a finite set `T` of primes of `F`, all of norm at least `P ≥ 1`,
`∑_{𝔭 ∈ T} 1/N𝔭² ≤ 2 [F:ℚ] / P` (used in case (iii) of the proof of Lemma `cm:lem:X`:
"`∑_{𝔭 ∈ 𝒲} N𝔭⁻² ≤ g ∑_{n ≥ P₁} n⁻² ≤ 2g/P₁`").

Proof: at most `[F:ℚ]` primes of `F` have a given norm `n` (they lie over the same rational
prime, because `N𝔭` is a power of the rational prime below `𝔭`), and `∑_{n ≥ N} n⁻² ≤ 2/N`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveZeta
import Mathlib.NumberTheory.RamificationInertia.Inertia

open NumberField
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemX

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- At most `[F:ℚ]` primes of `F` have norm `n`. -/
theorem card_norm_eq_le (T : Finset (PrimeF K)) (n : ℕ) :
    (T.filter fun 𝔭 => qv K 𝔭 = n).card ≤ Module.finrank ℚ K.F := by
  let pf : PrimeF K → ℕ := fun 𝔭 => Ideal.absNorm (𝔭.asIdeal.under ℤ)
  have hunder : ∀ 𝔭 : PrimeF K, 𝔭.asIdeal.under ℤ = Ideal.span {(pf 𝔭 : ℤ)} := fun 𝔭 =>
    (Int.ideal_span_absNorm_eq_self _).symm
  have hq0 : ∀ 𝔭 : PrimeF K, 0 < qv K 𝔭 := fun 𝔭 =>
    Nat.pos_of_ne_zero (fun h => 𝔭.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have hdvd : ∀ 𝔭 : PrimeF K, pf 𝔭 ∣ qv K 𝔭 := by
    intro 𝔭
    have h1 : ((qv K 𝔭 : ℕ) : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap]
      have := Ideal.absNorm_mem 𝔭.asIdeal
      simpa [qv] using this
    rw [hunder, Ideal.mem_span_singleton] at h1
    exact_mod_cast h1
  have hpf0 : ∀ 𝔭 : PrimeF K, 0 < pf 𝔭 := fun 𝔭 => Nat.pos_of_dvd_of_pos (hdvd 𝔭) (hq0 𝔭)
  have hI0 : ∀ 𝔭 : PrimeF K, 𝔭.asIdeal.under ℤ ≠ ⊥ := by
    intro 𝔭
    rw [hunder, Ne, Ideal.span_singleton_eq_bot]
    have := hpf0 𝔭
    exact_mod_cast this.ne'
  have hprime : ∀ 𝔭 : PrimeF K, (pf 𝔭).Prime := by
    intro 𝔭
    have h1 : (𝔭.asIdeal.under ℤ).IsPrime := inferInstance
    rw [hunder, Ideal.span_singleton_prime (by have := hpf0 𝔭; exact_mod_cast this.ne')] at h1
    exact Nat.prime_iff_prime_int.2 h1
  have hpow : ∀ 𝔭 : PrimeF K, ∃ f : ℕ, qv K 𝔭 = pf 𝔭 ^ f := fun 𝔭 =>
    ⟨_, Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔭.asIdeal (𝔭.asIdeal.under ℤ)
      inferInstance (hI0 𝔭)⟩
  rcases (T.filter fun 𝔭 => qv K 𝔭 = n).eq_empty_or_nonempty with h | ⟨𝔭₀, h𝔭₀⟩
  · rw [h]; simp
  have hn : qv K 𝔭₀ = n := (Finset.mem_filter.1 h𝔭₀).2
  set I : Ideal ℤ := 𝔭₀.asIdeal.under ℤ with hI
  have : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (hI0 𝔭₀)
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 K.F) ℚ K.F (hI0 𝔭₀))
  refine Finset.card_le_card_of_injOn (fun 𝔭 : PrimeF K => 𝔭.asIdeal) (fun 𝔭 h𝔭 => ?_)
    (fun a _ b _ hab => IsDedekindDomain.HeightOneSpectrum.ext hab)
  rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff (hI0 𝔭₀)]
  refine ⟨𝔭.isPrime, ⟨?_⟩⟩
  have h𝔭n : qv K 𝔭 = n := (Finset.mem_filter.1 (Finset.mem_coe.1 h𝔭)).2
  obtain ⟨f₀, hf₀⟩ := hpow 𝔭₀
  have h1 : pf 𝔭 ∣ pf 𝔭₀ ^ f₀ := by
    rw [← hf₀, hn, ← h𝔭n]; exact hdvd 𝔭
  have h2 : pf 𝔭 = pf 𝔭₀ :=
    (Nat.prime_dvd_prime_iff_eq (hprime 𝔭) (hprime 𝔭₀)).1 ((hprime 𝔭).dvd_of_dvd_pow h1)
  show 𝔭₀.asIdeal.under ℤ = 𝔭.asIdeal.under ℤ
  rw [hunder, hunder, h2]

/-- **`∑_{𝔭 ∈ T} N𝔭⁻² ≤ 2[F:ℚ]/P`** if all primes of `T` have norm at least `P ≥ 1`. -/
theorem sum_inv_sq_tail (T : Finset (PrimeF K)) {P : ℝ} (hP : 1 ≤ P)
    (hT : ∀ 𝔭 ∈ T, P ≤ (qv K 𝔭 : ℝ)) :
    ∑ 𝔭 ∈ T, 1 / (qv K 𝔭 : ℝ) ^ 2 ≤ 2 * (Module.finrank ℚ K.F : ℝ) / P := by
  set d := Module.finrank ℚ K.F with hd
  set k : ℕ := ⌈P⌉₊ - 1 with hk
  have hceil : 1 ≤ ⌈P⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero]; linarith)
  have hk1 : ((k + 1 : ℕ) : ℝ) = (⌈P⌉₊ : ℝ) := by
    rw [hk, Nat.sub_add_cancel hceil]
  set M : ℕ := (T.image (qv K)).sup id + 1 with hM
  have hsub : T.image (qv K) ⊆ Finset.Ioo k M := by
    intro n hn
    obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_Ioo]
    constructor
    · have h1 : ⌈P⌉₊ ≤ qv K 𝔭 := Nat.ceil_le.2 (hT 𝔭 h𝔭)
      omega
    · have : qv K 𝔭 ≤ (T.image (qv K)).sup id := Finset.le_sup (f := id) hn
      omega
  calc ∑ 𝔭 ∈ T, 1 / (qv K 𝔭 : ℝ) ^ 2
      = ∑ n ∈ T.image (qv K), ∑ 𝔭 ∈ T.filter (fun 𝔭 => qv K 𝔭 = n), 1 / (qv K 𝔭 : ℝ) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun 𝔭 h => Finset.mem_image_of_mem (qv K) h) _).symm
    _ = ∑ n ∈ T.image (qv K),
          ((T.filter fun 𝔭 => qv K 𝔭 = n).card : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_congr rfl (fun 𝔭 h𝔭 => by rw [(Finset.mem_filter.1 h𝔭).2, one_div] :
          ∀ 𝔭 ∈ T.filter (fun 𝔭 => qv K 𝔭 = n), 1 / (qv K 𝔭 : ℝ) ^ 2 = ((n : ℝ) ^ 2)⁻¹),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ T.image (qv K), (d : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_norm_eq_le K T n
    _ = d * ∑ n ∈ T.image (qv K), ((n : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ d * ∑ n ∈ Finset.Ioo k M, ((n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          (Nat.cast_nonneg d)
    _ ≤ d * (2 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le k M) (Nat.cast_nonneg d)
    _ ≤ 2 * (d : ℝ) / P := by
        have h1 : P ≤ (k : ℝ) + 1 := by
          have := Nat.le_ceil P
          have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [← h2, hk1]; exact this
        have hP0 : 0 < P := by linarith
        rw [mul_div_assoc, mul_comm (2:ℝ) ((d:ℝ) / P), div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
        exact div_le_div_of_nonneg_left (by norm_num) hP0 h1

end

end LemX
end PartIV
end ArithmeticRigidity

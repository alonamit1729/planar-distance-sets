/-
# Part IV: `∑_𝔭 N𝔭⁻² < ∞` over the primes of `F`

`primeZetaTwo K : PrimeZetaTwo K` (the hypothesis (L) of `SieveClassical.lean`), with the
constant `[F:ℚ] ζ(2)`: at most `[F:ℚ]` primes of `F` lie over a rational prime `p`
(Mathlib: `Ideal.card_primesOverFinset_le_finrank`, deprecated there but not yet replaced), and
each has norm at least `p`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveClassical
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.Analysis.PSeries

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- **`∑_𝔭 N𝔭⁻² < ∞`** over the primes of `F`: at most `[F:ℚ]` primes lie over a rational
prime `p`, each of norm at least `p`. -/
theorem primeZetaTwo : PrimeZetaTwo K := by
  set d := Module.finrank ℚ K.F with hd
  have hsumm : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  refine ⟨d * ∑' n : ℕ, 1 / (n : ℝ) ^ 2, fun T => ?_⟩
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
  have hle : ∀ 𝔭 : PrimeF K, pf 𝔭 ≤ qv K 𝔭 := fun 𝔭 => Nat.le_of_dvd (hq0 𝔭) (hdvd 𝔭)
  have hfib : ∀ n : ℕ, (T.filter fun 𝔭 => pf 𝔭 = n).card ≤ d := by
    intro n
    rcases (T.filter fun 𝔭 => pf 𝔭 = n).eq_empty_or_nonempty with h | ⟨𝔭₀, h𝔭₀⟩
    · rw [h]; simp
    have hn : pf 𝔭₀ = n := (Finset.mem_filter.1 h𝔭₀).2
    set I : Ideal ℤ := 𝔭₀.asIdeal.under ℤ with hI
    have hI0 : I ≠ ⊥ := by
      rw [hI, hunder, Ne, Ideal.span_singleton_eq_bot]
      have := hpf0 𝔭₀
      exact_mod_cast this.ne'
    have : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hI0
    refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 K.F) ℚ K.F hI0)
    refine Finset.card_le_card_of_injOn (fun 𝔭 : PrimeF K => 𝔭.asIdeal) (fun 𝔭 h𝔭 => ?_)
      (fun a _ b _ hab => IsDedekindDomain.HeightOneSpectrum.ext hab)
    rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hI0]
    refine ⟨𝔭.isPrime, ⟨?_⟩⟩
    rw [hI, hunder, hunder, hn, (Finset.mem_filter.1 (Finset.mem_coe.1 h𝔭)).2]
  calc ∑ 𝔭 ∈ T, 1 / (qv K 𝔭 : ℝ) ^ 2 ≤ ∑ 𝔭 ∈ T, 1 / ((pf 𝔭 : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun 𝔭 _ => ?_
        have h1 : (0 : ℝ) < pf 𝔭 := by exact_mod_cast hpf0 𝔭
        have h2 : ((pf 𝔭 : ℕ) : ℝ) ≤ qv K 𝔭 := by exact_mod_cast hle 𝔭
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le h2 2)
    _ = ∑ n ∈ T.image pf, ∑ 𝔭 ∈ T.filter (fun 𝔭 => pf 𝔭 = n), 1 / ((pf 𝔭 : ℕ) : ℝ) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun 𝔭 h => Finset.mem_image_of_mem pf h) _).symm
    _ = ∑ n ∈ T.image pf, ((T.filter fun 𝔭 => pf 𝔭 = n).card : ℝ) * (1 / (n : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_congr rfl (fun 𝔭 h𝔭 => by rw [(Finset.mem_filter.1 h𝔭).2] :
          ∀ 𝔭 ∈ T.filter (fun 𝔭 => pf 𝔭 = n), 1 / ((pf 𝔭 : ℕ) : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ T.image pf, (d : ℝ) * (1 / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hfib n
    _ = d * ∑ n ∈ T.image pf, 1 / (n : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ d * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum _ (fun _ _ => by positivity))
          (Nat.cast_nonneg d)

end
end Sieve
end PartIV
end ArithmeticRigidity

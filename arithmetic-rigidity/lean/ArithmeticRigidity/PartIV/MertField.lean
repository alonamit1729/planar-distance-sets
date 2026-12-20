/-
# Part IV: the prime-counting inputs of the block sieve, for general `K`

Paper: `hexagon/part3.tex`, `cm:eq:Vlower` and the proof of Lemma `cm:lem:splitsieve` ("The
quantities `G_j` and `V_j`"); used through Lemma `nc:lem:R` of `part4.tex`.

## Proved here (no hypothesis is left; no `sorry`, no axiom beyond `propext`,
`Classical.choice`, `Quot.sound`)

* `Mert.pf K 𝔭`: the rational prime below a prime `𝔭` of `F`; `pf_prime`, `pf_dvd_qv`,
  `qv_eq_pow` (`N𝔭 = p^f`), `card_pf_eq_le` (at most `[F:ℚ]` primes of `F` above `p`),
  `sum_pf_le` (`∑_{𝔭 ∈ T} h(p_𝔭) ≤ [F:ℚ] ∑_{n ∈ S} h(n)`).
* **`Mert.blockMertens K : LemR.BlockMertens K`**, with `w₀ = 4`, `N₀ = 4 [F:ℚ]`,
  `G = [F:ℚ] (3 + ζ(2)) + 1`.
* **`Mert.vLower K : LemR.VLower K`** (`cm:eq:Vlower`), with
  `c = exp(-[K:ℚ] (3 - log log 2) - 4 [F:ℚ] ζ(2))`.
* `Mert.splitSieve`, `Mert.r1Balanced`, `Mert.lemmaR_of_blocks'`: the theorems of
  `LemRParams.lean` with the two (L) hypotheses removed.

The rational input is `MertRational.lean` (Mertens' upper bounds, proved from Chebyshev's
`θ(x) ≤ x log 4` of Mathlib), so `BlockMertens` and `VLower` are no longer (L) hypotheses.

## ISSUES

1. `cm:eq:Vlower` and the block bound are correct as stated. The paper's `G = g` and
   `N₀ = g w₀` (for `w₀` large) are replaced by the explicit `w₀ = 4`, `G = g(3 + ζ(2)) + 1`,
   `N₀ = 4g`; `BlockMertens` leaves these constants free, so nothing changes downstream.
2. In the block bound the primes of degree `f ≥ 2` over `ℚ` with `w ≤ p^f ≤ w²` have `p < w`
   possibly, so they are not covered by `∑_{w ≤ p ≤ w²} 1/p`; they are bounded by
   `∑ 1/p² ≤ ζ(2)` (the paper's sentence "from (M_ℚ) and at most `g` primes above each `p`"
   silently includes this).
-/
import ArithmeticRigidity.PartIV.LemRParams
import ArithmeticRigidity.PartIV.LemXTail
import ArithmeticRigidity.PartIV.MertRational
import ArithmeticRigidity.PartIII.ClassNumberForm

open NumberField
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Mert

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable (K : CField)

/-! ## The rational prime below a prime of `F` -/

/-- The rational prime below `𝔭`. -/
def pf (𝔭 : PrimeF K) : ℕ := Ideal.absNorm (𝔭.asIdeal.under ℤ)

theorem under_eq (𝔭 : PrimeF K) : 𝔭.asIdeal.under ℤ = Ideal.span {(pf K 𝔭 : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

theorem qv_pos (𝔭 : PrimeF K) : 0 < qv K 𝔭 :=
  Nat.pos_of_ne_zero (fun h => 𝔭.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem pf_dvd_qv (𝔭 : PrimeF K) : pf K 𝔭 ∣ qv K 𝔭 := by
  have h1 : ((qv K 𝔭 : ℕ) : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap]
    have := Ideal.absNorm_mem 𝔭.asIdeal
    simpa [qv] using this
  rw [under_eq, Ideal.mem_span_singleton] at h1
  exact_mod_cast h1

theorem pf_pos (𝔭 : PrimeF K) : 0 < pf K 𝔭 :=
  Nat.pos_of_dvd_of_pos (pf_dvd_qv K 𝔭) (qv_pos K 𝔭)

theorem pf_le_qv (𝔭 : PrimeF K) : pf K 𝔭 ≤ qv K 𝔭 :=
  Nat.le_of_dvd (qv_pos K 𝔭) (pf_dvd_qv K 𝔭)

theorem under_ne_bot (𝔭 : PrimeF K) : 𝔭.asIdeal.under ℤ ≠ ⊥ := by
  rw [under_eq, Ne, Ideal.span_singleton_eq_bot]
  have := pf_pos K 𝔭
  exact_mod_cast this.ne'

theorem pf_prime (𝔭 : PrimeF K) : (pf K 𝔭).Prime := by
  have h1 : (𝔭.asIdeal.under ℤ).IsPrime := inferInstance
  rw [under_eq, Ideal.span_singleton_prime (by have := pf_pos K 𝔭; exact_mod_cast this.ne')] at h1
  exact Nat.prime_iff_prime_int.2 h1

/-- `N𝔭 = p^f`. -/
theorem qv_eq_pow (𝔭 : PrimeF K) : ∃ f : ℕ, qv K 𝔭 = pf K 𝔭 ^ f :=
  ⟨_, Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔭.asIdeal (𝔭.asIdeal.under ℤ)
    inferInstance (under_ne_bot K 𝔭)⟩

/-- At most `[F:ℚ]` primes of `F` lie above a rational prime. -/
theorem card_pf_eq_le (T : Finset (PrimeF K)) (n : ℕ) :
    (T.filter fun 𝔭 => pf K 𝔭 = n).card ≤ Module.finrank ℚ K.F := by
  rcases (T.filter fun 𝔭 => pf K 𝔭 = n).eq_empty_or_nonempty with h | ⟨𝔭₀, h𝔭₀⟩
  · rw [h]; simp
  have hn : pf K 𝔭₀ = n := (Finset.mem_filter.1 h𝔭₀).2
  set I : Ideal ℤ := 𝔭₀.asIdeal.under ℤ with hI
  have hI0 : I ≠ ⊥ := under_ne_bot K 𝔭₀
  have : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hI0
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 K.F) ℚ K.F hI0)
  refine Finset.card_le_card_of_injOn (fun 𝔭 : PrimeF K => 𝔭.asIdeal) (fun 𝔭 h𝔭 => ?_)
    (fun a _ b _ hab => IsDedekindDomain.HeightOneSpectrum.ext hab)
  rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hI0]
  refine ⟨𝔭.isPrime, ⟨?_⟩⟩
  rw [hI, under_eq, under_eq, hn, (Finset.mem_filter.1 (Finset.mem_coe.1 h𝔭)).2]

/-- `∑_{𝔭 ∈ T} h(p_𝔭) ≤ [F:ℚ] ∑_{n ∈ S} h(n)` if `h ≥ 0` on `S` and `p_𝔭 ∈ S` for `𝔭 ∈ T`. -/
theorem sum_pf_le (T : Finset (PrimeF K)) (S : Finset ℕ) (h : ℕ → ℝ) (h0 : ∀ n ∈ S, 0 ≤ h n)
    (hTS : ∀ 𝔭 ∈ T, pf K 𝔭 ∈ S) :
    ∑ 𝔭 ∈ T, h (pf K 𝔭) ≤ (Module.finrank ℚ K.F : ℝ) * ∑ n ∈ S, h n := by
  calc ∑ 𝔭 ∈ T, h (pf K 𝔭)
      = ∑ n ∈ S, ∑ 𝔭 ∈ T.filter (fun 𝔭 => pf K 𝔭 = n), h (pf K 𝔭) :=
        (Finset.sum_fiberwise_of_maps_to hTS _).symm
    _ = ∑ n ∈ S, ((T.filter fun 𝔭 => pf K 𝔭 = n).card : ℝ) * h n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_congr rfl (fun 𝔭 h𝔭 => by rw [(Finset.mem_filter.1 h𝔭).2] :
          ∀ 𝔭 ∈ T.filter (fun 𝔭 => pf K 𝔭 = n), h (pf K 𝔭) = h n),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, (Module.finrank ℚ K.F : ℝ) * h n := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (h0 n hn)
        exact_mod_cast card_pf_eq_le K T n
    _ = _ := by rw [Finset.mul_sum]

/-- `ζ(2)`. -/
def Z2 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

theorem sum_inv_sq_le (S : Finset ℕ) : ∑ n ∈ S, 1 / (n : ℝ) ^ 2 ≤ Z2 :=
  (Real.summable_one_div_nat_pow.2 one_lt_two).sum_le_tsum _ (fun _ _ => by positivity)

theorem Z2_nonneg : 0 ≤ Z2 := tsum_nonneg fun _ => by positivity

/-- `∑_{𝔭 ∈ T} 1/p_𝔭² ≤ [F:ℚ] ζ(2)`. -/
theorem sum_pf_inv_sq_le (T : Finset (PrimeF K)) :
    ∑ 𝔭 ∈ T, 1 / ((pf K 𝔭 : ℕ) : ℝ) ^ 2 ≤ (Module.finrank ℚ K.F : ℝ) * Z2 :=
  (sum_pf_le K T (T.image (pf K)) (fun n => 1 / (n : ℝ) ^ 2) (fun _ _ => by positivity)
    (fun 𝔭 h => Finset.mem_image_of_mem _ h)).trans
    (mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (Nat.cast_nonneg _))

/-! ## `BlockMertens` -/

/-- **The primes of `F` in blocks** (the hypothesis `BlockMertens` of `LemRParams.lean`), from
Mertens' upper bound over `ℚ`. -/
theorem blockMertens : LemR.BlockMertens K := by
  set d := Module.finrank ℚ K.F with hd
  refine ⟨4, d * (3 + Z2) + 1, d * 4, le_rfl, ?_, ?_, ?_⟩
  · have := Z2_nonneg
    positivity
  · intro 𝒬 h𝒬
    have hmaps : ∀ 𝔭 ∈ 𝒬, qv K 𝔭 ∈ Finset.range 4 := fun 𝔭 h𝔭 => by
      rw [Finset.mem_range]
      have := h𝒬 𝔭 h𝔭
      exact_mod_cast this
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ n ∈ Finset.range 4, (𝒬.filter fun 𝔭 => qv K 𝔭 = n).card
        ≤ ∑ _n ∈ Finset.range 4, d := Finset.sum_le_sum fun n _ => LemX.card_norm_eq_le K 𝒬 n
      _ = d * 4 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · intro w 𝒬 hw h𝒬
    have hw1 : (1 : ℝ) < w := by linarith
    have hlw : 0 < Real.log w := Real.log_pos hw1
    set N : ℕ := ⌊w ^ 2⌋₊ with hN
    have hw2 : (16 : ℝ) ≤ w ^ 2 := by nlinarith
    have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
    let h1 : ℕ → ℝ := fun n => if w ≤ (n : ℝ) then 1 / (n : ℝ) else 0
    let h2 : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
    have h10 : ∀ n, 0 ≤ h1 n := fun n => by
      show 0 ≤ (if w ≤ (n : ℝ) then 1 / (n : ℝ) else 0)
      split_ifs <;> positivity
    have hmem : ∀ 𝔭 ∈ 𝒬, pf K 𝔭 ∈ P N := fun 𝔭 h𝔭 => by
      rw [mem_P]
      refine ⟨pf_prime K 𝔭, Nat.le_floor ?_⟩
      have : ((pf K 𝔭 : ℕ) : ℝ) ≤ qv K 𝔭 := by exact_mod_cast pf_le_qv K 𝔭
      exact this.trans (h𝒬 𝔭 h𝔭).2
    -- each term
    have hterm : ∀ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ) ≤ h1 (pf K 𝔭) + h2 (pf K 𝔭) := by
      intro 𝔭 h𝔭
      obtain ⟨f, hf⟩ := qv_eq_pow K 𝔭
      have hp0 : (0 : ℝ) < pf K 𝔭 := by exact_mod_cast pf_pos K 𝔭
      have hp1 : (1 : ℝ) ≤ pf K 𝔭 := by exact_mod_cast pf_pos K 𝔭
      have hh2 : 0 ≤ h2 (pf K 𝔭) := by
        show 0 ≤ 1 / ((pf K 𝔭 : ℕ) : ℝ) ^ 2
        positivity
      rcases Nat.lt_or_ge f 2 with hf2 | hf2
      · have hf1 : f = 1 := by
          rcases Nat.eq_zero_or_pos f with h0 | h0
          · exfalso
            have h4 := (h𝒬 𝔭 h𝔭).1
            rw [hf, h0, pow_zero] at h4
            push_cast at h4
            linarith
          · omega
        rw [hf1, pow_one] at hf
        have hwp : w ≤ ((pf K 𝔭 : ℕ) : ℝ) := by
          have := (h𝒬 𝔭 h𝔭).1
          rwa [hf] at this
        have : h1 (pf K 𝔭) = 1 / ((pf K 𝔭 : ℕ) : ℝ) := if_pos hwp
        rw [this, hf]
        linarith
      · have hle : ((pf K 𝔭 : ℕ) : ℝ) ^ 2 ≤ (qv K 𝔭 : ℝ) := by
          rw [hf]
          push_cast
          exact pow_le_pow_right₀ hp1 hf2
        have : 1 / (qv K 𝔭 : ℝ) ≤ h2 (pf K 𝔭) :=
          one_div_le_one_div_of_le (by positivity) hle
        linarith [h10 (pf K 𝔭)]
    -- the two sums over rational primes
    have hS1 : ∑ n ∈ P N, h1 n ≤ 3 := by
      have e : ∑ n ∈ P N, h1 n = ∑ p ∈ (P N).filter (fun p : ℕ => w ≤ (p : ℝ)), 1 / (p : ℝ) :=
        (Finset.sum_filter _ _).symm
      rw [e]
      refine (sum_inv_block_le hN1 hw1).trans ?_
      rw [div_le_iff₀ hlw]
      have hNle : (N : ℝ) ≤ w ^ 2 := Nat.floor_le (by positivity)
      have hlN : Real.log N ≤ 2 * Real.log w := by
        have := Real.log_le_log (by exact_mod_cast hN1) hNle
        rwa [Real.log_pow] at this
      have hl4 : Real.log 4 ≤ Real.log w := Real.log_le_log (by norm_num) hw
      linarith
    have hS2 : ∑ n ∈ P N, h2 n ≤ Z2 := sum_inv_sq_le _
    calc ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ)
        ≤ ∑ 𝔭 ∈ 𝒬, (h1 (pf K 𝔭) + h2 (pf K 𝔭)) := Finset.sum_le_sum hterm
      _ ≤ (d : ℝ) * ∑ n ∈ P N, (h1 n + h2 n) :=
          sum_pf_le K 𝒬 (P N) (fun n => h1 n + h2 n)
            (fun n _ => add_nonneg (h10 n) (by show 0 ≤ 1 / (n : ℝ) ^ 2; positivity)) hmem
      _ ≤ (d : ℝ) * (3 + Z2) := by
          rw [Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (add_le_add hS1 hS2) (Nat.cast_nonneg _)
      _ ≤ d * (3 + Z2) + 1 := by linarith

/-! ## `VLower` -/

/-- `(1 - u)² ≥ exp(-2u - 4u²)` for `0 ≤ u ≤ 1/2`. -/
theorem one_sub_sq_ge {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp (-(2 * u) - 4 * u ^ 2) ≤ (1 - u) ^ 2 := by
  have h1 : Real.exp (-(u + 2 * u ^ 2)) ≤ 1 - u := by
    have hx := Real.add_one_le_exp (u + 2 * u ^ 2)
    have hpos : 0 < u + 2 * u ^ 2 + 1 := by positivity
    rw [Real.exp_neg]
    refine (inv_anti₀ hpos hx).trans ?_
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 - 2 * u)]
  have e : -(2 * u) - 4 * u ^ 2 = -(u + 2 * u ^ 2) + -(u + 2 * u ^ 2) := by ring
  rw [e, Real.exp_add, pow_two (1 - u)]
  exact mul_le_mul h1 h1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h1)

/-- **`cm:eq:Vlower`** (the hypothesis `VLower` of `LemRSieve.lean`):
`V_𝒬 ≥ c (log 2z)^{-[K:ℚ]}` if all primes of `𝒬` have norm at most `z`. -/
theorem vLower : LemR.VLower K := by
  set d := Module.finrank ℚ K.F with hd
  have hdeg : K.degree = 2 * d := PartIII.finrank_K_eq K
  set Cm : ℝ := 3 - Real.log (Real.log 2) with hCm
  refine ⟨Real.exp (-(2 * d * Cm + 4 * (d * Z2))), Real.exp_pos _, fun z 𝒬 hz h𝒬 => ?_⟩
  set N : ℕ := ⌊z⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hz)
  have hNz : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hL : 0 < Real.log (2 * z) := Real.log_pos (by linarith)
  have hq2 : ∀ 𝔭 : PrimeF K, (2 : ℝ) ≤ pf K 𝔭 := fun 𝔭 => by exact_mod_cast (pf_prime K 𝔭).two_le
  have hpq : ∀ 𝔭 : PrimeF K, ((pf K 𝔭 : ℕ) : ℝ) ≤ qv K 𝔭 := fun 𝔭 => by
    exact_mod_cast pf_le_qv K 𝔭
  -- `∑ 1/N𝔭 ≤ d (log log 2z + Cm)`
  have hS1 : ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ) ≤ d * (Real.log (Real.log (2 * z)) + Cm) := by
    have hmem : ∀ 𝔭 ∈ 𝒬, pf K 𝔭 ∈ P N := fun 𝔭 h𝔭 => by
      rw [mem_P]
      exact ⟨pf_prime K 𝔭, Nat.le_floor ((hpq 𝔭).trans (h𝒬 𝔭 h𝔭))⟩
    have hmono : Real.log (Real.log N) ≤ Real.log (Real.log (2 * z)) := by
      have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      refine Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) ?_)
      linarith
    calc ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ) ≤ ∑ 𝔭 ∈ 𝒬, 1 / ((pf K 𝔭 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun 𝔭 _ =>
            one_div_le_one_div_of_le (by linarith [hq2 𝔭]) (hpq 𝔭)
      _ ≤ (d : ℝ) * ∑ n ∈ P N, 1 / (n : ℝ) :=
          sum_pf_le K 𝒬 (P N) (fun n => 1 / (n : ℝ)) (fun _ _ => by positivity) hmem
      _ ≤ d * (Real.log (Real.log (2 * z)) + Cm) :=
          mul_le_mul_of_nonneg_left ((sum_inv_le hN2).trans (by linarith)) (Nat.cast_nonneg _)
  -- `∑ 1/N𝔭² ≤ d ζ(2)`
  have hS2 : ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ) ^ 2 ≤ d * Z2 :=
    (Finset.sum_le_sum fun 𝔭 _ => one_div_le_one_div_of_le (by have := hq2 𝔭; positivity)
      (pow_le_pow_left₀ (by linarith [hq2 𝔭]) (hpq 𝔭) 2)).trans (sum_pf_inv_sq_le K 𝒬)
  have hV : Real.exp (∑ 𝔭 ∈ 𝒬, (-(2 * (1 / (qv K 𝔭 : ℝ))) - 4 * (1 / (qv K 𝔭 : ℝ)) ^ 2))
      ≤ sieveV K 𝒬 := by
    rw [Real.exp_sum]
    unfold sieveV
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun 𝔭 _ => ?_
    have hq : (2 : ℝ) ≤ qv K 𝔭 := (hq2 𝔭).trans (hpq 𝔭)
    refine one_sub_sq_ge (by positivity) ?_
    exact one_div_le_one_div_of_le (by norm_num) hq
  refine le_trans ?_ hV
  have e1 : ∑ 𝔭 ∈ 𝒬, (-(2 * (1 / (qv K 𝔭 : ℝ))) - 4 * (1 / (qv K 𝔭 : ℝ)) ^ 2)
      = -(2 * ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ)) - 4 * ∑ 𝔭 ∈ 𝒬, 1 / (qv K 𝔭 : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    rw [one_div_pow]
  have e2 : Real.exp (-(2 * d * Cm + 4 * (d * Z2))) / Real.log (2 * z) ^ K.degree
      = Real.exp (-(2 * (d * (Real.log (Real.log (2 * z)) + Cm))) - 4 * (d * Z2)) := by
    have e3 : -(2 * (d * (Real.log (Real.log (2 * z)) + Cm))) - 4 * (d * Z2)
        = -(2 * d * Cm + 4 * (d * Z2)) + -(((2 * d : ℕ) : ℝ) * Real.log (Real.log (2 * z))) := by
      push_cast; ring
    rw [e3, Real.exp_add, Real.exp_neg (((2 * d : ℕ) : ℝ) * _), Real.exp_nat_mul,
      Real.exp_log hL, hdeg, div_eq_mul_inv]
  rw [e1, e2, Real.exp_le_exp]
  linarith

/-! ## Consequences -/

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- Lemma `cm:lem:splitsieve` from (P) `SplitPair K` alone. -/
theorem splitSieve (hSP : LemR.SplitPair K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) : LemR.SplitSieve K 𝔞 :=
  LemR.splitSieve_of K hSP (blockMertens K) h𝔞

/-- `nc:eq:R1` for balanced radii, from (P) `SplitPair K` alone. -/
theorem r1Balanced (hSP : LemR.SplitPair K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) :
    LemR.R1Balanced K 𝔞 c :=
  LemR.r1Balanced_of_blocks K h𝔞 c hSP (blockMertens K) (vLower K)

/-- **Lemma `nc:lem:R`** from (P) `SplitPair`, `Dichotomy`, `CaseII` (no (L) hypothesis). -/
theorem lemmaR_of_blocks' (hSP : LemR.SplitPair K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0)
    (hD : LemR.Dichotomy K 𝔞 (Geo.balConst K)) (hII : LemR.CaseII K 𝔞 (Geo.balConst K)) :
    LemmaR K 𝔞 :=
  LemR.lemmaR_of_blocks K h𝔞 hSP (blockMertens K) (vLower K) hD hII

end

end Mert
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Mert.blockMertens
#print axioms Mert.vLower
#print axioms Mert.lemmaR_of_blocks'
end AxiomCheck

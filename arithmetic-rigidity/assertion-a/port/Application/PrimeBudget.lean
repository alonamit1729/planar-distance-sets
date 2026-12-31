module
public import Application.EulerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Estimating the finite Euler product by three reciprocal sums -/
@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
open Classical
namespace PriceEntropy

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

namespace PrimePairs
variable (P : PrimePairs I T ι)

variable {κ : Type*} [Fintype ι] [Fintype κ] {v : κ → HeightOneSpectrum R}

/-- A first moment, an absolute second moment, and a second moment on the
tested primes only. The first allows any fixed constant times T squared eventually. -/
structure Budget (v : κ → HeightOneSpectrum R) (L : ℝ) : Prop where
  degreeOne : ∀ i c, (P.side c i).asIdeal.absNorm = P.p i
  first : (∑ j, P.reciprocal v j) ≤ log L + T^3/2
  second : 100 * (∑ j, (P.reciprocal v j)^2) ≤ T^2
  rare : 100 * (∑ j : (ι × Bool) ⊕ κ, (P.pairCost j)^2) ≤ exp (-(T^6))

omit [Fintype ι] [Fintype κ] in
private theorem reciprocal_le_half (v : κ → HeightOneSpectrum R) (j : (ι × Bool) ⊕ κ) :
    P.reciprocal v j ≤ 1/2 := by
  let w := P.pairPrime v j
  have : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
  have hw : 1 < w.asIdeal.absNorm :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot, Ideal.absNorm_eq_one_iff.not.mpr
        w.isPrime.ne_top⟩
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
    (show 2 ≤ w.asIdeal.absNorm from hw))

omit [Fintype ι] [Fintype κ] in
private theorem cost_le (hT : 100 ≤ T) (j : (ι × Bool) ⊕ κ) :
    P.pairCost j ≤ 1/20 := by
  rcases j with ⟨i,c⟩|j
  · change (1:ℝ) / P.p i ≤ 1/20
    exact one_div_le_one_div_of_le (by norm_num)
      ((show 20 ≤ exp T by linarith only [hT,add_one_le_exp T]).trans (P.large i).le)
  · exact (show (0:ℝ) ≤ 1/20 by norm_num)

/-- Both prime ideals in each test contribute to the linear term. -/
theorem cost_sum : (∑ j : (ι × Bool) ⊕ κ, P.pairCost j) = P.mass := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, mass, mul_sum]
  simp only [Fintype.sum_bool, pairCost, Sum.elim_inl, Sum.elim_inr, sum_const_zero,
    add_zero, two_mul]

omit [Fintype ι] [Fintype κ] in
private theorem geom_nonneg {α : ℝ} (hα : 0 ≤ α)
    (v : κ → HeightOneSpectrum R) (j : (ι × Bool) ⊕ κ) :
    0 ≤ P.geom v α j :=
  div_nonneg (mul_nonneg (P.pairFactor_nonneg hα _) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
    (sub_nonneg.mpr (recip_absNorm_lt_one (P.pairPrime v j)).le)

/-- Quantitative form of the Euler-product and designated-prime estimates
in §28.5. These hypotheses concern only prime ideals. -/
theorem euler_estimates {L α : ℝ} (hT : 100 ≤ T)
    (hb : P.Budget v L) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    0 ≤ P.eulerProd v α ∧ P.eulerProd v α ≤ exp (log L - (1-α)*P.mass + T^3) ∧
    0 ≤ P.designated v α ∧ P.designated v α ≤ exp (-(T^6)) := by
  have he (j : (ι × Bool) ⊕ κ) : P.pairCost j = 0 ∨ P.pairCost j = P.reciprocal v j := by
    rcases j with ⟨i,c⟩|j
    · right
      change (1:ℝ)/P.p i = 1/((P.side c i).asIdeal.absNorm:ℝ)
      rw [hb.degreeOne]
    · exact Or.inl rfl
  have ht := fun j => P.tail_bounds v hα hα' j (P.reciprocal_le_half v j) (P.cost_le hT j) (he j)
  have hg (j : (ι × Bool) ⊕ κ) (_ : j ∈ univ) :=
    add_nonneg zero_le_one (P.geom_nonneg hα v j)
  refine ⟨prod_nonneg hg, ?_, ?_, ?_⟩
  · have hsum := sum_le_sum (s := univ) fun j _ => (ht j).1
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, P.cost_sum] at hsum
    have h3 : 2*T^2 ≤ T^3 := by
      rw [pow_succ T 2, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hT]) (sq_nonneg _)
    calc
      _ ≤ ∏ j, exp (P.geom v α j) :=
        prod_le_prod₀ hg (fun j _ => (add_comm _ _).trans_le (add_one_le_exp _))
      _ ≤ _ := by
        rw [← exp_sum, exp_le_exp]
        linarith only [hsum,hb.first,hb.second,h3]
  · refine sum_nonneg fun j _ => ?_
    rw [mul_assoc, mul_div_assoc]
    exact mul_nonneg (P.pairCost_nonneg _) (P.geom_nonneg hα v _)
  · exact (sum_le_sum fun j _ => (ht j).2).trans ((mul_sum _ _ _).symm.le.trans hb.rare)

end PrimePairs
end PriceEntropy

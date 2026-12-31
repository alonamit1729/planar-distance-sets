module

public import Application.MarkWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two cutoffs in the first moment of Price §28

The two sieve inputs concern products of local agreement factors. An exponential
tilt pays for the lower cutoff on the hit count. The upper bound on the remaining
weights pays for the excluded lines, even at the minimum density of a rectangle union.
-/

@[expose] public noncomputable section
open Real Finset Filter Classical
namespace PriceEntropy

variable {Ω ι : Type*} [Fintype ι]

/-- Product before either cutoff, with zero local factor for a double hit. -/
def baseProd (p : ι → ℤ × ℤ) : ℝ :=
  ∏ i, (1 - (1/2:ℝ) * ((if 0 < (p i).1 then 1 else 0) +
                         (if 0 < (p i).2 then 1 else 0)))

/-- The tilted coefficient for `h = 1/200`. -/
def tiltLambda : ℝ := 1 - exp (-(1/200))/2

/-- The second product in the proof of (28.3), with one factor per agreement. -/
def tiltProd (p : ι → ℤ × ℤ) : ℝ :=
  ∏ i, (1 - tiltLambda * (if 0 < (p i).1 then 1 else 0)) *
       (1 - tiltLambda * (if 0 < (p i).2 then 1 else 0))

/-- Segment weight including the line restriction `good`. -/
def cutWeight (μ : ℝ) (p : ι → ℤ × ℤ) (good : Prop) : ℝ :=
  if good then rawWeight μ p else 0

/-- Nonnegativity after the line cutoff. -/
theorem cutWeight_nonneg (μ : ℝ) (p : ι → ℤ × ℤ) (good : Prop) :
    0 ≤ cutWeight μ p good := by
  unfold cutWeight
  split
  · exact rawWeight_nonneg μ p
  · exact le_rfl

/-- The line cutoff can only decrease the weight. -/
theorem cutWeight_le_rawWeight (μ : ℝ) (p : ι → ℤ × ℤ) (good : Prop) :
    cutWeight μ p good ≤ rawWeight μ p := by
  unfold cutWeight
  split
  · exact le_rfl
  · exact rawWeight_nonneg μ p

private theorem tiltProd_nonneg (p : ι → ℤ × ℤ) : 0 ≤ tiltProd p := by
  have aux (a : ℤ) : 0 ≤ 1 - tiltLambda * (if 0 < a then 1 else 0) := by
    split
    · rw [mul_one, tiltLambda, sub_sub_cancel]
      exact div_nonneg (exp_pos _).le (by norm_num)
    · simp
  exact prod_nonneg fun i _ => mul_nonneg (aux (p i).1) (aux (p i).2)

private theorem no_double_products (p : ι → ℤ × ℤ)
    (hd : ∀ i, ¬ (0 < (p i).1 ∧ 0 < (p i).2)) :
    baseProd p = (1/2:ℝ) ^ hitCount p ∧
    tiltProd p = exp ((hitCount p:ℝ) * (-(1/200))) * ((1/2:ℝ) ^ hitCount p) := by
  constructor
  · unfold baseProd hitCount
    rw [← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h₁ : 0 < (p i).1
    · have h₂ : ¬ 0 < (p i).2 := fun h => hd i ⟨h₁, h⟩
      norm_num [h₁, h₂]
    · by_cases h₂ : 0 < (p i).2 <;> norm_num [h₁, h₂]
  · unfold tiltProd hitCount
    rw [exp_nat_mul, ← mul_pow, ← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h₁ : 0 < (p i).1
    · have h₂ : ¬ 0 < (p i).2 := fun h => hd i ⟨h₁, h⟩
      simp [h₁, h₂, tiltLambda, div_eq_mul_inv]
    · by_cases h₂ : 0 < (p i).2 <;> simp [h₁, h₂, tiltLambda, div_eq_mul_inv]

/-- Pointwise cost of removing segments with fewer than `(99/200) μ` hits.
A double hit already annihilates the base product. -/
theorem baseProd_le_rawWeight_add_tilt (μ : ℝ) (p : ι → ℤ × ℤ) :
    baseProd p ≤ rawWeight μ p + exp ((1/200)*(99/200)*μ) * tiltProd p := by
  have ht := mul_nonneg (exp_pos ((1/200)*(99/200)*μ)).le (tiltProd_nonneg p)
  by_cases hd : ∀ i, ¬ (0 < (p i).1 ∧ 0 < (p i).2)
  · obtain ⟨hb, he⟩ := no_double_products p hd
    by_cases hj : (99/200:ℝ)*μ ≤ hitCount p
    · rw [rawWeight, ite_eq_left ⟨hd, hj⟩, hb]
      exact le_add_of_nonneg_right ht
    · apply le_add_of_nonneg_of_le (rawWeight_nonneg μ p)
      rw [hb, he, ← mul_assoc, ← exp_add]
      exact le_mul_of_one_le_left (by positivity) (one_le_exp (by linarith only [hj]))
  · push Not at hd
    obtain ⟨i, h₁, h₂⟩ := hd
    have hz : baseProd p = 0 := by
      unfold baseProd
      exact prod_eq_zero (mem_univ i) (by norm_num [h₁, h₂])
    rw [hz]
    exact add_nonneg (rawWeight_nonneg μ p) ht

private theorem sum_baseProd_le (s : Finset Ω) (ord : Ω → ι → ℤ × ℤ)
    (ok : Ω → Prop) (μ : ℝ) :
    ∑ i ∈ s, baseProd (ord i) ≤ (∑ i ∈ s, cutWeight μ (ord i) (ok i)) +
      exp ((1/200)*(99/200)*μ) * (∑ i ∈ s, tiltProd (ord i)) +
      ((s.filter fun i => ¬ ok i).card:ℝ) * exp (-(99/200)*log 2*μ) := by
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => (baseProd_le_rawWeight_add_tilt μ (ord i)).trans ?_
  by_cases h : ok i
  · simp [cutWeight, h]
  · simp only [cutWeight, h, ↓reduceIte, not_false_eq_true, zero_add]
    exact (add_le_add_left (rawWeight_le μ (ord i)) _).trans_eq (add_comm _ _)

private theorem tiltLambda_margin :
    1/2 + (1/200)*(99/200) + 1/100000 ≤ tiltLambda := by
  have h : exp (-(1/200)) ≤ (1/200 + 1 : ℝ)⁻¹ := by
    rw [exp_neg]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr (add_one_le_exp _)
  unfold tiltLambda
  linarith only [h]

private theorem cutoff_losses {C T L μ ρ : ℝ} (hc : 1 ≤ C)
    (ht : 1 ≤ T) (htc : 4*C^2 ≤ T) (htl : C ≤ log T)
    (hl : 1 ≤ L) (hs : T^(100000000:ℕ) ≤ L^(1/1000:ℝ))
    (hlo : log L - 1300*log T ≤ μ) (hhi : μ ≤ log L + C)
    (hρ : (T^(100000000:ℕ))^(-(1/50):ℝ) ≤ ρ) :
    4*C^2 * (exp ((1/200)*(99/200)*μ) * exp (-tiltLambda*μ)) ≤ exp (-μ/2) ∧
    4*C^2 * (L^(-(17/100):ℝ) * exp (-(99/200)*log 2*μ)) ≤ ρ * exp (-μ/2) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hl₀ := zero_lt_one.trans_le hl
  have hg := log_le_log (pow_pos ht₀ 100000000) hs
  rw [log_pow, Nat.cast_ofNat, log_rpow hl₀] at hg
  have hμ : 0 ≤ μ := by linarith only [hlo, hg, hc, htl]
  have hc' := htc.trans_eq (exp_log ht₀).symm
  constructor
  · apply (mul_le_mul_of_nonneg_right hc' (by positivity)).trans
    rw [← exp_add, ← exp_add, exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right tiltLambda_margin hμ
    linarith only [hm, hlo, hg, hc, htl]
  · apply (mul_le_mul_of_nonneg_right hc' (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hρ (exp_pos _).le)
    rw [rpow_def_of_pos hl₀, rpow_def_of_pos (pow_pos ht₀ 100000000), log_pow,
      Nat.cast_ofNat, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right log_two_gt_d9.le hμ
    linarith only [hm, hhi, hg, hc, htl]

/-- Price (28.3) for a finite family of density at least `S^(-1/50)`. The hypotheses
are the two local product estimates and an upper bound on the number excluded by the
line condition. The threshold on `T` depends only on their common constant. -/
theorem eventually_cut_mass_density {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ {Ω ι : Type*} [Fintype ι] (s : Finset Ω)
      (ord : Ω → ι → ℤ × ℤ) (ok : Ω → Prop) (n L μ ρ : ℝ),
      0 < n → 1 ≤ L → T^(100000000:ℕ) ≤ L^(1/1000:ℝ) →
      log L - 1300*log T ≤ μ → μ ≤ log L + C →
      (T^(100000000:ℕ))^(-(1/50):ℝ) ≤ ρ →
      ρ * n^2 * exp (-μ/2) ≤ C * (∑ i ∈ s, baseProd (ord i)) →
      (∑ i ∈ s, tiltProd (ord i)) ≤ C * ρ * n^2 * exp (-tiltLambda * μ) →
      ((s.filter fun i => ¬ ok i).card : ℝ) ≤ C * n^2 * L^(-(17/100):ℝ) →
      ρ * n^2 * exp (-μ/2) ≤ (2*C) * (∑ i ∈ s, cutWeight μ (ord i) (ok i)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*C^2),
    tendsto_log_atTop.eventually (eventually_ge_atTop C)] with T ht htc htl
  intro Ω ι _ s ord ok n L μ ρ _hn hl hs hlo hhi hρ hb htilt hbad
  have hc₀ := zero_le_one.trans hc
  have hρ₀ : 0 ≤ ρ :=
    (rpow_nonneg (pow_nonneg (zero_le_one.trans ht) _) _).trans hρ
  obtain ⟨h₁, h₂⟩ := cutoff_losses hc ht htc htl hl hs hlo hhi hρ
  have he : 4*C * (exp ((1/200)*(99/200)*μ) * (∑ i ∈ s, tiltProd (ord i))) ≤
      ρ * n^2 * exp (-μ/2) := by
    calc
      _ ≤ 4*C * (exp ((1/200)*(99/200)*μ) * (C * ρ * n^2 * exp (-tiltLambda*μ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htilt (exp_pos _).le)
          (by positivity)
      _ = ρ * n^2 * (4*C^2 * (exp ((1/200)*(99/200)*μ) * exp (-tiltLambda*μ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hf : 4*C * (((s.filter fun i => ¬ ok i).card:ℝ) * exp (-(99/200)*log 2*μ)) ≤
      ρ * n^2 * exp (-μ/2) := by
    calc
      _ ≤ 4*C * (C * n^2 * L^(-(17/100):ℝ) * exp (-(99/200)*log 2*μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbad (exp_pos _).le)
          (by positivity)
      _ = n^2 * (4*C^2 * (L^(-(17/100):ℝ) * exp (-(99/200)*log 2*μ))) := by ring
      _ ≤ n^2 * (ρ * exp (-μ/2)) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg n)
      _ = _ := by ring
  have hsum := mul_le_mul_of_nonneg_left (sum_baseProd_le s ord ok μ) hc₀
  linarith only [hb, hsum, he, hf]

/-- Whole-square specialization of (28.3), with density one. -/
theorem eventually_cut_mass {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ {Ω ι : Type*} [Fintype ι] (s : Finset Ω)
      (ord : Ω → ι → ℤ × ℤ) (ok : Ω → Prop) (n L μ : ℝ),
      0 < n → 1 ≤ L → T^(100000000:ℕ) ≤ L^(1/1000:ℝ) →
      log L - 1300*log T ≤ μ → μ ≤ log L + C →
      n^2 * exp (-μ/2) ≤ C * (∑ i ∈ s, baseProd (ord i)) →
      (∑ i ∈ s, tiltProd (ord i)) ≤ C * n^2 * exp (-tiltLambda * μ) →
      ((s.filter fun i => ¬ ok i).card : ℝ) ≤ C * n^2 * L^(-(17/100):ℝ) →
      n^2 * exp (-μ/2) ≤ (2*C) * (∑ i ∈ s, cutWeight μ (ord i) (ok i)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_cut_mass_density hc] with T ht h
  intro Ω ι _ s ord ok n L μ hn hl hs hlo hhi
  simpa only [one_mul, mul_one] using h s ord ok n L μ 1 hn hl hs hlo hhi
    (rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ ht) (by norm_num))

end PriceEntropy

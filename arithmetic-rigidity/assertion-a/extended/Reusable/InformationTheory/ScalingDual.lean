module

public import Reusable.InformationTheory.ScalingData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duality for entropy maximization with row caps on a symmetric kernel

The duality gap controls both the squared Hellinger distance to the scaled
measure and the complementary slackness defect. This gives uniqueness of
the optimal measure even if the optimal potentials are not unique.
-/

public section

open Real Finset

namespace InformationTheory

private theorem edge_bound {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w)
    (h : 0 < g → 0 < w) (u : ℝ) :
    g * log (w / g) + g + g * u + (√g - √(exp u * w)) ^ 2 ≤ exp u * w := by
  rcases hg.eq_or_lt with h0 | h0
  · simp only [← h0, zero_mul, zero_add, sqrt_zero, zero_sub, neg_sq,
      sq_sqrt (mul_nonneg (exp_pos u).le hw), le_refl]
  have hw' := h h0
  have hw'' := mul_pos (exp_pos u) hw'
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos hw'' h0))) hg
  have he : g * (√(exp u * w) / √g - 1) = √g * √(exp u * w) - g := by
    rw [mul_sub, mul_one, ← mul_div_assoc, sub_left_inj, div_eq_iff (sqrt_pos.mpr h0).ne']
    rw [mul_right_comm, ← sq, sq_sqrt hg]
  rw [log_sqrt (div_pos hw'' h0).le, sqrt_div hw''.le, he,
    log_div hw''.ne' h0.ne', log_mul (exp_pos u).ne' hw'.ne', log_exp] at ht
  rw [log_div hw'.ne' h0.ne', sub_sq, sq_sqrt hg, sq_sqrt hw''.le]
  linarith only [ht]

private theorem edge_eq {w : ℝ} (hw : 0 ≤ w) (u : ℝ) :
    let g := exp u * w
    g * log (w / g) + g + g * u = g := by
  rcases hw.eq_or_lt with e|e
  · simp [← e]
  dsimp only
  rw [log_div e.ne' (mul_pos (exp_pos u) e).ne', log_mul (exp_pos u).ne' e.ne', log_exp]
  ring

variable {ι : Type*} [Fintype ι]

private theorem edge_sum {g : ι → ι → ℝ} (hs : ∀ i j, g i j = g j i) (x : ι → ℝ) :
    (∑ i, ∑ j, g i j * (x i + x j)) = 2 * ∑ i, (∑ j, g i j) * x i := by
  have h : (∑ i, ∑ j, g i j * x j) = ∑ i, (∑ j, g i j) * x i := by
    rw [sum_comm]
    simp only [sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  simp only [mul_add, sum_add_distrib, h, ← sum_mul, two_mul]

variable {D : ℝ} {p x : ι → ℝ} {k γ : ι → ι → ℝ}

private theorem capacity_sum (h1 : ∑ i, p i = 1) (γ : ι → ι → ℝ) (x : ι → ℝ) (D : ℝ) :
    (∑ i, (p i - ∑ j, γ i j) * (D - x i)) =
      (1 - ∑ i, ∑ j, γ i j) * D - (∑ i, p i * x i) + ∑ i, (∑ j, γ i j) * x i := by
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, h1]
  ring

/-- A stationary potential produces a feasible partial coupling. -/
theorem CappedScaling.partialPair (h : CappedScaling D p k x) (hp : ∀ i, 0 ≤ p i)
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, k i j = k j i) :
    PartialPair p k (scaledPair p k x) where
  nonneg i j := mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (hk i j) (hp i)) (hp j))
  symm i j := by
    unfold scaledPair
    rw [add_comm (x i),hs i j,mul_right_comm (k j i)]
  row := h.row
  support i j hij := pos_of_mul_pos_right hij (exp_pos _).le

/-- Exact equality of primal and dual objectives under complementary slackness.
The primal mass may vanish. -/
theorem CappedScaling.value_eq_cost (h : CappedScaling D p k x) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, k i j = k j i) :
    pairValue D p k (scaledPair p k x) = scalingCost p k x := by
  let g := scaledPair p k x
  have hγ : PartialPair p k g := h.partialPair hp hk hs
  have hsum : (∑ i, ∑ j, (g i j * log (k i j * p i * p j / g i j) +
      g i j + g i j * (x i + x j))) = ∑ i, ∑ j, g i j := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      edge_eq (mul_nonneg (mul_nonneg (hk i j) (hp i)) (hp j)) (x i + x j)
  simp only [sum_add_distrib, edge_sum hγ.symm x] at hsum
  have hcap : (∑ i, (p i - ∑ j, g i j) * (D - x i)) = 0 := by
    apply sum_eq_zero
    intro i _
    rcases (h.upper i).eq_or_lt with he|he
    · rw [he,sub_self,mul_zero]
    · rw [show ∑ j, g i j = p i from h.tight i he,sub_self,zero_mul]
  rw [capacity_sum h1] at hcap
  change pairValue D p k g = (∑ i, ∑ j, g i j) - 1 - 2 * ∑ i, p i * x i
  unfold pairValue
  linarith only [hsum,hcap]

/-- Weak duality with a stability estimate. The gap bounds the unnormalized squared
Hellinger distance and a nonnegative term for unused row capacities. -/
theorem PartialPair.hellinger_le_gap (h : PartialPair p k γ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hk : ∀ i j, 0 ≤ k i j) (hx : ∀ i, x i ≤ D) :
    let H := ∑ i, ∑ j, (√(γ i j) - √(scaledPair p k x i j)) ^ 2
    let R := ∑ i, (p i - ∑ j, γ i j) * (D - x i)
    0 ≤ R ∧ H + 2 * R ≤ scalingCost p k x - pairValue D p k γ := by
  intro H R
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (h.row i)) (sub_nonneg.mpr (hx i))
  have hsum : (∑ i, ∑ j, (γ i j * log (k i j * p i * p j / γ i j) +
      γ i j + γ i j * (x i + x j) + (√(γ i j) - √(scaledPair p k x i j)) ^ 2)) ≤
          ∑ i, ∑ j, scaledPair p k x i j := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      edge_bound (h.nonneg i j) (mul_nonneg (mul_nonneg (hk i j) (hp i)) (hp j))
        (h.support i j) (x i + x j)
  simp only [sum_add_distrib, edge_sum h.symm x] at hsum
  unfold H R scalingCost pairValue
  rw [capacity_sum h1]
  linarith only [hsum]

/-- Every potential satisfying just the upper bound gives an upper bound on the
value at every feasible partial coupling. -/
theorem PartialPair.value_le_cost (h : PartialPair p k γ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hk : ∀ i j, 0 ≤ k i j) (hx : ∀ i, x i ≤ D) :
    pairValue D p k γ ≤ scalingCost p k x := by
  obtain ⟨hr,hle⟩ := h.hellinger_le_gap hp h1 hk hx
  exact sub_nonneg.mp ((add_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
    (mul_nonneg zero_le_two hr)).trans hle)

/-- A partial coupling attaining a feasible dual cost is uniquely determined by the
potential. This remains true for kernels with zeros or zero-mass vertices. -/
theorem PartialPair.eq_scaledPair_of_value_eq_cost (h : PartialPair p k γ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hk : ∀ i j, 0 ≤ k i j)
    (hx : ∀ i, x i ≤ D) (he : pairValue D p k γ = scalingCost p k x) :
    γ = scaledPair p k x := by
  obtain ⟨hr,hle⟩ := h.hellinger_le_gap hp h1 hk hx
  rw [he, sub_self] at hle
  have hz := (le_add_of_nonneg_right (mul_nonneg zero_le_two hr)).trans hle
  have heq := le_antisymm hz (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
  funext i j
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp heq i (mem_univ _)
  have hj := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (mem_univ _)
  have hn : 0 ≤ scaledPair p k x i j :=
    mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (hk i j) (hp i)) (hp j))
  exact (sqrt_inj (h.nonneg i j) hn).mp (eq_of_sub_eq_zero (sq_eq_zero_iff.mp hj))

end InformationTheory

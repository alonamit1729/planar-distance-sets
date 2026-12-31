module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted frame potential and energies of centered sphere configurations

A real weighted frame has total squared correlation at least its squared
trace divided by the dimension. The bound also holds for signed weights.
-/

public section

open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem swap_double_sums {κ : Type*} [Fintype κ] (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The real weighted Welch bound. Weights may have either sign, and the vectors
need not have unit norm. The right side is the dimension times the squared
Hilbert–Schmidt norm of the weighted frame operator. -/
theorem weighted_welch_bound (w : ι → ℝ) (u : ι → E) :
    (∑ i, w i * ‖u i‖^2)^2 ≤ (Module.finrank ℝ E : ℝ) *
      ∑ i, ∑ j, inner ℝ (u i) (u j) ^ 2 * w i * w j := by
  let κ := Fin (Module.finrank ℝ E)
  let b := stdOrthonormalBasis ℝ E
  let c := fun (i : ι) (a : κ) => inner ℝ (b a) (u i)
  let m := fun (a d : κ) => ∑ i, w i * (c i a * c i d)
  have hdot (i j : ι) : inner ℝ (u i) (u j) = ∑ a, c i a * c j a := by
    rw [← b.sum_inner_mul_inner (u i) (u j)]
    exact sum_congr rfl fun a _ => by unfold c; rw [real_inner_comm (b a) (u i)]
  have ht : ∑ i, w i * ‖u i‖^2 = ∑ a, m a a := by
    simp_rw [← real_inner_self_eq_norm_sq, hdot, mul_sum]
    exact sum_comm
  have hs : (∑ i, ∑ j, inner ℝ (u i) (u j) ^ 2 * w i * w j) =
      ∑ a, ∑ d, m a d ^ 2 := by
    simp only [hdot, m, sq, sum_mul_sum]
    simp only [sum_mul]
    rw [swap_double_sums]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [ht,hs]
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ : κ => (1 : ℝ)) (fun a => m a a)
  simp only [one_mul, one_pow, sum_const, card_univ, κ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum fun a _ => single_le_sum (f := fun d => m a d ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

/-- A centered weighted family of unit vectors in dimension two or three has
this lower bound for the averaged chordal kernel raised to the power one
less than the dimension. The weights may be signed and need no normalization. -/
theorem sphere_energy_lower_bound {β : ℕ} (w : ι → ℝ) (u : ι → E)
    (hu : ∀ i, ‖u i‖ = 1) (hmean : ∀ d : E, ∑ i, w i * inner ℝ d (u i) = 0)
    (hβ : 1 ≤ β) (hβ' : β ≤ 2) (hd : Module.finrank ℝ E = β + 1) :
    (∑ i, w i)^2 / ((β : ℝ) + 1) ≤
      ∑ i, ∑ j, ((1 - inner ℝ (u i) (u j)) / 2)^β * w i * w j := by
  have hs : ∑ i, ∑ j, w i * w j = (∑ i, w i)^2 := by rw [sq, sum_mul_sum]
  have hz : ∑ i, ∑ j, w i * (w j * inner ℝ (u i) (u j)) = 0 := by
    simp only [← mul_sum,hmean,mul_zero,sum_const_zero]
  have hb : β = 1 ∨ β = 2 := by omega
  rcases hb with rfl | rfl
  · have he (a b x : ℝ) : ((1 - x)/2)^1 * a * b = (a*b - a*(b*x))/2 := by ring
    simp only [he, ← sum_div, sum_sub_distrib, hs, hz]
    norm_num
  · have he (a b x : ℝ) :
        ((1 - x)/2)^2 * a * b = (a*b - (a*(b*x)+a*(b*x)) + x^2*a*b)/4 := by ring
    simp only [he, ← sum_div, sum_add_distrib, sum_sub_distrib, hs, hz]
    have h := weighted_welch_bound w u
    simp only [hu, one_pow, mul_one, hd] at h
    norm_num at h ⊢
    linarith only [h]

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential sums with bounded occupancy of unit cubes

For vectors with coordinate sum zero, the sum of their positive parts is half
their ℓ¹ norm. Rounding to a unit cube gives a product of one-dimensional
weights whose total mass is bounded independently of the range of coordinates.
-/

public section

open Real

namespace Finset

private theorem sum_exp_floor_weight_le (t : Finset ℤ) :
    ∑ z ∈ t, exp ((1 - |(z : ℝ)|) / 2) ≤ 20 := by
  let r := exp (-(1/2))
  have hr : 0 ≤ r := (exp_pos _).le
  have hr' : r ≤ 2/3 := by
    rw [show r = (exp (1/2))⁻¹ from exp_neg _, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (1/2)]
  have he : exp (1/2) ≤ 2 := by
    rw [← neg_neg (1/2 : ℝ), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (-(1/2))]
  have hs : (∑ n ∈ t.image Int.natAbs, r^n) ≤ 3 := by
    have h₁ : r < 1 := by linarith only [hr']
    apply ((summable_geometric_of_lt_one hr h₁).sum_le_tsum _
      (fun n _ => pow_nonneg hr n)).trans
    rw [tsum_geometric_of_lt_one hr h₁, inv_le_iff_one_le_mul₀ (sub_pos.mpr h₁)]
    linarith only [hr']
  have hm : ∀ z ∈ t, z.natAbs ∈ t.image Int.natAbs := fun _ hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to hm (fun z => exp ((1 - |(z : ℝ)|) / 2))]
  calc
    _ ≤ ∑ n ∈ t.image Int.natAbs, 2 * (exp (1/2) * r^n) := by
      refine sum_le_sum fun n _ => ?_
      let S := t.filter fun z => z.natAbs = n
      have hsub : S ⊆ {(n : ℤ), -(n : ℤ)} := by
        intro z hz
        rw [mem_insert, mem_singleton]
        exact Int.natAbs_eq_iff.mp (mem_filter.mp hz).2
      have hc : (S.card : ℝ) ≤ 2 := by
        have h := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_singleton] at h
        exact_mod_cast h
      calc
        _ = ∑ _z ∈ S, exp (1/2) * r^n := by
          refine sum_congr rfl fun z hz => ?_
          rw [← (mem_filter.mp hz).2]
          unfold r
          rw [← exp_nat_mul, ← exp_add, Nat.cast_natAbs, Int.cast_abs]
          congr 1
          ring
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (exp_pos _).le (pow_nonneg hr n))
    _ ≤ 2 * (exp (1/2) * 3) := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (exp_pos _).le) zero_le_two
    _ ≤ 20 := by linarith only [he]

/-- A finite family of real vectors with coordinate sum zero has bounded
exponential mass if each unit cube contains at most `U` members. Multiplicities
are counted on the original index set. The constant grows only exponentially
in the number of coordinates. -/
theorem sum_exp_neg_posPart_le {X ι : Type*} [Fintype ι] (s : Finset X) (l : X → ι → ℝ)
    (U : ℝ) (hu : 0 ≤ U) (hz : ∀ x ∈ s, ∑ i, l x i = 0)
    (hc : ∀ v : ι → ℤ, ((s.filter fun x => (fun i => ⌊l x i⌋) = v).card : ℝ) ≤ U) :
    ∑ x ∈ s, exp (-(∑ i, max (l x i) 0)) ≤ U * 20 ^ Fintype.card ι := by
  classical
  let v (x : X) (i : ι) := ⌊l x i⌋
  let V := s.image v
  let B (i : ι) := V.image fun y => y i
  let f (z : ℤ) := exp ((1 - |(z : ℝ)|) / 2)
  let w (y : ι → ℤ) := ∏ i, f (y i)
  have hw (y) : 0 ≤ w y := prod_nonneg fun _ _ => (exp_pos _).le
  have hp (x) (hx : x ∈ s) : exp (-(∑ i, max (l x i) 0)) ≤ w (v x) := by
    have h (i : ι) :
        -max (l x i) 0 + l x i * (1/2) ≤ (1 - |(v x i : ℝ)|) / 2 := by
      have hb : |(v x i : ℝ)| ≤ 1 + 2 * max (l x i) 0 - l x i := by
        unfold v
        exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (l x i), le_max_right (l x i) 0],
          by linarith only [Int.floor_le (l x i), le_max_left (l x i) 0]⟩
      linarith only [hb]
    have hs := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_add_distrib, sum_neg_distrib, ← sum_mul, hz x hx, zero_mul, add_zero] at hs
    unfold w f
    rw [← exp_sum, exp_le_exp]
    exact hs
  have hm : ∀ x ∈ s, v x ∈ V := fun _ hx => mem_image_of_mem _ hx
  have hsub : V ⊆ Fintype.piFinset B :=
    fun _ hy => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun y => y i) hy
  calc
    _ ≤ ∑ x ∈ s, w (v x) := sum_le_sum hp
    _ ≤ U * ∑ y ∈ V, w y := by
      rw [← sum_fiberwise_of_maps_to hm (fun x => w (v x)), mul_sum]
      refine sum_le_sum fun y _ => ?_
      calc
        _ = ∑ _x ∈ s.filter (fun x => v x = y), w y :=
          sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hc y) (hw y)
    _ ≤ U * ∏ i, ∑ z ∈ B i, f z := by
      rw [prod_univ_sum B (fun _ => f)]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw y) hu
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hu
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun i _ => sum_exp_floor_weight_le (B i))

end Finset

module

public import Application.MiddleSpatialTail
public import Application.HighSpatial
import Reusable.Analysis.MixedTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Explicit constants in the incidence summation of §2.6 -/

public section
open Real Finset
namespace PriceEntropy

/-- Absorb the two tail moments and the high multiplicity term, without
letting the incidence constant depend on the coplanarity cap. -/
private theorem spatial_sum_scale {B D m M s : ℝ} (hb : 1 ≤ B) (hd : 1 ≤ D)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hs : 1 ≤ s) :
    8*B*(3*(m*12 + m^(1/2:ℝ)*(2*D*M^(3/2:ℝ))^(1/2:ℝ) +
      m^(2/3:ℝ)*(D*M*s)^(1/3:ℝ))) + 4*B*M ≤
    24*B*(12+2*D)*(m^(1/2:ℝ)*M^(3/4:ℝ) +
      m^(2/3:ℝ)*M^(1/3:ℝ)*s^(1/3:ℝ) + m + M) := by
  have hd' := zero_lt_one.trans_le hd
  have hb' := zero_lt_one.trans_le hb
  have hs' := zero_lt_one.trans_le hs
  have h₁ : (2*D*M^(3/2:ℝ))^(1/2:ℝ) ≤ 2*D*M^(3/4:ℝ) := by
    rw [mul_rpow (by positivity) (by positivity),← rpow_mul hM,
      show (3/2:ℝ)*(1/2) = 3/4 by norm_num]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by linarith only [hd] : 1 ≤ 2*D)
      (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have h₂ : (D*M*s)^(1/3:ℝ) ≤ D*M^(1/3:ℝ)*s^(1/3:ℝ) := by
    rw [mul_rpow (by positivity) hs'.le,mul_rpow hd'.le hM]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le hd (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (rpow_one _)
  calc
    _ ≤ 8*B*(3*(m*12 + m^(1/2:ℝ)*(2*D*M^(3/4:ℝ)) +
        m^(2/3:ℝ)*(D*M^(1/3:ℝ)*s^(1/3:ℝ)))) + 4*B*M := by
          gcongr
    _ ≤ _ := by
      let a := m^(1/2:ℝ)*M^(3/4:ℝ)
      let b := m^(2/3:ℝ)*M^(1/3:ℝ)*s^(1/3:ℝ)
      have ha : 0 ≤ a := by unfold a; positivity
      have hbb : 0 ≤ b := by unfold b; positivity
      have h : 0 ≤ B*(288*a + 288*b + 24*D*b + 48*D*m + 284*M + 48*D*M) := by positivity
      unfold a b at h
      linarith only [h]

/-- The integer rich-point estimate is needed only on the middle range in
§2.6. Complex graph incidence handles the high degrees, with no real-plane
projection choice. No growth factor in the number of lines is incurred. -/
theorem SpatialMiddleRich.spatial {D B : ℝ} (h : SpatialMiddleRich D)
    (hd : 1 ≤ D) (g : ComplexGraphIncidence B) (hb : 1 ≤ B) :
    SpatialBound (24*B*(12+2*D)) := by
  intro P L m s hm hs hp
  let M : ℝ := L.card
  let x (p) := (through L p:ℝ)
  let y (p) := min (x p) (√M/2)
  let high (p) := 4*B*√M ≤ x p
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hb' := zero_lt_one.trans_le hb
  have hd' := zero_lt_one.trans_le hd
  have hs' := zero_lt_one.trans_le hs
  have hlow := sum_le_of_inv_sq_cube_tail P y hm
    (show 0 ≤ 2*D*M^(3/2:ℝ) by positivity)
    (show 0 ≤ D*M*s by positivity) (by norm_num : (0:ℝ) < 12) (h.truncated hd L P hs hp)
  classical
  have hhi := g.high hb (P.filter high) L (fun p h' => (mem_filter.mp h').2)
  refine le_trans ?_ (spatial_sum_scale hb hd ((Nat.cast_nonneg _).trans hm) hM hs)
  have hsplit (p) : x p ≤ 8*B*y p + (if high p then x p else 0) := by
    have hx : 0 ≤ x p := Nat.cast_nonneg _
    by_cases hh : high p
    · rw [ite_eq_left hh]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (le_min hx (by positivity)))
    rw [ite_eq_right hh,add_zero]
    unfold y
    rcases le_total (x p) (√M/2) with h'|h'
    · rw [min_eq_left h']
      exact le_mul_of_one_le_left hx (by linarith only [hb])
    · rw [min_eq_right h']
      have ht : x p ≤ 4*B*√M := (not_le.mp hh).le
      exact ht.trans_eq (by ring)
  have he := sum_le_sum (s := P) (fun p _ => hsplit p)
  rw [sum_add_distrib,← mul_sum,← sum_filter] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hlow (by positivity)) hhi)

end PriceEntropy

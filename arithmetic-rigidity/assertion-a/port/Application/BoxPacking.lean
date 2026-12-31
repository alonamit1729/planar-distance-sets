module

public import Application.BoxAffine
public import Reusable.Analysis.AffineGridSums
import Reusable.Analysis.PowerPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell control in §29 directly from multiplicative separation

Clear the denominators on each pair, without partitioning by
denominator. The volume loss is still absorbed by the quadratic
allowance when the dimension is at most the box parameter.
-/

public section
open Real Finset Module
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2500000

private theorem room_for_box {q n d : ℝ} (h : 4 ≤ q) (hd : d ≤ q) (hn : 1 ≤ n)
    (ht : q ^ 41 ≤ log (2*n) ^ (2/25:ℝ)) :
    d * q ^ 40 ≤ log n := by
  have hq : 1 ≤ q := by linarith
  have hn' : 0 < n := by linarith
  have hnl : 0 < log (2*n) := log_pos (by linarith)
  have he : 4 ≤ q ^ 41 := h.trans (le_self_pow₀ hq (by decide))
  have ht' : 1 ≤ log (2*n) := by
    by_contra! hall
    have ha := Real.rpow_le_one hnl.le hall.le (by norm_num : (0:ℝ) ≤ 2/25)
    linarith only [he,ht,ha]
  have hs : q^41 ≤ √(log (2*n)) := by
    rw [Real.sqrt_eq_rpow]
    exact ht.trans (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num))
  have hsq := (Real.le_sqrt (by positivity) hnl.le).mp hs
  rw [Real.log_mul (by norm_num) hn'.ne'] at hsq
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ q ^ 41 := by rw [pow_succ q 40, mul_comm d]; exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ log n := by nlinarith only [hsq,h₂,he]

/-- Uniform maximum grid mass for the box law. The separated points
are the actual point coordinates before any choice of grid shift. -/
theorem box_cell_mass_of_separation {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] (v : Y → E)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) (a : Fin (finrank ℝ E) → ℝ)
    {q M : ℝ} (hM : 5 ≤ M) (hq : 4 ≤ q) (hn : 1 ≤ (Fintype.card Y:ℝ))
    (hV : q ^ 41 ≤ log (2 * (Fintype.card Y:ℝ)) ^ (2/25:ℝ))
    (hd : 0 < finrank ℝ E) (hdq : (finrank ℝ E:ℝ) ≤ q)
    (hsep : ∀ i j, i ≠ j → exp (-((2*(finrank ℝ E:ℝ)+1)*q)) ≤
      (Fintype.card Y:ℝ) * ‖v i - v j‖ ^ finrank ℝ E) :
    let cell y := gridIndex a (exp (-(q^40))) (e (v y))
    ∀ u, ((univ.filter fun y => cell y = u).card : ℝ) / Fintype.card Y ≤
      exp (-(finrank ℝ E : ℝ) * q ^ 40 + M * q ^ 2) := by
  intro cell u
  let n := (Fintype.card Y : ℝ)
  let d := finrank ℝ E
  let s := univ.filter fun y => cell y = u
  let R := exp (q - q^40)
  let D := exp (-((2*(d:ℝ)+1)*q)) / n
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hq' : 0 < q := by linarith
  have hD : 0 < D := div_pos (exp_pos _) hn'
  have hR : 0 < R := exp_pos _
  have hDR : D ≤ R ^ d := by
    have hb : (d:ℝ) * q ^ 40 ≤ log n := room_for_box hq hdq hn hV
    unfold D R
    rw [← exp_nat_mul, ← exp_log hn' , ← exp_sub, exp_le_exp]
    nlinarith only [hb, show 0 ≤ (d:ℝ)*q by positivity,hq']
  have hdiam : ∀ i ∈ s, ∀ j ∈ s, ‖v i - v j‖ ≤ R := by
    intro i hi j hj
    have he : cell i = cell j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    dsimp only [cell] at he
    have ht := EuclideanSpace.norm_sub_le_of_gridIndex_eq (exp_pos _) he
    rw [Fintype.card_fin, ← map_sub, e.norm_map] at ht
    refine ht.trans ?_
    unfold R
    rw [sub_eq_add_neg,exp_add]
    have hs : √(finrank ℝ E:ℝ) ≤ q := (Real.sqrt_le_iff.mpr ⟨hq'.le,by nlinarith⟩)
    exact mul_le_mul_of_nonneg_right (hs.trans (show q ≤ exp q by linarith only [Real.add_one_le_exp q])) (exp_pos _).le
  have hpower := Metric.card_mul_le_of_pow_separation hd hD hR hDR hdiam
    (fun i _ j _ hij => (div_le_iff₀' hn').mpr (hsep i j hij))
  change (s.card:ℝ) / n ≤ exp (-(d:ℝ) * q ^ 40 + M * q ^ 2)
  apply le_of_mul_le_mul_right _ (exp_pos (-((2*(d:ℝ)+1)*q)))
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine hpower.trans ?_
  have h3 : 3 ≤ exp q := le_trans (by linarith) (show q ≤ exp q by linarith only [Real.add_one_le_exp q])
  calc
    (3*R)^d ≤ (exp q*R)^d := by gcongr
    _ ≤ _ := by
      unfold R
      rw [← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
      have hb : (d:ℝ) ≤ q := hdq
      have h₁ := mul_le_mul_of_nonneg_right hb hq'.le
      have h₂ := mul_le_mul_of_nonneg_right hM (sq_nonneg q)
      nlinarith only [h₁,h₂,hq]

end PriceEntropy

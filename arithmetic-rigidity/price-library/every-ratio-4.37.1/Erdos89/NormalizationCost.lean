module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.Precision

@[expose] public section

/-!
# Constants for the affine normalization
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}



theorem Large.w_lower (h : Large N q C) : 1 < exp (-7*q) * N := by
  rw [h.card,← Real.exp_add,Real.one_lt_exp_iff]
  linarith [h.big,h.ge]

theorem Large.w_upper (h : Large N q C) : exp (-7*q) ≤ 1/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),← exp_zero]
  cap_bound
  linarith [h.size]

theorem Large.gap (h : Large P.card q C) (hp : ratio P ≤ exp q) :
    (distinctDistances P:ℝ) * gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*firstLevel q)) < exp (-7*q)^4 * P.card := by
  have hc := h.const
  have hd := h.distances hp
  have ht := large_level h.size (le_refl (firstLevel q))
  have hg : Cap (gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*firstLevel q))) (12*q) := by
    rw [gapCost,middle,Real.log_exp,h.log]
    cap_bound
    simp only [max_def]
    split_ifs <;> linarith [h.size]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  cap_bound
  linarith [h.ge]

theorem Large.round (h : Large N q C) (hy : Range q y) :
    4096*(precision y:ℝ) ≤ exp (400*y) := by
  have hv := large_level h.size hy.1
  have := prec_high (by linarith [h.ge] : 1 ≤ y)
  cap_bound
  linarith [h.ge]

theorem Large.rad (h : Large N q C) (hy : Range q y) :
    1000*density q*exp (3000*q)^16 < exp (-y) := by
  unfold density
  have he : 10000*exp q < exp (2*q) := by
    convert exp_step h.size 1 using 1
    all_goals norm_num
  have hh := exp_le_exp.mpr (show 2*q ≤ 5*q by linarith [h.ge])
  cap_bound
  linarith [h.ge,h.poly,hy.2]

theorem Large.disk_cost (h : Large P.card q C) (hp : ratio P ≤ exp q) (hy : Range q y) :
    (distinctDistances P:ℝ) * (64*C*Real.log (middle q) +
      (7744*exp (3000*q)^96/exp (-y))^4*exp (-100*y)) < P.card/16 := by
  have hc := h.const
  have hd := h.distances hp
  rw [middle,Real.log_exp,lt_div_iff₀ (by norm_num : (0:ℝ)<16)]
  conv_rhs => rw [h.card]
  cap_bound
  rw [max_def]
  split <;> linarith [h.size,large_level h.size hy.1]

theorem Large.loss_bound {s : ℝ} {E : Finset ℂ}
    (h : Large P.card q C) (hp : ratio P ≤ exp q)
    (he : Extraction P z (density q) (baseError P q C) (exp (3000*q)) s E) :
    ((P \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ 3*P.card ≤ 4*E.card := by
  have hv := h.discard (h.distances hp)
  have hn : (0:ℝ) < P.card := Nat.cast_pos.mpr h.pos
  have hh := he.loss
  unfold baseError at hh
  constructor
  · apply le_of_mul_le_mul_right _ hn
    apply hh.trans
    conv_rhs => rw [h.card,← Real.exp_add,← Real.exp_add]
    cap_bound
    linarith [h.size]
  apply small_loss he.sub hn hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  conv_rhs => rw [h.card,← Real.exp_nat_mul]
  cap_bound
  linarith [h.size]

end Erdos89.Scale

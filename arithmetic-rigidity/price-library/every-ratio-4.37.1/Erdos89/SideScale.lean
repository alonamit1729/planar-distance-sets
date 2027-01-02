module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.BudgetScale

@[expose] public section

/-!
# Verifying the rank and side length parameters
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}



theorem Large.density_pos (h : Large N q C) : 1 < density q * N := by
  rw [density,h.card,← Real.exp_add,Real.one_lt_exp_iff]
  linarith [h.scale,exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge])]

theorem Large.grid_size (h : Large N q C) :
    2048000*exp (3000*q)^9 ≤ middle q ^ 2 * density q := by
  unfold middle density
  rw [← Real.exp_natCast_mul 2 (exp (8*q)),← Real.exp_add]
  cap_bound
  linarith [exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge]),
    exp_le_exp.mpr (show q ≤ 8*q by linarith [h.ge]),h.poly,h.size]

theorem Large.k_pos (h : Large N q C) : 0 < doubling q :=
  Nat.ceil_pos.mpr (by linarith [h.ge])

theorem Large.k_big (h : Large N q C) :
    64*exp (3000*q)^80 ≤ exp (doubling q) := by
  cap_bound
  unfold doubling
  linarith [Nat.le_ceil (300000*q),h.size]

theorem Large.k_small (h : Large N q C) : (doubling q:ℝ) ≤ 300001*q := by
  unfold doubling
  linarith [Nat.ceil_lt_add_one (by linarith [h.ge] : 0 ≤ 300000*q),h.ge]

theorem Large.rank (h : Large N q C) :
    Cap (rankBound (doubling q)) (q/8) := by
  have hk : Cap (doubling q) (q/64) := by
    refine ⟨Nat.cast_nonneg _,h.k_small.trans ?_⟩
    have := h.q_cap
    cap_bound
    linarith [h.size]
  unfold rankBound
  push_cast
  cap_bound
  linarith [h.size]

theorem Large.loss_small (h : Large N q C) :
    Additive.loss (doubling q) ≤ exp q := by
  have := h.rank
  unfold Additive.loss
  cap_bound
  linarith [h.size]

theorem Large.side_bound (_h : Large N q C) :
    Cap (side q) (exp (3*q)+1) :=
  (Cap.unit _).ceil (exp_pos _).le

theorem Large.side_cost (h : Large N q C) :
    (4*(side q:ℝ)+1)^rankBound (doubling q) ≤ exp (exp (4*q)) := by
  have h₁ : 4*(side q:ℝ)+1 ≤ exp (exp (7*q/2)) := by
    have hs := h.side_bound
    have hv : 1000 * exp (3*q) ≤ exp (7*q/2) := by
      cap_bound
      linarith [h.size]
    cap_bound
    rw [max_def]
    split <;> linarith [Real.add_one_le_exp (3*q),h.ge]
  apply (pow_le_pow_left₀ (by positivity) h₁ _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh := h.rank
  cap_bound
  linarith [h.ge]

theorem Large.long (h : Large N q C) :
    8*density q * exp (Additive.loss (doubling q)) *
      (4*(side q:ℝ)+1)^rankBound (doubling q) < 1 := by
  have hb : 0 ≤ 8*density q * exp (Additive.loss (doubling q)) := by unfold density; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.side_cost hb)
  unfold density
  rw [← Real.exp_zero]
  have ht : 10000*exp (4*q) < exp (5*q) := by
    convert exp_step h.size 4 using 1
    norm_num
  cap_bound
  linarith [h.loss_small,exp_le_exp.mpr (show q ≤ 4*q by linarith [h.ge]),
    Real.add_one_le_exp q,h.ge]

end Erdos89.Scale

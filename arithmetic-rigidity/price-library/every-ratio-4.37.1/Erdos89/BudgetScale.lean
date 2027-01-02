module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.LargeScale

@[expose] public section

/-!
# Costs at the first scale
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}



def listCount (q : ℝ) := (1/exp (-200*q)^4 + (1/exp (-100*q))^2)*19

def listLoss (N d : ℕ) (C q : ℝ) :=
  2*(exp (-100*q)*N^2 + √((d:ℝ)*lightCost N C (middle q) (exp (-200*q))))

def discarded (N d : ℕ) (C q : ℝ) :=
  budget N d C (middle q) (exp (3000*q)) (listCount q) (listLoss N d C q)

theorem Large.list_count (h : Large N q C) : Cap (listCount q) (900*q) := by
  unfold listCount
  cap_bound
  rw [max_def]
  split <;> linarith [h.size]

theorem Large.light (h : Large N q C) :
    Cap (lightCost N C (middle q) (exp (-200*q))) (3*Real.log N + 10*q) := by
  have h₁ := h.num
  have h₂ := h.const
  rw [lightCost,middle,Real.log_exp,h.log]
  cap_bound
  rw [max_def]
  split <;> linarith [h.size]

theorem Large.list_loss (h : Large N q C) (hd : Cap d (Real.log N - 49*q)) :
    Cap (listLoss N d C q) (2*Real.log N - 18*q) := by
  have h₁ := h.num
  have h₂ := h.light
  unfold listLoss
  cap_bound
  rw [max_def]
  split <;> linarith [h.size]

theorem Large.poly (h : Large N q C) : 10^7*q ≤ exp q := by
  have := h.q_cap
  cap_bound
  linarith [h.size]

theorem Large.big (h : Large N q C) : 10^7*q < Real.log N :=
  h.poly.trans_lt ((exp_le_exp.mpr (by linarith [h.ge] : q ≤ 8*q)).trans_lt h.scale)

theorem Large.discard (h : Large N q C) (hd : Cap d (Real.log N - 49*q)) :
    Cap (discarded N d C q) (2*Real.log N - 16*q) := by
  have h₁ := h.num
  have h₂ := h.const
  have h₃ := h.list_count
  have h₄ := h.list_loss hd
  unfold discarded budget
  rw [middle,Real.log_exp,h.log]
  cap_bound
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]

theorem Large.discard_small (h : Large N q C) (hd : Cap d (Real.log N - 49*q)) :
    100*discarded N d C q ≤ (N:ℝ)^2 := by
  have hh := h.discard hd
  rw [h.card,← Real.exp_nat_mul]
  cap_bound
  linarith [h.size]

theorem Large.start (h : Large P.card q C) (hC : SparseCount C)
    (a : Coordinate P) :
    Budget P a.val (middle q) (exp (3000*q)) (discarded P.card (distinctDistances P) C q) := by
  have hc := h.const.nonneg
  have ht : 1 ≤ exp (3000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hh : exp (-100*q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.ge])
  exact Coordinate.to_budget (a.listed hC hc h.pos h.middle_ge h.Hδ (exp_pos _)
    (exp_pos _) hh) hC hc h.middle_ge ht h.pos

end Erdos89.Scale

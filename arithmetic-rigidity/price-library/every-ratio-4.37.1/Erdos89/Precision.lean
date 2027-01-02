module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).
-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.SideScale

@[expose] public section

/-!
# Uniform precision range for slope estimates
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}



def Range (q y : ℝ) := firstLevel q ≤ y ∧ y ≤ exp q

theorem prec_pos (y : ℝ) : 1 ≤ precision y :=
  Nat.ceil_pos.mpr (exp_pos _)

theorem prec_low (y : ℝ) : exp (300*y) ≤ precision y := Nat.le_ceil _

theorem prec_high (hy : 1 ≤ y) : Cap (precision y) (301*y) :=
  ((Cap.unit _).ceil (show 0 ≤ 300*y by linarith)).mono (by linarith)

theorem Large.prec_size (h : Large N q C) (hy : Range q y) :
    4*precision y ≤ side q := by
  have hv := large_level h.size hy.1
  have hs := prec_high (show 1 ≤ y by linarith [h.ge])
  have h₁ : 4*(precision y:ℝ) ≤ exp (exp (3*q)) := by
    have h₂ := exp_step h.size 1
    have ht := exp_le_exp.mpr (show (1+1)*q ≤ 3*q by linarith [h.ge])
    rw [one_mul] at h₂
    cap_bound
    linarith [hy.2,Real.add_one_le_exp q,h.ge]
  exact_mod_cast (h₁.trans (Nat.le_ceil _))

theorem Large.prec_dispersion (h : Large N q C) (hy : Range q y) :
    361*exp (10*doubling q)*exp (3000*q)^16 ≤ exp (-120*y)^2 * precision y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prec_low y)
    (show 0 ≤ exp (-120*y)^2 by positivity))
  rw [← Real.exp_natCast_mul _ (-120*y),← Real.exp_add]
  cap_bound
  linarith [large_level h.size hy.1,h.k_small,h.ge]

theorem Large.prec_parents (h : Large N q C) (hy : Range q y) :
    100352*exp (3000*q)^8 ≤ exp (-120*y)*middle q*density q := by
  have hh : 10000*exp (5*q) < exp (6*q) := by
    convert exp_step h.size 5 using 1
    norm_num
  have h₁ := exp_le_exp.mpr (show 6*q ≤ 8*q by linarith [h.ge])
  have h₂ := exp_le_exp.mpr (show q ≤ 5*q by linarith [h.ge])
  unfold middle density
  rw [← Real.exp_add,← Real.exp_add]
  cap_bound
  linarith [h.poly,h.ge,hy.2]

theorem Large.prec_loss (h : Large N q C) (hy : Range q y) :
    50000*exp (-120*y) ≤ 1 ∧ 3200000*exp (-120*y)*C*L N ≤ exp (-100*y) := by
  have hc := h.const
  have hv := large_level h.size hy.1
  constructor
  · rw [← Real.exp_zero]
    cap_bound
    linarith [h.ge]
  rw [h.log]
  cap_bound
  linarith [h.ge]

def baseError (P : Finset ℂ) (q C : ℝ) :=
  discarded P.card (distinctDistances P) C q

theorem Large.slopes (h : Large P.card q C) (hp : ratio P ≤ exp q)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ s E, Extraction P a.val (density q) (baseError P q C) (exp (3000*q)) s E ∧
      ∀ y, Range q y → SlopeBound a E (middle q) (precision y) (exp (-100*y)) := by
  have h₁ : 0 < density q := exp_pos _
  have h₂ : density q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [exp_pos (5*q)])
  have ht : 1 ≤ exp (3000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hs : 1 ≤ side q := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨s,E,he,hh⟩ := (h.start hC a).slopes (M:=side q) hC h.const.nonneg h.middle_ge
    h.pos h₁ h₂ h.density_pos ht h.grid_size (h.discard_small (h.distances hp))
    h.k_big h.k_pos hs h.long
  refine ⟨s,E,he,?_⟩
  intro y hy
  have hv := h.prec_loss hy
  exact (hh _ (prec_pos y) (h.prec_size hy) _ (exp_pos _) hv.1
    (h.prec_dispersion hy) (h.prec_parents hy)).mono Subset.rfl hv.2

end Erdos89.Scale

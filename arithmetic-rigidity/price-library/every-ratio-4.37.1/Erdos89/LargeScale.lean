module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.Cap
public import Erdos89.Disk
public import Erdos89.DegreeReduction

@[expose] public section

/-!
# Parameters in the affine-coordinate estimate

Write q = W/100. The large threshold below is immaterial. All grid,
rounding, and incidence constants have been fixed in the finite lemmas.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}



def middle (q : ℝ) := exp (exp (8*q))
def density (q : ℝ) := exp (-exp (5*q))
def side (q : ℝ) := ⌈exp (exp (3*q))⌉₊
def doubling (q : ℝ) := ⌈300000*q⌉₊
def precision (y : ℝ) := ⌈exp (300*y)⌉₊
def firstLevel (q : ℝ) := (100*q)^3

structure Large (N : ℕ) (q : ℝ) (C : ℝ) : Prop where
  pos : 0 < N
  size : 10^15 ≤ q
  log : L N = exp (100*q)
  scale : exp (8*q) < Real.log N
  const : Cap C q

open Filter

theorem eventually_large (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Large N (W N / 100) C := by
  have ht := tendsto_W.atTop_div_const (by norm_num : (0:ℝ) < 100)
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (10^15)),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)] with N hn hq hc'
  let q := W N/100
  have he : L N = exp (100*q) := by
    rw [show 100*q = W N by unfold q;ring,W,exp_log (L_pos (by omega))]
  refine ⟨by omega,hq,he,?_,hc,hc'⟩
  have h₁ := L_le_log hn
  rw [he] at h₁
  have h₂ : 2 * exp (8*q) < exp (100*q) := by
    cap_bound
    change 10^15 ≤ q at hq
    linarith
  change exp (8*q) < _
  linarith

theorem Large.ge (h : Large N q C) : 1 ≤ q := by linarith [h.size]
theorem Large.posq (h : Large N q C) : 0 < q := by linarith [h.ge]

theorem Large.num (h : Large N q C) : Cap N (Real.log N) :=
  ⟨Nat.cast_nonneg _,(exp_log (Nat.cast_pos.mpr h.pos)).symm.le⟩

theorem Large.card (h : Large N q C) : (N:ℝ) = exp (Real.log N) := h.num.le.antisymm
    (exp_log (Nat.cast_pos.mpr h.pos)).le

theorem Large.distances (h : Large P.card q C) (hp : ratio P ≤ exp q) :
    Cap (distinctDistances P) (Real.log P.card - 49*q) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [exp_sub,← h.card]
  have ht := (ratio_le_iff h.pos (exp q)).mp hp
  rw [h.log,← Real.exp_half,show 100*q/2 = 50*q by ring] at ht
  have he : exp (50*q) = exp (49*q) * exp q := by rw [← Real.exp_add]; ring_nf
  rw [he, mul_comm (exp q), mul_div_mul_right _ _ (exp_pos q).ne'] at ht
  exact ht

theorem Large.middle_ge (h : Large N q C) : 2 ≤ middle q := by
  unfold middle
  linarith [Real.add_one_le_exp (8*q),Real.add_one_le_exp (exp (8*q)),h.ge]

theorem Large.Hδ (h : Large N q C) : 1/middle q ≤ exp (-200*q)^2 := by
  unfold middle
  rw [← Real.exp_nat_mul]
  cap_bound
  have ht := Real.add_one_le_exp (4*q)
  have he : exp (8*q) = exp (4*q) * exp (4*q) := by rw [← Real.exp_add]; ring_nf
  nlinarith [h.size]

theorem Large.q_cap (h : Large N q C) : Cap q (q/128) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/128 = q/256 + q/256 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/256)
  nlinarith [h.size]

theorem Large.first (h : Large N q C) : firstLevel q ≤ exp q := by
  have := h.q_cap
  unfold firstLevel
  cap_bound
  linarith [h.size]

theorem large_level (hq : 10^15 ≤ q) (hy : firstLevel q ≤ y) :
    10^12*q ≤ y := by
  unfold firstLevel at hy
  have h₁ : (10:ℝ)^15 ≤ q^2 := by nlinarith
  have h₂ : 0 ≤ q := by linarith
  linarith [mul_le_mul_of_nonneg_right h₁ h₂]

theorem exp_step (hq : 10^15 ≤ q) (x : ℝ) :
    10000 * exp (x*q) < exp ((x+1)*q) := by
  cap_bound
  linarith

end Erdos89.Scale

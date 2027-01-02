module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.RegularGrid

@[expose] public section

/-!
# Intermediate exponential scales

There is ample room between the log-log scale q and exp q. The function
level q j is multiplicative under addition of the indices.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

def level (q j : ℝ) := exp (j*q/10000)
def mesh (q : ℝ) := exp (level q 22)
def growth (q : ℝ) := exp (level q 5)
def actionBound (q : ℝ) := exp (level q 16)
def detection (q : ℝ) := exp (level q 14)
def expense (q : ℝ) (P : Finset ℂ) := exp (-16*q)*P.card^2
def toll (P : Finset ℂ) := (P.card:ℝ)^3
def Limit (P : Finset ℂ) (q v : ℝ) := v ≤ exp (26*q) * toll P

theorem level_pos (q j : ℝ) : 0 < level q j := exp_pos _

theorem level_add (q i j : ℝ) : level q (i+j) = level q i * level q j := by
  unfold level;rw [← exp_add];ring_nf

variable {j k : ℝ}

theorem Large.very_small (h : Large N q C) : Cap q (q/1000000) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/1000000 = q/2000000 + q/2000000 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/2000000)
  nlinarith [h.size]

theorem Large.next (h : Large N q C) (j : ℝ) :
    10^12 * level q j ≤ level q (j+1) := by
  unfold level
  cap_bound
  linarith [h.size]

theorem Large.level_mono (h : Large N q C) (hj : j ≤ k) : level q j ≤ level q k :=
  Real.exp_le_exp.mpr (by gcongr; exact h.posq.le)

theorem Large.level_ge (h : Large N q C) (hj : 1 ≤ j) : 10^12 * q ≤ level q j := by
  apply le_trans _ (h.level_mono hj)
  have := h.very_small
  unfold level
  cap_bound;linarith [h.size]

theorem Large.step (h : Large N q C) (hj : j+1 ≤ k) :
    10^12*level q j ≤ level q k := (h.next j).trans (h.level_mono hj)

theorem Large.level_range (h : Large N q C) (hj : 1 ≤ j) (hk : j ≤ 10000) :
    Range q (level q j) := by
  have hq := h.very_small
  constructor
  · unfold firstLevel level
    cap_bound
    linarith [h.ge,h.size,mul_le_mul_of_nonneg_right hj h.posq.le]
  unfold level
  rw [exp_le_exp];linarith [mul_le_mul_of_nonneg_right hk h.posq.le]

theorem Large.first_small (h : Large N q C) : 10000*firstLevel q ≤ level q 1 := by
  have hq := h.very_small
  unfold firstLevel level
  cap_bound;linarith [h.size]

theorem Large.growth_ge (h : Large N q C) : factor q ≤ growth q := by
  unfold growth factor
  rw [exp_le_exp]
  linarith [h.ge,h.level_ge (show (1:ℝ) ≤ 5 by norm_num)]

theorem Large.two_factor (h : Large N q C) : 2 ≤ factor q := by
  unfold factor
  cap_bound;linarith [h.size]

theorem Large.supply_small (h : Large P.card q C) (hp : ratio P ≤ exp q)
    (hv : Limit P q v) (hv' : Limit P q v') :
    (P.card:ℝ) + 2*expense q P + Real.sqrt ((distinctDistances P:ℝ)*(2*v+v')) ≤
      exp (-11*q)*P.card^2 := by
  have hd := h.distances hp
  have hn := h.num
  have hh : 2*v+v' ≤ 2*(exp (26*q)*toll P) + exp (26*q)*toll P :=
    add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hv'
  apply le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))))
  unfold expense toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  cap_bound
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]


theorem Supply.small (h : Supply S G (expense q P) v) (hr : Regime P q C)
    (hs : S ⊆ P) (hv : Limit P q v) (hv' : Limit P q v')
    {A : Finset Segment} (ha : A ⊆ S ×ˢ S)
    (hh : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ A ∧ z.2 ∈ A ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    (A.card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  have hn : 0 ≤ v := by
    obtain ⟨E,_,ht⟩ := h
    simpa using ht ∅ (empty_subset _) (by simp)
  apply (h.test hs ha hh).trans
  apply le_trans _ (hr.supply_small hr.ratio_le hv hv')
  have : 0 ≤ expense q P := by unfold expense;positivity
  gcongr <;> linarith

theorem Large.limit_toll (h : Large P.card q C) : Limit P q (toll P) := by
  apply le_mul_of_one_le_left (by unfold toll;positivity)
  apply Real.one_le_exp_iff.mpr
  linarith [h.ge]

end Erdos89.Scale

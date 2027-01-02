module

public import Erdos89.UniformCost

@[expose] public section

/-!
# Number of cells, slope bounds and mesh sizes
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

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

def Size (q : ℝ) (ι : Type*) [Fintype ι] := Cap (Fintype.card ι) (q/10000)

theorem Size.sub (h : Size q ι) (I : Finset ι) : Cap I.card (q/10000) :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_univ I)).trans (Cap.le h)⟩

theorem Size.dim (h : Size q ι) : (Fintype.card ι:ℝ) ≤ level q 1 := by
  simpa [level] using Cap.le h

theorem Size.pow (h : Size q ι) (hl : Large N q C) (I : Finset ι)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap (x^I.card) (level q 2) := by
  have hn := h.sub I
  apply ((Cap.small hx hx').pow I.card).mono
  unfold level
  cap_bound
  linarith [hl.size]

theorem Size.power (h : Size q ι) (_hl : Large N q C) (I : Finset ι) (j : ℝ) :
    Cap (exp (level q j)^I.card) (level q (j+1)) := by
  have hn := h.sub I
  apply ((Cap.unit _).pow I.card).mono
  unfold level
  cap_bound
  linarith

theorem Large.frame_error (h : Large N q C) (hs : Size q ι) (I : Finset ι) :
    Fintype.card ι * (3^I.card * actionBound q) * (2*exp (level q 1)) ≤ mesh q := by
  have hm := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold Size at hs
  unfold actionBound mesh
  cap_bound
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.level_mono (show (1:ℝ) ≤ 2 by norm_num),h.level_mono (show (2:ℝ) ≤ 16 by norm_num),
    h.step (show (16:ℝ)+1 ≤ 22 by norm_num)]

theorem Large.frame_radius (h : Large N q C) :
    2*(2*exp (level q 1))+4 ≤ exp (level q (3/2)) := by
  cap_bound;rw [max_def]
  have ht : 1000*level q 1 ≤ level q (3/2) := by
    unfold level;cap_bound;linarith [h.size]
  split <;> linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]

theorem Size.grid_count (h : Size q ι) (hl : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    Cap (gridCount (ι × Bool) ⌈exp (level q j)⌉₊) (level q (j+3/2)) := by
  have ha := (Cap.unit (level q j)).ceil (level_pos _ _).le
  have hb : Cap (2*(⌈exp (level q j)⌉₊:ℝ)+1) (2*level q j) := by
    cap_bound
    rw [max_def]
    split <;> linarith [hl.size,hl.level_ge hj]
  rw [gridCount,Fintype.card_prod,Fintype.card_bool]
  apply (hb.pow _).mono
  push_cast
  unfold level Size at *
  cap_bound
  linarith [hl.size]

theorem Frame.count (hf : Frame a S I G B (mesh q) w)
    (h : Large N q C) (hs : Size q ι) :
    Cap ((complexAxes ι).data S (samples a w) (samples a w)).rows.card (level q (24+3/2)) := by
  have hh := hs.grid_count h (show (1:ℝ) ≤ 24 by norm_num)
  refine ⟨Nat.cast_nonneg _,le_trans (grid_card ?_) hh.le⟩
  intro t ht s hs' j
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs'
  apply le_trans ((complexAxes ι).gap _ _ j)
  apply le_trans _ (Nat.le_ceil _)
  have hu : ‖samples a w x - samples a w y‖ ≤ (mesh q)^I.card :=
    (pi_norm_le_iff_of_nonneg (by unfold mesh; positivity)).mpr
      fun k => (le_osc a (w k) hx hy).trans (hf.size k)
  apply (add_le_add hu le_rfl).trans
  have he : Cap ((mesh q)^I.card) (level q 23) := by
    convert hs.power h I 22 using 1
    all_goals norm_num [mesh]
  cap_bound
  rw [max_eq_left (level_pos _ _).le]
  linarith [h.level_ge (show (1:ℝ) ≤ 23 by norm_num),h.step (show (23:ℝ)+1 ≤ 24 by norm_num),h.size]

end Erdos89.Scale

module

public import Erdos89.MeshTest

@[expose] public section

/-!
# Small error on differences with identical grid labels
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

def Accurate {α : Type*} [Sub α] (X : ℂ → α) (z : ℂ → ℂ) :=
  ∀ x y s t : ℂ, X x - X y = X s - X t → ‖(z x - z y) - (z s - z t)‖ ≤ 1

theorem cell_error {V κ : Type*} [NormedAddCommGroup V] (e : Axes V κ)
    {x y s t : V} (h : e.cell x - e.cell y = e.cell s - e.cell t) :
    ‖(x-y) - (s-t)‖ ≤ 4 := by
  apply le_trans (e.norm _ 2 (by norm_num) ?_) (by norm_num)
  intro j
  have hj := congrFun h j
  simp only [Pi.sub_apply,Axes.cell] at hj
  have ht := congrArg (fun m : ℤ => (m:ℝ)) hj
  push_cast at ht
  simp only [map_sub,abs_le]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord j y),Int.floor_le (e.coord j y),
    Int.lt_floor_add_one (e.coord j x),Int.floor_le (e.coord j x),
    Int.lt_floor_add_one (e.coord j s),Int.floor_le (e.coord j s),
    Int.lt_floor_add_one (e.coord j t),Int.floor_le (e.coord j t)]

theorem Frame.accurate (hf : Frame a S I G B (mesh q) w) (h : Large N q C)
    (hs : Size q ι) (hb : b ∈ rows I) (hu : osc a S b ≤ exp (level q 20)) :
    Accurate (labelsOf a w) (along a b) := by
  obtain ⟨c,_,hc,he⟩ := hf.expand _ hb
  have ht : Fintype.card ι * ‖c‖ * 4 ≤ 1 := by
    have ht : Fintype.card ι * (3^I.card * osc a S b) * 4 ≤ mesh q := by
      have h₁ := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
      have h₂ : Cap (osc a S b) (level q 20) := ⟨osc_nonneg ..,hu⟩
      unfold Size at hs
      unfold mesh
      cap_bound
      linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
        h.level_mono (show (2:ℝ) ≤ 20 by norm_num),h.step (show (20:ℝ)+1 ≤ 22 by norm_num)]
    apply le_of_mul_le_mul_left _ (show 0 < mesh q from exp_pos _)
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _),ht]
  intro x y s t hx
  have hm : ‖(samples a w x-samples a w y)-(samples a w s-samples a w t)‖ ≤ 4 :=
    cell_error (complexAxes ι) hx
  unfold Describes at hc
  simp only [hc,← dotProduct_sub]
  exact (dot_norm ..).trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ht)

end Erdos89.Scale

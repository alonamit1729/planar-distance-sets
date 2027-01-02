module

public import Erdos89.Spread
public import Erdos89.Partition

@[expose] public section

/-!
# A partition detecting a prescribed slope

A part records the target parent and the rounded translation that
would realize a prescribed slope. The first coordinate limits the
variation of this translation at a nearby motion.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}


abbrev Tag := Label × Label

def output (z : ℂ → ℂ) (u : ℂ) (y : ℂ) := z y / u

def res (z : ℂ → ℂ) (u : ℂ) (p : Segment) := output z u p.2 - z p.1

def tag (z : ℂ → ℂ) (u : ℂ) (n : ℕ) (p : Segment) : Tag :=
  (grid (output z u) p.2,Axes.plane.cell ((8*(n:ℂ)) * res z u p))

def Close (a : Coordinate P) (u : ℂ) (n : ℕ) (g : Motion) : Prop :=
  32*(n:ℝ)*‖a.slope g/u - 1‖ ≤ 1

theorem tag_sep (h : tag z u n p = tag z u n q) (he : p.2 = q.2) :
    (n:ℝ)*dist (z p.1) (z q.1) ≤ 1/4 := by
  have hi : Axes.plane.cell ((8*(n:ℂ)) * res z u p) =
      Axes.plane.cell ((8*(n:ℂ)) * res z u q) := congrArg Prod.snd h
  have hh := Axes.plane.near hi
  rw [← mul_sub,res,res,he,sub_sub_sub_cancel_left,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_ofNat,← dist_eq_norm,dist_comm] at hh
  linarith

theorem out_rel (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g) (a : Coordinate P) (u : ℂ) :
    output a.val u p.2 - output a.val u q.2 = (a.slope g / u) * (a.val p.1 - a.val q.1) := by
  have hs : matchesOf (E ×ˢ E) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product he he)
  rw [output,output,← sub_div,a.rel _ _ (hs hp) _ (hs hq),div_mul_eq_mul_div]

theorem Close.norms (h : Close a u n g) (hn : 1 ≤ n) :
    1/2 ≤ ‖a.slope g/u‖ ∧ ‖a.slope g/u‖ ≤ 2 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold Close at h
  have hs : ‖a.slope g/u-1‖ ≤ 1/2 := by nlinarith [norm_nonneg (a.slope g/u-1)]
  have h₁ := abs_le.mp ((abs_norm_sub_norm_le (a.slope g/u) 1).trans hs)
  rw [norm_one] at h₁
  constructor <;> linarith

theorem Close.targets (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g)
    (hs : grid a.val p.1 = grid a.val q.1) :
    ‖output a.val u p.2 - output a.val u q.2‖ ≤ 4 := by
  have ht := Axes.plane.near (x:=a.val p.1) (y:=a.val q.1) hs
  rw [out_rel he hp hq,norm_mul]
  exact (mul_le_mul (h.norms hn).2 ht (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem Close.residual (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g)
    (ht : grid (output a.val u) p.2 = grid (output a.val u) q.2) :
    ‖(8*(n:ℂ)) * res a.val u p - (8*(n:ℂ)) * res a.val u q‖ ≤ 1 := by
  have hs := Axes.plane.near (x:=output a.val u p.2) (y:=output a.val u q.2) ht
  rw [out_rel he hp hq,norm_mul] at hs
  have h₁ : ‖a.val p.1 - a.val q.1‖ ≤ 4 := by
    nlinarith [(h.norms hn).1,norm_nonneg (a.val p.1 - a.val q.1)]
  have h₂ : res a.val u p - res a.val u q =
      (a.slope g/u - 1) * (a.val p.1-a.val q.1) := by
    rw [res,res,sub_sub_sub_comm,out_rel he hp hq,sub_mul,one_mul]
  rw [← mul_sub,h₂,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
  unfold Close at h
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (n:ℝ)*‖a.slope g/u - 1‖ by positivity)]

end Erdos89.Scale

module

public import Erdos89.SlopeClasses

@[expose] public section

/-!
# Relative disks in the punctured complex plane
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {v t : ℂ}

def Approx (n : ℕ) (u t : ℂ) := u ≠ 0 ∧ 1024*(n:ℝ)*‖t-u‖ ≤ ‖u‖

def stretch (n : ℕ) (i : ℤ) (u : ℂ) := (256*(n:ℂ)) * scaledSlope u i

def chart (n : ℕ) (u : ℂ) : ℤ × Label :=
  (bin ‖u‖,Axes.plane.cell (stretch n (bin ‖u‖) u))

theorem chart_dist (n : ℕ) (i : ℤ) (u v : ℂ) :
    ‖stretch n i v - stretch n i u‖ = 256*(n:ℝ)*‖v-u‖/exp i := by
  rw [stretch,stretch,← mul_sub,scaledSlope,scaledSlope,← sub_div,norm_mul,norm_mul,
    Complex.norm_natCast,Complex.norm_ofNat,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_div_assoc]

theorem Approx.level (h : Approx n u t) (hn : 1 ≤ n) :
    |bin ‖u‖ - bin ‖t‖| ≤ 9 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h.1
  have hb : 2 * ‖t-u‖ ≤ ‖u‖ := by nlinarith [h.2,norm_nonneg (t-u)]
  have he := abs_le.mp (abs_norm_sub_norm_le t u)
  exact bin_near hu (by linarith) (by linarith) (by linarith)

theorem level_bounds (hu : u ≠ 0) :
    exp (bin ‖u‖) ≤ ‖u‖ ∧ ‖u‖ ≤ 3*exp (bin ‖u‖) := by
  have h := scaled_bounds (norm_pos_iff.mpr hu) rfl
  rw [scaledSlope,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity)] at h
  exact h

theorem Approx.unit (h : Approx n u t) :
    ‖stretch n (bin ‖u‖) t - stretch n (bin ‖u‖) u‖ ≤ 1 := by
  rw [chart_dist,div_le_iff₀ (by positivity)]
  linarith [h.2,(level_bounds h.1).2,exp_pos (bin ‖u‖:ℝ)]

theorem Approx.close (h : Approx n u (a.slope g)) (hv : v ≠ 0)
    (he : chart n u = chart n v) : Close a v n g := by
  have hi : bin ‖u‖ = bin ‖v‖ := congrArg Prod.fst he
  have hx := Axes.plane.near (x:=stretch n (bin ‖u‖) u) (y:=stretch n (bin ‖v‖) v)
    (congrArg Prod.snd he)
  have hy := h.unit
  rw [hi] at hx hy
  have hh := (norm_sub_le_norm_sub_add_norm_sub (stretch n (bin ‖v‖) (a.slope g))
    (stretch n (bin ‖v‖) u) (stretch n (bin ‖v‖) v)).trans (add_le_add hy hx)
  rw [chart_dist,div_le_iff₀ (by positivity)] at hh
  unfold Close
  rw [div_sub_one hv,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hv)]
  linarith [(level_bounds hv).1,norm_nonneg v]

theorem chart_count {I : Finset (ℤ × Label)} (hn : 1 ≤ n)
    (h : ∀ c ∈ I, ∃ u, Approx n u t ∧ chart n u = c) :
    I.card ≤ 2299 := by
  let J := Icc (bin ‖t‖-9) (bin ‖t‖+9)
  have hj : ∀ c ∈ I, c.1 ∈ J := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := h c hc
    have hh := abs_le.mp (hu.level hn)
    change bin ‖u‖ ∈ Icc _ _
    exact mem_Icc.mpr (by omega)
  have he (i) : (((I.filter fun c => c.1 = i).card):ℝ) ≤ 121 := by
    let S := I.filter fun c => c.1 = i
    have hs : Set.InjOn Prod.snd (S:Set (ℤ × Label)) :=
      fun _ hx _ hy eq => Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    rw [← card_image_iff.mpr hs]
    apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
    apply grid_card
    intro a ha b hb j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := h x (mem_filter.mp hx).1
    obtain ⟨v,hv,rfl⟩ := h y (mem_filter.mp hy).1
    have h₁ : bin ‖u‖ = i := (mem_filter.mp hx).2
    have h₂ : bin ‖v‖ = i := (mem_filter.mp hy).2
    have hu' := hu.unit
    have hv' := hv.unit
    rw [h₁,norm_sub_rev] at hu'
    rw [h₂] at hv'
    have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu' hv')
    simp only [chart,h₁,h₂]
    apply (Axes.plane.gap _ _ j).trans
    push_cast
    linarith
  have hc := fibers hj (fun i _ => he i)
  rw [show J.card = 19 by unfold J;rw [Int.card_Icc];omega] at hc
  norm_num at hc
  exact_mod_cast hc

end Erdos89.Scale

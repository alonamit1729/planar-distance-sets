module

public import Erdos89.ScaleLists
public import Erdos89.OppositeGrid

@[expose] public section

/-!
# Gridding a single affine coordinate

A logarithmic bin for the slope norm specifies the target grid up
to bounded distortion. Reversing the targets leaves this bin fixed.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {a : Coordinate P} {U : Finset ℂ} {s : ℝ} {g : Motion} {i : ℤ}

def scaleBy (s : ℝ) (z : ℂ → ℂ) := fun x => (s:ℂ) * z x

def grid (z : ℂ → ℂ) : ℂ → Bool → ℤ := Axes.plane.cell ∘ z

def target (z : ℂ → ℂ) (s : ℝ) (i : ℤ) := scaleBy (s / exp i) z

def scaledSlope (u : ℂ) (i : ℤ) := u / (exp (i:ℝ):ℂ)

def times (u : ℂ) : ℂ →+ ℂ := AddMonoidHom.mk' (u * ·) (mul_add u)

theorem scaled_bounds {u : ℂ} (hu : 0 < ‖u‖) (hi : bin ‖u‖ = i) :
    1 ≤ ‖scaledSlope u i‖ ∧ ‖scaledSlope u i‖ ≤ 3 := by
  rw [scaledSlope,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  subst i
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  constructor
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (exp_le_exp.mpr (Int.floor_le (log ‖u‖))).trans_eq (exp_log hu)
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [← Real.exp_add]
  exact (exp_log hu).symm.le.trans (exp_le_exp.mpr (Int.lt_floor_add_one _).le)

theorem Coordinate.acts (a : Coordinate P) (hu : U ⊆ P) (s : ℝ)
    (hp : 0 < ‖a.slope g‖) (hi : bin ‖a.slope g‖ = i) :
    Axes.Acts U (scaleBy s a.val) (target a.val s i) g (times (scaledSlope (a.slope g) i)) 4 := by
  obtain ⟨h₁,h₂⟩ := scaled_bounds hp hi
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro x
    change ‖scaledSlope (a.slope g) i * x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro x
    change _ ≤ 4 * ‖scaledSlope (a.slope g) i * x‖
    rw [norm_mul]
    nlinarith [norm_nonneg x]
  have hm : matchesOf (U ×ˢ U) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hu hu)
  intro x hx y hy
  change ((s / exp (i:ℝ):ℝ):ℂ) * a.val x.2 - ((s / exp (i:ℝ):ℝ):ℂ) * a.val y.2 =
    (a.slope g / (exp (i:ℝ):ℂ)) * ((s:ℂ) * a.val x.1 - s * a.val y.1)
  rw [Complex.ofReal_div,← mul_sub,a.rel _ _ (hm hx) _ (hm hy)]
  ring

theorem Coordinate.opposite_acts (a : Coordinate P) (hu : U ⊆ P) (s : ℝ)
    {x : Comparison} (hx : x ∈ all P) (hi : bin ‖a.slope (ofPair x)‖ = i) :
    Axes.Acts U (scaleBy s a.val) (target a.val s i) (ofPair (opposite x))
      (-(times (scaledSlope (a.slope (ofPair x)) i))) 4 := by
  have he : times (scaledSlope (a.slope (ofPair (opposite x))) i) =
      -times (scaledSlope (a.slope (ofPair x)) i) := by
    rw [a.neg hx]
    ext w
    change (-a.slope (ofPair x) / (exp (i:ℝ):ℂ)) * w =
      -(a.slope (ofPair x) / (exp (i:ℝ):ℂ) * w)
    rw [neg_div,neg_mul]
  rw [← he]
  exact a.acts hu s (a.nonzero (opposite_mem hx)) (by rw [a.neg hx,norm_neg,hi])

def indices (J : Finset ℤ) := J - J + Icc (-2) 2

theorem Coordinate.index_mem {J : Finset ℤ} {x : Comparison} (hx : x ∈ all P)
    (h₁ : bin (length a.val x.1) ∈ J) (h₂ : bin (length a.val x.2) ∈ J) :
    bin ‖a.slope (ofPair x)‖ ∈ indices J := by
  have ht := bin_mul (a.nonzero hx) (a.positive (mem_comparisons.mp hx).1)
  rw [← a.dist hx,abs_le] at ht
  refine mem_add.mpr ⟨_,sub_mem_sub h₂ h₁,bin ‖a.slope (ofPair x)‖ -
    (bin (length a.val x.2) - bin (length a.val x.1)),mem_Icc.mpr ?_,add_sub_cancel ..⟩
  omega

end Erdos89.Scale

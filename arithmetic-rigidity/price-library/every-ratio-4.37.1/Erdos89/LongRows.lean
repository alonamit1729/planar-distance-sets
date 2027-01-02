module

public import Erdos89.WordCost

@[expose] public section

/-!
# Long differences determine the next multiplier up to a small relative error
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

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

theorem close_ratios {x x' y y' z₁ z₂ : ℂ} {D H u L n : ℝ}
    (hl : 0 < L) (hL : L ≤ ‖x‖) (hn : 0 ≤ n)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ u) (hy : ‖y-y'‖ ≤ u)
    (h₃ : ‖z₂‖ ≤ H) (h₄ : 1 ≤ ‖z₂‖*H)
    (hk : n*H*(D+u+D+H*u) ≤ L) :
    n * ‖z₁/z₂ - 1‖ ≤ 1 := by
  have hp : 0 < ‖z₂‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he
    rw [← he,zero_mul] at h₄
    norm_num at h₄
  have hh : 0 ≤ H := hp.le.trans h₃
  have hd : ‖z₁-z₂‖*‖x‖ ≤ D+u+D+H*u := by
    rw [← norm_mul,show (z₁-z₂)*x = ((z₁*x-y)+(y-y')) + (y'-z₂*x') - z₂*(x-x') by ring]
    rw [norm_sub_rev] at h₁
    apply norm_sub_le_of_le (by exact (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add h₁ hy)) h₂))
    rw [norm_mul]
    exact mul_le_mul h₃ hx (norm_nonneg _) hh
  have ht := (mul_le_mul_of_nonneg_left hd (mul_nonneg hn hh)).trans (hk.trans hL)
  have hu : n * ‖z₁-z₂‖ * H ≤ 1 := by
    apply le_of_mul_le_mul_right _ (hl.trans_le hL)
    linarith only [ht]
  rw [div_sub_one (norm_ne_zero_iff.mp hp.ne'),norm_div,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  apply le_of_mul_le_mul_right (hu.trans h₄)
  linarith

theorem Large.compare_scale (h : Large N q C) (hy : Range q y) (ht : level q 1 ≤ y) (hd : 1 ≤ D) :
    32*(precision y:ℝ)*exp (level q 1) *
      (D+2*exp y+D+exp (level q 1)*(2*exp y)) ≤ exp (1000*y)*D := by
  · have hu : 1 ≤ y := by linarith [h.size,large_level h.size hy.1]
    have he := prec_high hu
    let R := exp (level q 1)
    have h₀ : 32*(precision y:ℝ)*R*(1+2*exp y+1+R*(2*exp y)) ≤ exp (1000*y) := by
      unfold R
      cap_bound
      simp only [max_def]
      split_ifs <;> linarith [h.size,large_level h.size hy.1]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (by linarith))
    rw [mul_assoc (32*_ * R),add_mul,add_mul,add_mul,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (add_le_add (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) hd)) le_rfl)
      (le_mul_of_one_le_right (by positivity) hd)

def gapFactor (q : ℝ) := exp (1000*level q 10)

theorem long_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : gapFactor q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 10)) (hy : ‖y-y'‖ ≤ 2*exp (level q 10))
    (h₃ : Band q z₂) :
    32*(precision (level q 10):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)

end Erdos89.Scale

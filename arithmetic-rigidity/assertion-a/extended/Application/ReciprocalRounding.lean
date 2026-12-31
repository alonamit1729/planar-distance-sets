module

public import Application.ReciprocalReal
public import Application.ReciprocalGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Rounding the multipliers for the contracting difference

The gap between two original complex embedding values can be used
before replacing a nearly real reciprocal pair by real coordinates.
The rounding estimate also works for nearly compact multipliers.
-/

@[expose] public section

open Real

namespace PriceEntropy

/-- The scalar tolerances used in §8.5 survive simultaneous perturbations.
Here H is H₀, G is C₁mH₀, and R is Q₀. -/
theorem rounded_gap {k : Type*} [NormedAddCommGroup k] {a b a' b' : k} {G H R : ℝ}
    (hG : 2 * H ≤ G) (hR : 2 * (G + 3) ≤ R)
    (ha : ‖a - a'‖ ≤ exp (-R/2)) (hb : ‖b - b'‖ ≤ exp (-R/2))
    (hl : exp (-G) ≤ ‖a - b‖) (hu : ‖a - b‖ ≤ 2 * exp (-(2 * H))) :
    exp (-G) / 2 ≤ ‖a' - b'‖ ∧ ‖a' - b'‖ ≤ 3 * exp (-(2 * H)) := by
  have herr : 4 * exp (-R/2) ≤ exp (-G) := by
    have h : log 4 + -R/2 ≤ -G := by
      linarith only [hR,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    simpa only [exp_add,exp_log (by norm_num : (0:ℝ) < 4)] using exp_le_exp.mpr h
  have hh : exp (-G) ≤ exp (-(2 * H)) := exp_le_exp.mpr (neg_le_neg hG)
  have h := dist_dist_dist_le a b a' b'
  rw [Real.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,abs_le] at h
  constructor
  · linarith only [ha,hb,h.2,herr,hl]
  · linarith only [ha,hb,h.1,herr,hu,hh,exp_pos (-G)]

namespace Reciprocal

private theorem round_to_real {a b : ℂ} {s t G H R : ℝ}
    (hG : 2 * H ≤ G) (hR : 2 * (G + 3) ≤ R)
    (ha : ‖a - (s : ℂ)‖ ≤ exp (-R/2)) (hb : ‖b - (t : ℂ)‖ ≤ exp (-R/2))
    (hl : exp (-G) ≤ ‖a - b‖) (hu : ‖a - b‖ ≤ 2 * exp (-(2 * H))) :
    exp (-G) / 2 ≤ ‖s - t‖ ∧ ‖s - t‖ ≤ 3 * exp (-(2 * H)) := by
  simpa only [← Complex.ofReal_sub, Complex.norm_real] using rounded_gap hG hR ha hb hl hu

variable {Y γ : Type} {C W R : ℝ}

/-- A sufficient bound for the real reciprocal chart in terms of the
modulus and the imaginary part of the original scalar. -/
theorem near_real_bound {z : ℂ}
    (hC : 0 ≤ C) (hW : 4 * (C + 1) ≤ W) (hR : 4 * (C * W ^ 3) + 2 ≤ R)
    (hl : exp (-(C * W ^ 3)) ≤ ‖z‖) (hu : ‖z‖ ≤ exp (C * W ^ 3)) (hi : |z.im| ≤ exp (-R)) :
    z.re ≠ 0 ∧ ‖z.re‖ + ‖(z.re)⁻¹‖ ≤ exp (W ^ 4 / 2) := by
  have hw : 1 ≤ W := by linarith only [hC,hW]
  have h := near_real (by positivity) hR hl hu hi
  exact ⟨h.1, multiplier_bound h.1 (by linarith only [hC,hW]) hW
    (h.2.1.trans (by linarith only [one_le_pow₀ hw (n := 3)]))⟩

/-- A real point block attached to a family of nearly real complex multipliers.
The bounds here refer only to the original complex numbers. -/
noncomputable def nearBlock (x : Y → BlockCol ℝ) (z : γ → ℂ)
    (hC : 0 ≤ C) (hW : 4 * (C + 1) ≤ W) (hR : 4 * (C * W ^ 3) + 2 ≤ R)
    (hl : ∀ j, exp (-(C * W ^ 3)) ≤ ‖z j‖) (hu : ∀ j, ‖z j‖ ≤ exp (C * W ^ 3))
    (hi : ∀ j, |(z j).im| ≤ exp (-R)) : PointBlock ℝ Y γ W :=
  block x (fun j => (z j).re)
    (fun j => (near_real_bound hC hW hR (hl j) (hu j) (hi j)).1)
    (fun j => (near_real_bound hC hW hR (hl j) (hu j) (hi j)).2)

/-- Without any separation hypotheses on the rounded real values,
separation in both original complex embeddings suffices to control
the entire rounded comparison difference in §8.5. -/
theorem norm_nearBlock_sub (x : Y → BlockCol ℝ) (z : γ → ℂ)
    (hC : 0 ≤ C) (hW : 4 * (C + 1) ≤ W) (hR : 4 * (C * W ^ 3) + 2 ≤ R)
    (hl : ∀ j, exp (-(C * W ^ 3)) ≤ ‖z j‖) (hu : ∀ j, ‖z j‖ ≤ exp (C * W ^ 3))
    (hi : ∀ j, |(z j).im| ≤ exp (-R)) (j l : γ) {G H : ℝ}
    (hG : 2 * H ≤ G) (hQ : 2 * (G + 3) ≤ R)
    (h₁ : exp (-G) ≤ ‖z j - z l‖) (h₂ : ‖z j - z l‖ ≤ 2 * exp (-(2 * H)))
    (h₃ : exp (-G) ≤ ‖(z j)⁻¹ - (z l)⁻¹‖) (h₄ : ‖(z j)⁻¹ - (z l)⁻¹‖ ≤ 2 * exp (-(2 * H)))
    (v : BlockCol ℝ) :
    let p := nearBlock x z hC hW hR hl hu hi
    exp (-G) / 2 * ‖v‖ ≤ ‖p.comparisonMap j v - p.comparisonMap l v‖ ∧
    ‖p.comparisonMap j v - p.comparisonMap l v‖ ≤ 3 * exp (-(2 * H)) * ‖v‖ := by
  have hw : 1 ≤ W := by linarith only [hC,hW]
  have hB : 0 ≤ C * W ^ 3 := by positivity
  have hj := (near_real hB hR (hl j) (hu j) (hi j)).2.2
  have ht := (near_real hB hR (hl l) (hu l) (hi l)).2.2
  have hh : exp (-R) ≤ exp (-R/2) := exp_le_exp.mpr (by linarith only [hB,hR])
  have ha := round_to_real hG hQ (hj.1.trans hh) (ht.1.trans hh) h₁ h₂
  have hb := round_to_real hG hQ hj.2 ht.2 h₃ h₄
  exact norm_comparisonMap_block_sub x (fun i => (z i).re)
    (fun i => (near_real_bound hC hW hR (hl i) (hu i) (hi i)).1)
    (fun i => (near_real_bound hC hW hR (hl i) (hu i) (hi i)).2)
    j l (by positivity) ha.1 hb.1 ha.2 hb.2 v

end Reciprocal
end PriceEntropy


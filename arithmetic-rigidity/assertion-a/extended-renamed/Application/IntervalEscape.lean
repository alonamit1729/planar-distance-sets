module

public import Application.IntervalScales
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # From diameter control on one complex disk to real interval escape -/
public section
open Finset Real
namespace PriceEntropy

set_option maxHeartbeats 900000 in
/-- If a single disk of sufficient occupancy forces a small bulk
diameter, a macroscopic slab test rules out a cover by many much
narrower intervals. The scaled row is allowed an arbitrary translation. -/
theorem interval_escape_of_diameter {Y : Type*} [DecidableEq Y]
    (E : Finset Y) (f : Y → ℝ) (g : Y → ℂ) (b : ℂ) {n W : ℝ}
    (hn : 0 < n) (hE : 3*n ≤ 4*(E.card:ℝ))
    (hg : ∀ x ∈ E, g x = (exp (W^5000):ℂ) * (f x:ℂ) + b)
    (hslab : ∀ c : ℝ, ((E.filter fun x => |f x-c| ≤ exp (-(W^400))).card:ℝ)
      ≤ n*exp (-(W^200)))
    (hw : W^4040 + W^400 ≤ W^5000) (hw' : 2 ≤ exp (W^4000)) (hw'' : 4 ≤ exp (W^200))
    (hdiam : ∀ c : ℂ, n*exp (-(2*W^4000)) ≤ ((E.filter fun x => ‖g x-c‖ ≤ 1).card:ℝ) →
      ∃ S ⊆ E, n/2 ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x-g y‖ ≤ exp (W^4040)) :
    ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (W^4000) →
      ∃ x ∈ E, ∀ t ∈ U, exp (-(W^5000))/2 < |f x-t| := by
  classical
  intro U hU
  by_contra! h
  let c := fun t : ℝ => (exp (W^5000):ℂ) * (t:ℂ) + b
  let F := fun t => E.filter fun x => ‖g x-c t‖ ≤ 1
  have herr (x) (hx : x ∈ E) (t) :
      ‖g x-c t‖ = exp (W^5000)*|f x-t| := by
    unfold c
    rw [hg x hx,add_sub_add_right_eq_sub,← mul_sub,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have hsub : E ⊆ U.biUnion F := by
    intro x hx
    obtain ⟨t,ht,he⟩ := h x hx
    refine mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hx,?_⟩⟩
    rw [herr x hx]
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
    rw [← mul_div_assoc,← exp_add,add_neg_cancel,exp_zero]
    norm_num
  have hbig : ∃ t ∈ U, n*exp (-(2*W^4000)) ≤ ((F t).card:ℝ) := by
    by_contra! hsmall
    have hcount : (E.card:ℝ) ≤ (U.card:ℝ)*(n*exp (-(2*W^4000))) := by
      refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
      rw [Nat.cast_sum]
      exact (sum_le_sum fun i hi => (hsmall i hi).le).trans_eq (by rw [sum_const,nsmul_eq_mul])
    have hhalf : (E.card:ℝ) ≤ n / 2 := by
      refine hcount.trans ((mul_le_mul_of_nonneg_right hU (by positivity)).trans ?_)
      rw [mul_left_comm,← exp_add,show W^4000 + -(2*W^4000) = -(W^4000) by ring,
        exp_neg,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hn.le (by norm_num) hw'
    linarith only [hn,hE,hhalf]
  obtain ⟨t,_,ht⟩ := hbig
  obtain ⟨S,hS,hs,hd⟩ := hdiam (c t) ht
  have hne : S.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hn,hs]))
  obtain ⟨y,hy⟩ := hne
  have hsl : S ⊆ E.filter fun x => |f x-f y| ≤ exp (-(W^400)) := by
    intro x hx
    refine mem_filter.mpr ⟨hS hx,?_⟩
    apply le_of_mul_le_mul_left _ (exp_pos (W^5000))
    rw [← herr x (hS hx) (f y),← exp_add]
    have hy' : c (f y) = g y := (hg y (hS hy)).symm
    rw [hy']
    exact (hd x hx y hy).trans (exp_le_exp.mpr (by linarith only [hw]))
  have hh := hs.trans ((Nat.cast_le.mpr (card_le_card hsl)).trans (hslab (f y)))
  rw [exp_neg,← div_eq_mul_inv] at hh
  have h₄ := hh.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hw'')
  linarith only [hn,h₄]

end PriceEntropy

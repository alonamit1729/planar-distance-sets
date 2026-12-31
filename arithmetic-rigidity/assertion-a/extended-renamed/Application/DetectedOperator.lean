module

public import Application.AffineDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Affine operator bounds after reconditioning in §7.3 -/

public section

open Finset Real Filter

namespace PriceEntropy

/-- After removing at most `n³` first-match comparisons, every affine action
on the retained matches has bounded operator norm. Test each output coordinate
against the same set of source cells and use the sup norm on both products. -/
theorem eventually_detected_operator {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y Λ : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Λ]
      (z : Y → ℂ) (E S : Finset Y) (l : Y → Λ),
      let n := (Fintype.card Y:ℝ)
      let h := (log L)^100
      let k := exp (L^(3/20:ℝ))
      let J := middleMotions z k
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      let X := E.image l
      ∀ G : Finset ↥J,
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C → S ⊆ E →
      (X.card:ℝ) ≤ k →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((M j ∩ (E ×ˢ E)).image fun p => (l p.1,l p.2)).filter
          fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      X.Nonempty →
      (∀ i ∈ S.image l, n*exp (-10*h) ≤ ((S.filter fun y => l y = i).card:ℝ)*X.card) →
      let R := (log L)^400
      ∀ {m : ℕ} (w : Y → Fin m → ℂ),
      (∀ x ∈ S, ‖w x‖ ≤ 1) →
      (∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
        ((S.filter fun x => ‖g (w x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(log L)^200)) →
      (∀ x ∈ S, ∀ y ∈ S, l x = l y → ‖w x-w y‖ ≤ exp (-R)/2) →
      ∃ G' ⊆ G, ∃ B : Finset ((Y × Y) × (Y × Y)), (B.card:ℝ) ≤ n^3 ∧
        (∀ j ∈ G', ∀ (A : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) (b : Fin m → ℂ),
          (∀ p ∈ M j ∩ (S ×ˢ S), w p.2 = A (w p.1)+b) → ‖A‖ ≤ exp (2*R)) ∧
        ∀ q ∈ allComparisons z, q.1 ∈ S ×ˢ S → q ∉ B →
          ∀ j ∈ G, j.val = directMotion z q → j ∈ G' := by
  filter_upwards [eventually_affine_detection hc,
    tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with L hdet hw
  intro Y Λ _ _ _ z E S l n h k J M X G hL hn hz hg hS hx he hd hX hpop R m w hw' hsmall hdiam
  obtain ⟨G', hsub, B, hB, hrow, hret⟩ :=
    hdet z E S l G hL hn hz hg hS hx he hd S hS (Subset.refl _) hX hpop
  have hR : 2 ≤ R := hw.trans (le_self_pow₀ (one_le_two.trans hw) (by decide : 400 ≠ 0))
  have hcost : 2*1*exp R ≤ exp (2*R) := by
    rw [mul_one, ← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (exp_pos _).ne',
      log_exp]
    linarith only [hR, log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨G', hsub, B, hB, ?_, hret⟩
  intro j hj A b ha
  apply A.opNorm_le_bound (exp_pos _).le
  intro v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let f := (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).comp A
  change ‖f v‖ ≤ _
  refine (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (hrow w R hsmall hdiam j hj f (b i) 1 zero_le_one ?_).trans hcost
  intro p hp
  have hy := (mem_product.mp (mem_inter.mp hp).2).2
  change ‖(A (w p.1)+b) i‖ ≤ 1
  rw [← ha p hp]
  exact (norm_le_pi_norm (w p.2) i).trans (hw' _ hy)

end PriceEntropy

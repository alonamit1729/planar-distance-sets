module

public import Application.AffineDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Operator bounds for the extended chart in §7.4 -/

public section

open Finset Real Filter

namespace PriceEntropy

private theorem extended_multiplier_bound {W : ℝ} (hw : 10000 ≤ W)
    {u : ℂ} (hl : |log ‖u‖| ≤ 2071*W^3) : ‖u‖ ≤ exp (W^400/2) := by
  by_cases hu : u = 0
  · rw [hu, norm_zero]
    exact (exp_pos _).le
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hgap : 10000*W^3 ≤ W^400 := by
    apply (mul_le_mul_of_nonneg_right hw (pow_nonneg hW₀ 3)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hW (by decide)
  rw [← log_le_iff_le_exp (norm_pos_iff.mpr hu)]
  linarith only [(abs_le.mp hl).2, hgap, pow_nonneg hW₀ 3]

private theorem extended_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {T : V →L[ℂ] V} {f : V →L[ℂ] ℂ} {u : ℂ} {R : ℝ} (hR : 10 ≤ R)
    (hT : ‖T‖ ≤ exp (2*R)) (hu : ‖u‖ ≤ exp (R/2)) (hf : ‖f‖ ≤ exp (7*R))
    (x : V) (y : ℂ) : ‖(T x,u*y+f x)‖ ≤ exp (20*R)*‖(x,y)‖ := by
  have hsum : ‖u‖ + ‖f‖ ≤ exp (20*R) := by
    apply le_trans _ (show 2*exp (7*R) ≤ exp (20*R) from ?_)
    · rw [two_mul]
      exact add_le_add (hu.trans (exp_le_exp.mpr (by linarith only [hR]))) hf
    · rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp]
      linarith only [hR, log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · refine (T.le_opNorm _).trans (mul_le_mul ?_ (le_max_left _ _) (norm_nonneg _) (exp_pos _).le)
    exact hT.trans (exp_le_exp.mpr (by linarith only [hR]))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hsum (le_max_of_le_left (norm_nonneg _)))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
      ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))

/-- Bound the last row and the extended triangular operator after restricting
to the set `S` of bounded residuals. The disk and cell tests still use `P`.
The comparison loss for this restriction is at most `n³`. -/
theorem eventually_extended_operator {C : ℝ} (hc : 0 ≤ C) :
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
      ∀ P ⊆ E, S ⊆ P → X.Nonempty →
      (∀ i ∈ P.image l, n*exp (-10*h) ≤ ((P.filter fun y => l y = i).card:ℝ)*X.card) →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : Y → V),
      let R := (log L)^400
      (∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
        ((P.filter fun x => ‖g (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(log L)^200)) →
      (∀ x ∈ P, ∀ y ∈ P, l x = l y → ‖v x-v y‖ ≤ exp (-R)/2) →
      ∀ w : Y → ℂ, (∀ x ∈ S, ‖w x‖ ≤ exp (5*R)) →
      ∃ G' ⊆ G, ∃ B : Finset ((Y × Y) × (Y × Y)), (B.card:ℝ) ≤ n^3 ∧
        (∀ j ∈ G', ∀ (T : V →L[ℂ] V) (u : ℂ) (f : V →L[ℂ] ℂ) (c : ℂ),
          ‖T‖ ≤ exp (2*R) → |log ‖u‖| ≤ 2071*(log L)^3 →
          (∀ p ∈ M j, w p.2 = u*w p.1+(f (v p.1)+c)) →
          ‖f‖ ≤ exp (7*R) ∧ ∀ x : V, ∀ y : ℂ, ‖(T x,u*y+f x)‖ ≤ exp (20*R)*‖(x,y)‖) ∧
        ∀ q ∈ allComparisons z, q.1 ∈ S ×ˢ S → q ∉ B →
          ∀ j ∈ G, j.val = directMotion z q → j ∈ G' := by
  filter_upwards [eventually_affine_detection hc,
    tendsto_log_atTop.eventually (eventually_ge_atTop (10000 : ℝ))] with L hdet hw
  intro Y Λ _ _ _ z E S l n h k J M X G hL hn hz hg hS hx he hd P hp hs hX hpop
    V _ _ v R hsmall hdiam w hbound
  obtain ⟨G', hsub, B, hB, hrow, hret⟩ :=
    hdet z E S l G hL hn hz hg hS hx he hd P hp hs hX hpop
  have hR : 10 ≤ R := by
    have hW : 10 ≤ log L := by linarith only [hw]
    exact hW.trans (le_self_pow₀ (by linarith only [hW]) (by decide : 400 ≠ 0))
  have hcost : 2*(2*(exp (R/2)*exp (5*R)))*exp R ≤ exp (7*R) := by
    rw [← exp_add, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_exp]
    linarith only [hR, log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨G', hsub, B, hB, ?_, hret⟩
  intro j hj T u f c hT hl hact
  have hu : ‖u‖ ≤ exp (R/2) := extended_multiplier_bound hw hl
  have hf : ‖f‖ ≤ exp (7*R) := by
    refine (hrow v R hsmall hdiam j hj f c _ (by positivity) ?_).trans hcost
    intro p hpm
    obtain ⟨hm, hp'⟩ := mem_inter.mp hpm
    obtain ⟨hx', hy'⟩ := mem_product.mp hp'
    have heq : f (v p.1)+c = w p.2-u*w p.1 := by rw [hact p hm, add_sub_cancel_left]
    rw [heq, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (hbound _ hy').trans (le_mul_of_one_le_left (exp_pos _).le
        (one_le_exp_iff.mpr (by linarith only [hR])))
    · rw [norm_mul]
      exact mul_le_mul hu (hbound _ hx') (norm_nonneg _) (exp_pos _).le
  exact ⟨hf, extended_norm_bound hR hT hu hf⟩

end PriceEntropy

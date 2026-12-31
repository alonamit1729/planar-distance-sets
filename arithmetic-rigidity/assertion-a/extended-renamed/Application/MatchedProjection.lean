module

public import Application.WordDiameter
public import Reusable.Analysis.DiagonalGrid
import Reusable.Combinatorics.LabelMass
public import Application.ProjectionBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# From one crowded disk to bounded diameter

This is the finite matched-label argument in §7.2. We use diagonal
coordinates throughout. The label map is arbitrary and can be taken
in a different coordinate frame.
-/

public section
open Finset Real
open scoped Pointwise
namespace PriceEntropy

set_option maxHeartbeats 600000 in
/-- A disk with large mass forces small diameter on most points.
Only the occupied matched labels and the variation of the tested words
are required from the grid. The cell population and doubling estimates
are deliberately weakened to `exp h`. -/
theorem matched_projection_diameter {Y γ ι A : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ] [Fintype ι]
    [AddCommGroup A] [DecidableEq A]
    (E : Finset Y) (l : Y → A) (z : Y → ι → ℂ) (M : γ → Finset (Y × Y))
    (u : γ → ι → ℂ) (a : ι → ℂ) {b h H H₁ : ℝ}
    (hd : 1 ≤ Fintype.card ι) (hh : 10 ≤ h) (hH : h ≤ H)
    (hdh : (Fintype.card ι:ℝ) ≤ H) (hH₁ : 100 * (Fintype.card ι:ℝ)^2 * H ≤ H₁)
    (hb : 0 ≤ b) (hn : 0 < (Fintype.card Y:ℝ))
    (hsize : (Fintype.card Y:ℝ)/2 + (Fintype.card ι:ℝ)^2*b ≤ E.card)
    (hu : ∀ j i, ‖u j i‖ ≤ exp H₁)
    (ha : ∀ j, ∃ t : ι → ℂ, ∀ p ∈ M j, z p.2 = u j*z p.1+t)
    (hslope : ∀ i, ∀ c : ℂ, c ≠ 0 →
      (∑ j with ‖u j i/c-1‖ ≤ exp (-1035*H₁), ((M j ∩ (E ×ˢ E)).card:ℝ)^2) ≤
        (Fintype.card Y:ℝ)^3*exp (-100*H₁))
    (hm : ∀ T ⊆ E ×ˢ E, b*Fintype.card Y/2 ≤ (T.card:ℝ) → (Fintype.card Y:ℝ)^3 <
      (((univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
        (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T).card:ℝ))
    (hdiff : ((E.image l - E.image l).card:ℝ) ≤ exp h*(E.image l).card)
    (hpop : ∀ i ∈ E.image l, ((E.filter fun y => l y = i).card:ℝ)*(E.image l).card ≤
      Fintype.card Y * exp h)
    (hmatch : ∀ j, ((E.image l).card:ℝ) ≤ exp (5*h) *
      (((M j ∩ (E ×ˢ E)).image fun p => l p.1).card:ℝ))
    (herr : ∀ w ∈ diagonalWords u (Fintype.card ι),
      let f := fun x => (a*w) ⬝ᵥ z x
      ∀ x ∈ E, ∀ y ∈ E, ∀ s ∈ E, ∀ t ∈ E, l x-l s = l y-l t →
        ‖(f x-f s)-(f y-f t)‖ ≤ 4)
    (c : ℂ)
    (hmass : (Fintype.card Y:ℝ)*exp (-H) ≤ ((E.filter fun x => ‖a ⬝ᵥ z x-c‖ ≤ 1).card:ℝ)) :
    ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ (Fintype.card ι:ℝ)^2*b ∧
      ∀ x ∈ P, ∀ y ∈ P, ‖a ⬝ᵥ z x - a ⬝ᵥ z y‖ ≤
        exp (1100*(Fintype.card ι:ℝ)*H₁) := by
  have hp : 0 ≤ h := by linarith only [hh]
  have hH' : 0 ≤ H₁ := le_trans (mul_nonneg (by positivity) (hp.trans hH)) hH₁
  let T := E.filter fun x => ‖a ⬝ᵥ z x-c‖ ≤ 1
  have ht : (Fintype.card Y:ℝ) ≤ exp H*T.card := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hmass
    rw [mul_comm]
    exact hmass
  have hT : ((E.image l).card:ℝ) ≤ exp (H+h)*(T.image l).card := by
    rw [exp_add]
    exact card_image_le_of_occupancy E T l hn (exp_pos H).le (filter_subset _ _) ht hpop
  have hne : E.Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos.mp ((show 0 < (Fintype.card Y:ℝ)/2 +
      (Fintype.card ι:ℝ)^2*b by positivity).trans_le hsize)
  have hword := card_grid_diagonalWords_le E l z u a (Fintype.card ι) hne
    (one_le_exp_iff.mpr hp) (one_le_exp_iff.mpr (show 0 ≤ 5*h by positivity)) (exp_pos _).le
    hdiff ⟨T,filter_subset _ _,hT,c,fun _ hx => (mem_filter.mp hx).2.trans one_le_two⟩
    (fun j => by
      let S := M j ∩ (E ×ˢ E)
      obtain ⟨t,ht'⟩ := ha j
      refine ⟨S.image Prod.fst,?_,?_,t,?_⟩
      · intro x hx
        obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
        exact (mem_product.mp (mem_inter.mp hp').2).1
      · rw [image_image]
        exact hmatch j
      · intro x hx
        obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
        exact ⟨p.2,(mem_product.mp (mem_inter.mp hp').2).2,ht' p (mem_inter.mp hp').1⟩)
    herr
  obtain ⟨hN,hcount,hdiam⟩ := projection_budget hd hh hH hdh hH₁
  obtain ⟨P,hP,hcut,hdia⟩ := diameter_of_word_grids E z M u a
    (ε := exp (-1035*H₁)) (D := (Fintype.card Y:ℝ)^3*exp (-100*H₁)) hN hb (exp_pos _).le
    (exp_pos _) (exp_le_one_iff.mpr (by linarith only [hH'])) (by positivity) hu (by
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) hcount)
    (fun j p hj q hq => by
      obtain ⟨t,ht'⟩ := ha j
      rw [ht' p hj,ht' q hq,add_sub_add_right_eq_sub,mul_sub])
    hslope hm hsize hword
  exact ⟨P,hP,hcut,fun x hx y hy => (hdia x hx y hy).trans hdiam⟩

end PriceEntropy

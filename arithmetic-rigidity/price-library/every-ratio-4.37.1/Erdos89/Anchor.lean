module

public import Erdos89.Gap

@[expose] public section

/-!
# A common affine normalization

We center on a point of the set with a smallest radius reaching the
prescribed population. Every point retains a definite supply of far
partners and the gap estimate allows the deletion of few outliers.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}


def Centered (P E : Finset ℂ) (z : ℂ → ℂ) (w : ℝ) :=
  ∀ x ∈ E, ((E.filter fun y => Dist.dist (z x) (z y) < 1).card:ℝ) ≤ w*P.card

theorem Coordinate.center (a : Coordinate P) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ b : Coordinate P, b.slope = a.slope ∧
      (∀ x, ‖b.val x‖ = ‖a.val x-c‖/r) ∧
      (∀ x y, Dist.dist (b.val x) (b.val y) = Dist.dist (a.val x) (a.val y)/r) ∧
      ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  let f := fun x => (a.val x-c)/(r:ℂ)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd (x y) : Dist.dist (f x) (f y) = Dist.dist (a.val x) (a.val y)/r := by
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
  have hi : Set.InjOn f (P : Set ℂ) := by
    intro x hx y hy h
    apply a.inj hx hy
    apply sub_left_injective (b:=c)
    exact (div_left_inj' hr').mp h
  have he : ∀ g, ∀ x ∈ matchesOf (P ×ˢ P) g, ∀ y ∈ matchesOf (P ×ˢ P) g,
      f x.2 - f y.2 = a.slope g * (f x.1 - f y.1) := by
    intro g x hx y hy
    unfold f
    rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      a.rel g x hx y hy,mul_div_assoc]
  refine ⟨⟨f,hi,a.slope,he⟩,rfl,?_,hd,fun _ => rfl⟩
  intro x
  change ‖f x‖ = _
  unfold f
  rw [norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem SlopeBound.anchor {η w : ℝ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hw : 1 < w*P.card) (hw' : w * P.card ≤ E.card)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : (distinctDistances P:ℝ) * gapCost P.card C H δ η < w^4 * P.card) :
    ∃ b : Coordinate P, b.slope = a.slope ∧ Centered P E b.val w ∧
      (((E.filter fun y => 4096*n ≤ ‖b.val y‖).card):ℝ) < w*P.card ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  have hv := zero_lt_one.trans hw
  have hu := hv.trans_le hw'
  have hen := Nat.cast_pos.mp hu
  have hw₀ : 0 < w := pos_of_mul_pos_left hv (Nat.cast_nonneg _)
  let ρ := w*P.card/E.card
  have hρ := div_pos hv hu
  obtain ⟨r,hr⟩ := get_radii a.val hen hρ ((div_le_one hu).mpr hw')
  have hrho : ρ * E.card = w*P.card := div_mul_cancel₀ _ hu.ne'
  obtain ⟨x,hx,hm⟩ := exists_min_image E r (card_pos.mp hen)
  have hr' := hr.positive (a.inj.mono (show (E:Set ℂ) ⊆ P from he)) (hrho.symm ▸ hw) hx
  obtain ⟨b,hb,hb',hh,hq⟩ := a.center (a.val x) hr'
  refine ⟨b,hb,?_,?_,r x,hr',_,hq⟩
  · intro y hy
    rw [← hrho]
    apply le_trans _ (hr.small y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨hu',hd⟩ := mem_filter.mp hu
    rw [hh,div_lt_iff₀ hr',one_mul] at hd
    exact mem_filter.mpr ⟨hu',hd.trans_le (hm _ hy)⟩
  have hin : w*P.card ≤ ((E.filter fun y => ‖a.val y-a.val x‖ ≤ r x).card:ℝ) := by
    simp_rw [← dist_eq_norm,dist_comm _ (a.val x)]
    rw [← hrho]
    exact hr.large _ hx
  have hout := h.gap hn hC hc hH hp he hr' hw₀ hd hd' hη hcost hin
  simpa only [hb',le_div_iff₀ hr'] using hout

end Erdos89.Scale

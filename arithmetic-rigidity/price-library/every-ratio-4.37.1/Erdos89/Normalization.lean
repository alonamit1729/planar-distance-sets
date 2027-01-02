module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.NormalizationCost

@[expose] public section

/-!
# Affine normalization and small disks at all intermediate scales
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


structure Normalized (a : Coordinate P) (q : ℝ) (S : Finset ℂ) : Prop where
  sub : S ⊆ P
  loss : ((P \ S).card:ℝ) ≤ exp (-6*q)*P.card
  bounded : ∀ x ∈ S, ‖a.val x‖ ≤ exp (400*firstLevel q)
  disk : ∀ y, Range q y → ∀ c : ℂ,
    ((S.filter fun x => exp (400*y)*‖a.val x-c‖ ≤ 1).card:ℝ) < exp (-y)*P.card
  slopes : ∀ y, Range q y → SlopeBound a S (middle q) (precision y) (exp (-100*y))

theorem Large.normalize (h : Large P.card q C) (hp : ratio P ≤ exp q)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ b : Coordinate P, ∃ S, Normalized b q S ∧ b.slope = a.slope ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/r := by
  obtain ⟨s,E,he,hs⟩ := h.slopes hp hC a
  obtain ⟨hl,hl'⟩ := h.loss_bound hp he
  have hw : exp (-7*q) * P.card ≤ E.card := by
    have h₁ : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast hl'
    nlinarith [h.w_upper]
  have hr : Range q (firstLevel q) := ⟨le_rfl,h.first⟩
  obtain ⟨b,hb,hc,ht,r,hr',c,hb'⟩ := (hs _ hr).anchor (prec_pos _)
    hC h.const.nonneg h.middle_ge h.pos he.sub h.w_lower hw h.Hδ (exp_pos _)
    (exp_pos _).le (h.gap hp)
  let F := fun x => 4096*(precision (firstLevel q):ℝ) ≤ ‖b.val x‖
  let S := E.filter fun x => ¬ F x
  have hu : S ⊆ E := filter_subset _ _
  have hu' := hu.trans he.sub
  have hs' : ∀ y, Range q y → SlopeBound b E (middle q) (precision y) (exp (-100*y)) := by
    simpa only [SlopeBound,Close,hb] using hs
  refine ⟨b,S,⟨hu',?_,?_,?_,fun y hy => (hs' y hy).mono hu le_rfl⟩,hb,r,hr',c,hb'⟩
  · have heq : (P \ S).card = (P \ E).card + (E.filter F).card := by
      have h₁ := card_sdiff_add_card_eq_card he.sub
      have h₂ := card_sdiff_add_card_eq_card hu'
      have h₃ : (E.filter F).card + S.card = E.card := card_filter_add_card_filter_not _
      omega
    rw [heq,Nat.cast_add]
    apply (add_le_add hl ht.le).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    cap_bound
    rw [max_def]
    split <;> linarith [h.size]
  · intro x hx
    exact (le_of_not_ge (mem_filter.mp hx).2).trans (h.round hr)
  intro y hy x
  have ht' : 512*(precision y:ℝ) ≤ exp (400*y) := by linarith [h.round hy]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
    (he.disk hb' hr' hc h.w_upper h.pos hl' hC h.const.nonneg h.middle_ge (hs' y hy)
      (prec_pos _) ht' (exp_pos _).le (h.disk_cost hp hy) (h.rad hy) (exp_pos _) x)

end Erdos89.Scale

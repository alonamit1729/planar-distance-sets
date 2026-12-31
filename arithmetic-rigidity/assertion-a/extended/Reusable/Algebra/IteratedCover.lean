module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Iterating finite covers for a sumset and a linear image
-/

public section
open Finset
open scoped Pointwise

namespace LinearMap
variable {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]

/-- If the double sum and the linear image of C admit finite covers
by translates of C, then so does the sum of the first n images of
the double sum. The centers work simultaneously for all choices. -/
theorem exists_cover_sum_pow (D : E →ₗ[R] E) (C : Set E) (A B : Finset E)
    (hz : 0 ∈ C) (ha : ∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C)
    (hb : ∀ x ∈ C, ∃ b ∈ B, D x - b ∈ C) (n : ℕ) :
    ∃ F : Finset E, F.card ≤ (A.card ^ 2 * B.card) ^ n ∧
      ∀ u : Fin n → E, (∀ j, u j ∈ C + C) →
        ∃ f ∈ F, (∑ j, (D ^ j.val) (u j)) - f ∈ C := by
  classical
  induction n with
  | zero =>
    refine ⟨{0},by simp,fun u _ => ⟨0,by simp,?_⟩⟩
    simpa using hz
  | succ n ih =>
    obtain ⟨F,hF,hcover⟩ := ih
    refine ⟨((A + A) + B) + F.image D,?_,?_⟩
    · refine card_add_le.trans ?_
      refine le_trans (Nat.mul_le_mul (card_add_le.trans
        (Nat.mul_le_mul_right B.card card_add_le)) (card_image_le.trans hF)) ?_
      rw [pow_succ' _ n,sq]
    · intro u hu
      let v := ∑ j : Fin n, (D ^ j.val) (u j.succ)
      obtain ⟨f,hf,hv⟩ := hcover (fun j => u j.succ) (fun j => hu _)
      obtain ⟨a,ha',hx⟩ := ha _ (hu 0)
      obtain ⟨b,hb',hy⟩ := hb (v-f) hv
      obtain ⟨c,hc,hz'⟩ := ha _ (Set.add_mem_add hx hy)
      refine ⟨a + c + b + D f,mem_add.mpr ⟨_,mem_add.mpr
        ⟨_,mem_add.mpr ⟨a,ha',c,hc,rfl⟩,b,hb',rfl⟩,_,mem_image_of_mem _ hf,rfl⟩,?_⟩
      have hs : ∑ j, (D ^ j.val) (u j) = u 0 + D v := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero,pow_zero,one_apply_eq_self,Fin.val_succ,
          pow_succ',mul_apply_eq_comp,v,map_sum]
      rw [hs]
      rw [map_sub] at hz'
      convert hz' using 1
      abel

end LinearMap

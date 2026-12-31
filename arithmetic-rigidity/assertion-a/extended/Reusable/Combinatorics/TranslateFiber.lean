module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Translating many tuples to a common tuple

The same translate is used in every coordinate. The count is on the
tuple space, so repetitions among coordinates present no obstruction.
-/

public section
open scoped Pointwise
namespace Finset

/-- From any nonempty family of tuples in a finite set, select a tuple
of differences admitting many simultaneous translates into the family. -/
theorem exists_large_shift_fiber {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) {s : ℕ} (A : Finset (Fin s → X)) (hx : X.Nonempty) (ha : A.Nonempty) :
    ∃ (v : Fin s → G) (U : Finset G), U.Nonempty ∧ U ⊆ X ∧
      A.card * X.card ≤ (X-X).card ^ s * U.card ∧
      ∀ u ∈ U, ∃ a ∈ A, ∀ i, (a i : G) = v i + u := by
  classical
  let S := X - X
  let _ : Nonempty ↥S := by
    obtain ⟨x,hx'⟩ := hx
    exact ⟨⟨_,sub_mem_sub hx' hx'⟩⟩
  let f : ((Fin s → X) × X) → (Fin s → S) :=
    fun a i => ⟨(a.1 i : G) - (a.2 : G), sub_mem_sub (a.1 i).property a.2.property⟩
  let P := A ×ˢ (univ : Finset X)
  let fiber := fun v => P.filter fun a => f a = v
  obtain ⟨v,_,hmax⟩ := univ.exists_max_image (fun v => (fiber v).card) univ_nonempty
  let π : ((Fin s → X) × X) → G := fun a => a.2
  let U := (fiber v).image π
  have he (a) (h : a ∈ fiber v) (i : Fin s) :
      (a.1 i : G) = (v i : G) + (a.2 : G) := by
    exact sub_eq_iff_eq_add.mp (congrArg (fun w : Fin s → S => (w i : G)) (mem_filter.mp h).2)
  have hc : U.card = (fiber v).card := by
    apply card_image_of_injOn
    intro a ha' b hb' hab
    have h : (a.2 : G) = (b.2 : G) := hab
    refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext h)
    exact (he a ha' i).trans (by rw [h,← he b hb' i])
  have hsize : A.card * X.card ≤ S.card ^ s * U.card := by
    have hm : Set.MapsTo f (P : Set _) (univ : Finset (Fin s → S)) := fun _ _ => mem_univ _
    calc
      _ = P.card := by unfold P; rw [card_product,card_univ,Fintype.card_coe]
      _ = ∑ w, (fiber w).card := card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _w : Fin s → S, (fiber v).card := sum_le_sum hmax
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
                        Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,hc]
  have hpos := lt_of_lt_of_le (Nat.mul_pos (card_pos.mpr ha) (card_pos.mpr hx)) hsize
  refine ⟨fun i => (v i : G), U, card_pos.mp (Nat.pos_of_mul_pos_left hpos), ?_, hsize, ?_⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact a.2.property
  intro u hu
  obtain ⟨a,h,rfl⟩ := mem_image.mp hu
  exact ⟨a.1,(mem_product.mp (mem_filter.mp h).1).1,he a h⟩

end Finset

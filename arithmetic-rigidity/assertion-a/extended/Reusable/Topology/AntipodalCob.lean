module
public import Reusable.Topology.AntipodalBase
public import Mathlib.Algebra.Group.Pi.Basic

/-! # Coboundary identities in characteristic two -/
public section
namespace Antipodal
variable {X : Type*}

/-- The coboundary is additive. -/
theorem cob_add (c d : List X → ZMod 2) : cob (c + d) = cob c + cob d := by
  funext s
  induction s generalizing c d with
  | nil => simp [cob]
  | cons x s ih =>
    simp only [Pi.add_apply, cob]
    rw [show (fun t => c (x :: t) + d (x :: t)) =
      (fun t => c (x :: t)) + (fun t => d (x :: t)) from rfl, ih, Pi.add_apply]
    ac_rfl

/-- Agreement on all sublists suffices for agreement of coboundaries. -/
theorem cob_congr {c d : List X → ZMod 2} (s : List X)
    (h : ∀ t : List X, t ⊆ s → c t = d t) : cob c s = cob d s := by
  induction s generalizing c d with
  | nil => rfl
  | cons x s ih =>
    rw [cob, cob, h s (List.subset_cons_of_subset x (by exact fun _ a => a))]
    exact congrArg (_ + ·) (ih (c := fun t => c (x :: t)) (d := fun t => d (x :: t))
      fun t ht => h _ (List.cons_subset_cons x ht))

/-- Each double deletion occurs twice. -/
theorem cob_cob (c : List X → ZMod 2) : cob (cob c) = 0 := by
  funext s
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    rw [cob, show (fun t => cob c (x :: t)) = c + cob (fun t => c (x :: t)) from rfl,
      cob_add, Pi.add_apply, ih, Pi.zero_apply, add_zero, ZModModule.add_self, Pi.zero_apply]

end Antipodal

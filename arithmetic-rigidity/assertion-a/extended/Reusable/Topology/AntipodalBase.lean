module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Basic

/-! # Mod-two cochains on ordered lists -/
@[expose] public section
namespace Antipodal
variable {X : Type*}

/-- The augmented simplicial coboundary on lists. Each entry is deleted once. -/
def cob (c : List X → ZMod 2) : List X → ZMod 2
  | [] => 0
  | x :: s => c s + cob (fun t => c (x :: t)) s

/-- Every vertex in the list has antipodal labels. No two vertices in the
list have opposite labels. -/
def Compatible {J : Type*} [Neg X] (L : X → J × Bool) (s : List X) : Prop :=
  (∀ x ∈ s, L (-x) = ((L x).1, !(L x).2)) ∧
  (∀ x ∈ s, ∀ y ∈ s, (L x).1 = (L y).1 → (L x).2 = (L y).2)

end Antipodal

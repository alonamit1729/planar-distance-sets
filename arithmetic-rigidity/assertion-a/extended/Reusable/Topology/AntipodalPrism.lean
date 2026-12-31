module

public import Reusable.Topology.AntipodalCob

/-!
# The cochain prism between two vertex maps

With coefficients modulo two there are no orientation signs. Each term
of the prism has a prefix mapped by the first map and a suffix mapped
by the second map, with the switch vertex appearing in both pieces.
-/

@[expose] public section
namespace Antipodal
variable {X Y : Type*}

/-- The cochain homotopy between the two pullbacks on ordered lists. -/
def prism (f g : X → Y) (c : List Y → ZMod 2) : List X → ZMod 2
  | [] => 0
  | x :: l => c (f x :: g x :: l.map g) + prism f g (fun s => c (f x :: s)) l

private theorem prism_add_apply (f g : X → Y) (c d : List Y → ZMod 2) (s : List X) :
    prism f g (fun l => c l + d l) s = prism f g c s + prism f g d s := by
  induction s generalizing c d with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [prism]
    rw [ih (fun s => c (f x :: s)) (fun s => d (f x :: s))]
    ac_rfl

/-- The prism is additive in the input cochain. -/
theorem prism_add (f g : X → Y) (c d : List Y → ZMod 2) :
    prism f g (c + d) = prism f g c + prism f g d := by
  funext s
  exact prism_add_apply f g c d s

/-- Vanishing on one dimension higher over the combined image suffices.
The input lists need not be injective or nonempty. -/
theorem prism_eq_zero (f g : X → Y) (c : List Y → ZMod 2) (s : List X)
    (h : ∀ t : List Y, t.length = s.length + 1 →
      (∀ y ∈ t, ∃ x ∈ s, y = f x ∨ y = g x) → c t = 0) :
    prism f g c s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons x l ih =>
    have h₁ : c (f x :: g x :: l.map g) = 0 := by
      refine h _ (by simp) ?_
      intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨z, hz, rfl⟩
      · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨x, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨z, List.mem_cons_of_mem x hz, Or.inr rfl⟩
    rw [prism, h₁, zero_add]
    apply ih
    intro t ht hmem
    refine h _ (by simp [ht]) ?_
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
    · obtain ⟨z, hz, he⟩ := hmem y hy
      exact ⟨z, List.mem_cons_of_mem x hz, he⟩

private theorem cob_add_apply (c d : List X → ZMod 2) (s : List X) :
    cob (fun l => c l + d l) s = cob c s + cob d s := by
  exact congrFun (cob_add c d) s

/-- Deleting vertices commutes with mapping them. -/
theorem cob_pullback (g : X → Y) (c : List Y → ZMod 2) (s : List X) :
    cob (fun l => c (l.map g)) s = cob c (s.map g) := by
  induction s generalizing c with
  | nil => simp [cob]
  | cons x l ih =>
    simp only [cob, List.map_cons]
    rw [ih (fun s => c (g x :: s))]

private theorem arrange (a b c d e f h : ZMod 2) (ih : c + f = h + e) :
    a + (b + c) + (d + (e + b) + (a + f)) = h + d := by
  calc
    _ = (a + a) + (b + b) + ((c + f) + e) + d := by ac_rfl
    _ = _ := by rw [ih, add_assoc h]; simp only [ZModModule.add_self, zero_add, add_zero]

/-- The two pullbacks differ by the coboundary of the prism plus the
prism of the coboundary. This includes the augmented degree. -/
theorem prism_cob (f g : X → Y) (c : List Y → ZMod 2) (s : List X) :
    cob (prism f g c) s + prism f g (cob c) s = c (s.map f) + c (s.map g) := by
  induction s generalizing c with
  | nil => simp only [prism, cob, List.map_nil, ZModModule.add_self]
  | cons x l ih =>
    simp only [cob, prism, List.map_cons]
    rw [cob_add_apply (fun s => c (f x :: g x :: s.map g)) (prism f g (fun s => c (f x :: s))),
      cob_pullback g (fun s => c (f x :: g x :: s)),
      prism_add_apply f g c (cob (fun s => c (f x :: s)))]
    exact arrange _ _ _ _ _ _ _ (ih (fun s => c (f x :: s)))

end Antipodal

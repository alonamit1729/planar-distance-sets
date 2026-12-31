/-
The colouring of residues in Section 17.1 of Price's manuscript (Hexagon 2612.03581v1).

"Color each residue in each coordinate independently with two colors. Take first points of the
first color throughout and second points of the second color throughout. Each separated pair
survives with probability `2^{−4|J|}`. Some rectangle thus has area `≥ S^{−1/1000}`."
(Section 17.1)

Here each coordinate `t` of a finite list `T` labels a point `x` by `f t x` (its first residue in
that coordinate), and two points are separated when their labels differ in every coordinate of
`T`. Colour the labels red and blue: the red points of `X` against the blue points of `Y` form a
rectangle of separated pairs. Averaging over all colourings gives one whose rectangle keeps at
least the fraction `4^{−|T|}` of the separated pairs (`|T| = 2|J|` in the manuscript).

* `card_colourings_ge`: the colourings in which one given set of labels is red and another blue.
* `exists_separated_rect`: the rectangle; `card_sep_eq_sum`: the separated pairs point by point.
-/
import Mathlib

open Finset

namespace ArithmeticRigidity.AssertionB

section Colouring

/-- Among the subsets of `Tr`, those that contain `U` and miss `V` (disjoint subsets of `Tr`)
number at least `2^{|Tr|}/(2^{|U|} 2^{|V|})`. -/
theorem card_colourings_ge {β : Type*} [DecidableEq β] {Tr U V : Finset β} (hU : U ⊆ Tr)
    (hV : V ⊆ Tr) (hUV : Disjoint U V) :
    2 ^ #Tr ≤ 2 ^ #U * 2 ^ #V * #(Tr.powerset.filter fun S => U ⊆ S ∧ Disjoint V S) := by
  set W := Tr \ (U ∪ V) with hW
  have hsub : U ∪ V ⊆ Tr := union_subset hU hV
  have hcard : #W + #(U ∪ V) = #Tr := card_sdiff_add_card_eq_card hsub
  have hcardUV : #(U ∪ V) = #U + #V := card_union_of_disjoint hUV
  have hWU : Disjoint W U := Disjoint.mono_right subset_union_left disjoint_sdiff_self_left
  have hWV : Disjoint W V := Disjoint.mono_right subset_union_right disjoint_sdiff_self_left
  have himg : W.powerset.image (fun S => S ∪ U) ⊆
      Tr.powerset.filter fun S => U ⊆ S ∧ Disjoint V S := by
    intro S hS
    obtain ⟨S', hS', rfl⟩ := mem_image.1 hS
    have hS'W := mem_powerset.1 hS'
    refine mem_filter.2 ⟨mem_powerset.2 (union_subset (hS'W.trans sdiff_subset) hU),
      subset_union_right, ?_⟩
    rw [disjoint_union_right]
    exact ⟨(Disjoint.mono_left hS'W hWV).symm, hUV.symm⟩
  have hinj : Set.InjOn (fun S => S ∪ U) (W.powerset : Set (Finset β)) := by
    intro S₁ h₁ S₂ h₂ he
    have h₁' : Disjoint S₁ U := Disjoint.mono_left (mem_powerset.1 h₁) hWU
    have h₂' : Disjoint S₂ U := Disjoint.mono_left (mem_powerset.1 h₂) hWU
    have e₁ := union_sdiff_cancel_right h₁'
    have e₂ := union_sdiff_cancel_right h₂'
    simp only at he
    rw [← e₁, ← e₂, he]
  have hle : 2 ^ #W ≤ #(Tr.powerset.filter fun S => U ⊆ S ∧ Disjoint V S) := by
    rw [← card_powerset W, ← card_image_of_injOn hinj]
    exact card_le_card himg
  calc 2 ^ #Tr = 2 ^ #U * 2 ^ #V * 2 ^ #W := by
        rw [← hcard, hcardUV, ← pow_add, ← pow_add]
        ring_nf
    _ ≤ 2 ^ #U * 2 ^ #V * #(Tr.powerset.filter fun S => U ⊆ S ∧ Disjoint V S) :=
        Nat.mul_le_mul_left _ hle

variable {α τ γ : Type*} [DecidableEq α] [DecidableEq τ] [DecidableEq γ]

/-- **The colouring of residues.** For labels `f t` on a finite list `T` of coordinates and two
finite sets `X`, `Y`, there are `A ⊆ X` and `B ⊆ Y` whose pairs are all separated (different
labels in every coordinate of `T`), with `4^{|T|}|A||B|` at least the number of separated pairs
of `X × Y`. -/
theorem exists_separated_rect (T : Finset τ) (f : τ → α → γ) (X Y : Finset α) :
    ∃ A ⊆ X, ∃ B ⊆ Y, (∀ x ∈ A, ∀ y ∈ B, ∀ t ∈ T, f t x ≠ f t y) ∧
      #((X ×ˢ Y).filter fun p => ∀ t ∈ T, f t p.1 ≠ f t p.2) ≤ 4 ^ #T * (#A * #B) := by
  obtain ⟨lab, hlab⟩ : ∃ lab : α → Finset (τ × γ), lab = fun x => T.image fun t => (t, f t x) :=
    ⟨_, rfl⟩
  have mem_lab : ∀ x e, e ∈ lab x ↔ ∃ t ∈ T, (t, f t x) = e := by
    intro x e
    rw [hlab]
    exact mem_image
  have card_lab : ∀ x, #(lab x) ≤ #T := by
    intro x
    rw [hlab]
    exact card_image_le
  obtain ⟨Tr, hTr⟩ : ∃ Tr : Finset (τ × γ), Tr = (X ∪ Y).biUnion lab := ⟨_, rfl⟩
  have lab_sub : ∀ x ∈ X ∪ Y, lab x ⊆ Tr := by
    intro x hx
    rw [hTr]
    exact subset_biUnion_of_mem lab hx
  obtain ⟨sep, hsep⟩ : ∃ sep : Finset (α × α),
      sep = (X ×ˢ Y).filter fun p => ∀ t ∈ T, f t p.1 ≠ f t p.2 := ⟨_, rfl⟩
  have mem_sep : ∀ p, p ∈ sep ↔ (p.1 ∈ X ∧ p.2 ∈ Y) ∧ ∀ t ∈ T, f t p.1 ≠ f t p.2 := by
    intro p
    rw [hsep, mem_filter, mem_product]
  obtain ⟨Aof, hAof⟩ : ∃ Aof : Finset (τ × γ) → Finset α,
      Aof = fun S => X.filter fun x => lab x ⊆ S := ⟨_, rfl⟩
  obtain ⟨Bof, hBof⟩ : ∃ Bof : Finset (τ × γ) → Finset α,
      Bof = fun S => Y.filter fun y => Disjoint (lab y) S := ⟨_, rfl⟩
  have mem_Aof : ∀ S x, x ∈ Aof S ↔ x ∈ X ∧ lab x ⊆ S := by
    intro S x
    rw [hAof]
    exact mem_filter
  have mem_Bof : ∀ S y, y ∈ Bof S ↔ y ∈ Y ∧ Disjoint (lab y) S := by
    intro S y
    rw [hBof]
    exact mem_filter
  have key1 : ∀ S, ∀ x ∈ Aof S, ∀ y ∈ Bof S, ∀ t ∈ T, f t x ≠ f t y := by
    intro S x hx y hy t ht he
    have hxS := ((mem_Aof S x).1 hx).2
    have hyS := ((mem_Bof S y).1 hy).2
    have h1 : (t, f t x) ∈ lab x := (mem_lab x _).2 ⟨t, ht, rfl⟩
    have h2 : (t, f t x) ∈ lab y := (mem_lab y _).2 ⟨t, ht, by rw [he]⟩
    exact Finset.disjoint_left.1 hyS h2 (hxS h1)
  have key2 : ∀ p ∈ sep, Disjoint (lab p.1) (lab p.2) := by
    intro p hp
    have hs := ((mem_sep p).1 hp).2
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    obtain ⟨t, ht, rfl⟩ := (mem_lab _ _).1 h1
    obtain ⟨t', -, he⟩ := (mem_lab _ _).1 h2
    rw [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    rw [he1] at he2
    exact hs t ht he2.symm
  have key3 : ∀ S, Aof S ×ˢ Bof S = sep.filter fun p => lab p.1 ⊆ S ∧ Disjoint (lab p.2) S := by
    intro S
    ext p
    rw [mem_product, mem_filter, mem_sep, mem_Aof, mem_Bof]
    constructor
    · rintro ⟨⟨hx, hxS⟩, hy, hyS⟩
      exact ⟨⟨⟨hx, hy⟩, key1 S p.1 ((mem_Aof S _).2 ⟨hx, hxS⟩) p.2
        ((mem_Bof S _).2 ⟨hy, hyS⟩)⟩, hxS, hyS⟩
    · rintro ⟨⟨⟨hx, hy⟩, -⟩, hxS, hyS⟩
      exact ⟨⟨hx, hxS⟩, hy, hyS⟩
  have hdc0 : ∑ S ∈ Tr.powerset, #(sep.filter fun p => lab p.1 ⊆ S ∧ Disjoint (lab p.2) S) =
      ∑ p ∈ sep, #(Tr.powerset.filter fun S => lab p.1 ⊆ S ∧ Disjoint (lab p.2) S) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have hdc : ∑ S ∈ Tr.powerset, #(Aof S ×ˢ Bof S) = ∑ p ∈ sep,
      #(Tr.powerset.filter fun S => lab p.1 ⊆ S ∧ Disjoint (lab p.2) S) := by
    rw [← hdc0]
    exact sum_congr rfl fun S _ => by rw [key3 S]
  have hpair : ∀ p ∈ sep, 2 ^ #Tr ≤
      4 ^ #T * #(Tr.powerset.filter fun S => lab p.1 ⊆ S ∧ Disjoint (lab p.2) S) := by
    intro p hp
    obtain ⟨hx, hy⟩ := ((mem_sep p).1 hp).1
    have hU : lab p.1 ⊆ Tr := lab_sub _ (mem_union_left _ hx)
    have hV : lab p.2 ⊆ Tr := lab_sub _ (mem_union_right _ hy)
    have h := card_colourings_ge hU hV (key2 p hp)
    have h1 : 2 ^ #(lab p.1) ≤ 2 ^ #T := Nat.pow_le_pow_right (by norm_num) (card_lab _)
    have h2 : 2 ^ #(lab p.2) ≤ 2 ^ #T := Nat.pow_le_pow_right (by norm_num) (card_lab _)
    have h3 : 2 ^ #(lab p.1) * 2 ^ #(lab p.2) ≤ 4 ^ #T := by
      calc 2 ^ #(lab p.1) * 2 ^ #(lab p.2) ≤ 2 ^ #T * 2 ^ #T := Nat.mul_le_mul h1 h2
        _ = 4 ^ #T := by rw [← mul_pow]; norm_num
    exact h.trans (Nat.mul_le_mul_right _ h3)
  have hsum : ∑ _S ∈ Tr.powerset, #sep ≤ ∑ S ∈ Tr.powerset, 4 ^ #T * #(Aof S ×ˢ Bof S) := by
    rw [← mul_sum, hdc, sum_const, card_powerset, smul_eq_mul, mul_sum]
    calc 2 ^ #Tr * #sep = ∑ _p ∈ sep, 2 ^ #Tr := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ sep, 4 ^ #T *
          #(Tr.powerset.filter fun S => lab p.1 ⊆ S ∧ Disjoint (lab p.2) S) := sum_le_sum hpair
  obtain ⟨S, -, hS⟩ := exists_le_of_sum_le (powerset_nonempty Tr) hsum
  refine ⟨Aof S, fun x hx => ((mem_Aof S x).1 hx).1, Bof S, fun y hy => ((mem_Bof S y).1 hy).1,
    key1 S, ?_⟩
  rw [← hsep]
  rwa [card_product] at hS

/-- The separated pairs of `X × Y`, counted point by point of `X`. -/
theorem card_sep_eq_sum (T : Finset τ) (f : τ → α → γ) (X Y : Finset α) :
    #((X ×ˢ Y).filter fun p => ∀ t ∈ T, f t p.1 ≠ f t p.2) =
      ∑ x ∈ X, #(Y.filter fun y => ∀ t ∈ T, f t x ≠ f t y) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

end Colouring

end ArithmeticRigidity.AssertionB

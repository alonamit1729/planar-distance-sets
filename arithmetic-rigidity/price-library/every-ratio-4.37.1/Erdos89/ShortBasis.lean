module

public import Erdos89.Volumetric

@[expose] public section

/-!
# A flag of subspaces for successive radii

Minimize the sum of 1 plus the norm over spanning subsets. Removing a
longest vector then leaves a hyperplane containing every strictly shorter
vector in the entire input.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}

def space (f : G → V) (A : Finset G) :=
  Submodule.span ℝ (f '' (↑A : Set G))

omit [FiniteDimensional ℝ V] in
theorem mem_space (f : G → V) {a : G} (ha : a ∈ A) : f a ∈ space f A :=
  Submodule.subset_span ⟨a,ha,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem space_mono (f : G → V) {B : Finset G} (h : A ⊆ B) :
    space f A ≤ space f B :=
  Submodule.span_mono (Set.image_mono h)

omit [FiniteDimensional ℝ V] in
theorem space_le {W : Submodule ℝ V} (h : ∀ a ∈ A, f a ∈ W) : space f A ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact h _ ha)

variable [DecidableEq G]

omit [FiniteDimensional ℝ V] in
theorem space_insert (f : G → V) (A : Finset G) (a : G) :
    space f (insert a A) = space f A ⊔ ℝ ∙ f a := by
  unfold space
  rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]

theorem step_basis (h : 0 < finrank ℝ (space f A)) :
    ∃ v ∈ A, ∃ B ⊆ A, f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      ∀ x ∈ A, ‖f x‖ < ‖f v‖ → f x ∈ space f B := by
  let E := A.powerset.filter fun B => space f B = space f A
  let g := fun x => 1 + ‖f x‖
  obtain ⟨S,hS,hmin⟩ := exists_min_image E (fun B => ∑ a ∈ B, g a)
    (show E.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
  obtain ⟨hs,he⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  have hn : S.Nonempty := by
    by_contra! h'
    rw [← he,h'] at h
    rw [space, Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at h
    omega
  obtain ⟨v,hv,hmax⟩ := exists_max_image S (fun a => ‖f a‖) hn
  let B := S.erase v
  have hb : B ⊆ A := (erase_subset _ _).trans hs'
  have hS : space f B ⊔ ℝ ∙ f v = space f A := by
    rw [← space_insert, show insert v B = S from insert_erase hv,he]
  have hsum : ∑ i ∈ S, g i = g v + ∑ i ∈ B, g i := (add_sum_erase _ _ hv).symm
  have hv' : f v ∉ space f B := by
    intro ht
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)] at hS
    have e := hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb,hS⟩)
    rw [hsum] at e
    have hg : 0 < g v := by unfold g; positivity
    linarith
  have hr : finrank ℝ (space f B)+1 = finrank ℝ (space f A) := by
    rw [← hS,Submodule.finrank_sup_span_singleton hv']
  refine ⟨v,hs' hv,B,hb,hv',hr,fun a ha => hmax _ (mem_erase.mp ha).2,?_⟩
  intro x hx hlt
  by_contra ht
  have hxb : x ∉ B := fun hx => ht (mem_space f hx)
  have hx' : insert x B ⊆ A := insert_subset hx hb
  have he' : space f (insert x B) = space f A := by
    apply Submodule.eq_of_le_of_finrank_le (space_mono f hx')
    rw [space_insert,Submodule.finrank_sup_span_singleton ht,hr]
  have hcmp := hmin (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hx',he'⟩)
  rw [hsum,sum_insert hxb] at hcmp
  unfold g at hcmp
  linarith

end Erdos89.Additive

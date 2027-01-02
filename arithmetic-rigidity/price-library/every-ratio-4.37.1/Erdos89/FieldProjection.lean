module

public import Erdos89.RichLines

@[expose] public section

/-!
# Generic projection of affine lines over a subfield

On a finite set of displacements an E-linear functional can be chosen
so that the graph projection into ℂ² preserves all E-directions and
creates no new collinearities.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89

def Stable (E : Subfield ℂ) : Prop := ∀ z ∈ E, conj z ∈ E

def Over (P : Finset ℂ) (E : Subfield ℂ) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ ∀ x ∈ P, u * x + v ∈ E

namespace Beck

variable {E : Subfield ℂ} {P : Finset ℂ} {x y : ℂ}

def parallel (E : Subfield ℂ) (x y : ℂ) : Submodule E (ℂ →ₗ[E] ℂ) where
  carrier := {f | f x * y = f y * x}
  add_mem' := by
    intro f g hf hg
    change f x * y = f y * x at hf
    change g x * y = g y * x at hg
    simp only [Set.mem_ofPred_eq,LinearMap.add_apply,add_mul,hf,hg]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    change f x * y = f y * x at hf
    change (c • f x) * y = (c • f y) * x
    rw [smul_mul_assoc,smul_mul_assoc,hf]

theorem parallel_proper (h : x/y ∉ E) : parallel E x y ≠ ⊤ := by
  have hy : y ≠ 0 := fun he => h (by rw [he,div_zero]; exact E.zero_mem)
  have hx : x ∉ Submodule.span E ({y} : Set ℂ) := by
    intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    apply h
    rw [← hc,Subfield.smul_def,smul_eq_mul,mul_div_cancel_right₀ _ hy]
    exact c.property
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hx
  have hfy : f y = 0 := hker (Submodule.subset_span (Set.mem_singleton _))
  let g := (Algebra.linearMap E ℂ).comp f
  intro he
  have hh : g ∈ parallel E x y := by rw [he]; exact Submodule.mem_top
  change (f x : ℂ) * y = (f y : ℂ) * x at hh
  rw [hfy,Subfield.coe_zero,zero_mul] at hh
  exact hf (Subtype.ext ((mul_eq_zero.mp hh).resolve_right hy))

theorem project (E : Subfield ℂ) (S : Finset ℂ) :
    ∃ f : ℂ →ₗ[E] ℂ, ∀ x ∈ S, ∀ y ∈ S, f x * y = f y * x → x/y ∈ E := by
  let T := (S ×ˢ S).filter (fun p => p.1/p.2 ∉ E)
  let W (p : T) := parallel E p.val.1 p.val.2
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W
    (fun p => parallel_proper (mem_filter.mp p.property).2)
  refine ⟨f,?_⟩
  intro x hx y hy he
  by_contra h
  exact hf ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩⟩ he

theorem parallel_of_ratio {f : ℂ →ₗ[E] ℂ} (hy : y ≠ 0) (h : x/y ∈ E) :
    f x * y = f y * x := by
  let c : E := ⟨x/y,h⟩
  have he : x = c • y := (div_mul_cancel₀ _ hy).symm
  rw [he,map_smul,Subfield.smul_def,Subfield.smul_def,smul_eq_mul,smul_eq_mul]
  ring

def Faithful (P : Finset ℂ) (f : ℂ →ₗ[E] ℂ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    f (a-b)*(c-d) = f (c-d)*(a-b) → (a-b)/(c-d) ∈ E

theorem projection (P : Finset ℂ) (E : Subfield ℂ) : ∃ f : ℂ →ₗ[E] ℂ, Faithful P f := by
  obtain ⟨f,hf⟩ := project E ((P ×ˢ P).image fun a => a.1 - a.2)
  exact ⟨f,fun a ha b hb c hc d hd => hf _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    _ (mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,rfl⟩)⟩

theorem Faithful.line {f : ℂ →ₗ[E] ℂ} (hf : Faithful P f) {g : Motion} {z : ℂ}
    (hx : x ∈ sectionOf P f g) (hy : y ∈ sectionOf P f g) (hz : z ∈ sectionOf P f g) :
    (z-x)/(y-x) ∈ E := by
  obtain ⟨hx,hx'⟩ := mem_section.mp hx
  obtain ⟨hy,hy'⟩ := mem_section.mp hy
  obtain ⟨hz,hz'⟩ := mem_section.mp hz
  apply hf z hz x hx y hy x hx
  rw [map_sub,map_sub,← hz',← hx',← hy']
  unfold Motion.act
  ring

end Beck
end Erdos89

module

public import Erdos89.Regular

@[expose] public section

/-!
# Lifting a finite planar configuration to a field
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {K : Subfield ℂ}

def into (K : Subfield ℂ) (x : ℂ) : K :=
  if h : x ∈ K then ⟨x,h⟩ else 0

theorem into_coe {x : ℂ} (h : x ∈ K) : (into K x : ℂ) = x := by
  simp [into,h]

def multiplier (σ : K →+* ℂ) (g : Motion) := σ (into K g.u)

theorem multiplier_inj {A : Finset (K →+* ℂ)} {g : Motion}
    (h : separates A g.u) : Set.InjOn (fun σ : K →+* ℂ => multiplier σ g) ↑A := by
  obtain ⟨hg,hi⟩ := h
  simpa only [multiplier,into,dif_pos hg] using hi

structure Lift (P : Finset ℂ) (K : Subfield ℂ) where
  u : ℂ
  v : ℂ
  ne : u ≠ 0
  mem : ∀ x ∈ P, u*x+v ∈ K

theorem lift_of_over (h : Over P K) : Nonempty (Lift P K) := by
  obtain ⟨u,v,hu,h⟩ := h
  exact ⟨u,v,hu,h⟩

namespace Lift

variable (f : Lift P K)

def val (x : ℂ) := into K (f.u*x+f.v)

theorem value {x : ℂ} (hx : x ∈ P) : (f.val x : ℂ) = f.u*x+f.v := into_coe (f.mem x hx)

theorem inj : Set.InjOn f.val ↑P := by
  intro x hx y hy he
  have hh := congrArg (fun t : K => (t:ℂ)) he
  rw [f.value hx,f.value hy] at hh
  exact mul_left_cancel₀ f.ne (add_right_cancel hh)

theorem relation {g : Motion} {x y : Segment} (hx : x ∈ matchesOf (P ×ˢ P) g)
    (hy : y ∈ matchesOf (P ×ˢ P) g) :
    f.val x.2 - f.val y.2 = into K g.u * (f.val x.1 - f.val y.1) := by
  obtain ⟨hx,eh⟩ := mem_matchesOf.mp hx
  obtain ⟨hy,eh'⟩ := mem_matchesOf.mp hy
  obtain ⟨hx,hx'⟩ := mem_product.mp hx
  obtain ⟨hy,hy'⟩ := mem_product.mp hy
  have ht : (f.val x.2 : ℂ) - f.val y.2 = g.u * ((f.val x.1 : ℂ) - f.val y.1) := by
    rw [f.value hx',f.value hy',f.value hx,f.value hy,← eh,← eh',act,act]
    ring
  by_cases he : x.1 = y.1
  · rw [he] at ht ⊢
    rw [sub_self,mul_zero] at ht ⊢
    exact Subtype.ext (sub_eq_zero.mp ht) |> sub_eq_zero.mpr
  have hd : (f.val x.1 : ℂ) - f.val y.1 ≠ 0 :=
    sub_ne_zero.mpr fun h => he (f.inj hx hy (Subtype.ext h))
  have hg : g.u ∈ K := by
    rw [← (div_eq_iff hd).mpr ht]
    exact K.div_mem (K.sub_mem (f.val _).property (f.val _).property)
      (K.sub_mem (f.val _).property (f.val _).property)
  apply Subtype.ext
  change (f.val x.2 : ℂ) - f.val y.2 = (into K g.u:ℂ) * ((f.val x.1 : ℂ) - f.val y.1)
  rw [into_coe hg,ht]

def coordinate (σ : K →+* ℂ) : Coordinate P where
  val := fun x => σ (f.val x)
  inj := fun _ hx _ hy he => f.inj hx hy (σ.injective he)
  slope := multiplier σ
  rel := by
    intro g x hx y hy
    simpa only [map_sub,map_mul,multiplier] using congrArg σ (f.relation hx hy)

end Lift
end Erdos89.Scale

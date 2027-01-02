module

public import Erdos89.CommonSet

@[expose] public section

/-!
# Linear combinations of affine coordinates

Rows act on differences. This removes translations throughout the flag.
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

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

def rows (I : Finset ι) : Submodule ℂ (ι → ℂ) where
  carrier := { f | ∀ i ∉ I, f i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
  smul_mem' := fun c _ hx i hi => by simp [hx i hi]

omit [Fintype ι] in
theorem rows_iff : f ∈ rows I ↔ ∀ i ∉ I, f i = 0 := Iff.rfl

omit [Fintype ι] in
theorem rows_mono {J : Finset ι} (h : I ⊆ J) : rows I ≤ rows J :=
  fun _ hf i hi => hf i (mt (@h i) hi)

omit [Fintype ι] in
theorem rows_empty (hf : f ∈ rows ∅) : f = 0 :=
  funext fun i => hf i (notMem_empty _)

omit [Fintype ι] in
theorem rows_reduce (hf : f ∈ rows (insert i I)) (hi : f i = 0) : f ∈ rows I := by
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ hi
  exact hf j (by simp [h,hj])

def moved (a : ι → Coordinate P) (g : Motion) (f : ι → ℂ) : ι → ℂ :=
  fun i => f i * (a i).slope g

omit [Fintype ι] in
theorem rows_moved (hf : f ∈ rows I) : moved a g f ∈ rows I :=
  fun i hi => by simp [moved,hf i hi]

def residual (a : ι → Coordinate P) (g : Motion) (i : ι) (f : ι → ℂ) :=
  moved a g f - (a i).slope g • f

omit [Fintype ι] in
theorem rows_residual (hf : f ∈ rows (insert i I)) : residual a g i f ∈ rows I := by
  apply rows_reduce ((rows _).sub_mem (rows_moved hf) ((rows _).smul_mem _ hf))
  simp [moved,mul_comm]

def along (a : ι → Coordinate P) (f : ι → ℂ) (x : ℂ) : ℂ :=
  f ⬝ᵥ (fun i => (a i).val x)

theorem along_add (x : ℂ) : along a (f+b) x = along a f x + along a b x := add_dotProduct ..

theorem along_sub (x : ℂ) : along a (f-b) x = along a f x - along a b x := sub_dotProduct ..

theorem along_smul (c x : ℂ) : along a (c • f) x = c * along a f x := smul_dotProduct ..

theorem along_moved {t s : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    along a f t.2 - along a f s.2 = along a (moved a g f) t.1 - along a (moved a g f) s.1 := by
  simp only [along,← dotProduct_sub]
  simp only [dotProduct,Pi.sub_apply,moved]
  exact sum_congr rfl fun i _ => by rw [(a i).rel _ _ ht _ hs,mul_assoc]

theorem along_residual {t s : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    along a (residual a g i f) t.1 - along a (residual a g i f) s.1 =
    (along a f t.2 - along a f s.2) - (a i).slope g * (along a f t.1 - along a f s.1) := by
  rw [along_moved ht hs,residual,along_sub,along_sub,along_smul,along_smul]
  ring

def onPairs (a : ι → Coordinate P) (S : Finset ℂ) : (ι → ℂ) →ₗ[ℂ] (S × S → ℂ) where
  toFun f := fun t => along a f t.1 - along a f t.2
  map_add' := by
    intro f b
    ext1 t
    simp only [along_add,Pi.add_apply]
    abel
  map_smul' := by
    intro c f
    ext1 t
    simp only [along_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub]

def osc (a : ι → Coordinate P) (S : Finset ℂ) (f : ι → ℂ) := ‖onPairs a S f‖

theorem osc_nonneg (a : ι → Coordinate P) (S : Finset ℂ) (f : ι → ℂ) :
    0 ≤ osc a S f := norm_nonneg _

theorem osc_le (hu : 0 ≤ u) (h : ∀ x ∈ S, ∀ y ∈ S, ‖along a f x-along a f y‖ ≤ u) :
    osc a S f ≤ u :=
  (pi_norm_le_iff_of_nonneg hu).mpr (fun t => h _ t.1.property _ t.2.property)

theorem le_osc (a : ι → Coordinate P) (f : ι → ℂ) (hx : x ∈ S) (hy : y' ∈ S) :
    ‖along a f x-along a f y'‖ ≤ osc a S f :=
  norm_le_pi_norm (onPairs a S f) (⟨x,hx⟩,⟨y',hy⟩)

theorem osc_mono (h : U ⊆ S) : osc a U f ≤ osc a S f :=
  osc_le (osc_nonneg ..) (fun _ hx _ hy => le_osc a f (h hx) (h hy))

theorem osc_smul (a : ι → Coordinate P) (S : Finset ℂ) (c : ℂ) (f : ι → ℂ) :
    osc a S (c • f) = ‖c‖ * osc a S f := by rw [osc,osc,map_smul,norm_smul]

theorem osc_sub (a : ι → Coordinate P) (S : Finset ℂ) (f b : ι → ℂ) :
    osc a S (f-b) ≤ osc a S f + osc a S b := by simp only [osc,map_sub];exact norm_sub_le ..

end Erdos89.Scale

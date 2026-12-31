module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The common kernel of functionals with triangular evaluations

A pivot for a row need only vanish on the subsequent rows. The test
vectors are chosen individually and need no prescribed normalization.
-/

@[expose] public section

namespace LinearMap
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Each functional has a witness on which it is nonzero but all later
functionals vanish. The order is chosen to read the rows from the most
recent equation to the oldest one. -/
def HasKernelPivots (s : List (V →ₗ[K] K)) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun f t h => (∃ v, f v ≠ 0 ∧ ∀ g ∈ t, g v = 0) ∧ h) s

private def commonKer (s : List (V →ₗ[K] K)) : Submodule K V :=
  s.foldr (fun f p => p ⊓ f.ker) ⊤

private theorem mem_commonKer (s : List (V →ₗ[K] K)) (v : V) :
    v ∈ commonKer s ↔ ∀ f ∈ s, f v = 0 := by
  induction s with
  | nil => simp [commonKer]
  | cons f s ih =>
    change v ∈ commonKer s ⊓ f.ker ↔ _
    rw [Submodule.mem_inf, LinearMap.mem_ker, ih, List.forall_mem_cons, and_comm]

variable [FiniteDimensional K V]

private theorem commonKer_finrank (s : List (V →ₗ[K] K)) (hs : HasKernelPivots s) :
    finrank K (commonKer s) + s.length = finrank K V := by
  induction s with
  | nil => exact (Nat.add_zero _).trans (finrank_top K V)
  | cons f s ih =>
    change (∃ v, f v ≠ 0 ∧ ∀ g ∈ s, g v = 0) ∧ HasKernelPivots s at hs
    obtain ⟨⟨v,hv,hg⟩,ht⟩ := hs
    have hn : f.domRestrict (commonKer s) ≠ 0 := by
      intro h
      exact hv (LinearMap.congr_fun h ⟨v,(mem_commonKer s v).mpr hg⟩)
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    rw [← Submodule.finrank_map_subtype_eq (commonKer s), ker_domRestrict,
      Submodule.map_comap_subtype] at hd
    change finrank K (commonKer s ⊓ f.ker : Submodule K V) + (s.length + 1) = _
    rw [Nat.add_comm s.length, ← Nat.add_assoc, hd, ih ht]

/-- A triangular family of one fewer equations than the dimension has
a nonzero solution. All solutions are scalar multiples of that one. -/
theorem exists_generator_of_kernel_pivots (s : List (V →ₗ[K] K))
    (hd : finrank K V = s.length + 1) (hs : HasKernelPivots s) :
    ∃ x : V, x ≠ 0 ∧ (∀ f ∈ s, f x = 0) ∧
      ∀ y : V, (∀ f ∈ s, f y = 0) → ∃ c : K, y = c • x := by
  have h := commonKer_finrank s hs
  have he : finrank K (commonKer s) = 1 := by omega
  obtain ⟨x,hx,hm⟩ := finrank_eq_one_iff'.mp he
  refine ⟨x, fun e => hx (Subtype.ext e), (mem_commonKer s x).mp x.property, ?_⟩
  intro y hy
  obtain ⟨c,hc⟩ := hm ⟨y,(mem_commonKer s y).mpr hy⟩
  exact ⟨c, congrArg Subtype.val hc.symm⟩

end LinearMap

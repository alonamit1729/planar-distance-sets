module

public import Mathlib

@[expose] public section

/-!
# Multilinear sieve polynomials on finite families

A coefficient bound in the basis of products of centered kernels is useful
because their averaged absolute moments are controlled by a single Bessel
inequality. The cost of a monomial is the sum of log norms in its support.
We allow arbitrary real observations, in particular the indicator of a
chosen set of ordered pairs.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*}

/-- Product of the designated kernels on a subset of the coordinates. -/
def term (z : ι → X → ℝ) (s : Finset ι) (x : X) : ℝ := ∏ i ∈ s, z i x

@[simp] theorem term_empty (z : ι → X → ℝ) (x : X) : term z ∅ x = 1 := prod_empty

theorem term_union [DecidableEq ι] (z : ι → X → ℝ) {B D : Finset ι} (h : Disjoint B D) (x : X) :
    term z (B ∪ D) x = term z B x * term z D x := prod_union h

/-- A polynomial on B of cost ≤ L, coefficient bound M and constant c. -/
def Poly (z : ι → X → ℝ) (w : ι → ℝ) (B : Finset ι) (L M c : ℝ) (f : X → ℝ) : Prop :=
  ∃ a : Finset ι → ℝ, a ∅ = c ∧
    (∀ s ⊆ B, |a s| ≤ M) ∧ (∀ s ⊆ B, a s ≠ 0 → (∑ i ∈ s, w i) ≤ L) ∧
    ∀ x, f x = ∑ s ∈ B.powerset, a s * term z s x

/-- Gluing two supports is a bijection on powersets of disjoint blocks. -/
theorem sum_union_pow [DecidableEq ι] {B D : Finset ι} (h : Disjoint B D) (f : Finset ι → ℝ) :
    ∑ s ∈ (B ∪ D).powerset, f s =
      ∑ b ∈ B.powerset, ∑ d ∈ D.powerset, f (b ∪ d) := by
  let g : Finset ι × Finset ι → ℝ := fun u => f (u.1 ∪ u.2)
  rw [← sum_product _ _ g]
  symm
  apply sum_nbij' (fun p => p.1 ∪ p.2) (fun s => (s ∩ B,s ∩ D))
  · intro p hp
    have m := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp m.1) (mem_powerset.mp m.2))
  · intro s _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨b,d⟩ hp
    have m := mem_product.mp hp
    have hb : b ⊆ B := mem_powerset.mp m.1
    have hd : d ⊆ D := mem_powerset.mp m.2
    apply Prod.ext <;> dsimp only
    · rw [union_inter_distrib_right, inter_eq_left.mpr hb,
        disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hd), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hd,
        disjoint_iff_inter_eq_empty.mp (h.mono_left hb), empty_union]
  · intro s hs
    exact (inter_union_distrib_left s B D).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · intro p _
    rfl

namespace Poly

variable {z : ι → X → ℝ} {w : ι → ℝ} {B D : Finset ι}
    {L M c L' M' c' : ℝ} {f g : X → ℝ}

theorem coeff_nonneg (h : Poly z w B L M c f) : 0 ≤ M := by
  obtain ⟨a,_,hm,_⟩ := h
  exact (abs_nonneg _).trans (hm ∅ (empty_subset B))

theorem mono (h : Poly z w B L M c f) (hl : L ≤ L') (hm : M ≤ M') :
    Poly z w B L' M' c f := by
  obtain ⟨a,ha,hb,hc,he⟩ := h
  exact ⟨a,ha,fun s hs => (hb s hs).trans hm,fun s hs hne => (hc s hs hne).trans hl,he⟩

theorem add (hf : Poly z w B L M c f) (hg : Poly z w B L M' c' g) :
    Poly z w B L (M+M') (c+c') (fun x => f x + g x) := by
  obtain ⟨a,ha,hb,hc,he⟩ := hf
  obtain ⟨b,ha',hb',hc',he'⟩ := hg
  refine ⟨fun s => a s + b s,congrArg₂ (· + ·) ha ha',fun s hs =>
    (abs_add_le _ _).trans (add_le_add (hb s hs) (hb' s hs)),?_,?_⟩
  · intro s hs hne
    by_cases h : a s = 0
    · exact hc' s hs (by simpa [h] using hne)
    · exact hc s hs h
  · intro x
    simp only [he x, he' x, add_mul, sum_add_distrib]

theorem const_mul (r : ℝ) (hf : Poly z w B L M c f) :
    Poly z w B L (|r| * M) (r*c) (fun x => r * f x) := by
  obtain ⟨a,ha,hb,hc,he⟩ := hf
  refine ⟨fun s => r * a s,congrArg (r * ·) ha,?_,?_,?_⟩
  · intro s hs
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)
  · exact fun s hs h => hc s hs (right_ne_zero_of_mul h)
  · intro x
    simp only [he x,mul_sum,mul_assoc]

theorem mul [DecidableEq ι] (hf : Poly z w B L M c f) (hg : Poly z w D L' M' c' g) (h : Disjoint B D) :
    Poly z w (B ∪ D) (L+L') (M*M') (c*c') (fun x => f x * g x) := by
  have hf_nonneg := hf.coeff_nonneg
  obtain ⟨a,ha,hb,hc,he⟩ := hf
  obtain ⟨b,ha',hb',hc',he'⟩ := hg
  refine ⟨fun s => a (s ∩ B) * b (s ∩ D),by simp [ha,ha'],?_,?_,?_⟩
  · intro s _
    rw [abs_mul]
    exact mul_le_mul (hb _ inter_subset_right) (hb' _ inter_subset_right)
      (abs_nonneg _) hf_nonneg
  · intro s hs hne
    have h1 := hc (s ∩ B) inter_subset_right (left_ne_zero_of_mul hne)
    have h2 := hc' (s ∩ D) inter_subset_right (right_ne_zero_of_mul hne)
    have hd := h.mono (show s ∩ B ⊆ B from inter_subset_right)
      (show s ∩ D ⊆ D from inter_subset_right)
    have heq := (inter_union_distrib_left s B D).symm.trans (inter_eq_left.mpr hs)
    exact (show (∑ i ∈ s, w i) = _ from (congrArg (fun t => ∑ i ∈ t, w i) heq.symm).trans
      (sum_union hd)).trans_le (add_le_add h1 h2)
  · intro x
    dsimp only
    rw [he,he',sum_mul_sum, sum_union_pow h]
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    have hs' := mem_powerset.mp hs
    have ht' := mem_powerset.mp ht
    rw [union_inter_distrib_right,union_inter_distrib_right,
      inter_eq_left.mpr hs',inter_eq_left.mpr ht',
      disjoint_iff_inter_eq_empty.mp (h.symm.mono_left ht'),
      disjoint_iff_inter_eq_empty.mp (h.mono_left hs'),union_empty,empty_union,
      term_union _ (h.mono hs' ht')]
    ring

theorem empty (z : ι → X → ℝ) (w : ι → ℝ) (c : ℝ) :
    Poly z w ∅ 0 |c| c (fun _ => c) := by
  exact ⟨fun _ => c,rfl,fun _ _ => le_rfl,fun _ h _ => by simp [subset_empty.mp h],
    fun _ => by simp⟩

end Poly
end Erdos89.Sieve

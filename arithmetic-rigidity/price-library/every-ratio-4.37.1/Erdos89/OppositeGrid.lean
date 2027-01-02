module

public import Erdos89.AffineGrid

@[expose] public section

/-!
# The change of order in an affine comparison

The source sum minus the source of any opposite match is carried, by
the original affine map, to the target of that opposite match. This
controls a whole list of sums for each pair of cells.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]

namespace Axes

variable {e : Axes V ι} {z w : ℂ → V} {U P : Finset ℂ} {g : Motion}
  {M : V →+ V} {K T : ℝ} {m : ℕ}


def source (z : ℂ → V) (x : Comparison) (a : Segment) := z x.1.1 + z x.1.2 - z a.1

theorem source_identity {x : Comparison} {a : Segment}
    (hx : x ∈ all U) (h : Acts U z w (ofPair (opposite x)) (-M) K)
    (ha : a ∈ matchesOf (U ×ˢ U) (ofPair (opposite x))) :
    w a.2 - w x.2.1 = M (source z x a - z x.1.1) := by
  have hh := h.diff _ ha _ (right_mem (opposite_mem hx))
  change w a.2 - w x.2.1 = - M (z a.1 - z x.1.2) at hh
  rw [hh,← map_neg]
  congr 1
  unfold source
  abel

theorem source_compare {x y : Comparison} {a b : Segment}
    (hx : x ∈ all U) (hy : y ∈ all U)
    (h : Acts U z w (ofPair x) M K) (he : ofPair y = ofPair x)
    (h₁ : Acts U z w (ofPair (opposite x)) (-M) K)
    (h₂ : Acts U z w (ofPair (opposite y)) (-M) K)
    (ha : a ∈ matchesOf (U ×ˢ U) (ofPair (opposite x)))
    (hb : b ∈ matchesOf (U ×ˢ U) (ofPair (opposite y))) :
    w a.2 - w b.2 = M (source z x a - source z y b) := by
  have h₃ := h.diff _ (left_mem hx) _ (he ▸ left_mem hy : left y ∈ matchesOf (U ×ˢ U) (ofPair x))
  change w x.2.1 - w y.2.1 = M (z x.1.1 - z y.1.1) at h₃
  have h₄ := source_identity hx h₁ ha
  have h₅ := source_identity hy h₂ hb
  rw [map_sub] at h₃ h₄ h₅ ⊢
  rw [sub_eq_iff_eq_add.mp h₄,sub_eq_iff_eq_add.mp h₅,sub_eq_iff_eq_add.mp h₃]
  abel

theorem grid_lists {S : Finset Comparison} (hs : S ⊆ all U)
    (h : Acts U z w g M K)
    (he : ∀ x ∈ S, ofPair x = g)
    (h' : ∀ x ∈ S, Acts U z w (ofPair (opposite x)) (-M) K)
    (e : Axes V ι) (hm : 2*K + 4 ≤ m) :
    (e.data U z w).Lists (gridCount ι m) S := by
  let d := e.data U z w
  let R := fun c => S.filter fun x => c ∈ d.edges (ofPair (opposite x))
  let L := fun c => (R c).image fun x => d.total x.1
  refine ⟨L,?_,fun x hx c hc => mem_image_of_mem _ (mem_filter.mpr ⟨hx,hc⟩)⟩
  intro c _
  apply grid_card
  intro i hi j hj t
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hj
  obtain ⟨hx,hcx⟩ := mem_filter.mp hx'
  obtain ⟨hy,hcy⟩ := mem_filter.mp hy'
  obtain ⟨a,ha,hac⟩ := mem_image.mp hcx
  obtain ⟨b,hb,hbc⟩ := mem_image.mp hcy
  have hl := hac.trans hbc.symm
  have h₁ : ‖z a.1 - z b.1‖ ≤ 2 := e.near (congrArg Prod.fst hl)
  have h₂ : ‖w a.2 - w b.2‖ ≤ 2 := e.near (congrArg Prod.snd hl)
  have h₃ := source_compare (hs hx) (hs hy) ((he _ hx).symm ▸ h : Acts U z w (ofPair x) M K)
    ((he y hy).trans (he x hx).symm) (h' _ hx) (h' _ hy) ha hb
  have h₄ : ‖source z x a - source z y b‖ ≤ K*2 :=
    (h.lower _).trans (mul_le_mul_of_nonneg_left (h₃ ▸ h₂) h.pos)
  have heq : z x.1.1 + z x.1.2 - (z y.1.1 + z y.1.2) =
      (source z x a - source z y b) + (z a.1 - z b.1) := by unfold source; abel
  apply (e.sum_gap (z x.1.1) (z x.1.2) (z y.1.1) (z y.1.2) t).trans
  rw [heq]
  linarith [norm_add_le (source z x a - source z y b) (z a.1 - z b.1)]


theorem grid_qualified {S : Finset Comparison} (hs : S ⊆ all U)
    (F : Motion → (V →+ V))
    (h : ∀ x ∈ S, Acts U z w (ofPair x) (F (ofPair x)) K ∧
      Acts U z w (ofPair (opposite x)) (-(F (ofPair x))) K)
    (e : Axes V ι) (hm : 2*K + 4 ≤ m)
    (hk : ∀ x ∈ S, ∀ g ∈ ({ofPair x,ofPair (opposite x)} : Finset Motion),
      gridCount ι m * (e.data U z w).rows.card * T ≤ mass P g) :
    (e.data U z w).Qualified P (gridCount ι m) T S := by
  have hm' : K * 2 + 1 ≤ m := by linarith
  refine ⟨hs,fun x hx => ⟨(h x hx).1.valence e hm',hk _ hx _ (by simp)⟩,
    fun x hx => ⟨(h x hx).2.valence e hm',hk _ hx _ (by simp)⟩,?_⟩
  intro g
  rcases eq_empty_or_nonempty (S.filter fun x => ofPair x = g) with he|⟨x,hx⟩
  · rw [he]
    exact ⟨fun _ => ∅,fun c _ => by simpa using zero_le_one.trans (gridCount_one ι m),by simp⟩
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  refine grid_lists ((filter_subset _ _).trans hs) (h x hx').1
    (fun _ hy => (mem_filter.mp hy).2) ?_ _ hm
  intro y hy
  rw [← (mem_filter.mp hy).2]
  exact (h y (mem_filter.mp hy).1).2

end Axes
end Erdos89

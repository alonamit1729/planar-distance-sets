module

public import Erdos89.Normalization

@[expose] public section

/-!
# Keeping a common supply of equal-length comparisons

The first error counts exceptional segments. The second counts exceptional
comparisons. A restriction of the point set costs nothing in this convention.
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

def Supply (S : Finset ℂ) (G : Motion → Prop) (u v : ℝ) : Prop :=
  ∃ E : Finset Segment, (E.card:ℝ) ≤ u ∧
    ∀ R ⊆ comparisons (S.offDiag \ E) lengthOf,
      (∀ z ∈ R, ¬G (ofPair z)) → (R.card:ℝ) ≤ v

theorem Supply.mono (h : Supply S G u v) (hs : U ⊆ S)
    (hg : ∀ g, G g → G' g) (hu : u ≤ u') (hv : v ≤ v') :
    Supply U G' u' v' := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he.trans hu,?_⟩
  intro R hR hbad
  exact (hr R (hR.trans (comparisons_mono (sdiff_subset_sdiff (offDiag_mono hs)
    Subset.rfl) _)) (fun z hz t => hbad z hz (hg _ t))).trans hv

theorem Supply.prune (h : Supply S G u v)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, G (ofPair z) ∧ ¬G' (ofPair z)) → (R.card:ℝ) ≤ v') :
    Supply S G' u (v+v') := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,?_⟩
  intro R hR hbad
  rw [← card_filter_add_card_filter_not (s:=R) (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  exact add_le_add (hr _ ((filter_subset _ _).trans hR) (fun _ hz => (mem_filter.mp hz).2))
    (ha _ ((filter_subset _ _).trans (hR.trans (comparisons_mono sdiff_subset _)))
      fun z hz => ⟨(mem_filter.mp hz).2,hbad z (mem_filter.mp hz).1⟩)

theorem Supply.inter (h : Supply S G u v) (h' : Supply S G' u' v') :
    Supply S (fun g => G g ∧ G' g) (u+u') (v+v') := by
  obtain ⟨E,he,hr⟩ := h
  obtain ⟨F,hf,ht⟩ := h'
  refine ⟨E ∪ F,?_,?_⟩
  · exact (Nat.cast_le.mpr (card_union_le E F)).trans (by rw [Nat.cast_add];exact add_le_add he hf)
  intro R hR hbad
  rw [← card_filter_add_card_filter_not (s:=R) (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  apply add_le_add
  · exact hr _ ((filter_subset _ _).trans (hR.trans (comparisons_mono
      (sdiff_subset_sdiff Subset.rfl subset_union_left) _))) (fun _ hz => (mem_filter.mp hz).2)
  exact ht _ ((filter_subset _ _).trans (hR.trans (comparisons_mono
    (sdiff_subset_sdiff Subset.rfl subset_union_right) _))) fun z hz t =>
      hbad z (mem_filter.mp hz).1 ⟨(mem_filter.mp hz).2,t⟩

theorem Supply.both (h : Supply S G u v) :
    ∃ (E : Finset Segment) (F : Finset Comparison), (E.card:ℝ) ≤ 2*u ∧ (F.card:ℝ) ≤ 2*v ∧
      ∀ z ∈ comparisons (S.offDiag \ E) lengthOf, z ∉ F →
        G (ofPair z) ∧ G (ofPair (opposite z)) := by
  obtain ⟨E,he,hr⟩ := h
  let F := (comparisons (S.offDiag \ E) lengthOf).filter fun z => ¬G (ofPair z)
  have hf : (F.card:ℝ) ≤ v := hr _ (filter_subset _ _) fun _ hz => (mem_filter.mp hz).2
  refine ⟨E ∪ E.image Prod.swap,F ∪ F.image opposite,?_,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    exact add_le_add he ((Nat.cast_le.mpr card_image_le).trans he)
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    exact add_le_add hf ((Nat.cast_le.mpr card_image_le).trans hf)
  intro z hz hn
  have hz' := comparisons_mono (sdiff_subset_sdiff Subset.rfl subset_union_left) lengthOf hz
  have ho : opposite z ∈ comparisons (S.offDiag \ E) lengthOf := by
    have hs := opposite_mem (comparisons_mono sdiff_subset _ hz')
    obtain ⟨_,h₂,he⟩ := mem_comparisons.mp hs
    refine mem_comparisons.mpr ⟨(mem_comparisons.mp hz').1,mem_sdiff.mpr ⟨h₂,?_⟩,he⟩
    intro h
    exact (mem_sdiff.mp (mem_comparisons.mp hz).2.1).2 (mem_union_right _
      (mem_image.mpr ⟨_,h,rfl⟩))
  constructor
  · by_contra ha
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hz',ha⟩))
  by_contra ha
  exact hn (mem_union_right _ (mem_image.mpr ⟨opposite z,mem_filter.mpr ⟨ho,ha⟩,rfl⟩))


theorem Supply.test (h : Supply S G u v) (hs : S ⊆ P) {T : Finset Segment}
    (ht : T ⊆ S ×ˢ S)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ T ∧ z.2 ∈ T ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    (T.card:ℝ) ≤ P.card + u + Real.sqrt ((distinctDistances P:ℝ) * (v+v')) := by
  obtain ⟨E,he,hr⟩ := h
  let A := T ∩ (S.offDiag \ E)
  have hu : T ⊆ S.diag ∪ E ∪ A := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (ht hxy)
    by_cases hh : x = y
    · subst y;exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨hx,rfl⟩))
    by_cases hb : (x,y) ∈ E
    · exact mem_union_left _ (mem_union_right _ hb)
    exact mem_union_right _ (mem_inter.mpr ⟨hxy,mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hh⟩,hb⟩⟩)
  have hb := ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (card_union_le _ _) _)
  rw [diag_card] at hb
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at hh
  apply hh.trans
  apply add_le_add (add_le_add (Nat.cast_le.mpr (card_le_card hs)) he)
  apply Real.le_sqrt_of_sq_le
  have ht' : A ⊆ S.offDiag := inter_subset_right.trans sdiff_subset
  apply (poor_via_CS (ht'.trans (offDiag_mono hs))).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← card_filter_add_card_filter_not (s:=comparisons A lengthOf)
    (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  apply add_le_add
  · exact hr _ ((filter_subset _ _).trans (comparisons_mono inter_subset_right _))
      fun _ hz => (mem_filter.mp hz).2
  apply ha _ ((filter_subset _ _).trans (comparisons_mono ht' _))
  intro z hz
  obtain ⟨hz',hg⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz'
  exact ⟨(mem_inter.mp h₁).1,(mem_inter.mp h₂).1,hg⟩

end Erdos89.Scale

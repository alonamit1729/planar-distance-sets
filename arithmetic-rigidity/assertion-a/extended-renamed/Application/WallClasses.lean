module

public import Application.WallPlane
public import Application.ChainCharge
import Mathlib.Tactic.Choose

/-! # Summing over planes on the zero set of a polynomial -/
public section
namespace PriceEntropy.Wall
open Finset MvPolynomial

/-- Lines with valid labels partition into classes of cardinal at most
the plane cap. A concurrent subfamily with one valid label is covered. -/
theorem plane_classes (L : Finset (ℂ × ℂ)) {s : ℝ} (hl : PlaneCap L s)
    (w : ℂ × ℂ → Fin 3 → ℝ) :
    ∃ V : Finset (Finset (ℂ × ℂ)), (∀ A ∈ V, (A.card : ℝ) ≤ s) ∧
    (∑ A ∈ V, A.card) ≤ L.card ∧
    ∀ p : ℂ × ℝ, ∀ J : Finset (ℂ × ℂ), J ⊆ L → J.Nonempty →
      (∀ l ∈ J, pt l p.2 = p) → (∃ u, ∀ l ∈ J, Valid w l ∧ label w l = u) →
      ∃ A ∈ V, J.card ≤ through A p := by
  classical
  let K := L.filter (Valid w)
  let S := K.image (label w)
  let A := fun u => K.filter fun l => label w l = u
  have rep (u) (hu : u ∈ S) : ∃ l ∈ K, label w l = u := mem_image.mp hu
  refine ⟨S.image A, ?_, ?_, ?_⟩
  · intro B hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨l,hk,he⟩ := rep u hu
    have hvalid := (mem_filter.mp hk).2
    refine hl u.1 (by rw [← he]; exact hvalid.1) u.2 (A u)
      ((filter_subset _ K).trans (filter_subset _ L)) ?_
    intro m hm t
    obtain ⟨hm',hm''⟩ := mem_filter.mp hm
    rw [← hm'']
    exact (mem_filter.mp hm').2.2 t
  · have inj : Set.InjOn A ↑S := by
      intro u hu v _ huv
      obtain ⟨l,hk,he⟩ := rep u hu
      have hv : l ∈ A v := huv ▸ (show l ∈ A u from mem_filter.mpr ⟨hk,he⟩)
      exact he.symm.trans (mem_filter.mp hv).2
    rw [sum_image inj]
    unfold A
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_card ((filter_subset _ K).trans (filter_subset _ L))
  · rintro p J hj ⟨l,hl'⟩ hp ⟨u,hu⟩
    have hsub (m) (hm : m ∈ J) : m ∈ K := mem_filter.mpr ⟨hj hm,(hu m hm).1⟩
    have hmem : u ∈ S := mem_image.mpr ⟨l,hsub l hl',(hu l hl').2⟩
    refine ⟨A u,mem_image_of_mem _ hmem,card_le_card ?_⟩
    intro m hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hsub m hm,(hu m hm).2⟩,
      (congrArg Prod.fst (hp m hm)).symm⟩

end PriceEntropy.Wall

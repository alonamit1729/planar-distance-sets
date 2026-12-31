module

public import Application.CommonCoordinates
import Application.RegularSegments

/-!
# The starting family in §7.1

Obtain regular segments and the actual comparison event in the original
segment law. Both orders must have retained motions. The affine equations
on every match and the estimates on subsets survive this selection.
-/
public section
open Finset Real Filter
namespace PriceEntropy

/-- The comparison event with all four endpoints retained, both segments
regular, and the remaining comparison exceptions removed. -/
@[expose] noncomputable def regularComparisons {Y : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y → ℂ) (P : Finset Y) (D : Finset (Y × Y))
    (U : Finset ((Y × Y) × (Y × Y))) :=
  (allComparisons z).filter fun q => (q.1.1,q.2.1) ∈ (P ×ˢ P) \ D ∧
    (q.1.2,q.2.2) ∈ (P ×ˢ P) \ D ∧ q ∉ U

/-- The initial motion family has bounded log moduli, and covers
the two orders on all regular comparisons outside the given exceptions. -/
theorem CommonCoordinates.exists_regular_family {Y ι : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype ι] {z : Y → ℂ} {L : ℝ}
    {J : Finset (ℂ × ℂ)} {V : ι → Y → ℂ} {u : ι → ↥J → ℂ} {P : Finset Y}
    (a : CommonCoordinates z L J V u P) (hz : Function.Injective z)
    (h₁ : 1 ≤ (log L)^3) (h₂ : (log L)^3 ≤ L^(1/100:ℝ))
    (U : Finset ((Y × Y) × (Y × Y)))
    (hm : ∀ q ∈ allComparisons z, q ∉ U → directMotion z q ∈ J ∧
      directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∈ J) :
    let h := (log L)^3
    ∃ (D : Finset (Y × Y)) (G : Finset ↥J),
      (D.card:ℝ) ≤ Fintype.card ι * (Fintype.card Y:ℝ)^2 * exp (-h) ∧
      (∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ D → ∀ i, exp (-1035*h) ≤ ‖V i x-V i y‖) ∧
      (∀ j ∈ G, ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*h) ∧
      ∀ q ∈ regularComparisons z P D U, ∃ j ∈ G, ∃ j' ∈ G,
        j.val = directMotion z q ∧ j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
        ∀ i, u i j' = -u i j := by
  classical
  intro h
  obtain ⟨D,hD,hsym,hsep,hlog⟩ := exists_regular_segments P V h₁ a.bound
    (fun i c => (a.disks i P (Subset.refl _) h le_rfl h₂ c).le)
  let G := univ.filter fun j => ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*h
  refine ⟨D,G,hD,hsep,fun _ hj => (mem_filter.mp hj).2,?_⟩
  intro q hq
  obtain ⟨hcomp,h₁',h₂',he⟩ := mem_filter.mp hq
  obtain ⟨hs,hs'⟩ := hm q hcomp he
  let j : ↥J := ⟨directMotion z q,hs⟩
  let t := ((q.1.1,q.2.2),(q.2.1,q.1.2))
  let j' : ↥J := ⟨directMotion z t,hs'⟩
  have hc := (mem_allComparisons hz).mp hcomp
  have hrev : IsComparison z t := (uniformSegmentWeight_symmetries hz hc).2.2.1
  have eqn (q : (Y × Y) × (Y × Y)) (hc : IsComparison z q)
      (g : ↥J) (he : g.val = directMotion z q) (i : ι) :
      V i q.1.2-V i q.2.2 = u i g*(V i q.1.1 - V i q.2.1) := by
    obtain ⟨t,ht⟩ := a.action i g
    have hp := (directMotion_spec hz hc).2
    rw [← he] at hp
    rw [ht _ hp.1,ht _ hp.2,add_sub_add_right_eq_sub,mul_sub]
  obtain ⟨hxy,hD₁⟩ := mem_sdiff.mp h₁'
  obtain ⟨hab,hD₂⟩ := mem_sdiff.mp h₂'
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hx',hy'⟩ := mem_product.mp hab
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,j',mem_filter.mpr ⟨mem_univ _,?_⟩,rfl,rfl,?_⟩
  · exact fun i => hlog _ hx _ hy _ hx' _ hy' hD₁ hD₂ i _ (eqn q hc j rfl i)
  · exact fun i => hlog _ hx _ hy _ hy' _ hx' hD₁ (hsym _ _ hD₂) i _ (eqn t hrev j' rfl i)
  · intro i
    apply mul_right_cancel₀ (sub_ne_zero.mpr ((a.injective i).ne hc.1))
    rw [neg_mul,← eqn q hc j rfl i,neg_sub]
    exact (eqn t hrev j' rfl i).symm

end PriceEntropy

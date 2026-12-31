module

public import Application.WallClasses
import Mathlib.Tactic.Choose

/-! # Rich points on a partitioning surface including its singular locus -/
public section
open Finset MvPolynomial
namespace PriceEntropy

/-- The wall estimate at arbitrary degree. Each assigned line is charged at
most once to its plane, and the exceptional point count costs at most
six times the degree times the number of lines divided by the threshold. -/
theorem Wall.rich_points (L : Finset (ℂ × ℂ)) (P : Finset (ℂ × ℝ))
    (F : MvPolynomial (Fin 3) ℝ) {s : ℝ} {j d : ℕ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (hs : PlaneCap L s)
    (hj : 6 ≤ j) (hr : ∀ p ∈ P, j ≤ through L p) :
    ∃ (V : Finset (Finset (ℂ × ℂ))) (E : Finset (ℂ × ℝ)),
    (∀ A ∈ V, (A.card : ℝ) ≤ s) ∧ (∑ A ∈ V, A.card) ≤ L.card ∧
    E.card * j ≤ 6*d*L.card ∧
    ∀ p ∈ P, eval (Wall.coord p) F = 0 → p ∉ E →
      ∃ A ∈ V, j ≤ 2 * through A p := by
  classical
  obtain ⟨G,a,N,c,hg,hstep,hend,hc,hdeg,hdeg'⟩ := Wall.exists_chain F hF
  choose T w ht hreg using Wall.line_pivot G a hstep hend hc
    (fun i hi => (hdeg i hi).trans hd) (fun i hi b => (hdeg' i hi b).trans hd)
  obtain ⟨V,hv,hv',hclass⟩ := Wall.plane_classes L hs w
  obtain ⟨E,he,hcount⟩ := Wall.exists_charged_points L P d j T ht hr
  refine ⟨V,E,hv,hv',he,?_⟩
  intro p hp hz hp'
  let J := L.filter fun l => Wall.pt l p.2 = p ∧ p.2 ∉ T l
  have hJ : j ≤ 2*J.card := hcount p hp hp'
  have hJ' : 3 ≤ J.card := by omega
  have hinc (l) (hl : l ∈ J) : Wall.pt l p.2 = p := (mem_filter.mp hl).2.1
  have hcom := Wall.common_plane G a w p J hJ' hinc (fun l hl =>
    hreg l p (hinc l hl) (mem_filter.mp hl).2.2 (by rwa [hg]))
  obtain ⟨A,ha,ht'⟩ := hclass p J (filter_subset _ L) (card_pos.mp (by omega)) hinc hcom
  exact ⟨A,ha,hJ.trans (Nat.mul_le_mul_left 2 ht')⟩

end PriceEntropy

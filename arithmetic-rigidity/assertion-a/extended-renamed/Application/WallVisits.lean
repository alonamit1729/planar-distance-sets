module

public import Application.WallData
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Connected.Basic
import Reusable.Algebra.CountIntervals
import Application.ChainWall
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose

/-! # Line visits to components outside a polynomial zero set -/

public section
open Finset
namespace PriceEntropy.Wall

/-- At most degree plus one distinct labels of connected components are
met by one line. Labels may be the components themselves or the sets of
lines meeting each component. -/
theorem visit_bound {α : Type*} (l : ℂ × ℂ) (F : MvPolynomial (Fin 3) ℝ)
    (I : Finset α) (J : Set (ℂ × ℝ) → α)
    (hI : ∀ A ∈ I, ∃ p : ℂ × ℝ,
      let V := connectedComponentIn {x : ℂ × ℝ | MvPolynomial.eval (coord x) F ≠ 0} p
      A = J V ∧ ∃ t, pt l t ∈ V) :
    I.card ≤ F.totalDegree + 1 := by
  let S := {x : ℂ × ℝ | MvPolynomial.eval (coord x) F ≠ 0}
  have hrep : ∀ A ∈ I, ∃ t, (cut l F).eval t ≠ 0 ∧ A = J (connectedComponentIn S (pt l t)) := by
    intro A hA
    obtain ⟨p, hV, t, ht⟩ := hI A hA
    refine ⟨t, ?_, hV.trans (congrArg J (connectedComponentIn_eq ht))⟩
    rw [cut_eval]
    exact connectedComponentIn_subset S p ht
  choose! t hn he using hrep
  refine le_trans (Polynomial.card_le_natDegree_add_one_of_root_separation
    (cut l F) I t hn ?_) (Nat.add_le_add_right (cut_degree l F) 1)
  intro A hA B hB hab hroot
  have hcont : Continuous (pt l) := by
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk
      continuous_id
  have hsub : pt l '' Set.Icc (t A) (t B) ⊆ S := by
    rintro _ ⟨u, hu, rfl⟩
    have hz := hroot u hu
    rw [cut_eval] at hz
    exact hz
  have hA' := Set.mem_image_of_mem (pt l) (Set.left_mem_Icc.mpr hab)
  have hB' := Set.mem_image_of_mem (pt l) (Set.right_mem_Icc.mpr hab)
  have hmem := (isPreconnected_Icc.image (pt l) hcont.continuousOn).subset_connectedComponentIn
    hA' hsub hB'
  exact (he A hA).trans ((congrArg J (connectedComponentIn_eq hmem)).trans (he B hB).symm)

end PriceEntropy.Wall

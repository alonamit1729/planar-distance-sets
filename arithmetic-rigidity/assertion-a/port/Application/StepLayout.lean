module

public import Application.LowerPredictor
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Affine graphs with lower triangular perturbations on a rescaled grid
-/

@[expose] public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ} {Y γ : Type}
    {L : ℕ} (p : ∀ n, PointBlock (K n) Y γ Q)

variable {α Λ : Type} [DecidableEq Y]
  (t : α → γ) (z : α → (Y × Y) × (Y × Y))
  (M : γ → Finset (Y × Y)) (S : Finset Y) {V J : ℝ} {m : ℕ}

/-- At one scale, derive the normal frames, prediction and projector
bounds from the affine law and an approximation to its slope. Only
the comparison planes need be rounded. -/
theorem CubicalLayout.of_lower
    (N E : γ → TangentSum K L →L[ℝ] TangentSum K L) (b : γ → TangentSum K L)
    (hJ : 1 ≤ J)
    (hbd : ∀ x ∈ S, ‖pointPrefix p L x‖ ≤ exp V)
    (hmatch : ∀ i, (z i).1 ∈ M (t i) ∩ (S ×ˢ S))
    (hact : ∀ j, ∀ a ∈ M j ∩ (S ×ˢ S), pointPrefix p L a.2 =
      (comparisonSlope p L j + N j + E j) (pointPrefix p L a.1) + b j)
    (hN : ∀ j (i h : Fin L), i ≤ h → ∀ v, N j (PiLp.single 2 h v) i = 0)
    (hn : ∀ j, ‖N j‖ + ‖E j‖ ≤ exp (-3 * J))
    (he : ∀ j, ∀ x ∈ S, ‖E j‖ * ‖pointPrefix p L x‖ ≤ exp (-2 * J))
    (group : α → Λ) (fine : α → Fin (Module.finrank ℝ (Past K L)) → Fin (m ^ 2))
    (cube : Past K L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (Past K L))))
    (lower : Λ → Fin (Module.finrank ℝ (Past K L)) → ℝ)
    (hm : exp J = m)
    (hidx : ∀ i r,
      lower (group i) r + (fine i r).val * exp (-J) ≤ cube (pairPrefix p L (z i).1) r ∧
      cube (pairPrefix p L (z i).1) r < lower (group i) r + ((fine i r).val + 1 : ℝ) * exp (-J))
    (hg : Function.Surjective group)
    (hside : ∀ a b, group a = group b →
      ‖(comparisonFrame p L (t a)).firstSubspace.starProjection -
        (comparisonFrame p L (t b)).firstSubspace.starProjection‖ ≤ exp (-J)) :
    Nonempty (CubicalLayout p L J V 1 3 t z M S group m fine) := by
  choose c A hs hr using fun (i : Fin L) j => exists_lower_predictor p i j
    (N j) (E j) (b j) (hN j i)
  obtain ⟨e,u,_,hu,_,hp⟩ := CubicalLayout.exists_graph_frame p M S
    (fun j => comparisonSlope p L j + N j + E j) b hact
  have hd (j : γ) : ‖(e j).firstSubspace.starProjection -
      (comparisonFrame p L j).firstSubspace.starProjection‖ ≤ exp (-3 * J) := by
    refine (hp j).trans ?_
    rw [show comparisonSlope p L j + N j + E j - comparisonSlope p L j =
      N j + E j by abel]
    exact (norm_add_le _ _).trans (hn j)
  refine ⟨⟨hbd,e,u,hu,hd,c,A,?_,?_,cube,lower,hm,hidx,hg,?_⟩⟩
  · intro i a
    rw [one_mul]
    exact (hr i (t a) (z a).1 (hact _ _ (hmatch a))).trans
      (he _ _ (mem_product.mp (mem_inter.mp (hmatch a)).2).1)
  · intro i j
    exact (hs i j).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((hn j).trans (exp_le_exp.mpr (by linarith only [hJ]))))
  · intro a b hab
    have d := dist_triangle4 (e (t a)).firstSubspace.starProjection
      (comparisonFrame p L (t a)).firstSubspace.starProjection
      (comparisonFrame p L (t b)).firstSubspace.starProjection
      (e (t b)).firstSubspace.starProjection
    simp only [dist_eq_norm] at d
    rw [norm_sub_rev (comparisonFrame p L (t b)).firstSubspace.starProjection
      (e (t b)).firstSubspace.starProjection] at d
    linarith only [d,hd (t a),hd (t b),hside a b hab,
      exp_le_exp.mpr (show -3 * J ≤ -J by linarith only [hJ])]

end PriceEntropy

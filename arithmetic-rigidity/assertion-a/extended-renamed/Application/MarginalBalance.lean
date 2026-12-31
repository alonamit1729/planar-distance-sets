module

public import Application.DirectionAtoms
public import Reusable.Analysis.AtomicBalance
public import Reusable.Analysis.HopfFrame

/-!
# A common normalization of the marginal direction law in §3.4

Having tested the paired and independent graph laws, use the resulting
strict atom bound to balance the original directions. The transformation
is independent of the incidence point. No law-independent bound on its
condition number is asserted.
-/

public section

open MeasureTheory Real Filter EuclideanGeometry Matrix
open scoped Classical

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "EndPt" => (V × V) →ₗ[ℝ] V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- A common determinant-one matrix balances the projective law whenever
all its atoms are strictly smaller than half. The mean of the normalized
rank-one projectors is exactly half the identity. -/
theorem exists_balanced_directions {ι : Type*} [Fintype ι]
    {u : ι → V} {w : ι → ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (ha : ∀ z, directionAtom u w z < 1 / 2) :
    ∃ A : Mat, let v := directionImage A ∘ u
      A.det = 1 ∧ A.IsHermitian ∧ (∀ i, ‖v i‖ = 1) ∧
      (∑ i, w i • hopfCoords (v i)) = 0 ∧
      (∑ i, w i • vecMulVec (v i).ofLp (star (v i).ofLp)) = (1 / 2 : ℝ) • (1 : Mat) := by
  have hn : ∀ i, ‖hopfCoords (u i)‖ = 1 := fun i => by rw [norm_hopfCoords, hu, one_pow]
  obtain ⟨x,hx⟩ := exists_sphereBoost_centered (hopfCoords ∘ u) w hn hw h1 ha
  let v := directionImage (spinFactor x) ∘ u
  have hv (i) : ‖v i‖ = 1 := by
    have h : 0 < ‖(spinFactor x).toEuclideanLin (u i)‖ ^ 2 := by
      rw [norm_spinFactor_sq_of_unit x (hu i)]
      exact sphereFactor_pos x (hn i)
    exact directionImage_unit (norm_pos_iff.mpr (fun hz => by simp [hz] at h))
  have hb : ∑ i, w i • hopfCoords (v i) = 0 := by
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (w i • ·) (hopfCoords_normalize_spinFactor x (hu i))
  exact ⟨spinFactor x, det_spinFactor x, conjTranspose_spinFactor x, hv, hb,
    sum_smul_vecMulVec_of_hopfCoords_eq_zero hv h1 hb⟩

/-- Uniform finite-list implication of the single-block entropy comparison.
A slack below `1 / 32` suffices for an exact common normalization. The
weights are the marginal masses of the original posterior, integrated
against the actual incidence density. -/
theorem single_block_balance {W : ℕ → Finset (Y → ℝ)}
    (hw : ∀ j, ∀ w ∈ W j, IsSliceTest w)
    (hex : ∀ n, ∀ᶠ j in atTop, normalizeSliceTest (cutGram n) ∈ W j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
    {M D : ℝ} {u : ι → V} {X C : EndPt} {b c : V → ℝ} {f : Y → ℝ} {p : Y → ι → ℝ}
    (h : BlockReference M u X C (graphMarginal u f p) b c)
    (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1) (hm : Measurable p)
    (hql : ∀ i, Integrable (fun y => (f y * p y i) * log (f y * p y i)))
    (hgl : ∀ i, Integrable (fun s => graphMarginal u f p i s * log (graphMarginal u f p i s)))
    (hfl : Integrable (fun y => f y * log (f y)))
    (_ : Integrable (fun y => f y * log (f y / (b (X y) * c (C y)))))
    (_ : 1 ≤ D) (_ : listBlockSlack M D ε (W j) u X C b c f p < 1 / 32),
    let w := fun i => ∫ y, f y * p y i
    ∃ A : Mat, let v := directionImage A ∘ u
      A.det = 1 ∧ A.IsHermitian ∧ (∀ i, ‖v i‖ = 1) ∧
      (∑ i, w i • hopfCoords (v i)) = 0 ∧
      (∑ i, w i • vecMulVec (v i).ofLp (star (v i).ofLp)) = (1 / 2 : ℝ) • (1 : Mat) := by
  filter_upwards [single_block_atoms hw hex hε] with j hj
  intro ι _ _ M D u X C b c f p h hf hf₀ hf1 hp h1 hm hql hgl hfl hI hD hS w
  obtain ⟨hn,hs,_,_,ha⟩ := hj h hf hf₀ hf1 hp h1 hm hql hgl hfl hI hD
  exact exists_balanced_directions h.unit hn hs (ha hS)

end PriceEntropy

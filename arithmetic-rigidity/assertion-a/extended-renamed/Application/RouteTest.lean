module

public import Application.PlaneSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the direction route to a finite list of slice tests

The chosen matrix is admissible for the supremum defining Price's test
functional. Thus the same bound controls every transformed test. The
unperturbed test alone suffices for an explicit estimate on the defect.
-/

public section

open Real Finset InformationTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

variable {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace K (Fin 2)}
variable {p x : ι → ℝ} {D ε A : ℝ} {B : Matrix (Fin 2) (Fin 2) K}

private theorem DirectionRoute.transformed_test (h : DirectionRoute D u p x B)
    (hu : ∀ i, ‖u i‖ = 1) (hD : 1 ≤ D) {w : V × V → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hw₀ : ∀ v : V, ‖v‖ = 1 → 0 < sliceC v w)
    (hA : ∀ T : Mat, T.det = 1 → ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) →
      (∑ i, p i * log (sliceC (u i) (w ∘ leftColumns T))) ≤ A) :
    (∑ i, p i * log (sliceC (directionImage B (u i)) w)) ≤
      A + 2 * (Module.finrank ℝ K : ℝ) * (∑ i, p i * log ‖B.toEuclideanLin (u i)‖) := by
  have hB := hA B h.determinant (h.norm.trans (exp_le_exp.mpr (by linarith only [hD])))
  have hi (i : ι) : p i * log (sliceC (u i) (w ∘ leftColumns B)) =
      p i * log (sliceC (directionImage B (u i)) w) -
        2 * (Module.finrank ℝ K : ℝ) * (p i * log ‖B.toEuclideanLin (u i)‖) := by
    have hn := h.positive i
    rw [sliceC_map (hu i) h.determinant hn hw hc,
      log_mul (inv_pos.mpr (pow_pos hn _)).ne' (hw₀ _ (directionImage_unit hn)).ne',
      log_inv, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [hi] at hB
  rw [sum_sub_distrib, ← mul_sum] at hB
  exact sub_le_iff_le_add.mp hB

/-- Price (3.6) for the finite maximum defining the transformed test
functional. The hypotheses on A use only its upper-bound property.
This also applies to perturbed tests whose values vary with direction. -/
theorem DirectionRoute.test_list (h : DirectionRoute D u p x B)
    (hu : ∀ i, ‖u i‖ = 1) (hD : 1 ≤ D)
    {W : Finset (V × V → ℝ)} (hW : W.Nonempty)
    (hw : ∀ w ∈ W, Continuous w) (hc : ∀ w ∈ W, HasCompactSupport w)
    (hw₀ : ∀ w ∈ W, ∀ v : V, ‖v‖ = 1 → 0 < sliceC v w)
    (hA : ∀ w ∈ W, ∀ T : Mat, T.det = 1 →
      ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) →
      (∑ i, p i * log (sliceC (u i) (w ∘ leftColumns T))) ≤ A) :
    let R := W.sup' hW (fun w => ∑ i, p i * log (sliceC (directionImage B (u i)) w)) -
      (1 / 2) * log ((Module.finrank ℝ K : ℝ) + 1)
    log ((Module.finrank ℝ K : ℝ) + 1) -
      4 * (Module.finrank ℝ K : ℝ) * (∑ i, p i * log ‖B.toEuclideanLin (u i)‖) +
      2 * R ≤ 2 * A := by
  have hmax : W.sup' hW (fun w => ∑ i, p i * log (sliceC (directionImage B (u i)) w)) ≤
      A + 2 * (Module.finrank ℝ K : ℝ) * (∑ i, p i * log ‖B.toEuclideanLin (u i)‖) := by
    rw [Finset.sup'_le_iff]
    intro w hmem
    exact h.transformed_test hu hD (hw w hmem) (hc w hmem) (hw₀ w hmem) (hA w hmem)
  dsimp only
  linarith only [hmax]

/-- An individual test with a uniform logarithmic lower bound controls
the gap, with the full penalty from the auxiliary antipodes. -/
theorem DirectionRoute.test_bound (h : DirectionRoute D u p x B)
    (hu : ∀ i, ‖u i‖ = 1) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hD : 1 ≤ D)
    {w : V × V → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hw₀ : ∀ v : V, ‖v‖ = 1 → 0 < sliceC v w)
    (hε : ∀ v : V, ‖v‖ = 1 → log ((Module.finrank ℝ K : ℝ) + 1) - ε ≤ 2 * log (sliceC v w))
    (hA : ∀ B : Mat, B.det = 1 → ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) →
      (∑ i, p i * log (sliceC (u i) (w ∘ leftColumns B))) ≤ A) :
    routingGap D u p (scaledPair p (directionKernel u) x) B ≤
      pairValue D p (directionKernel u) (scaledPair p (directionKernel u) x) +
        2 * A + (3 * exp (-2 * D) + ε) := by
  have htest := h.transformed_test hu hD hw hc hw₀ hA
  have hlow : (∑ i, p i * (log ((Module.finrank ℝ K : ℝ) + 1) - ε)) ≤
      ∑ i, 2 * (p i * log (sliceC (directionImage B (u i)) w)) := by
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hε _ (directionImage_unit (h.positive i))) (hp i)
  rw [← sum_mul, h1, one_mul, ← mul_sum] at hlow
  unfold routingGap
  dsimp only
  linarith only [htest, hlow]

end PriceEntropy

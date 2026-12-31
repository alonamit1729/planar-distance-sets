module

public import Application.SliceBounds
import Reusable.Analysis.BoundedSupportFunction
import Mathlib.Tactic.Positivity

/-!
# The test envelope for the single-block inequality

For a fixed list of tests take the supremum over the entire matrix family.
The posterior enters only as the coefficients of a linear functional on a
bounded set. This gives continuity in the posterior and hence measurability
without selecting a maximizing matrix.
-/

@[expose] public section

open MeasureTheory Real Matrix

namespace PriceEntropy

variable {K ι : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- A normalized nonnegative test in the single-block argument. -/
structure IsSliceTest (w : Y → ℝ) : Prop where
  cont : Continuous w
  compact : HasCompactSupport w
  nonneg : ∀ y, 0 ≤ w y
  mass : (∫ y, w y ^ (4 / 3 : ℝ)) = 1

/-- Each vector uses the same test and the same matrix for every direction label. -/
def sliceLogVectors (D : ℝ) (u : ι → V) (W : Finset (Y → ℝ)) : Set (ι → ℝ) :=
  {x | ∃ w ∈ W, ∃ B : Mat, B.det = 1 ∧
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) ∧
    x = fun i => log (sliceC (u i) (w ∘ leftColumns B))}

/-- The identity transform is admissible throughout the truncation range. -/
theorem sliceLogVectors_nonempty {D : ℝ} {u : ι → V} {W : Finset (Y → ℝ)}
    (hD : 1 ≤ D) (hne : W.Nonempty) : (sliceLogVectors D u W).Nonempty := by
  obtain ⟨w, hw⟩ := hne
  refine ⟨_, w, hw, 1, det_one, ?_, rfl⟩
  have hD' : 0 ≤ D := zero_le_one.trans hD
  refine le_trans ?_ (one_le_exp (by positivity))
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖(1 : Mat).toEuclideanLin v‖ ≤ 1 * ‖v‖
  simp

/-- A common bound on all log scores in the list and its admissible transforms. -/
theorem sliceLogVectors_bounded {D : ℝ} {u : ι → V} {W : Finset (Y → ℝ)}
    (hu : ∀ i, ‖u i‖ = 1) (hne : W.Nonempty) (hw : ∀ w ∈ W, IsSliceTest w) :
    ∃ L : ℝ, ∀ x ∈ sliceLogVectors D u W, ∀ i, |x i| ≤ L := by
  have h (w : W) := bounded_log_sliceC D (hw w w.property).cont
    (hw w w.property).compact (hw w w.property).nonneg (hw w w.property).mass
  choose l hl using h
  obtain ⟨v, _, hv⟩ := W.attach.exists_max_image l (Finset.attach_nonempty_iff.mpr hne)
  refine ⟨l v, ?_⟩
  rintro _ ⟨w, hw', B, hdet, hB, rfl⟩ i
  exact (hl ⟨w, hw'⟩ (u i) (hu i) B hdet hB).2.trans
    (hv ⟨w, hw'⟩ (Finset.mem_attach _ _))

variable [Fintype ι]

/-- Supremum of the posterior-averaged log scores over admissible transforms
of a finite family of tests. -/
noncomputable def sliceEnvelope (D : ℝ) (u : ι → V) (W : Finset (Y → ℝ)) (p : ι → ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ => ∑ i, p i * x i) '' sliceLogVectors D u W)

/-- The actual supremum satisfies both envelope conditions in the single-block
inequality. Only the conditional labels need to be measurable. -/
theorem sliceEnvelope_spec {D : ℝ} {u : ι → V} {W : Finset (Y → ℝ)}
    {f : Y → ℝ} {p : Y → ι → ℝ}
    (hD : 1 ≤ D) (hu : ∀ i, ‖u i‖ = 1) (hne : W.Nonempty) (hw : ∀ w ∈ W, IsSliceTest w)
    (hf : Integrable f) (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1) (hm : Measurable p) :
    Integrable (fun y => f y * sliceEnvelope D u W (p y)) ∧
      (∀ w ∈ W, ∀ y, ∀ B : Mat, B.det = 1 →
        ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) →
        (∑ i, p y i * log (sliceC (u i) (w ∘ leftColumns B))) ≤ sliceEnvelope D u W (p y)) := by
  have hs := sliceLogVectors_nonempty (u := u) hD hne
  obtain ⟨L, hb⟩ := sliceLogVectors_bounded (D := D) hu hne hw
  have hc : Continuous (sliceEnvelope D u W) := Set.continuous_csSup_sum_mul hs hb
  constructor
  · refine hf.mul_bdd (c := L) (hc.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact Set.abs_csSup_sum_mul_le hs hb (hp y) (h1 y)
  · intro w hw' y B hdet hB
    exact Set.le_csSup_sum_mul hs hb (p y)
      (x := fun i => log (sliceC (u i) (w ∘ leftColumns B))) ⟨w, hw', B, hdet, hB, rfl⟩

end PriceEntropy

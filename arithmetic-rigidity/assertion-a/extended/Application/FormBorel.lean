module

public import Application.ConditionalPlanes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Measurable structure of the plane form parameter

On the level set of determinant one, the positive semidefinite cone
consists of positive definite matrices. This gives a closed realization of
the state variable used for disintegration in the conditional pair law.
-/

public section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace PriceEntropy

variable (K : Type*) [RCLike K]

private theorem measurableSet_planeForm :
    MeasurableSet {a : Fin 2 → Fin 2 → K |
      (Matrix.of a).PosDef ∧ (Matrix.of a).det = 1} := by
  have hc : IsClosed {A : Matrix (Fin 2) (Fin 2) K | A.PosSemidef ∧ A.det = 1} :=
    isClosed_setOfPred_posSemidef.inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have h : {A : Matrix (Fin 2) (Fin 2) K | A.PosDef ∧ A.det = 1} =
      {A : Matrix (Fin 2) (Fin 2) K | A.PosSemidef ∧ A.det = 1} := by
    ext A
    exact ⟨fun ha => ⟨ha.1.posSemidef, ha.2⟩,
      fun ha => ⟨ha.1.posDef_iff_det_ne_zero.mpr (ha.2.trans_ne one_ne_zero), ha.2⟩⟩
  rw [← h] at hc
  exact (Matrix.measurable_of (Fin 2) (Fin 2) K) hc.measurableSet

/-- The entrywise measurable space of determinant-one positive forms is
standard Borel, as needed for regular conditional distributions. -/
theorem standardBorelSpace_planeForm : StandardBorelSpace (PlaneForm K) :=
  (measurableSet_planeForm K).standardBorel

/-- The identity matrix supplies a fallback state for disintegration. -/
theorem nonempty_planeForm : Nonempty (PlaneForm K) :=
  ⟨⟨Matrix.of.symm 1, by rw [Equiv.apply_symm_apply]; exact ⟨PosDef.one, det_one⟩⟩⟩

/-- Forgetting the positivity and determinant witnesses is a measurable embedding. -/
theorem embedding_planeForm :
    MeasurableEmbedding (fun a : PlaneForm K => Matrix.of a.val) :=
  (Matrix.ofMeasurableEquiv (Fin 2) (Fin 2) K).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (measurableSet_planeForm K))

end PriceEntropy

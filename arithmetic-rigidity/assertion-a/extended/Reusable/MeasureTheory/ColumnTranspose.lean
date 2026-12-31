module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transposition of a pair of Euclidean columns preserves real volume
-/

@[expose] public section

namespace MeasureTheory

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "L" => WithLp 2 (V × V)

/-- Repackage two columns of a square matrix as its two rows. -/
noncomputable def transposeColumns (x : V × V) : V × V :=
  (!₂[x.1 0, x.2 0], !₂[x.1 1, x.2 1])

private noncomputable def columnIso : L ≃ₗᵢ[ℝ] L where
  toFun x := WithLp.toLp 2 (transposeColumns x.ofLp)
  invFun x := WithLp.toLp 2 (transposeColumns x.ofLp)
  left_inv x := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  right_inv x := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  map_smul' r x := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change (‖x.fst 0‖^2 + ‖x.snd 0‖^2) + (‖x.fst 1‖^2 + ‖x.snd 1‖^2) = _
    ring

variable [MeasurableSpace (EuclideanSpace K (Fin 2))] [BorelSpace (EuclideanSpace K (Fin 2))]

/-- Transposition preserves the product of real Euclidean volumes. -/
theorem volume_preserving_transposeColumns :
    MeasurePreserving (transposeColumns (K := K)) volume volume :=
  (WithLp.volume_preserving_ofLp V V).comp
    ((columnIso (K := K)).measurePreserving.comp (WithLp.volume_preserving_toLp V V))

/-- Transposition is a measurable embedding. -/
theorem measurableEmbedding_transposeColumns :
    MeasurableEmbedding (transposeColumns (K := K)) :=
  (MeasurableEquiv.toLp 2 (V × V)).symm.measurableEmbedding.comp
    ((columnIso (K := K)).toMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (V × V)).measurableEmbedding)

end MeasureTheory

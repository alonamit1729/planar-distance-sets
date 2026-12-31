module

public import Reusable.Probability.MatrixDensity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The endpoint contradiction after identifying the density

Price v1, Section 3.5, lines 1441–1462. The identification of the density after
an affine change of coordinates is the input. Neither independence of graph labels
nor a limiting argument is formalized in this file.
-/

public section

open MeasureTheory ProbabilityTheory Module Matrix Function

namespace PriceEntropy

variable {K E F : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]

local notation "M" => Matrix (Fin 2) (Fin 2) K

omit [MeasurableSpace K] [BorelSpace K] in
private theorem transport_image (e : M ≃ᵃ[ℝ] M) (X : M →ₗ[ℝ] E) :
    ∃ A : M →ₗ[ℝ] X.range, Surjective A ∧ ∃ g : E → X.range, Measurable g ∧
      ⇑A ∘ ⇑e = g ∘ ⇑X := by
  let A := X.rangeRestrict.comp e.linear.symm.toLinearMap
  let r := X.range.subtype.leftInverse
  refine ⟨A, X.surjective_rangeRestrict.comp e.linear.symm.surjective,
    fun w => r w + A (e 0), (r.continuous_of_finiteDimensional.add continuous_const).measurable,
    ?_⟩
  funext z
  have he : e z = e.linear z + e 0 := by simpa using e.map_vadd (0 : M) z
  have hr : r (X z) = X.rangeRestrict z :=
    LinearMap.leftInverse_apply_of_inj X.range.ker_subtype (X.rangeRestrict z)
  change A (e z) = r (X z) + A (e 0)
  rw [he, map_add, hr]
  change X.rangeRestrict (e.linear.symm (e.linear z)) + _ = _
  rw [LinearEquiv.symm_apply_apply]

/-- A finite law with the density (3.16) after an invertible real affine transformation
cannot have independent linear images of ranks twice the real dimension of the field.
The codomains may be larger than the images. -/
theorem limiting_density_excludes_independent_endpoints
    {μ P : Measure M} [μ.IsAddHaarMeasure] [IsFiniteMeasure P]
    (e : M ≃ᵃ[ℝ] M) {c : ℝ} (hc : 0 < c)
    (hd : P.map e = μ.withDensity fun Z =>
      ENNReal.ofReal (c / RCLike.re (1 + Z * Zᴴ).det ^ (2 * finrank ℝ K)))
    (X : M →ₗ[ℝ] E) (Y : M →ₗ[ℝ] F)
    (hx : finrank ℝ X.range = 2 * finrank ℝ K)
    (hy : finrank ℝ Y.range = 2 * finrank ℝ K) :
    ¬IndepFun X Y P := by
  intro hi
  have hm : 0 < 2 * finrank ℝ K := Nat.mul_pos (by decide) finrank_pos
  have : Nontrivial X.range := (finrank_pos_iff (R := ℝ)).mp (hx.symm ▸ hm)
  have : Nontrivial Y.range := (finrank_pos_iff (R := ℝ)).mp (hy.symm ▸ hm)
  have hdim : finrank ℝ M = finrank ℝ (X.range × Y.range) := by
    rw [finrank_matrix, finrank_prod, hx, hy, Fintype.card_fin]
    omega
  obtain ⟨A, ha, g, hg, he⟩ := transport_image e X
  obtain ⟨B, hb, k, hk, hf⟩ := transport_image e Y
  apply not_indepFun_of_det_one_add_mul_conjTranspose_density hc hm.ne' hd ha hb hdim
  have hcomp : IndepFun (⇑A ∘ ⇑e) (⇑B ∘ ⇑e) P := by
    rw [he, hf]
    exact hi.comp hg hk
  have hme : Measurable e := by
    have heq : ⇑e = fun z => e.linear z + e 0 := by
      funext z
      simpa using e.map_vadd (0 : M) z
    rw [heq]
    exact (e.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  have hA := A.continuous_of_finiteDimensional.measurable hs
  have hB := B.continuous_of_finiteDimensional.measurable ht
  rw [Measure.map_apply hme (hA.inter hB), Measure.map_apply hme hA, Measure.map_apply hme hB]
  exact hcomp.measure_inter_preimage_eq_mul s t hs ht

end PriceEntropy

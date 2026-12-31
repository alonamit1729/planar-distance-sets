module

public import Application.AffineEndpoints
public import Application.BlockReference
public import Reusable.InformationTheory.DensityKL

/-!
# The endpoint information term before and after normalization

The log ratio in the single-block estimate equals relative entropy of
the joint endpoint law against the two given references. When they are
the actual marginals it is mutual information. This remains the exact
value for the complementary linear coordinates on any affinely changed
matrix law.
-/

public section

open MeasureTheory Real InformationTheory

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [Fintype ι]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Relative entropy against the independent endpoint references is
exactly the integrated log ratio in the finite-list bound. The reference
densities need not be the true marginals. -/
theorem BlockReference.endpoint_klDiv {M : ℝ} {u : ι → V} {X C : EndPt}
    {a : ι → V → ℝ} {b c : V → ℝ} (h : BlockReference M u X C a b c)
    {f : Y → ℝ} (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y))))) :
    let P := volume.withDensity (fun y => ENNReal.ofReal (f y))
    let Q := (volume.withDensity (fun s => ENNReal.ofReal (b s))).prod
      (volume.withDensity (fun t => ENNReal.ofReal (c t)))
    let I := ∫ y, f y * log (f y / (b (X y) * c (C y)))
    0 ≤ I ∧ klDiv (P.map (fun y => (X y,C y))) Q = ENNReal.ofReal I := by
  intro P Q I
  let g := fun y => b (X y) * c (C y)
  let F := fun y => (X y, C y)
  have he : MeasurableEmbedding F :=
    (LinearEquiv.ofBijective (X.prod C)
      (orthogonal_endpoints_bijective h.orthogonal)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hv : MeasurePreserving F volume volume := volume_preserving_prod_of_norm_sq h.orthogonal
  obtain ⟨hg,hm⟩ := integrable_mul_prod_of_norm_sq h.orthogonal h.first_int h.second_int
  rw [h.first_mass, h.second_mass, mul_one] at hm
  have hg₀ : ∀ y, 0 < g y := fun y => mul_pos (h.first_pos _) (h.second_pos _)
  obtain ⟨hi,hk⟩ := klDiv_withDensity_ofReal hf hg (ae_of_all _ fun y => (hf₀ y).le)
    (ae_of_all _ hg₀) (hf1.trans hm.symm) hI
  let L := volume.withDensity (fun y => ENNReal.ofReal (g y))
  have hQ : L.map F = Q := by
    unfold Q
    rw [prod_withDensity₀ h.first_int.aemeasurable.ennreal_ofReal
      h.second_int.aemeasurable.ennreal_ofReal]
    ext s hs
    unfold L
    rw [he.map_apply, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs]
    simp only [g, ENNReal.ofReal_mul (h.first_pos _).le]
    exact hv.setLIntegral_comp_preimage_emb he
      (fun z => ENNReal.ofReal (b z.1) * ENNReal.ofReal (c z.2)) s
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ fun y => (hf₀ y).le) hf1
  have : IsProbabilityMeasure L := hg.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ fun y => (hg₀ y).le) hm
  refine ⟨hi, ?_⟩
  rw [← hQ]
  exact (he.klDiv_map P L).trans hk

/-- With the actual two marginal densities, the original log ratio
computes the mutual information of the complementary coordinates on
the normalized matrix law. Both matrices and the translation are free. -/
theorem BlockReference.affine_endpoint_information {M : ℝ} {u : ι → V} {X C : EndPt}
    {a : ι → V → ℝ} {b c : V → ℝ} (h : BlockReference M u X C a b c)
    {f : Y → ℝ} (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y)))))
    {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0) (T : Y) :
    let P := volume.withDensity (fun y => ENNReal.ofReal (f y))
    let ν := P.map (affineColumns A R T)
    let e := columnsLinearEquiv hA hR
    let X' := X.comp e.symm.toLinearMap
    let C' := C.comp e.symm.toLinearMap
    let I := ∫ y, f y * log (f y / (b (X y) * c (C y)))
    P.map X = volume.withDensity (fun s => ENNReal.ofReal (b s)) →
    P.map C = volume.withDensity (fun t => ENNReal.ofReal (c t)) →
      Function.Bijective (X'.prod C') ∧ 0 ≤ I ∧
      klDiv (ν.map (fun z => (X' z,C' z))) ((ν.map X').prod (ν.map C')) = ENNReal.ofReal I := by
  intro P ν e X' C' I hb hc
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ fun y => (hf₀ y).le) hf1
  obtain ⟨hi,hk⟩ := h.endpoint_klDiv hf hf₀ hf1 hI
  obtain ⟨he,ht⟩ := affine_endpoint_transport hA hR T h.orthogonal
  refine ⟨he, hi, (ht P).1.trans ?_⟩
  rw [hb, hc]
  exact hk

end PriceEntropy

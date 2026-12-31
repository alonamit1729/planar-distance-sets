module

public import Application.JointMoment
public import Application.FormBorel
public import Reusable.MeasureTheory.WeightedMarginalRN
public import Application.MomentPositivity

/-!
# The conditional density identity on plane forms

Disintegrate the recovered joint moment, retaining both direction
variables in a single product until the final a.e. statement. Work
with nonnegative extended integrals throughout the cancellation.
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 780000
open MeasureTheory ProbabilityTheory Matrix RCLike Metric Filter Topology
open scoped ComplexOrder ENNReal
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "R" => (Measure.prod σ (volume : Measure V))
local notation "Λ" => (Measure.prod (Measure.prod σ σ) (volume : Measure Y))
local notation "β" => Module.finrank ℝ K

/-- The real representative of the point density used in (3.12) and (3.13). -/
noncomputable def pointDensity (ν : Measure Y) (y : Y) : ℝ :=
  (ν.rnDeriv volume y).toReal

/-- Moving to the full matrix space leaves just the dimension constant
outside the second moment. The integrals here need not be finite. -/
theorem lintegral_formMoment (κ : Kernel (Y) (PlaneForm K)) (y : Y) (u v : Z) :
    ∫⁻ G, formMoment ((y,G),u,v) ∂κ y =
    ENNReal.ofReal ((β : ℝ) + 1) *
    ∫⁻ H, ENNReal.ofReal (gramJacSq H u * gramJacSq H v)
      ∂(κ.map (fun G => Matrix.of G.val)) y := by
  have hb := embedding_planeForm K
  rw [Kernel.map_apply κ hb.measurable, hb.lintegral_map,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro G
  simp only [formMoment, mul_assoc, ENNReal.ofReal_mul (show 0 ≤ (β : ℝ) + 1 by positivity)]

/-- Formula (3.12) as a conditional integral. The exceptional set of
directions may vary with the point. No moment assumption on the form
kernel is needed. -/
theorem conditional_moment_identity
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {γ : Measure (Z × V)} [IsProbabilityMeasure γ]
    (κ : Kernel (Y) (PlaneForm K)) [IsMarkovKernel κ]
    (hν : ν ≪ volume) (hv : (volume : Measure Y) ≪ ν) (hg : R ≪ γ)
    (he : (Λ).withDensity (labelMoment γ) =
      (((ν ⊗ₘ κ).prod ((σ).prod σ)).withDensity formMoment).map forgetForm) :
    ∀ᵐ y ∂(volume : Measure Y), ∀ᵐ u ∂σ, ∀ᵐ v ∂σ,
      ∫⁻ H, ENNReal.ofReal (gramJacSq H u * gramJacSq H v)
        ∂(κ.map (fun G => Matrix.of G.val)) y =
      ENNReal.ofReal ((((β : ℝ) + 1) * pointDensity ν y)⁻¹) *
        ENNReal.ofReal (labelValue γ y u * labelValue γ y v) := by
  have hd := Measure.ae_of_weighted_marginal ν volume κ ((σ).prod σ) hν
    (measurable_formMoment K) (measurable_labelMoment γ) he
  filter_upwards [hd, Measure.rnDeriv_pos' hv, ν.rnDeriv_lt_top volume,
    hv.ae_le (ae_label_rn_pos_finite hν hg)] with y hy hpos hfin hrow
  have hk : 0 < (β : ℝ) + 1 := by positivity
  have hf : 0 < pointDensity ν y := ENNReal.toReal_pos_iff.mpr ⟨hpos,hfin⟩
  have hm := mul_pos hk hf
  filter_upwards [Measure.ae_ae_of_ae_prod hy, hrow] with u hu huf
  filter_upwards [hu, hrow] with v huv hvf
  rw [labelMoment_eq_of_lt_top γ y u v huf.2 hvf.2, lintegral_formMoment] at huv
  rw [← mul_assoc, mul_comm (ν.rnDeriv volume y)] at huv
  rw [ENNReal.ofReal_inv_of_pos hm, huv]
  have hc : ENNReal.ofReal (((β : ℝ) + 1) * pointDensity ν y) =
      ENNReal.ofReal ((β : ℝ) + 1) * ν.rnDeriv volume y := by
    rw [ENNReal.ofReal_mul hk.le, pointDensity, ENNReal.ofReal_toReal hfin.ne]
  rw [← hc, ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top]

end PriceEntropy

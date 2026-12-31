module

public import Application.HopfVolume
public import Application.HopfSection
public import Application.Offset
import Reusable.MeasureTheory.SphereAE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lifting offset factorization from directions to all vector parameters

The projective section supplies a single representative of each class.
For a scalar multiple the offset scales linearly, while the form scales by
the squared norm. The new factor absorbs both changes. This argument only
uses row-wise almost-everywhere statements.
-/

public section

open Metric EuclideanGeometry MeasureTheory Matrix RCLike

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "S" => hopfSection K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

private theorem offset_smul_left (c : K) (u : V) (y : Y) :
    offset (c • u) y = c • offset u y := by
  ext i
  fin_cases i <;> simp [offset] <;> ring

/-- If quadratic evaluations depend only on the offset for almost every
chosen projective representative, the same holds for volume-almost every
vector. The factors can depend on the vector with no measurability in the
parameter. -/
theorem ae_offset_factors_of_section {B : Y → Mat}
    (h : ∀ᵐ u ∂σ, ∃ f : V → ℝ, ∀ᵐ y ∂(volume : Measure Y),
      re (star (S u).val.ofLp ⬝ᵥ (B y *ᵥ (S u).val.ofLp)) = f (offset (S u).val y)) :
    ∀ᵐ u ∂(volume : Measure V), ∃ f : V → ℝ, ∀ᵐ y ∂(volume : Measure Y),
      re (star u.ofLp ⬝ᵥ (B y *ᵥ u.ofLp)) = f (offset u y) := by
  rw [← map_hopfProjection K] at h
  have h' := ae_of_ae_map (H).continuous.measurable.aemeasurable h
  unfold Measure.unitSphereProbability at h'
  dsimp only at h'
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))] at h'
  apply Measure.ae_of_ae_toSphere_smul
  filter_upwards [h'] with x hx
  intro r hr
  obtain ⟨f, hf⟩ := hx
  obtain ⟨c, hc, he⟩ := exists_unit_smul_of_hopfCoords_eq
    (mem_sphere_zero_iff_norm.mp (S (H x)).prop)
    (mem_sphere_zero_iff_norm.mp x.prop)
    (congrArg Subtype.val (hopfProjection_section K (H x)))
  let a := (r : K) * c
  have ha : a ≠ 0 := mul_ne_zero (RCLike.ofReal_ne_zero.mpr hr.ne')
    (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))
  have hu : r • x.val = a • (S (H x)).val := by
    rw [show a = (r : K) * c from rfl, mul_smul, ← he]
    exact PiLp.ext fun i => RCLike.real_smul_eq_coe_mul _ _
  have hs : star a * a = ((‖a‖ ^ 2 : ℝ) : K) := by
    change (starRingEnd K) a * a = _
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  refine ⟨fun z => ‖a‖ ^ 2 * f (a⁻¹ • z), ?_⟩
  filter_upwards [hf] with y hy
  rw [hu, offset_smul_left, inv_smul_smul₀ ha, WithLp.ofLp_smul, star_smul,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, hs, smul_eq_mul,
    RCLike.re_ofReal_mul, hy]

end PriceEntropy

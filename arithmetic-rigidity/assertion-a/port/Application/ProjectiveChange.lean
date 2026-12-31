module

public import Application.HopfSection
public import Application.AffineOffsets
public import Application.PairTarget
public import Reusable.Analysis.IncidenceDef
import Mathlib.Topology.Instances.Matrix

/-!
# Projective change of variables in unit coordinates

The measurable section is only used to define the map. Its action on a
lift and its real stretch are independent of the chosen phase.
-/

@[expose] public section

open MeasureTheory Metric Matrix EuclideanGeometry
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "S" => hopfSection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "β" => Module.finrank ℝ K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

/-- Forward change on the unit sphere. -/
noncomputable def liftChange {L : Mat} (hL : L.det = 1) (x : X) : X :=
  ⟨directionImage L x.val, mem_sphere_zero_iff_norm.mpr
    (directionImage_unit (column_stretch_pos (hL.trans_ne one_ne_zero)
      (mem_sphere_zero_iff_norm.mp x.prop)))⟩

/-- The induced map in Hopf coordinates. -/
noncomputable def projectiveChange {L : Mat} (hL : L.det = 1) (z : Z) : Z :=
  H (liftChange hL (S z))

/-- Jacobian for a determinant-one matrix acting on directions. -/
noncomputable def projectiveJac (B : Mat) (z : Z) : ℝ :=
  (‖B.toEuclideanLin (S z).val‖ ^ (2 * β))⁻¹

theorem projectiveJac_nonneg (B : Mat) (z : Z) : 0 ≤ projectiveJac B z :=
  inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)

private theorem phase_section (x : X) :
    ∃ c : K, ‖c‖ = 1 ∧ (S (H x)).val = c • x.val := by
  refine exists_unit_smul_of_hopfCoords_eq (mem_sphere_zero_iff_norm.mp x.prop)
    (mem_sphere_zero_iff_norm.mp (S (H x)).prop) ?_
  exact congrArg Subtype.val (hopfProjection_section K (H x)).symm

theorem projectiveChange_hopf {L : Mat} (hL : L.det = 1) (x : X) :
    projectiveChange hL (H x) = H (liftChange hL x) := by
  obtain ⟨c,hc,he⟩ := phase_section x
  apply Subtype.ext
  change hopfCoords (directionImage L (S (H x)).val) = hopfCoords (directionImage L x.val)
  rw [he, directionImage, map_smul, norm_smul, hc, one_mul, smul_comm _ c,
    hopfCoords_smul, hc, one_pow, one_smul]
  rfl

theorem projectiveJac_hopf (B : Mat) (x : X) :
    projectiveJac B (H x) = (‖B.toEuclideanLin x.val‖ ^ (2 * β))⁻¹ := by
  obtain ⟨c,hc,he⟩ := phase_section x
  rw [projectiveJac, he, map_smul, norm_smul, hc, one_mul]

theorem det_inv_one {L : Mat} (hL : L.det = 1) : L⁻¹.det = 1 := by
  rw [Matrix.det_nonsing_inv, hL, Ring.inverse_one]

theorem projectiveChange_inv {L : Mat} (hL : L.det = 1) (z : Z) :
    projectiveChange (det_inv_one hL) (projectiveChange hL z) = z := by
  have h := projectiveChange_hopf (det_inv_one hL) (liftChange hL (S z))
  refine h.trans ((congrArg (H) ?_).trans (hopfProjection_section K z))
  exact Subtype.ext (directionImage_inv (hL.trans_ne one_ne_zero)
    (mem_sphere_zero_iff_norm.mp (S z).prop))

/-- Resolve the limiting incidence relation after any scalar
renormalization to determinant one. No phase of either lift is prescribed. -/
theorem projectiveChange_incident {L M : Mat} (hL : L.det = 1) {x w : X}
    {c : K} (he : L = c • M) (hi : projectiveIncidence M x.val w.val) :
    projectiveChange hL (H x) = H w := by
  rw [projectiveChange_hopf]
  apply Subtype.ext
  have h : L.toEuclideanLin x.val = c • M.toEuclideanLin x.val := by
    rw [he, map_smul, LinearMap.smul_apply]
  have hz : directionImage L x.val 0 * w.val 1 - directionImage L x.val 1 * w.val 0 = 0 := by
    unfold projectiveIncidence at hi
    simp only [directionImage, h, PiLp.smul_apply, smul_eq_mul, mul_assoc,
      ← mul_sub, hi, mul_zero]
  have hd := dist_hopfCoords_sq (mem_sphere_zero_iff_norm.mp (liftChange hL x).prop)
    (mem_sphere_zero_iff_norm.mp w.prop)
  change dist (hopfCoords (directionImage L x.val)) (hopfCoords w.val) ^ 2 / 4 =
    ‖directionImage L x.val 0 * w.val 1 - directionImage L x.val 1 * w.val 0‖ ^ 2 at hd
  rw [hz] at hd
  change hopfCoords (directionImage L x.val) = hopfCoords w.val
  simpa [div_eq_zero_iff, sq] using hd

local notation "D" => Fin 2 → Fin 2 → K
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_sl_inv {L : Ω → Mat} (hL : ∀ t, (L t).det = 1)
    (hm : Measurable (fun t => Matrix.of.symm (L t))) :
    Measurable (fun t => Matrix.of.symm ((L t)⁻¹)) := by
  have hc : Continuous (fun a : D => Matrix.of a) := continuous_id
  have ha : Continuous (fun a : D => Matrix.of.symm (Matrix.of a).adjugate) :=
    hc.matrix_adjugate
  simp only [Matrix.inv_def, hL, Ring.inverse_one, one_smul]
  exact ha.measurable.comp hm

set_option maxHeartbeats 600000 in
/-- Joint measurable evaluation on the Borel section. -/
theorem measurable_section_action {L : Ω → Mat} {z : Ω → Z} (hm : Measurable (fun t => Matrix.of.symm (L t)))
    (hz : Measurable z) : Measurable (fun t => (L t).toEuclideanLin (S (z t)).val) := by
  have hc : Continuous (fun a : (D) × V => Matrix.of a.1) := continuous_fst
  have hv : Continuous (fun a : (D) × V => a.2.ofLp) :=
    continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have he : Continuous (fun a : (D) × V => (Matrix.of a.1).toEuclideanLin a.2) :=
    (PiLp.continuous_toLp 2 _).comp (hc.matrix_mulVec hv)
  have hh : Measurable (fun t => (S (z t)).val) :=
    measurable_subtype_coe.comp ((measurable_hopfSection K).comp hz)
  have hpair : Measurable (fun t => (Matrix.of.symm (L t), (S (z t)).val)) := hm.prodMk hh
  have e := he.measurable.comp hpair
  simp only [Function.comp_def, Equiv.apply_symm_apply] at e
  exact e

theorem measurable_projectiveChange {L : Ω → Mat} {z : Ω → Z} (hL : ∀ t, (L t).det = 1)
    (hm : Measurable (fun t => Matrix.of.symm (L t))) (hz : Measurable z) :
    Measurable (fun t => projectiveChange (L := L t) (hL t) (z t)) := by
  have hv := measurable_section_action hm hz
  have hK : Measurable (fun t => (↑‖(L t).toEuclideanLin (S (z t)).val‖ : K)) :=
    RCLike.continuous_ofReal.measurable.comp hv.norm
  have hd : Measurable (fun t => directionImage (L t) (S (z t)).val) := hK.inv.smul hv
  have hx : Measurable (fun t => liftChange (L := L t) (hL t) (S (z t))) := hd.subtype_mk
  exact (H).continuous.measurable.comp hx

theorem measurable_projectiveJac {L : Ω → Mat} {z : Ω → Z} (hm : Measurable (fun t => Matrix.of.symm (L t)))
    (hz : Measurable z) : Measurable (fun t => projectiveJac (L t) (z t)) :=
  ((measurable_section_action hm hz).norm.pow_const _).inv

end PriceEntropy

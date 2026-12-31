module

public import Application.PlaneEquivalence
public import Application.ProjectiveJacobian
import Reusable.LinearAlgebra.Matrix.Shear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Translating projective row coordinates

The two row coefficients are measurable functions of the direction. Their
ratio cancels the choice of phase of the varying lift. All its translations
are induced by determinant-one projective maps, so the single-direction
Jacobian suffices for transporting null sets of this ratio.
-/

@[expose] public section

open MeasureTheory Metric Matrix EuclideanGeometry

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => (V × V)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "S" => hopfSection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- The signed determinant in the fixed measurable section. -/
noncomputable def sectionDet (u v : Z) : K :=
  (S u).val 0 * (S v).val 1 - (S u).val 1 * (S v).val 0

/-- Different projective directions have linearly independent lifts. -/
theorem sectionDet_ne {u v : Z} (h : u ≠ v) : sectionDet u v ≠ 0 := by
  have hf (z : Z) : hopfCoords (S z).val = z.val :=
    congrArg Subtype.val (hopfProjection_section K z)
  have hd := hopf_chord (mem_sphere_zero_iff_norm.mp (S u).prop)
    (mem_sphere_zero_iff_norm.mp (S v).prop)
  rw [hf, hf] at hd
  have hi := (inner_lt_one_iff_real_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.prop)
    (mem_sphere_zero_iff_norm.mp v.prop)).mpr (show u.val ≠ v.val from fun e => h (Subtype.ext e))
  have hp : 0 < ‖sectionDet u v‖ ^ 2 := hd ▸ div_pos (sub_pos.mpr hi) zero_lt_two
  intro he
  simp [he] at hp

private theorem measurable_sectionDet {Ω : Type*} [MeasurableSpace Ω] {u v : Ω → Z}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun a => sectionDet (u a) (v a)) := by
  have hc (i : Fin 2) : Measurable (fun z : Z => (S z).val i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      (measurable_subtype_coe.comp (measurable_hopfSection K))
  exact (((hc 0).comp hu).mul ((hc 1).comp hv)).sub (((hc 1).comp hu).mul ((hc 0).comp hv))

/-- Coefficient of the first offset row. -/
noncomputable def rowS (u v w : Z) : K := sectionDet w v / sectionDet u v

/-- Coefficient of the second offset row. -/
noncomputable def rowT (u v w : Z) : K := sectionDet u w / sectionDet u v

theorem measurable_rowS (u v : Z) : Measurable (rowS u v) :=
  (measurable_sectionDet (u := id) (v := fun _ => v) measurable_id measurable_const).div_const _

theorem measurable_rowT (u v : Z) : Measurable (rowT u v) :=
  (measurable_sectionDet (u := fun _ => u) (v := id) measurable_const measurable_id).div_const _

theorem rowS_ne {u v w : Z} (huv : u ≠ v) (hwv : w ≠ v) : rowS u v w ≠ 0 :=
  div_ne_zero (sectionDet_ne hwv) (sectionDet_ne huv)

theorem rowT_ne {u v w : Z} (huv : u ≠ v) (hwu : w ≠ u) : rowT u v w ≠ 0 :=
  div_ne_zero (sectionDet_ne hwu.symm) (sectionDet_ne huv)

/-- A simultaneous measurable choice of coefficients, valid even when
the third direction is one of the original two. -/
theorem planeRow_eq {u v : Z} (huv : u ≠ v) (w : Z) (y : Y) :
    planeRow (w, y) = rowS u v w • planeRow (u, y) + rowT u v w • planeRow (v, y) := by
  ext i
  fin_cases i <;> simp [planeRow, offset, rowS, rowT] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff (sectionDet_ne huv)] <;>
    unfold sectionDet <;> ring

private theorem section_smul {L : Mat} (hL : L.det = 1) (w : Z) :
    ∃ a : K, a ≠ 0 ∧ (S (projectiveChange hL w)).val = a • L.toEuclideanLin (S w).val := by
  let x := liftChange hL (S w)
  let z := projectiveChange hL w
  have hz : hopfCoords x.val = hopfCoords (S z).val :=
    congrArg Subtype.val (hopfProjection_section K z).symm
  obtain ⟨b, _, hb⟩ := exists_unit_smul_of_hopfCoords_eq
    (mem_sphere_zero_iff_norm.mp x.prop) (mem_sphere_zero_iff_norm.mp (S z).prop) hz
  change (S z).val = b • ((‖L.toEuclideanLin (S w).val‖ : K)⁻¹ • L.toEuclideanLin (S w).val) at hb
  rw [smul_smul] at hb
  refine ⟨_, ?_, hb⟩
  intro h
  have hn := mem_sphere_zero_iff_norm.mp (S z).prop
  simp [hb, h] at hn

/-- Every translation of the row ratio has a single determinant-one
realization, valid everywhere off the pole. -/
theorem exists_row_shear {u v : Z} (huv : u ≠ v) (c : K) :
    ∃ L : Mat, ∃ hL : L.det = 1, ∀ w : Z, w ≠ u →
      rowS u v (projectiveChange hL w) / rowT u v (projectiveChange hL w) =
        rowS u v w / rowT u v w + c := by
  have hd (x y : Fin 2 → K) : det ![x, y] = x 0 * y 1 - x 1 * y 0 := det_fin_two ![x,y]
  have h (x y : Z) (hne : x ≠ y) : det ![(S x).val.ofLp, (S y).val.ofLp] ≠ 0 := by
    rw [hd]
    exact sectionDet_ne hne
  obtain ⟨L, hL, he⟩ := exists_det_one_translate_det_ratio (h u v huv) c
  refine ⟨L, hL, fun w hw => ?_⟩
  obtain ⟨a, ha, heq⟩ := section_smul hL w
  simp only [rowS, rowT, div_div_div_cancel_right₀ (sectionDet_ne huv)]
  have hg := he (S w).val.ofLp (h u w hw.symm)
  simp only [hd] at hg
  unfold sectionDet
  rw [heq]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm ((S u).val 0) a,
    mul_left_comm ((S u).val 1) a, ← mul_sub]
  exact (mul_div_mul_left _ _ ha).trans hg

end PriceEntropy

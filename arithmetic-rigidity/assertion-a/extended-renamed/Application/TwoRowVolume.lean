module

public import Application.RowEquivalence
import Application.RowSpan
import Application.OffsetPair

/-!
# Returning from two rows to the point law

For a transverse pair the row map is precisely the two-offset map. Its
measurable inverse pulls back the measure class because its real Jacobian
is constant and strictly positive.
-/

public section

open MeasureTheory Metric EuclideanGeometry

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "S" => hopfSection K

/-- If two transverse offset rows are jointly equivalent to volume, then
the same holds for their original point law. -/
theorem point_equiv_of_rows {u v : Z} (huv : u ≠ v) {ν : Measure Y}
    (h₁ : twoRowLaw ν u v ≪ volume) (h₂ : (volume : Measure Y) ≪ twoRowLaw ν u v) :
    ν ≪ volume ∧ (volume : Measure Y) ≪ ν := by
  let w : Z → V := fun z => (S z).val
  have hw (z : Z) : ‖w z‖ = 1 := mem_sphere_zero_iff_norm.mp (S z).prop
  have heq : hopfCoords ∘ w = Subtype.val :=
    funext fun z => congrArg Subtype.val (hopfProjection_section K z)
  have hk : 0 < directionKernel w u v := by
    rw [directionKernel_eq hw, heq]
    exact pos_of_mul_pos_right (directionPairDensity_pos (p := (u, v)) huv)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  obtain ⟨e, he⟩ := exists_offset_pair_equiv hk
  have hν : ν.map e = twoRowLaw ν u v := by rw [he]; rfl
  have hV := map_volume_offset_pair hk
  rw [← he] at hV
  have h₃ : ν.map e ≪ (volume : Measure Y).map e := by
    rw [hν, hV]
    exact h₁.trans (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr hk)).ne')
  have h₄ : (volume : Measure Y).map e ≪ ν.map e := by
    rw [hν, hV]
    exact Measure.smul_absolutelyContinuous.trans h₂
  simpa only [e.map_symm_map] using
    And.intro (h₃.map e.symm.measurable) (h₄.map e.symm.measurable)

end PriceEntropy

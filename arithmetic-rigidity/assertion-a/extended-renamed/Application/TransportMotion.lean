module

public import Application.TwoOrientationsFiber
public import Mathlib.Algebra.Field.Subfield.Defs

/-!
# Transport of the two motions to the sample in the number field

A direct similarity changes the multiplier of a reversing motion by the ratio
of its scale to the conjugate scale. The transported multiplier is recovered
from the two differences in the sample field, even when the similarity itself
is not defined over that field.
-/

@[expose] public noncomputable section

open Finset
open scoped ComplexConjugate

namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

/-- The vector from the first endpoint to the second in the given coordinates. -/
def segmentDiff {F : Type*} [Sub F] (z : Y → F) (s : Y × Y) : F := z s.2 - z s.1

/-- The multiplier in coordinates obtained by a direct similarity with scale `A`. -/
def mappedSlope (A : ℂ) (b : Bool) (a : ℂ × ℂ) : ℂ := A * a.1 / orientSource b A

/-- The source of a comparison is a nondegenerate ordered segment. -/
theorem first_segment_mem (x : Y → ℂ) (p : ↥(wholePairs x)) :
    p.val.1 ∈ orderedSegments Y :=
  (mem_product.mp (mem_filter.mp p.property).1).1

/-- The target of a comparison is a nondegenerate ordered segment. -/
theorem second_segment_mem (x : Y → ℂ) (p : ↥(wholePairs x)) :
    p.val.2 ∈ orderedSegments Y :=
  (mem_product.mp (mem_filter.mp p.property).1).2

private theorem orientSource_ne (b : Bool) {v : ℂ} (hv : v ≠ 0) : orientSource b v ≠ 0 := by
  cases b
  · exact hv
  · exact (map_ne_zero (starRingEnd ℂ)).mpr hv

private theorem orientSource_mul_sub (b : Bool) (a u v : ℂ) :
    orientSource b (a * (u - v)) = orientSource b a * (orientSource b u - orientSource b v) := by
  cases b
  · rfl
  · exact (map_mul (starRingEnd ℂ) _ _).trans (congrArg (conj a * ·) (map_sub _ _ _))

variable {x : Y → ℂ} {K : Subfield ℂ} {A B : ℂ} {z : Y → K}

omit [Fintype Y] in
private theorem coe_segmentDiff (hz : ∀ i, (z i : ℂ) = A * x i + B) (s : Y × Y) :
    (↑(segmentDiff z s) : ℂ) = A * (x s.2 - x s.1) := by
  rw [segmentDiff, Subfield.coe_sub, hz, hz, add_sub_add_right_eq_sub, mul_sub]

/-- In the sample field, the difference of a nondegenerate segment is nonzero. -/
theorem segmentDiff_ne (hx : Function.Injective x) (hA : A ≠ 0)
    (hz : ∀ i, (z i : ℂ) = A * x i + B) {s : Y × Y} (hs : s ∈ orderedSegments Y) :
    segmentDiff z s ≠ 0 := by
  apply (map_ne_zero K.subtype).mp
  change (↑(segmentDiff z s) : ℂ) ≠ 0
  rw [coe_segmentDiff hz]
  exact mul_ne_zero hA (sub_ne_zero.mpr (hx.ne (mem_offDiag.mp hs).2.2.symm))

/-- The multiplier acts on the source difference in the transported coordinates,
conjugating that difference in the reversing case. -/
theorem mappedSlope_spec (hx : Function.Injective x) (hA : A ≠ 0)
    (hz : ∀ i, (z i : ℂ) = A * x i + B) (b : Bool) (p : ↥(wholePairs x)) :
    (↑(segmentDiff z p.val.2) : ℂ) =
      mappedSlope A b (orientMotion x b p) * orientSource b (↑(segmentDiff z p.val.1) : ℂ) := by
  have hne := (mem_offDiag.mp (first_segment_mem x p)).2.2
  have hd := sub_ne_zero.mpr (((orientSource_injective b).comp hx).ne hne.symm)
  rw [coe_segmentDiff hz, coe_segmentDiff hz, mappedSlope, orientSource_mul_sub,
    ← mul_assoc, div_mul_cancel₀ _ (orientSource_ne b hA), mul_assoc]
  exact congrArg (A * ·) (div_mul_cancel₀ _ hd).symm

/-- The two differences have the same product with their complex conjugates. -/
theorem segmentDiff_norm_eq (hx : Function.Injective x) (hA : A ≠ 0)
    (hz : ∀ i, (z i : ℂ) = A * x i + B) (p : ↥(wholePairs x)) :
    (↑(segmentDiff z p.val.1) : ℂ) * conj (↑(segmentDiff z p.val.1) : ℂ) =
      (↑(segmentDiff z p.val.2) : ℂ) * conj (↑(segmentDiff z p.val.2) : ℂ) := by
  have h := mappedSlope_spec hx hA hz false p
  change _ = A * (orientMotion x false p).1 / A * (↑(segmentDiff z p.val.1) : ℂ) at h
  rw [mul_div_cancel_left₀ _ hA] at h
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, h, norm_mul, (orientMotion_spec hx p).1, one_mul]

/-- Both transported multipliers belong to any conjugation-stable sample field. -/
theorem mappedSlope_mem (hx : Function.Injective x) (hA : A ≠ 0)
    (hz : ∀ i, (z i : ℂ) = A * x i + B) (hk : ∀ v ∈ K, conj v ∈ K)
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) : mappedSlope A b a ∈ K := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp ha
  have hn : (↑(segmentDiff z p.val.1) : ℂ) ≠ 0 :=
    (map_ne_zero K.subtype).mpr (segmentDiff_ne hx hA hz (first_segment_mem x p))
  rw [(eq_div_iff (orientSource_ne b hn)).mpr (mappedSlope_spec hx hA hz b p).symm]
  refine K.div_mem (segmentDiff z p.val.2).property ?_
  cases b
  · exact (segmentDiff z p.val.1).property
  · exact hk _ (segmentDiff z p.val.1).property

end PriceEntropy

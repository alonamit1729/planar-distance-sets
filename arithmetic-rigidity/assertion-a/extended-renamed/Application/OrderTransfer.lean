module
public import Application.SplitOrder
import Mathlib.Tactic.Linarith

/-! # Valuation shift of a transported motion, in both orientations -/
@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
open Classical
namespace PriceEntropy

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

namespace PrimePairs
variable (P : PrimePairs I T ι)

/-- The ideal comparing the image ideal to the ambient ideal. -/
def ratio (A : ℂ) (b : Bool) (a : ℂ × ℂ) :=
  spanSingleton R⁰ (fieldSlope K A b a) * P.inputIdeal b / I

/-- Signed exponent at the first prime of the pair. -/
def shift (A : ℂ) (b : Bool) (a : ℂ × ℂ) (i : ι) : ℤ :=
  count K (P.left i) (P.ratio A b a)

/-- Neither member of the pair divides the denominator ideal. -/
def unmarked (A : ℂ) (b : Bool) (a : ℂ × ℂ) (i : ι) : Prop :=
  count K (P.left i) (denominatorPart (P.ratio A b a)) = 0 ∧
  count K (P.right i) (denominatorPart (P.ratio A b a)) = 0

variable [Fintype Y] {x : Y → ℂ} {z : Y → K} {A B : ℂ}

include P in
/-- Every actual label uses the transported slope. -/
theorem fieldSlope_coe (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) : (↑(fieldSlope K A b a) : ℂ) = mappedSlope A b a := by
  rw [fieldSlope, dite_eq_left (mappedSlope_mem h.inj h.scale h.coord P.stable b ha)]

/-- An equality over the field with the right input orientation. -/
theorem slope_spec (h : Placement I T x z A B) (b : Bool) (p : ↥(wholePairs x)) :
    segmentDiff z p.val.2 =
      fieldSlope K A b (orientMotion x b p) * P.input b (segmentDiff z p.val.1) := by
  apply Subtype.ext
  rw [Subfield.coe_mul, P.fieldSlope_coe h b (mem_image_of_mem _ (mem_univ p))]
  cases b <;> exact mappedSlope_spec h.inj h.scale h.coord _ p

include P in
/-- In particular no actual motion has zero slope. -/
theorem slope_ne (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) : fieldSlope K A b a ≠ 0 := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  have hn := segmentDiff_ne h.inj h.scale h.coord (second_segment_mem x p)
  rw [P.slope_spec h b p] at hn
  exact left_ne_zero_of_mul hn

/-- Equal lengths give conservation of the sum of the relative orders. -/
theorem order_sum (h : Placement I T x z A B) (p : ↥(wholePairs x)) (i : ι) :
    (P.orders z p.val.1 i).1 + (P.orders z p.val.1 i).2 =
      (P.orders z p.val.2 i).1 + (P.orders z p.val.2 i).2 := by
  have hs := segmentDiff_ne h.inj h.scale h.coord (first_segment_mem x p)
  have ht := segmentDiff_ne h.inj h.scale h.coord (second_segment_mem x p)
  let τ := onField P.stable
  have hem : segmentDiff z p.val.1 * τ (segmentDiff z p.val.1) =
      segmentDiff z p.val.2 * τ (segmentDiff z p.val.2) :=
    Subtype.ext (segmentDiff_norm_eq h.inj h.scale h.coord p)
  have e := congrArg (localOrder (P.side false i)) hem
  rw [localOrder_mul _ hs ((map_ne_zero_iff τ τ.injective).mpr hs),
      localOrder_mul _ ht ((map_ne_zero_iff τ τ.injective).mpr ht),
      P.localOrder_conj, P.localOrder_conj] at e
  simp only [Bool.not_false] at e
  dsimp only [orders, rel]
  omega

/-- At each prime, the ideal ratio records exactly the change of order,
with a swap of the source orders for reversing motions. -/
theorem order_shift (h : Placement I T x z A B) (b c : Bool) (p : ↥(wholePairs x)) (i : ι) :
    count K (P.side c i) (P.ratio A b (orientMotion x b p)) =
      P.rel c i (segmentDiff z p.val.2) -
      P.rel (if b then !c else c) i (segmentDiff z p.val.1) := by
  have hn := segmentDiff_ne h.inj h.scale h.coord (second_segment_mem x p)
  have e := P.slope_spec h b p
  rw [e] at hn
  have hu := left_ne_zero_of_mul hn
  have hv := right_ne_zero_of_mul hn
  have hf : spanSingleton R⁰ (fieldSlope K A b (orientMotion x b p)) ≠ 0 :=
    spanSingleton_ne_zero_iff.mpr hu
  rw [ratio, count_div _ (mul_ne_zero hf (P.inputIdeal_ne b)) P.nonzero,
      count_mul K _ hf (P.inputIdeal_ne b), ← P.input_order b c i]
  unfold rel
  rw [e, localOrder_mul _ hu hv]
  unfold localOrder
  omega

/-- The two exponents of the ideal ratio are opposite. -/
theorem opposite (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (i : ι) :
    count K (P.right i) (P.ratio A b a) = -P.shift A b a i := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  have e := P.order_sum h p i
  dsimp only [orders] at e
  change count K (P.side true i) _ = -count K (P.side false i) _
  rw [P.order_shift h b true p i, P.order_shift h b false p i]
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] <;> omega

/-- The mark test uses the actual denominator ideal in either orientation. -/
theorem unmarked_iff (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (i : ι) :
    P.unmarked A b a i ↔ P.shift A b a i = 0 := by
  have hj : P.ratio A b a ≠ 0 :=
    div_ne_zero (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha))
      (P.inputIdeal_ne b)) P.nonzero
  rw [unmarked, count_denominatorPart _ hj, count_denominatorPart _ hj,
    P.opposite h b ha i]
  unfold shift
  omega

end PrimePairs
end PriceEntropy

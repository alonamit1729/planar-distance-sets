module
public import Application.OrderTransfer
public import Application.MarkTilt
public import Application.ExcludedLines
public import Application.RectangleComparison

/-! # The two weights of a comparison in §28.2 -/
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

variable [Fintype ι] [Fintype Y]

/-- The line and mark cutoff on an ordered segment. Only evaluated off the diagonal. -/
def segmentWt (x : Y → ℂ) (z : Y → K) (s : Y × Y) : ℝ :=
  cutWeight P.mass (P.orders z s) (lineGood x s)

/-- Quarter per mark in the denominator of the multiplier ideal. -/
def labelWt (A : ℂ) (b : Bool) (a : ℂ × ℂ) : ℝ := markWeight (P.shift A b a)

variable {x : Y → ℂ} {z : Y → K} {A B : ℂ}

omit [Fintype ι] in
/-- Admissible ordered segments have nonnegative orders on both sides. -/
theorem orders_nonneg (h : Placement I T x z A B) {s : Y × Y}
    (hs : s ∈ orderedSegments Y) (i : ι) :
    0 ≤ (P.orders z s i).1 ∧ 0 ≤ (P.orders z s i).2 :=
  let e := segmentDiff_ne h.inj h.scale h.coord hs
  ⟨P.rel_nonneg false i z h.clear e, P.rel_nonneg true i z h.clear e⟩

private theorem raw_of_pos {s : Y × Y} (hs : 0 < P.segmentWt x z s) :
    P.segmentWt x z s = rawWeight P.mass (P.orders z s) := by
  unfold segmentWt cutWeight at hs ⊢
  split at hs
  · rename_i he
    rw [ite_eq_left he]
  · exact (lt_irrefl _ hs).elim

/-- Price (28.4) for actual field placements. The two shifts are determined
by the same source and target segments. -/
theorem segment_product_eq (h : Placement I T x z A B) (p : ↥(wholePairs x))
    (hs : 0 < P.segmentWt x z p.val.1) (ht : 0 < P.segmentWt x z p.val.2) :
    pairWeight x (P.segmentWt x z) p =
      P.labelWt A false (orientMotion x false p) * P.labelWt A true (orientMotion x true p) := by
  have es := P.raw_of_pos hs
  have et := P.raw_of_pos ht
  rw [pairWeight, es, et]
  exact rawWeight_mul_eq P.mass _ _ _ _
    (P.orders_nonneg h (first_segment_mem x p)) (P.orders_nonneg h (second_segment_mem x p))
    (P.order_sum h p) (P.order_shift h false false p) (P.order_shift h true false p)
    (es ▸ hs) (et ▸ ht)

/-- The estimate holds even when one of the cutoffs intervenes. -/
theorem segment_product_le (h : Placement I T x z A B) (p : ↥(wholePairs x)) :
    pairWeight x (P.segmentWt x z) p ≤
      P.labelWt A false (orientMotion x false p) * P.labelWt A true (orientMotion x true p) := by
  have hn : 0 ≤ P.labelWt A false (orientMotion x false p) *
      P.labelWt A true (orientMotion x true p) :=
    mul_nonneg (markWeight_nonneg _) (markWeight_nonneg _)
  rcases (show 0 ≤ P.segmentWt x z p.val.1 from cutWeight_nonneg _ _ _).eq_or_lt with hs|hs
  · rwa [pairWeight, ← hs, zero_mul]
  rcases (show 0 ≤ P.segmentWt x z p.val.2 from cutWeight_nonneg _ _ _).eq_or_lt with ht|ht
  · rwa [pairWeight, ← ht, mul_zero]
  exact (P.segment_product_eq h p hs ht).le

/-- Price (28.5) for either orientation and every unmarked sublist,
with no assumption on the number or type of hits on either segment. -/
theorem opposite_le_sieve (h : Placement I T x z A B) (p : ↥(wholePairs x))
    (b : Bool) (S : Finset ι) (hs : ∀ i ∈ S, P.unmarked A b (orientMotion x b p) i) :
    P.labelWt A (!b) (orientMotion x (!b) p) ≤ sieveWeight S (P.orders z p.val.1) := by
  have hz : ∀ i ∈ S, P.shift A b (orientMotion x b p) i = 0 :=
    fun i hi => (P.unmarked_iff h b (mem_image_of_mem _ (mem_univ p)) i).mp (hs i hi)
  have m := markWeight_le_sieve (P.orders z p.val.1) (P.orders z p.val.2)
    (P.shift A false (orientMotion x false p)) (P.shift A true (orientMotion x true p))
    (P.order_shift h false false p) (P.order_shift h true false p) b S
  cases b <;> exact m hz

end PrimePairs
end PriceEntropy

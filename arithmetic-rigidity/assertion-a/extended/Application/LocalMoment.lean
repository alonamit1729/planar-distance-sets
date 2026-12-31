module

public import Application.OrientLogMoment
public import Application.RectangleSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From local motion estimates to weighted comparison estimates

The two bounds in (28.9) need only hold on labels whose loss exceeds the
fixed constant. On the whole square each realized label occurs exactly
`k(k-1)` times. This lets us charge the entire `k²` error term of (28.8)
to the same fiber, without any saving from its exponential coefficient.
-/

@[expose] public noncomputable section

open Finset

namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

/-- Local estimates on the distinct motions of one orientation. The two
exceptional sums count each motion once with its squared match count.
The last bound tests the opposite orientation on its full comparison fiber. -/
structure LocalMoment (x : Y → ℂ) (b : Bool) (z e : ℂ × ℂ → ℝ)
    (other : ↥(wholePairs x) → ℝ) (C N W ε : ℝ) : Prop where
  loss : ∀ a, 0 ≤ e a
  plain : ∑ a ∈ orientLabels x b with C < e a, (orientCount x b a : ℝ)^2 * e a^5 ≤
    C * N * ε
  weighted : ∑ a ∈ orientLabels x b with C < e a, (orientCount x b a : ℝ)^2 * z a * e a^5 ≤
    C * N * W * ε
  localBound : ∀ a ∈ orientLabels x b, ∑ i with orientMotion x b i = a, other i ≤
    C * W * (orientLoss x b a * e a) *
      (((univ.filter fun i => orientMotion x b i = a).card : ℝ) + (orientCount x b a : ℝ)^2)

variable {x : Y → ℂ} {b : Bool} {z e : ℂ × ℂ → ℝ} {other : ↥(wholePairs x) → ℝ}
  {C N W ε : ℝ}

private theorem sum_comparison_le (hx : Function.Injective x) (b : Bool)
    (f : ℂ × ℂ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ p, f (orientMotion x b p) ≤ ∑ a ∈ orientLabels x b, (orientCount x b a : ℝ)^2 * f a := by
  have hm : ∀ p ∈ univ, orientMotion x b p ∈ orientLabels x b :=
    fun _ hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm (fun p => f (orientMotion x b p))]
  refine sum_le_sum fun a ha => ?_
  calc
    _ = ∑ _p ∈ univ.filter (fun p => orientMotion x b p = a), f a :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, (orient_fiber hx ha).2.2, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)) (hf a)

/-- The fifth powers of losses above the threshold give the exceptional weight.
Using the exact comparison multiplicity costs a factor of at most three. -/
theorem LocalMoment.exists_fiber (s : LocalMoment x b z e other C N W ε)
    (hx : Function.Injective x) (hz : ∀ a, 0 ≤ z a) (hc : 1 ≤ C)
    (hn : 0 ≤ N) (hw : 0 ≤ W) (he : 0 ≤ ε) :
    ∃ u, FiberSieve (orientMotion x b) (orientLoss x b) z e u other (3*C) N W ε := by
  have hc₀ := zero_le_one.trans hc
  have hC : C ≤ 3 * C := by linarith only [hc]
  have hCN := mul_le_mul_of_nonneg_right hC hn
  let u := fun a => if C < e a then e a^5 else 0
  have hu (a) : 0 ≤ u a := by
    dsimp only [u]
    split
    · exact pow_nonneg (s.loss a) _
    · exact le_rfl
  refine ⟨u, hz, s.loss, ?_, ?_, ?_, ?_⟩
  · intro a _
    dsimp only [u]
    split
    · exact le_add_of_nonneg_left (pow_nonneg (hc₀.trans hC) _)
    next ha =>
      rw [add_zero]
      exact pow_le_pow_left₀ (s.loss a) ((le_of_not_gt ha).trans hC) _
  · apply (sum_comparison_le hx b u hu).trans
    simpa only [u, sum_filter, mul_ite, mul_zero] using
      s.plain.trans (mul_le_mul_of_nonneg_right hCN he)
  · apply (sum_comparison_le hx b (fun a => z a * u a)
      (fun a => mul_nonneg (hz a) (hu a))).trans
    simpa only [u, sum_filter, mul_ite, mul_zero, mul_assoc] using
      s.weighted.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCN hw) he)
  · intro a ha
    obtain ⟨hk, _, hf⟩ := orient_fiber hx ha
    have hk' : 2 ≤ (orientCount x b a : ℝ) := by exact_mod_cast hk
    have hsq : (orientCount x b a : ℝ)^2 ≤
        2 * ((univ.filter fun i => orientMotion x b i = a).card : ℝ) := by
      rw [hf]
      nlinarith only [hk']
    apply (s.localBound a ha).trans
    have hp := mul_nonneg (mul_nonneg hc₀ hw) (mul_nonneg (orientLoss_nonneg x b a) (s.loss a))
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hp).trans_eq (by ring)

end PriceEntropy

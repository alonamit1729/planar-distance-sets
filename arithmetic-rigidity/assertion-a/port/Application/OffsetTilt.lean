module

public import Application.OffsetPair
public import Reusable.InformationTheory.Subdensity
import Mathlib.Tactic.Ring

/-!
# A tilted product test on two graph labels

The pointwise quadratic tilt stays nonnegative. This permits an upper
bound by the full independent product law even for parallel directions,
where the offset change of variables fails and the Jacobian vanishes.
-/

public section

open MeasureTheory InformationTheory Finset

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]

local notation "V" => EuclideanSpace K (Fin 2)

private theorem offset_pair_tilt (u : ι → V) (i j : ι) {a b : V → ℝ} {H : V × V → ℝ}
    (ha : Integrable a) (hb : Integrable b) (ha₀ : ∀ s, 0 ≤ a s) (hb₀ : ∀ s, 0 ≤ b s)
    (hm : Measurable H) (hh : ∀ z, |H z| ≤ 1) (t : ℝ) :
    let G := fun y : V × V =>
      directionKernel u i j * (a (offset (u i) y) * b (offset (u j) y)) *
        (1 + t ^ 2 / 3 + t * H (offset (u i) y, offset (u j) y))
    Integrable G ∧ (∫ y, G y) ≤ (1 + t ^ 2 / 3) * ((∫ s, a s) * ∫ s, b s) +
      t * ∫ z : V × V, (a z.1 * b z.2) * H z := by
  let F := fun z : V × V => (a z.1 * b z.2) * (1 + t ^ 2 / 3 + t * H z)
  have hab : Integrable (fun z : V × V => a z.1 * b z.2) := ha.mul_prod hb
  have ht : Integrable (fun z : V × V => (a z.1 * b z.2) * H z) :=
    hab.mul_bdd hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => (Real.norm_eq_abs _).trans_le (hh z)))
  have hF : F = fun z : V × V =>
      (1 + t ^ 2 / 3) * (a z.1 * b z.2) + t * ((a z.1 * b z.2) * H z) := by
    funext z
    unfold F
    ring
  have hi : Integrable F := by
    rw [hF]
    exact (hab.const_mul _).add (ht.const_mul t)
  have hf : (∫ z, F z) = (1 + t ^ 2 / 3) * ((∫ s, a s) * ∫ s, b s) +
      t * ∫ z : V × V, (a z.1 * b z.2) * H z := by
    rw [hF, integral_add (hab.const_mul _) (ht.const_mul _),
      integral_const_mul, integral_const_mul]
    exact congrArg (fun x => (1 + t ^ 2 / 3) * x +
      t * ∫ z : V × V, (a z.1 * b z.2) * H z) (integral_prod_mul a b)
  rw [← hf]
  have hk : 0 ≤ directionKernel u i j := pow_nonneg (norm_nonneg _) _
  rcases hk.eq_or_lt with h|h
  · have hpos : 0 ≤ ∫ z, F z :=
      integral_nonneg (fun z => mul_nonneg (mul_nonneg (ha₀ z.1) (hb₀ z.2))
        (test_tilt_nonneg (hh z) t))
    simp only [← h, zero_mul, integral_zero]
    exact ⟨integrable_zero _ _ _, hpos⟩
  · simp only [mul_assoc]
    have h1 := integrable_offset_pair_test h hi
    have h2 := integral_offset_pair_test h hi
    simpa only [F, mul_assoc] using And.intro h1 h2.le

/-- Bound the integrated tilted density by the independent expectation,
retaining all pairs of labels even for parallel directions. -/
theorem offset_tilt_sum [Fintype ι] (u : ι → V) {a : ι → V → ℝ} {H : ι → ι → V × V → ℝ}
    (ha : ∀ i, Integrable (a i)) (ha₀ : ∀ i s, 0 ≤ a i s)
    (ha1 : (∑ i, ∫ s, a i s) = 1) (hm : ∀ i j, Measurable (H i j))
    (hh : ∀ i j z, |H i j z| ≤ 1) (t : ℝ) :
    let G := fun y : V × V => ∑ i, ∑ j,
      directionKernel u i j * (a i (offset (u i) y) * a j (offset (u j) y)) *
      (1 + t ^ 2 / 3 + t * H i j (offset (u i) y, offset (u j) y))
    Integrable G ∧ (∫ y, G y) ≤ 1 + t ^ 2 / 3 +
      t * ∑ i, ∑ j, ∫ z : V × V, (a i z.1 * a j z.2) * H i j z := by
  let g := fun i j (y : V × V) =>
    directionKernel u i j * (a i (offset (u i) y) * a j (offset (u j) y)) *
      (1 + t ^ 2 / 3 + t * H i j (offset (u i) y, offset (u j) y))
  have hp i j := offset_pair_tilt u i j (ha i) (ha j) (ha₀ i) (ha₀ j) (hm i j) (hh i j) t
  have hi i : Integrable (fun y => ∑ j, g i j y) :=
    integrable_finsetSum _ (fun j _ => (hp i j).1)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  change (∫ y, ∑ i, ∑ j, g i j y) ≤ _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hh' i : (∫ y, ∑ j, g i j y) = ∑ j, ∫ y, g i j y :=
    integral_finsetSum _ (fun j _ => (hp i j).1)
  simp_rw [hh']
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => (hp i j).2)))
  simp only [sum_add_distrib, ← mul_sum, ha1, mul_one, le_refl]

end PriceEntropy

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A product reference density with exponential tails outside a box
-/

@[expose] public section

open Real Set Finset

namespace MeasureTheory

/-- Constant on the interval of length `l` starting at zero, with
exponentially decaying tails of scale `a`. -/
noncomputable def intervalTailDensity (l a x : ℝ) :=
  exp (-(max 0 (max (-x) (x - l))) / a) / (l + 2 * a)

private theorem integral_intervalTailDensity {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    (∫ x, intervalTailDensity l a x) = 1 := by
  let f (x : ℝ) := (Iic (0:ℝ)).indicator exp (x / a)
  let g (x : ℝ) := (Ioi (0:ℝ)).indicator (fun y => exp (-y)) ((x-l) / a)
  let h := (Ioc 0 l).indicator (fun _ => (1:ℝ))
  have hf : (∫ x, f x) = a := by
    unfold f
    rw [Measure.integral_comp_div, integral_indicator measurableSet_Iic, integral_exp_Iic_zero,
      abs_of_pos ha, smul_eq_mul, mul_one]
  have hg : (∫ x, g x) = a := by
    unfold g
    rw [integral_sub_right_eq_self (fun x => (Ioi (0:ℝ)).indicator (fun y => exp (-y)) (x/a)) l,
      Measure.integral_comp_div, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero,
      abs_of_pos ha, smul_eq_mul, mul_one]
  have hh : (∫ x, h x) = l := by
    rw [integral_indicator_const 1 measurableSet_Ioc, volume_real_Ioc, sub_zero,
      max_eq_left hl.le, smul_eq_mul, mul_one]
  have he (x : ℝ) : intervalTailDensity l a x = (f x + g x + h x) / (l + 2 * a) := by
    unfold intervalTailDensity f g h
    simp only [Set.indicator, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc, div_le_iff₀ ha, zero_mul,
      div_pos_iff_of_pos_right ha]
    by_cases hx : x ≤ 0
    · simp [hx, not_lt.mpr hx, show ¬0 < x-l by linarith, max_eq_left (show x-l ≤ -x by linarith)]
    by_cases hx' : x ≤ l
    · simp [hx, hx', not_le.mp hx, show ¬0 < x-l by linarith,
        max_eq_left (show max (-x) (x-l) ≤ 0 by exact max_le (by linarith) (by linarith))]
    · simp [hx, hx', show 0 < x-l by linarith, max_eq_right (show -x ≤ x-l by linarith),
        max_eq_right (show 0 ≤ x-l by linarith), ← neg_div]
  have hfi := Integrable.of_integral_ne_zero (hf.trans_ne ha.ne')
  have hgi := Integrable.of_integral_ne_zero (hg.trans_ne ha.ne')
  have hhi := Integrable.of_integral_ne_zero (hh.trans_ne hl.ne')
  simp_rw [he]
  rw [integral_div, integral_add (show Integrable (fun x => f x + g x) volume from hfi.add hgi) hhi, integral_add hfi hgi, hf, hg, hh,
    show a + a + l = l + 2 * a by ring, div_self (by positivity)]

/-- A probability density centered on an axis-aligned box. The vector `b`
is its lower corner. -/
noncomputable def boxDensity {ι : Type*} [Fintype ι] (l a : ℝ) (b x : ι → ℝ) :=
  ∏ i, intervalTailDensity l a (x i - b i)

/-- The density is positive, normalized and has a uniform lower bound
for points whose coordinates lie within `r` of their respective intervals. -/
theorem boxDensity_spec {ι : Type*} [Fintype ι] {l a : ℝ} (hl : 0 < l) (ha : 0 < a)
    (b : ι → ℝ) :
    (∫ x, boxDensity l a b x) = 1 ∧ (∀ x, 0 < boxDensity l a b x) ∧
    ∀ x r, 0 ≤ r → (∀ i, b i - r ≤ x i ∧ x i ≤ b i + l + r) →
      (l ^ Fintype.card ι)⁻¹ ≤ boxDensity l a b x *
        exp (Fintype.card ι * (log (1 + 2*a/l) + r/a)) := by
  constructor
  · unfold boxDensity
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
      (fun i x => intervalTailDensity l a (x - b i))]
    simp_rw [integral_sub_right_eq_self (intervalTailDensity l a), integral_intervalTailDensity hl ha]
    simp
  have hpos (x) : 0 < intervalTailDensity l a x := by unfold intervalTailDensity; positivity
  refine ⟨fun x => prod_pos fun i _ => hpos _, ?_⟩
  intro x r hr hx
  have hi (i) : l⁻¹ ≤ intervalTailDensity l a (x i - b i) *
      exp (log (1 + 2*a/l) + r/a) := by
    have hδ : max 0 (max (-(x i-b i)) (x i-b i-l)) ≤ r :=
      max_le hr (max_le (by linarith only [(hx i).1]) (by linarith only [(hx i).2]))
    rw [← log_le_log_iff (by positivity) (mul_pos (hpos _) (exp_pos _)),
      log_inv, log_mul (hpos _).ne' (exp_pos _).ne', log_exp, intervalTailDensity,
      log_div (exp_pos _).ne' (by positivity), log_exp,
      show 1 + 2 * a / l = (l + 2 * a) / l by rw [add_div, div_self hl.ne'],
      log_div (by positivity) hl.ne', neg_div]
    linarith only [div_le_div_of_nonneg_right hδ ha.le]
  have h := Finset.prod_le_prod₀ (s := univ) (fun _ _ => inv_nonneg.mpr hl.le) (fun i _ => hi i)
  rw [prod_const, prod_mul_distrib, prod_const, card_univ, inv_pow, ← exp_nat_mul] at h
  exact h

end MeasureTheory

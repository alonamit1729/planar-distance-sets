/-
Part IV, Section `nc:sub:twoset`: the constants `4/π`, `1`, `6/π` of Theorem `nc:lem:twoset`
are best possible ("Proof that the constants are best possible" in the paper).

* `sharp_a`: for the closed unit disc `B ⊆ ℂ`, `|{|w - w'|²}| = 4 = (4/π) |B|`.
* `sharp_b`: for the diamond `D = {|x| + |y| ≤ 1} ⊆ ℝ²`, `|D| = 2` and
  `|{(x - x')(y - y')}| = 2 = |D|`.
* `sharp_c`: for `S = {|z₁| + |z₂| ≤ 1} ⊆ ℂ²`, `|S| = π²/6` and
  `area {(z₁ - z₁')(z₂ - z₂')} = π = (6/π) |S|`.

No `sorry`, no axioms beyond the standard three.
-/
import ArithmeticRigidity.PartIV.TwoSetComplex

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal

set_option linter.deprecated false

/-! ## (a): the unit disc -/

theorem distSq_unitDisc :
    PartII.NormKneser.distSq (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1)
      = Icc (0 : ℝ) 4 := by
  ext r
  constructor
  · rintro ⟨⟨w, w'⟩, ⟨hw, hw'⟩, rfl⟩
    simp only [mem_closedBall_zero_iff] at hw hw'
    have h1 : ‖w - w'‖ ≤ 2 := (norm_sub_le w w').trans (by linarith)
    have h0 : 0 ≤ ‖w - w'‖ := norm_nonneg _
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨h0, h4⟩
    have hs : Real.sqrt r ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4
    have hs0 := Real.sqrt_nonneg r
    refine ⟨(((Real.sqrt r / 2 : ℝ) : ℂ), -((Real.sqrt r / 2 : ℝ) : ℂ)), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      linarith
    · rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      linarith
    · have : ((Real.sqrt r / 2 : ℝ) : ℂ) - -((Real.sqrt r / 2 : ℝ) : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
        push_cast; ring
      simp only [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt h0

/-- **Theorem `nc:lem:twoset`, sharpness of (a)**: equality for the unit disc. -/
theorem sharp_a :
    (volume (PartII.NormKneser.distSq (Metric.closedBall (0 : ℂ) 1)
        (Metric.closedBall (0 : ℂ) 1))).toReal
      = 4 / Real.pi * (volume (Metric.closedBall (0 : ℂ) 1)).toReal := by
  rw [distSq_unitDisc, Real.volume_Icc, Complex.volume_closedBall]
  have hpi := Real.pi_pos
  simp only [sub_zero, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal,
    NNReal.coe_real_pi]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  field_simp

/-! ## (b): the diamond -/

/-- The diamond `{|x| + |y| ≤ 1}`. -/
def diamond : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ 1}

theorem isCompact_diamond : IsCompact diamond := by
  have hcl : IsClosed diamond := isClosed_le (by fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1)))
    hcl ?_
  rintro ⟨x, y⟩ h
  simp only [diamond, mem_setOf_eq] at h
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have h1 := abs_le.mp (show |x| ≤ 1 by linarith)
  have h2 := abs_le.mp (show |y| ≤ 1 by linarith)
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

theorem lorImage_diamond : lorImage diamond diamond = Icc (-1 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨x', y'⟩⟩, ⟨h, h'⟩, rfl⟩
    simp only [diamond, mem_setOf_eq] at h h'
    simp only
    have ha : |x - x'| ≤ |x| + |x'| := abs_sub _ _
    have hb : |y - y'| ≤ |y| + |y'| := abs_sub _ _
    have h0a := abs_nonneg (x - x')
    have h0b := abs_nonneg (y - y')
    have hsum : |x - x'| + |y - y'| ≤ 2 := by linarith
    have hprod : |(x - x') * (y - y')| ≤ 1 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x - x'| - |y - y'|)]
    exact abs_le.mp hprod
  · rintro ⟨h1, h2⟩
    have hr : |r| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
    refine ⟨((1 / 2, r / 2), (-1 / 2, -r / 2)), ⟨?_, ?_⟩, ?_⟩
    · simp only [diamond, mem_setOf_eq]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_div, abs_two]; linarith
    · simp only [diamond, mem_setOf_eq]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), neg_div, abs_neg, abs_div, abs_two]
      linarith
    · simp only; ring

theorem sec_diamond (x : ℝ) : sec diamond x = Icc (|x| - 1) (1 - |x|) := by
  ext y
  simp only [sec, diamond, mem_preimage, mem_setOf_eq, mem_Icc]
  constructor
  · intro h
    have := abs_le.mp (show |y| ≤ 1 - |x| by linarith)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have : |y| ≤ 1 - |x| := abs_le.mpr ⟨by linarith, h2⟩
    linarith

theorem volume_diamond_ge : ENNReal.ofReal 2 ≤ volume diamond := by
  rw [Measure.volume_eq_prod, Measure.prod_apply isCompact_diamond.measurableSet]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' diamond) = ENNReal.ofReal (2 - 2 * |x|) := by
    intro x
    have := sec_diamond x
    unfold sec at this
    rw [this, Real.volume_Icc]; congr 1; ring
  simp only [hsec]
  have hpiece1 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - 2 * |x|) = ENNReal.ofReal 1 := by
    have e : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - 2 * |x|)
        = ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - 2 * x) :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx => by
        simp only [abs_of_pos hx.1]
    have hc : Continuous fun x : ℝ => 2 - 2 * x := by fun_prop
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => by
        simp only [Pi.zero_apply]; linarith [hx.2])),
      ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 - 2 * x) x := by
      intro x _
      have h2 : HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) _ x :=
        ((hasDerivAt_id x).const_mul (2 : ℝ)).sub ((hasDerivAt_id x).pow 2)
      refine h2.congr_deriv ?_
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    norm_num
  have hpiece2 : ∫⁻ x in Ioc (-1 : ℝ) 0, ENNReal.ofReal (2 - 2 * |x|) = ENNReal.ofReal 1 := by
    have e : ∫⁻ x in Ioc (-1 : ℝ) 0, ENNReal.ofReal (2 - 2 * |x|)
        = ∫⁻ x in Ioc (-1 : ℝ) 0, ENNReal.ofReal (2 + 2 * x) :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx => by
        simp only [abs_of_nonpos hx.2]; congr 1; ring
    have hc : Continuous fun x : ℝ => 2 + 2 * x := by fun_prop
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => by
        simp only [Pi.zero_apply]; linarith [hx.1])),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    congr 1
    have hd : ∀ x ∈ uIcc (-1 : ℝ) 0, HasDerivAt (fun x : ℝ => 2 * x + x ^ 2) (2 + 2 * x) x := by
      intro x _
      have h2 : HasDerivAt (fun x : ℝ => 2 * x + x ^ 2) _ x :=
        ((hasDerivAt_id x).const_mul (2 : ℝ)).add ((hasDerivAt_id x).pow 2)
      refine h2.congr_deriv ?_
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    norm_num
  have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioc (0 : ℝ) 1) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_le.mpr hx'.1)
  calc ENNReal.ofReal 2 = ENNReal.ofReal 1 + ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
    _ = ∫⁻ x in Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - 2 * |x|) := by
        rw [lintegral_union measurableSet_Ioc hdisj, hpiece1, hpiece2]
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 - 2 * |x|) := setLIntegral_le_lintegral _ _

theorem volume_lorImage_diamond : volume (lorImage diamond diamond) = ENNReal.ofReal 2 := by
  rw [lorImage_diamond, Real.volume_Icc]; norm_num

/-- The diamond has area `2`. (The upper bound is Theorem `nc:lem:twoset` (b) itself.) -/
theorem volume_diamond : volume diamond = ENNReal.ofReal 2 := by
  apply le_antisymm _ volume_diamond_ge
  have h := thm_twoset_b isCompact_diamond isCompact_diamond
  rw [min_self, volume_lorImage_diamond, ENNReal.toReal_ofReal (by norm_num)] at h
  rw [← ENNReal.ofReal_toReal isCompact_diamond.measure_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal h

/-- **Theorem `nc:lem:twoset`, sharpness of (b)**: equality for the diamond. -/
theorem sharp_b :
    (volume (lorImage diamond diamond)).toReal
      = min (volume diamond).toReal (volume diamond).toReal := by
  rw [min_self, volume_lorImage_diamond, volume_diamond]

/-! ## (c): the set `{|z₁| + |z₂| ≤ 1}` -/

/-- The set `{|z₁| + |z₂| ≤ 1} ⊆ ℂ²`. -/
def cxDiamond : Set (ℂ × ℂ) := {p | ‖p.1‖ + ‖p.2‖ ≤ 1}

theorem isCompact_cxDiamond : IsCompact cxDiamond := by
  have hcl : IsClosed cxDiamond := isClosed_le (by fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)) hcl ?_
  rintro ⟨z, v⟩ h
  simp only [cxDiamond, mem_setOf_eq] at h
  exact ⟨mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg v]),
    mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z])⟩

theorem cxImage_cxDiamond : cxImage cxDiamond cxDiamond = Metric.closedBall (0 : ℂ) 1 := by
  ext w
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨⟨⟨z, v⟩, ⟨z', v'⟩⟩, ⟨h, h'⟩, rfl⟩
    simp only [cxDiamond, mem_setOf_eq] at h h'
    simp only
    have ha : ‖z - z'‖ ≤ ‖z‖ + ‖z'‖ := norm_sub_le _ _
    have hb : ‖v - v'‖ ≤ ‖v‖ + ‖v'‖ := norm_sub_le _ _
    have h0a := norm_nonneg (z - z')
    have h0b := norm_nonneg (v - v')
    rw [norm_mul]
    nlinarith [sq_nonneg (‖z - z'‖ - ‖v - v'‖)]
  · intro hw
    refine ⟨((1 / 2, w / 2), (-1 / 2, -w / 2)), ⟨?_, ?_⟩, ?_⟩
    · simp only [cxDiamond, mem_setOf_eq, norm_div, Complex.norm_ofNat, norm_one]; linarith
    · simp only [cxDiamond, mem_setOf_eq, norm_div, Complex.norm_ofNat, norm_neg, norm_one]
      linarith
    · simp only; ring

theorem sec_cxDiamond (z : ℂ) : sec cxDiamond z = Metric.closedBall (0 : ℂ) (1 - ‖z‖) := by
  ext y
  simp only [sec, cxDiamond, mem_preimage, mem_setOf_eq, mem_closedBall_zero_iff]
  constructor <;> intro h <;> linarith

theorem integral_one_sub_sqrt_sq : ∫ x in (0 : ℝ)..1, (1 - Real.sqrt x) ^ 2 = 1 / 6 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - 4 / 3 * x ^ (3 / 2 : ℝ) + x ^ 2 / 2)
        ((1 - Real.sqrt x) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inr (by norm_num))
    have h2 : HasDerivAt (fun x : ℝ => x - 4 / 3 * x ^ (3 / 2 : ℝ) + x ^ 2 / 2) _ x :=
      ((hasDerivAt_id x).sub (h1.const_mul (4 / 3 : ℝ))).add
        (((hasDerivAt_id x).pow 2).div_const 2)
    refine h2.congr_deriv ?_
    have e : x ^ ((3 : ℝ) / 2 - 1) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]; norm_num
    have hsq := Real.sq_sqrt hx.1
    simp only [id, e]
    norm_num
    nlinarith
  have hc : Continuous fun x : ℝ => (1 - Real.sqrt x) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  rw [Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

theorem volume_cxDiamond_ge :
    ENNReal.ofReal (1 / 6) * (NNReal.pi : ℝ≥0∞) * (NNReal.pi : ℝ≥0∞) ≤ volume cxDiamond := by
  rw [Measure.volume_eq_prod, Measure.prod_apply isCompact_cxDiamond.measurableSet]
  set f : ℂ → ℝ := fun z => (max (1 - ‖z‖) 0) ^ 2 with hf
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hsec : ∀ z : ℂ, volume (Prod.mk z ⁻¹' cxDiamond)
      = ENNReal.ofReal (f z) * (NNReal.pi : ℝ≥0∞) := by
    intro z
    have := sec_cxDiamond z
    unfold sec at this
    rw [this, Complex.volume_closedBall, hf, ENNReal.ofReal_pow (le_max_right _ _)]
    congr 2
    rcases le_total (1 - ‖z‖) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  simp only [hsec]
  rw [lintegral_mul_const _ hfm.ennreal_ofReal]
  gcongr
  rw [lintegral_eq_lintegral_meas_le (volume : Measure ℂ)
    (Filter.Eventually.of_forall fun z => by rw [hf]; positivity) hfm.aemeasurable]
  have hc : Continuous fun x : ℝ => (1 - Real.sqrt x) ^ 2 := by fun_prop
  calc ENNReal.ofReal (1 / 6) * (NNReal.pi : ℝ≥0∞)
      = (∫⁻ l in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - Real.sqrt l) ^ 2)) * (NNReal.pi : ℝ≥0∞) := by
        rw [← integral_one_sub_sqrt_sq, intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
            (Filter.Eventually.of_forall fun x => by positivity)]
    _ = ∫⁻ l in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - Real.sqrt l) ^ 2) * (NNReal.pi : ℝ≥0∞) :=
        (lintegral_mul_const _ hc.measurable.ennreal_ofReal).symm
    _ ≤ ∫⁻ l in Ioc (0 : ℝ) 1, volume {z : ℂ | l ≤ f z} := by
        refine setLIntegral_mono' measurableSet_Ioc fun l hl => ?_
        have hs1 : Real.sqrt l ≤ 1 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl.2
        have hsub : Metric.closedBall (0 : ℂ) (1 - Real.sqrt l) ⊆ {z : ℂ | l ≤ f z} := by
          intro z hz
          rw [mem_closedBall_zero_iff] at hz
          have h1 : Real.sqrt l ≤ max (1 - ‖z‖) 0 := le_max_of_le_left (by linarith)
          calc l = Real.sqrt l ^ 2 := (Real.sq_sqrt hl.1.le).symm
            _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg l) h1 2
        calc ENNReal.ofReal ((1 - Real.sqrt l) ^ 2) * (NNReal.pi : ℝ≥0∞)
            = volume (Metric.closedBall (0 : ℂ) (1 - Real.sqrt l)) := by
              rw [Complex.volume_closedBall, ENNReal.ofReal_pow (by linarith)]
          _ ≤ _ := measure_mono hsub
    _ ≤ ∫⁻ l in Ioi (0 : ℝ), volume {z : ℂ | l ≤ f z} := lintegral_mono_set Ioc_subset_Ioi_self

theorem volume_cxImage_cxDiamond :
    (volume (cxImage cxDiamond cxDiamond)).toReal = Real.pi := by
  rw [cxImage_cxDiamond, Complex.volume_closedBall]
  simp

/-- The set `{|z₁| + |z₂| ≤ 1}` has volume `π²/6`. (The upper bound is Theorem `nc:lem:twoset`
(c) itself.) -/
theorem volume_cxDiamond : (volume cxDiamond).toReal = Real.pi ^ 2 / 6 := by
  have hpi := Real.pi_pos
  apply le_antisymm
  · have h := thm_twoset_c isCompact_cxDiamond isCompact_cxDiamond
    rw [min_self, volume_cxImage_cxDiamond, div_mul_eq_mul_div, div_le_iff₀ hpi] at h
    nlinarith
  · have h := ENNReal.toReal_mono isCompact_cxDiamond.measure_lt_top.ne volume_cxDiamond_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
    simp only [ENNReal.coe_toReal, NNReal.coe_real_pi] at h
    nlinarith

/-- **Theorem `nc:lem:twoset`, sharpness of (c)**: equality for `{|z₁| + |z₂| ≤ 1}`. -/
theorem sharp_c :
    (volume (cxImage cxDiamond cxDiamond)).toReal
      = 6 / Real.pi * min (volume cxDiamond).toReal (volume cxDiamond).toReal := by
  have hpi := Real.pi_pos
  rw [min_self, volume_cxImage_cxDiamond, volume_cxDiamond]
  field_simp

end TwoSet

end PartIV

end ArithmeticRigidity

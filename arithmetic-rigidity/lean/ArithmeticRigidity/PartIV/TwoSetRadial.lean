/-
Part IV, Section `nc:sub:twoset`: the one-dimensional statement behind Theorem `nc:lem:twoset` (c)
and Proposition `nc:prop:geomean` (c).

`cx_oneDim`: let `α, β : (0, ∞) → [0, ∞)` be measurable with
`(√s + √s')(√t + √u) ≤ c` whenever `0 < s ≤ α(t)` and `0 < s' ≤ β(u)` (inequality `nc:eq:cx1`
of the paper, in the form `nc:eq:cx3`). Then `∫α · ∫β ≤ (c²/6)²`.

The proof here is NOT the paper's Steps 4–6 (pairing of radii `q' = κq`, the integral `I(κ)` with
`arcosh`, and Lemma `nc:lem:hyp`). It uses the paper's hyperbolic coordinates in the other order:
for a direction `w` (the ray `s = e^{-4w} t` in the `(s, t)`-quadrant) let
`F_α(w) = ∫ 4 e^{-4w} t · 1[e^{-4w} t ≤ α(t)] dt`. Then

* `∫ F_α(w) dw = ∫ α` (Tonelli and `∫_{w₀}^∞ 4 t e^{-4w} dw = t e^{-4w₀}`): `lintegral_radF`;
* `F_α(w) F_β(w') ≤ H((w - w')/2)²` with `H(m) = 2c² e^{4m}/(e^{2m} + 1)⁴ = c²/(8 cosh⁴ m)`
  (from `nc:eq:cx3` and the inequality of arithmetic and geometric means): `radF_mul_le`;
* the Prékopa–Leindler inequality on the line (`pl_line`) for `F_α(w)`, `F_β(-w)`, `H`;
* `∫ H = c²/6`: `lintegral_Hc_le`.

So the sharp constant `6/π` comes from `∫ dm / cosh⁴ m = 4/3`.

No `sorry`, no axioms beyond the standard three.
-/
import ArithmeticRigidity.PartIV.TwoSetPL

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal

set_option linter.deprecated false

/-! ## Prékopa–Leindler for `[0, ∞]`-valued functions -/

theorem pl_line_ennreal {F G : ℝ → ℝ≥0∞} {H : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) (hH0 : ∀ x, 0 ≤ H x) {C : ℝ} (hHC : ∀ x, H x ≤ C)
    (h : ∀ x y, F x * G y ≤ ENNReal.ofReal (H ((x + y) / 2) ^ 2)) :
    (∫⁻ x, F x) * (∫⁻ x, G x) ≤ (∫⁻ x, ENNReal.ofReal (H x)) ^ 2 := by
  by_cases hG0 : ∀ y, G y = 0
  · simp [hG0]
  by_cases hF0 : ∀ x, F x = 0
  · simp [hF0]
  rw [not_forall] at hG0 hF0
  obtain ⟨y0, hy0⟩ := hG0
  obtain ⟨x0, hx0⟩ := hF0
  have hFfin : ∀ x, F x ≠ ⊤ := by
    intro x hx
    have := h x y0
    rw [hx, ENNReal.top_mul hy0, top_le_iff] at this
    exact ENNReal.ofReal_ne_top this
  have hGfin : ∀ y, G y ≠ ⊤ := by
    intro y hy
    have := h x0 y
    rw [hy, ENNReal.mul_top hx0, top_le_iff] at this
    exact ENNReal.ofReal_ne_top this
  have hC0 : 0 ≤ C := (hH0 0).trans (hHC 0)
  have hmul : ∀ x y, (F x).toReal * (G y).toReal ≤ H ((x + y) / 2) ^ 2 := by
    intro x y
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x y)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at this
  have hHsq : ∀ m, H m ^ 2 ≤ C ^ 2 := fun m => pow_le_pow_left₀ (hH0 m) (hHC m) 2
  have hbF : BddAbove (range fun x => (F x).toReal) := by
    have hpos : 0 < (G y0).toReal := ENNReal.toReal_pos hy0 (hGfin y0)
    refine ⟨C ^ 2 / (G y0).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ hpos]
    exact (hmul x y0).trans (hHsq _)
  have hbG : BddAbove (range fun y => (G y).toReal) := by
    have hpos : 0 < (F x0).toReal := ENNReal.toReal_pos hx0 (hFfin x0)
    refine ⟨C ^ 2 / (F x0).toReal, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [le_div_iff₀ hpos, mul_comm]
    exact (hmul x0 y).trans (hHsq _)
  have := pl_line hF.ennreal_toReal hG.ennreal_toReal hH (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) hH0 hbF hbG hmul
  simpa only [ENNReal.ofReal_toReal (hFfin _), ENNReal.ofReal_toReal (hGfin _)] using this

/-! ## The function `H` and its integral -/

/-- `H(m) = 2c² e^{4m} / (e^{2m} + 1)⁴ = c² / (8 cosh⁴ m)`. -/
noncomputable def Hc (c : ℝ) (m : ℝ) : ℝ :=
  2 * c ^ 2 * Real.exp (4 * m) / (Real.exp (2 * m) + 1) ^ 4

theorem Hc_nonneg (c m : ℝ) : 0 ≤ Hc c m := by unfold Hc; positivity

theorem Hc_neg (c m : ℝ) : Hc c (-m) = Hc c m := by
  unfold Hc
  have e1 : Real.exp (4 * -m) = (Real.exp (4 * m))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (2 * -m) = (Real.exp (2 * m))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have e3 : Real.exp (4 * m) = Real.exp (2 * m) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e1, e2, e3]
  have := Real.exp_pos (2 * m)
  field_simp
  ring

theorem Hc_le (c m : ℝ) : Hc c m ≤ 2 * c ^ 2 := by
  unfold Hc
  have h := Real.exp_pos (2 * m)
  have e3 : Real.exp (4 * m) = Real.exp (2 * m) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [div_le_iff₀ (by positivity), e3]
  have h1 : Real.exp (2 * m) ^ 2 ≤ (Real.exp (2 * m) + 1) ^ 4 := by
    have : Real.exp (2 * m) ^ 2 ≤ (Real.exp (2 * m) + 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (Real.exp (2 * m) + 1) ^ 2 := by nlinarith
    calc Real.exp (2 * m) ^ 2 ≤ (Real.exp (2 * m) + 1) ^ 2 * 1 := by linarith
      _ ≤ (Real.exp (2 * m) + 1) ^ 2 * (Real.exp (2 * m) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem measurable_Hc (c : ℝ) : Measurable (Hc c) := by
  unfold Hc; fun_prop

/-- An antiderivative of `H`. -/
noncomputable def Phic (c : ℝ) (m : ℝ) : ℝ :=
  c ^ 2 / 8 * (-4 * ((Real.exp (2 * m) + 1)⁻¹) ^ 2 + 8 / 3 * ((Real.exp (2 * m) + 1)⁻¹) ^ 3)

theorem hasDerivAt_Phic (c m : ℝ) : HasDerivAt (Phic c) (Hc c m) m := by
  have hp : HasDerivAt (fun m : ℝ => Real.exp (2 * m) + 1) (Real.exp (2 * m) * 2) m := by
    have := ((hasDerivAt_id m).const_mul (2 : ℝ)).exp.add_const (1 : ℝ)
    simpa using this
  have hpos : 0 < Real.exp (2 * m) + 1 := by positivity
  have hq := hp.inv hpos.ne'
  have h := (((hq.pow 2).const_mul (-4 : ℝ)).add ((hq.pow 3).const_mul (8 / 3 : ℝ))).const_mul
    (c ^ 2 / 8)
  have e3 : Real.exp (4 * m) = Real.exp (2 * m) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : HasDerivAt (Phic c) _ m := h
  refine h2.congr_deriv ?_
  unfold Hc
  rw [e3]
  simp only [Pi.inv_apply, Nat.cast_ofNat, pow_one,
    show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
  generalize Real.exp (2 * m) = E at hpos
  have hne : E + 1 ≠ 0 := hpos.ne'
  field_simp
  ring

theorem tendsto_Phic (c : ℝ) : Filter.Tendsto (Phic c) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℝ => (Real.exp (2 * m) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop two_pos)))
  have h := (((h1.pow 2).const_mul (-4 : ℝ)).add ((h1.pow 3).const_mul (8 / 3 : ℝ))).const_mul
    (c ^ 2 / 8)
  have h' : Filter.Tendsto (Phic c) Filter.atTop
      (nhds (c ^ 2 / 8 * (-4 * 0 ^ 2 + 8 / 3 * 0 ^ 3))) := h
  simpa using h'

theorem lintegral_Hc_Ioi (c : ℝ) :
    ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal (Hc c m) = ENNReal.ofReal (c ^ 2 / 12) := by
  have hd : ∀ m ∈ Ici (0 : ℝ), HasDerivAt (Phic c) (Hc c m) m := fun m _ => hasDerivAt_Phic c m
  have hnn : ∀ m ∈ Ioi (0 : ℝ), 0 ≤ Hc c m := fun m _ => Hc_nonneg c m
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg' hd hnn (tendsto_Phic c))
      (Filter.Eventually.of_forall fun m => Hc_nonneg c m),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn (tendsto_Phic c)]
  congr 1
  simp only [Phic, mul_zero, Real.exp_zero]
  ring

/-- `∫ H = c²/6`. -/
theorem lintegral_Hc (c : ℝ) : ∫⁻ m, ENNReal.ofReal (Hc c m) = ENNReal.ofReal (c ^ 2 / 6) := by
  have h1 : ∫⁻ m in Iic (0 : ℝ), ENNReal.ofReal (Hc c m)
      = ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal (Hc c m) := by
    rw [← setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm,
      ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_neg_eq_self]
    congr 1
    funext m
    simp only [indicator, mem_Iic, mem_Ici, Left.neg_nonpos_iff, Hc_neg]
  have h2 := lintegral_add_compl (μ := (volume : Measure ℝ))
    (fun m => ENNReal.ofReal (Hc c m)) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, h1, lintegral_Hc_Ioi, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
  rw [← h2]; congr 1; ring

/-! ## The radial functions -/

/-- The part of the subgraph of `γ` used below: `{(w, t) : t > 0, e^{-4w} t ≤ γ(t)}`. -/
def radS (γ : ℝ → ℝ≥0∞) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ ENNReal.ofReal (Real.exp (-4 * p.1) * p.2) ≤ γ p.2}

/-- The density `4 e^{-4w} t`. -/
noncomputable def radG (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp (-4 * p.1) * p.2)

/-- `F_γ(w) = ∫ 4 e^{-4w} t · 1[e^{-4w} t ≤ γ(t)] dt`. -/
noncomputable def radF (γ : ℝ → ℝ≥0∞) (w : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, (radS γ).indicator radG (w, t)

theorem measurableSet_radS {γ : ℝ → ℝ≥0∞} (hγ : Measurable γ) : MeasurableSet (radS γ) := by
  refine MeasurableSet.inter (s₁ := {p : ℝ × ℝ | 0 < p.2})
    (s₂ := {p : ℝ × ℝ | ENNReal.ofReal (Real.exp (-4 * p.1) * p.2) ≤ γ p.2}) ?_ ?_
  · exact measurableSet_lt measurable_const measurable_snd
  · exact measurableSet_le (by fun_prop) (hγ.comp measurable_snd)

theorem measurable_radG : Measurable radG := by unfold radG; fun_prop

theorem measurable_radF {γ : ℝ → ℝ≥0∞} (hγ : Measurable γ) : Measurable (radF γ) :=
  (measurable_radG.indicator (measurableSet_radS hγ)).lintegral_prod_right'

theorem lintegral_exp_Ici {t : ℝ} (ht : 0 < t) (w0 : ℝ) :
    ∫⁻ w in Ici w0, ENNReal.ofReal (4 * Real.exp (-4 * w) * t)
      = ENNReal.ofReal (t * Real.exp (-4 * w0)) := by
  rw [← setLIntegral_congr (Ioi_ae_eq_Ici (a := w0))]
  have hd : ∀ w ∈ Ici w0, HasDerivAt (fun w : ℝ => -(t * Real.exp (-4 * w)))
      (4 * Real.exp (-4 * w) * t) w := by
    intro w _
    have := (((hasDerivAt_id w).const_mul (-4 : ℝ)).exp.const_mul t).neg
    have h2 : HasDerivAt (fun w : ℝ => -(t * Real.exp (-4 * w))) _ w := this
    refine h2.congr_deriv ?_
    simp only [id, mul_one]; ring
  have hnn : ∀ w ∈ Ioi w0, 0 ≤ 4 * Real.exp (-4 * w) * t := fun w _ => by positivity
  have hlim : Filter.Tendsto (fun w : ℝ => -(t * Real.exp (-4 * w))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun w : ℝ => Real.exp (-4 * w)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0))
    simpa using (h1.const_mul t).neg
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnn)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  congr 1; ring

/-- The inner integral over the directions. -/
theorem lintegral_radS_fst {γ : ℝ → ℝ≥0∞} (hfin : ∀ t, 0 < t → γ t ≠ ⊤) (t : ℝ) :
    ∫⁻ w, (radS γ).indicator radG (w, t) = (Ioi (0 : ℝ)).indicator γ t := by
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    by_cases ha : γ t = 0
    · have : ∀ w : ℝ, (w, t) ∉ radS γ := by
        rintro w ⟨_, h2⟩
        rw [ha, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
        have : 0 < Real.exp (-4 * w) * t := by positivity
        linarith
      simp [this, ha]
    · have har : 0 < (γ t).toReal := ENNReal.toReal_pos ha (hfin t ht)
      set ar := (γ t).toReal with har_def
      set w0 := -Real.log (ar / t) / 4 with hw0
      have hmem : ∀ w : ℝ, (w, t) ∈ radS γ ↔ w ∈ Ici w0 := by
        intro w
        simp only [radS, mem_setOf_eq, ht, true_and, mem_Ici]
        rw [← ENNReal.ofReal_toReal (hfin t ht), ENNReal.ofReal_le_ofReal_iff har.le,
          ← le_div_iff₀ ht, ← Real.le_log_iff_exp_le (div_pos har ht), hw0]
        constructor <;> intro h <;> linarith
      have : (fun w : ℝ => (radS γ).indicator radG (w, t))
          = (Ici w0).indicator fun w => ENNReal.ofReal (4 * Real.exp (-4 * w) * t) := by
        funext w
        by_cases hw : w ∈ Ici w0
        · rw [indicator_of_mem hw, indicator_of_mem ((hmem w).mpr hw)]; rfl
        · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw ((hmem w).mp h))]
      rw [this, lintegral_indicator measurableSet_Ici, lintegral_exp_Ici ht]
      have e : Real.exp (-4 * w0) = ar / t := by
        rw [hw0, show -4 * (-Real.log (ar / t) / 4) = Real.log (ar / t) by ring,
          Real.exp_log (div_pos har ht)]
      rw [e, mul_div_cancel₀ _ ht.ne', ENNReal.ofReal_toReal (hfin t ht)]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    have : ∀ w : ℝ, (w, t) ∉ radS γ := fun w h => ht h.1
    simp [this]

/-- `∫ F_γ(w) dw = ∫₀^∞ γ`. -/
theorem lintegral_radF {γ : ℝ → ℝ≥0∞} (hγ : Measurable γ) (hfin : ∀ t, 0 < t → γ t ≠ ⊤) :
    ∫⁻ w, radF γ w = ∫⁻ t in Ioi (0 : ℝ), γ t := by
  unfold radF
  have hm : Measurable (Function.uncurry fun w t : ℝ => (radS γ).indicator radG (w, t)) :=
    measurable_radG.indicator (measurableSet_radS hγ)
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr fun t => lintegral_radS_fst hfin t

/-- `F_γ(w) ≤ 2 e^{-4w} T²` if the ray of direction `w` leaves the subgraph before `T`. -/
theorem radF_le {γ : ℝ → ℝ≥0∞} {w T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ t, (w, t) ∈ radS γ → t ≤ T) :
    radF γ w ≤ ENNReal.ofReal (2 * Real.exp (-4 * w) * T ^ 2) := by
  have h1 : ∀ t, (radS γ).indicator radG (w, t)
      ≤ (Ioc (0 : ℝ) T).indicator (fun t => ENNReal.ofReal (4 * Real.exp (-4 * w) * t)) t := by
    intro t
    by_cases h : (w, t) ∈ radS γ
    · rw [indicator_of_mem h, indicator_of_mem (show t ∈ Ioc (0 : ℝ) T from ⟨h.1, hT t h⟩)]
      rfl
    · rw [indicator_of_notMem h]; exact bot_le
  have hnn : ∀ t ∈ Ioc (0 : ℝ) T, 0 ≤ 4 * Real.exp (-4 * w) * t := fun t ht => by
    have := ht.1; positivity
  have hcont : Continuous fun t : ℝ => 4 * Real.exp (-4 * w) * t := by fun_prop
  calc radF γ w ≤ ∫⁻ t, (Ioc (0 : ℝ) T).indicator
          (fun t => ENNReal.ofReal (4 * Real.exp (-4 * w) * t)) t := lintegral_mono h1
    _ = ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (4 * Real.exp (-4 * w) * t) :=
        lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ t in Ioc (0 : ℝ) T, 4 * Real.exp (-4 * w) * t) :=
        (ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn))).symm
    _ = ENNReal.ofReal (2 * Real.exp (-4 * w) * T ^ 2) := by
        rw [← intervalIntegral.integral_of_le hT0, intervalIntegral.integral_const_mul,
          integral_id]
        congr 1; ring

theorem radF_eq_zero {γ : ℝ → ℝ≥0∞} {w : ℝ} (h : ¬ ∃ t, (w, t) ∈ radS γ) : radF γ w = 0 := by
  have : ∀ t, (radS γ).indicator radG (w, t) = 0 :=
    fun t => indicator_of_notMem (fun ht => h ⟨t, ht⟩) _
  simp [radF, this]

/-- The pointwise inequality for the Prékopa–Leindler inequality:
`F_α(w) F_β(w') ≤ H((w - w')/2)²`. -/
theorem radF_mul_le {α β : ℝ → ℝ≥0∞} {c : ℝ}
    (key : ∀ s s' t u : ℝ, 0 < s → 0 < s' → 0 < t → 0 < u → ENNReal.ofReal s ≤ α t →
      ENNReal.ofReal s' ≤ β u → (Real.sqrt s + Real.sqrt s') * (Real.sqrt t + Real.sqrt u) ≤ c)
    (w w' : ℝ) : radF α w * radF β w' ≤ ENNReal.ofReal (Hc c ((w - w') / 2) ^ 2) := by
  by_cases hE : ∃ t, (w, t) ∈ radS α
  swap
  · rw [radF_eq_zero hE, zero_mul]; exact bot_le
  by_cases hE' : ∃ t, (w', t) ∈ radS β
  swap
  · rw [radF_eq_zero hE', mul_zero]; exact bot_le
  set x := Real.exp (-w) with hx
  set x' := Real.exp (-w') with hx'
  have hx0 : 0 < x := Real.exp_pos _
  have hx0' : 0 < x' := Real.exp_pos _
  have e4 : Real.exp (-4 * w) = x ^ 4 := by
    rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4' : Real.exp (-4 * w') = x' ^ 4 := by
    rw [hx', ← Real.exp_nat_mul]; congr 1; push_cast; ring
  set P := c ^ 2 / (x + x') ^ 4 with hP
  have hpair : ∀ t t', (w, t) ∈ radS α → (w', t') ∈ radS β → t * t' ≤ P := by
    rintro t t' ⟨ht, hs⟩ ⟨ht', hs'⟩
    simp only at ht ht' hs hs'
    rw [e4] at hs
    rw [e4'] at hs'
    have hk := key (x ^ 4 * t) (x' ^ 4 * t') t t' (by positivity) (by positivity) ht ht' hs hs'
    have r1 : Real.sqrt (x ^ 4 * t) = x ^ 2 * Real.sqrt t := by
      rw [Real.sqrt_mul (by positivity), show x ^ 4 = (x ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have r1' : Real.sqrt (x' ^ 4 * t') = x' ^ 2 * Real.sqrt t' := by
      rw [Real.sqrt_mul (by positivity), show x' ^ 4 = (x' ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [r1, r1'] at hk
    set a := Real.sqrt t
    set b := Real.sqrt t'
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = t := Real.sq_sqrt ht.le
    have hb2 : b ^ 2 = t' := Real.sq_sqrt ht'.le
    have h1 : (x + x') ^ 2 * (a * b) ≤ c := by
      nlinarith [sq_nonneg (x * a - x' * b)]
    have h2 : ((x + x') ^ 2 * (a * b)) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [hP, le_div_iff₀ (by positivity), ← ha2, ← hb2]
    nlinarith
  obtain ⟨t0, ht0⟩ := hE
  obtain ⟨t0', ht0'⟩ := hE'
  have hbd : BddAbove {t | (w, t) ∈ radS α} := by
    refine ⟨P / t0', fun t ht => ?_⟩
    rw [le_div_iff₀ ht0'.1]
    exact hpair t t0' ht ht0'
  set T := sSup {t | (w, t) ∈ radS α} with hTdef
  have hT : ∀ t, (w, t) ∈ radS α → t ≤ T := fun t ht => le_csSup hbd ht
  have hT0 : 0 < T := lt_of_lt_of_le ht0.1 (hT t0 ht0)
  have hT' : ∀ t', (w', t') ∈ radS β → t' ≤ P / T := by
    intro t' ht'
    have h1 : T ≤ P / t' := csSup_le ⟨t0, ht0⟩ fun t ht => by
      rw [le_div_iff₀ ht'.1]; exact hpair t t' ht ht'
    rw [le_div_iff₀ ht'.1] at h1
    rw [le_div_iff₀ hT0]; linarith
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have b1 := radF_le hT0.le hT
  have b2 := radF_le (div_nonneg hP0 hT0.le) hT'
  rw [e4] at b1
  rw [e4'] at b2
  calc radF α w * radF β w'
      ≤ ENNReal.ofReal (2 * x ^ 4 * T ^ 2) * ENNReal.ofReal (2 * x' ^ 4 * (P / T) ^ 2) :=
        mul_le_mul' b1 b2
    _ = ENNReal.ofReal (2 * x ^ 4 * T ^ 2 * (2 * x' ^ 4 * (P / T) ^ 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (Hc c ((w - w') / 2) ^ 2) := by
        congr 1
        have e1 : Real.exp (2 * ((w - w') / 2)) = x' / x := by
          rw [hx, hx', ← Real.exp_sub]; congr 1; ring
        have e2 : Real.exp (4 * ((w - w') / 2)) = (x' / x) ^ 2 := by
          rw [← e1, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        unfold Hc
        rw [e1, e2, hP]
        field_simp
        ring

/-- **The one-dimensional statement behind Theorem `nc:lem:twoset` (c) and
Proposition `nc:prop:geomean` (c)**: inequality `nc:eq:cx3` implies `∫α · ∫β ≤ (c²/6)²`. -/
theorem cx_oneDim {α β : ℝ → ℝ≥0∞} (hαm : Measurable α) (hβm : Measurable β) {c : ℝ}
    (hαfin : ∀ t, 0 < t → α t ≠ ⊤) (hβfin : ∀ t, 0 < t → β t ≠ ⊤)
    (key : ∀ s s' t u : ℝ, 0 < s → 0 < s' → 0 < t → 0 < u → ENNReal.ofReal s ≤ α t →
      ENNReal.ofReal s' ≤ β u → (Real.sqrt s + Real.sqrt s') * (Real.sqrt t + Real.sqrt u) ≤ c) :
    (∫⁻ t in Ioi (0 : ℝ), α t) * (∫⁻ t in Ioi (0 : ℝ), β t)
      ≤ ENNReal.ofReal (c ^ 2 / 6) ^ 2 := by
  calc (∫⁻ t in Ioi (0 : ℝ), α t) * (∫⁻ t in Ioi (0 : ℝ), β t)
      = (∫⁻ w, radF α w) * (∫⁻ w, radF β (-w)) := by
        rw [lintegral_radF hαm hαfin, lintegral_neg_eq_self (radF β), lintegral_radF hβm hβfin]
    _ ≤ (∫⁻ m, ENNReal.ofReal (Hc c m)) ^ 2 := by
        refine pl_line_ennreal (F := radF α) (G := fun y => radF β (-y)) (measurable_radF hαm)
          ((measurable_radF hβm).comp measurable_neg) (measurable_Hc c) (Hc_nonneg c)
          (C := 2 * c ^ 2) (Hc_le c) fun x y => ?_
        have := radF_mul_le key x (-y)
        rwa [sub_neg_eq_add] at this
    _ = _ := by rw [lintegral_Hc]

end TwoSet

end PartIV

end ArithmeticRigidity

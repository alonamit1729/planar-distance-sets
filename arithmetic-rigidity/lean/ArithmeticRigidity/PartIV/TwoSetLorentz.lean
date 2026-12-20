/-
Part IV, Section `nc:sub:twoset`: Theorem `nc:lem:twoset` (b) (Lorentzian) and
Proposition `nc:prop:geomean` (b), for nonempty compact sets `W, W' ⊆ ℝ × ℝ`:

  `|{(x - x')(y - y')}| ≥ √(|W| |W'|) ≥ min(|W|, |W'|)`.

The proof is the paper's (Steps 1, 2, 3 of the proof of `nc:lem:twoset` (b), with the weighted sum
kept to the end as in the proof of `nc:prop:geomean` (b)).  Two changes of presentation:
the distribution functions are normalized (`s = t / h_a`, `1 - s = u / h_b`), so that Step 3 is an
integral over `(0, 1)` and no case distinction `h_a ≤ h_b` is needed; and `h_a` is the supremum of
the section measure (that it is attained is not needed).

No `sorry`, no axioms beyond the standard three.
-/
import ArithmeticRigidity.PartIV.TwoSetBasic

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal

set_option linter.deprecated false

/-! ## The one-dimensional statement -/

theorem lintegral_Ioi_eq_Ioo {γ : ℝ → ℝ≥0∞} (hγ : ∀ s, 1 < s → γ s = 0) :
    ∫⁻ s in Ioi (0 : ℝ), γ s = ∫⁻ s in Ioo (0 : ℝ) 1, γ s := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (1 : ℝ)))] with s hs
  have hs1 : s ≠ 1 := hs
  simp only [indicator, mem_Ioi, mem_Ioo]
  rcases lt_or_gt_of_ne hs1 with h | h
  · simp [h]
  · simp [hγ s h, not_lt.mpr h.le]

theorem lintegral_Ioo_reflect (γ : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (0 : ℝ) 1, γ (1 - s) = ∫⁻ s in Ioo (0 : ℝ) 1, γ s := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self ((Ioo (0 : ℝ) 1).indicator γ) 1]
  congr 1
  funext s
  have : (1 - s) ∈ Ioo (0 : ℝ) 1 ↔ s ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : s ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.mp h'))]

theorem affine_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < p * s + q * (1 - s) := by
  rcases hs0.lt_or_eq with h | h
  · have := mul_pos hp h; nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hs1)]
  · subst h; simpa using hq

/-- The one-dimensional statement behind Theorem `nc:lem:twoset` (b) and
Proposition `nc:prop:geomean` (b): inequality `nc:eq:Lor1` for two (normalized) distribution
functions implies `A B ≤ M²`. -/
theorem lorentz_oneDim {α β : ℝ → ℝ≥0∞} (hα : Antitone α) {ha hb M A B : ℝ}
    (hha : 0 < ha) (hhb : 0 < hb) (hM : 0 ≤ M) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ s in Ioi (0 : ℝ), α s = ENNReal.ofReal (A / ha))
    (hB : ∫⁻ s in Ioi (0 : ℝ), β s = ENNReal.ofReal (B / hb))
    (hα1 : ∀ s, 1 < s → α s = 0) (hβ1 : ∀ s, 1 < s → β s = 0)
    (key : ∀ s ∈ Ioo (0 : ℝ) 1,
      α s + β (1 - s) ≤ ENNReal.ofReal (2 * M / (ha * s + hb * (1 - s)))) :
    A * B ≤ M ^ 2 := by
  set g : ℝ → ℝ := fun s => 2 * M * (1 / (ha * s + hb * (1 - s))) with hg
  have hc : Continuous fun s : ℝ => ha * s + hb * (1 - s) :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hint1 : IntervalIntegrable (fun s : ℝ => 1 / (ha * s + hb * (1 - s))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const hc.continuousOn fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact (affine_pos hha hhb hs.1 hs.2).ne'
  have hint : IntervalIntegrable g volume 0 1 := hint1.const_mul _
  have hgI : IntegrableOn g (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).mono_set
      Ioo_subset_Ioc_self
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have := affine_pos hha hhb hs.1.le hs.2.le
    simp only [hg, Pi.zero_apply]
    positivity
  have h1 : ENNReal.ofReal (A / ha) + ENNReal.ofReal (B / hb)
      = ∫⁻ s in Ioo (0 : ℝ) 1, (α s + β (1 - s)) := by
    rw [lintegral_add_left hα.measurable, lintegral_Ioo_reflect β, ← lintegral_Ioi_eq_Ioo hα1,
      ← lintegral_Ioi_eq_Ioo hβ1, hA, hB]
  have h2 : ∫⁻ s in Ioo (0 : ℝ) 1, (α s + β (1 - s))
      ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (g s) := by
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    have := key s hs
    have e : 2 * M / (ha * s + hb * (1 - s)) = g s := by simp only [hg]; ring
    rwa [e] at this
  have h3 : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (g s)
      = ENNReal.ofReal (2 * M * ∫ s in (0 : ℝ)..1, 1 / (ha * s + hb * (1 - s))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgI hg0, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hJ := integral_inv_affine_le hha hhb
  set S := Real.sqrt (ha * hb) with hS
  have hSpos : 0 < S := Real.sqrt_pos.mpr (mul_pos hha hhb)
  have hS2 : S ^ 2 = ha * hb := Real.sq_sqrt (mul_pos hha hhb).le
  have h4 : A / ha + B / hb ≤ 2 * M * (1 / S) := by
    have h5 : ENNReal.ofReal (A / ha + B / hb)
        ≤ ENNReal.ofReal (2 * M * ∫ s in (0 : ℝ)..1, 1 / (ha * s + hb * (1 - s))) := by
      rw [ENNReal.ofReal_add (div_nonneg hA0 hha.le) (div_nonneg hB0 hhb.le), h1, ← h3]
      exact h2
    have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..1, 1 / (ha * s + hb * (1 - s)) := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro s hs
      exact (div_pos one_pos (affine_pos hha hhb hs.1 hs.2)).le
    have h6 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hJ0)).mp h5
    exact h6.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
  -- arithmetic and geometric means
  have hX : 0 ≤ A / ha := div_nonneg hA0 hha.le
  have hY : 0 ≤ B / hb := div_nonneg hB0 hhb.le
  have h7 : 4 * (A / ha) * (B / hb) ≤ (2 * M * (1 / S)) ^ 2 := by
    have : (A / ha + B / hb) ^ 2 ≤ (2 * M * (1 / S)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hX hY) h4 2
    nlinarith [sq_nonneg (A / ha - B / hb)]
  have h8 : 4 * (A / ha) * (B / hb) = 4 * (A * B) / S ^ 2 := by
    rw [hS2]; field_simp
  have h9 : (2 * M * (1 / S)) ^ 2 = 4 * M ^ 2 / S ^ 2 := by field_simp; ring
  rw [h8, h9, div_le_div_iff_of_pos_right (by positivity)] at h7
  linarith

/-! ## The geometry -/

/-- The image set `{(x - x')(y - y') : (x, y) ∈ W, (x', y') ∈ W'}`. -/
def lorImage (W W' : Set (ℝ × ℝ)) : Set ℝ :=
  (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1) * (p.1.2 - p.2.2)) '' (W ×ˢ W')

theorem isCompact_lorImage {W W' : Set (ℝ × ℝ)} (hW : IsCompact W) (hW' : IsCompact W') :
    IsCompact (lorImage W W') :=
  (hW.prod hW').image (by fun_prop)

/-- Step 1 of the proof of Theorem `nc:lem:twoset` (b). -/
theorem lor_step1 {W W' : Set (ℝ × ℝ)} (hW : IsCompact W) (hW' : IsCompact W') {x x' : ℝ}
    (hx : (sec W x).Nonempty) (hx' : (sec W' x').Nonempty) :
    ENNReal.ofReal |x - x'| * (volume (sec W x) + volume (sec W' x'))
      ≤ volume (lorImage W W') := by
  have hsub : (x - x') • (sec W x + -(sec W' x')) ⊆ lorImage W W' := by
    rintro _ ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    refine ⟨((x, y), (x', -z)), ⟨hy, hz⟩, ?_⟩
    simp [sub_eq_add_neg]
  have hbm := bm_line (isCompact_sec hW x) (isCompact_sec hW' x').neg hx hx'.neg
  rw [Measure.measure_neg] at hbm
  calc ENNReal.ofReal |x - x'| * (volume (sec W x) + volume (sec W' x'))
      ≤ ENNReal.ofReal |x - x'| * volume (sec W x + -(sec W' x')) := mul_le_mul_right hbm _
    _ = volume ((x - x') • (sec W x + -(sec W' x'))) := by
        rw [Measure.addHaar_smul]; simp
    _ ≤ _ := measure_mono hsub

theorem sec_ne_top {W : Set (ℝ × ℝ)} (hW : IsCompact W) (x : ℝ) : volume (sec W x) ≠ ⊤ :=
  (isCompact_sec hW x).measure_lt_top.ne

theorem bddAbove_secm {W : Set (ℝ × ℝ)} (hW : IsCompact W) : BddAbove (range (secm W)) := by
  refine ⟨(volume (Prod.snd '' W)).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ENNReal.toReal_mono (hW.image continuous_snd).measure_lt_top.ne
    (measure_mono fun y hy => ⟨(x, y), hy, rfl⟩)

/-- **Proposition `nc:prop:geomean` (b)** in the form `|W| |W'| ≤ M²`. -/
theorem lorentz_mul_le_sq {W W' : Set (ℝ × ℝ)} (hW : IsCompact W) (hW' : IsCompact W') :
    (volume W).toReal * (volume W').toReal ≤ (volume (lorImage W W')).toReal ^ 2 := by
  set M := (volume (lorImage W W')).toReal with hM
  have hIfin : volume (lorImage W W') ≠ ⊤ := (isCompact_lorImage hW hW').measure_lt_top.ne
  by_cases hA : volume W = 0
  · rw [hA]; simp; positivity
  by_cases hB : volume W' = 0
  · rw [hB]; simp; positivity
  have hpa := hsup_pos hW.measurableSet (sec_ne_top hW) (bddAbove_secm hW) hA
  have hpb := hsup_pos hW'.measurableSet (sec_ne_top hW') (bddAbove_secm hW') hB
  refine lorentz_oneDim (α := fun s => volume (lev W (hsup W) s))
    (β := fun s => volume (lev W' (hsup W') s)) (lev_antitone W _) hpa hpb ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_ ?_ ?_ ?_
  · rw [lintegral_lev hW.measurableSet (sec_ne_top hW) hpa, ENNReal.ofReal_div_of_pos hpa,
      ENNReal.ofReal_toReal hW.measure_lt_top.ne]
  · rw [lintegral_lev hW'.measurableSet (sec_ne_top hW') hpb, ENNReal.ofReal_div_of_pos hpb,
      ENNReal.ofReal_toReal hW'.measure_lt_top.ne]
  · intro s hs; simp [lev_eq_empty (bddAbove_secm hW) hpa hs]
  · intro s hs; simp [lev_eq_empty (bddAbove_secm hW') hpb hs]
  · intro s hs
    have hden : 0 < hsup W * s + hsup W' * (1 - s) := affine_pos hpa hpb hs.1.le hs.2.le
    have h2 : 2 * M / (hsup W * s + hsup W' * (1 - s))
        = 2 * (M / (hsup W * s + hsup W' * (1 - s))) := by ring
    rw [h2]
    refine line_two (lev_nonempty hpa hs.2) (lev_nonempty hpb (by linarith [hs.1])) ?_
    intro x hx x' hx'
    have hx1 : hsup W * s ≤ secm W x := by
      have := (le_div_iff₀ hpa).mp hx; linarith
    have hx1' : hsup W' * (1 - s) ≤ secm W' x' := by
      have := (le_div_iff₀ hpb).mp hx'; linarith
    have hne : (sec W x).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      have : secm W x = 0 := by simp [secm, hcon]
      nlinarith [mul_pos hpa hs.1]
    have hne' : (sec W' x').Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      have : secm W' x' = 0 := by simp [secm, hcon]
      nlinarith [mul_pos hpb (sub_pos.mpr hs.2)]
    have h3 := ENNReal.toReal_mono hIfin (lor_step1 hW hW' hne hne')
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_add (sec_ne_top hW x) (sec_ne_top hW' x')] at h3
    rw [le_div_iff₀ hden]
    calc |x - x'| * (hsup W * s + hsup W' * (1 - s))
        ≤ |x - x'| * (secm W x + secm W' x') :=
          mul_le_mul_of_nonneg_left (add_le_add hx1 hx1') (abs_nonneg _)
      _ ≤ M := h3

/-- **Proposition `nc:prop:geomean` (b)**: for compact `W, W' ⊆ ℝ²`,
`Leb {(x - x')(y - y') : (x, y) ∈ W, (x', y') ∈ W'} ≥ √(|W| |W'|)`. -/
theorem prop_geomean_b {W W' : Set (ℝ × ℝ)} (hW : IsCompact W) (hW' : IsCompact W') :
    Real.sqrt ((volume W).toReal * (volume W').toReal) ≤ (volume (lorImage W W')).toReal := by
  rw [← Real.sqrt_sq (ENNReal.toReal_nonneg (a := volume (lorImage W W')))]
  exact Real.sqrt_le_sqrt (lorentz_mul_le_sq hW hW')

theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt (a * b) := by
  apply Real.le_sqrt_of_sq_le
  rcases le_total a b with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **Theorem `nc:lem:twoset` (b)** (Lorentzian): for compact `W, W' ⊆ ℝ²`,
`Leb {(x - x')(y - y') : (x, y) ∈ W, (x', y') ∈ W'} ≥ min(|W|, |W'|)`. -/
theorem thm_twoset_b {W W' : Set (ℝ × ℝ)} (hW : IsCompact W) (hW' : IsCompact W') :
    min (volume W).toReal (volume W').toReal ≤ (volume (lorImage W W')).toReal :=
  (min_le_sqrt_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (prop_geomean_b hW hW')

end TwoSet

end PartIV

end ArithmeticRigidity

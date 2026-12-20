/-
Part IV, Section `nc:sub:twoset`: Theorem `nc:lem:twoset` (c) (complex) and
Proposition `nc:prop:geomean` (c), for compact sets `W, W' ⊆ ℂ × ℂ`:

  `area {(z₁ - z₁')(z₂ - z₂')} ≥ (6/π) √(|W| |W'|) ≥ (6/π) min(|W|, |W'|)`.

Steps 1 and 2 are the paper's (Brunn–Minkowski in the fibre and in the base, giving `nc:eq:cx1`);
the sets `A_t` are not shown to be compact (no upper semicontinuity): inner regularity of Lebesgue
measure is used instead. The rest is `cx_oneDim` of `TwoSetRadial.lean`, which replaces the paper's
Steps 3–6 by the Prékopa–Leindler inequality on the line.

No `sorry`, no axioms beyond the standard three.
-/
import ArithmeticRigidity.PartIV.TwoSetRadial

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal

set_option linter.deprecated false

/-- The image set `{(z₁ - z₁')(z₂ - z₂') : z ∈ W, z' ∈ W'}`. -/
def cxImage (W W' : Set (ℂ × ℂ)) : Set ℂ :=
  (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (p.1.1 - p.2.1) * (p.1.2 - p.2.2)) '' (W ×ˢ W')

theorem isCompact_cxImage {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') :
    IsCompact (cxImage W W') :=
  (hW.prod hW').image (by fun_prop)

/-- Multiplication by `d ∈ ℂ` multiplies areas by `|d|²`. -/
theorem volume_complex_smul (d : ℂ) (S : Set ℂ) :
    volume (d • S) = ENNReal.ofReal (‖d‖ ^ 2) * volume S := by
  have h := Measure.addHaar_image_linearMap (volume : Measure ℂ) (LinearMap.mul ℝ ℂ d) S
  have hdet : LinearMap.det (LinearMap.mul ℝ ℂ d) = ‖d‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  rw [hdet, abs_of_nonneg (by positivity)] at h
  rw [← h]
  congr 1

/-- Step 1 of the proof of Theorem `nc:lem:twoset` (c): Brunn–Minkowski in the fibre. -/
theorem cx_step1 {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') {z z' : ℂ}
    (hz : (sec W z).Nonempty) (hz' : (sec W' z').Nonempty) :
    ‖z - z'‖ ^ 2 * (Real.sqrt (secm W z) + Real.sqrt (secm W' z')) ^ 2
      ≤ (volume (cxImage W W')).toReal := by
  have hIfin : volume (cxImage W W') ≠ ⊤ := (isCompact_cxImage hW hW').measure_lt_top.ne
  have hsub : (z - z') • (sec W z + -(sec W' z')) ⊆ cxImage W W' := by
    rintro _ ⟨_, ⟨y, hy, v, hv, rfl⟩, rfl⟩
    refine ⟨((z, y), (z', -v)), ⟨hy, hv⟩, ?_⟩
    simp [sub_eq_add_neg]
  have hbm := PartII.BM.brunnMinkowski_complex (isCompact_sec hW z) (isCompact_sec hW' z').neg
    hz hz'.neg
  rw [Measure.measure_neg] at hbm
  have h1 : (Real.sqrt (secm W z) + Real.sqrt (secm W' z')) ^ 2
      ≤ (volume (sec W z + -(sec W' z'))).toReal := by
    have := pow_le_pow_left₀ (by positivity) hbm 2
    rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at this
  have h2 := ENNReal.toReal_mono hIfin (measure_mono (μ := volume) hsub)
  rw [volume_complex_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

theorem cx_sec_ne_top {W : Set (ℂ × ℂ)} (hW : IsCompact W) (z : ℂ) : volume (sec W z) ≠ ⊤ :=
  (isCompact_sec hW z).measure_lt_top.ne

theorem cx_lev_ne_top {W : Set (ℂ × ℂ)} (hW : IsCompact W) {t : ℝ} (ht : 0 < t) :
    volume (lev W 1 t) ≠ ⊤ := by
  have hsub : lev W 1 t ⊆ Prod.fst '' W := by
    intro z hz
    simp only [lev, mem_setOf_eq, div_one] at hz
    by_contra hcon
    have : sec W z = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      exact fun hy => hcon ⟨(z, y), hy, rfl⟩
    have : secm W z = 0 := by simp [secm, this]
    linarith
  exact ((hW.image continuous_fst).measure_lt_top.trans_le' (measure_mono hsub)).ne

theorem sec_nonempty_of_mem_lev {X Y : Type*} [MeasureSpace Y] {W : Set (X × Y)} {t : ℝ}
    (ht : 0 < t) {z : X} (hz : z ∈ lev W 1 t) : (sec W z).Nonempty := by
  simp only [lev, mem_setOf_eq, div_one] at hz
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have : secm W z = 0 := by simp [secm, hcon]
  linarith

/-- Step 2 of the proof of Theorem `nc:lem:twoset` (c): Brunn–Minkowski in the base, for compact
subsets of the level sets. -/
theorem cx_step2_compact {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) {K K' : Set ℂ} (hK : IsCompact K) (hK' : IsCompact K')
    (hKne : K.Nonempty) (hKne' : K'.Nonempty) (hKs : K ⊆ lev W 1 t) (hKs' : K' ⊆ lev W' 1 u) :
    (Real.sqrt (volume K).toReal + Real.sqrt (volume K').toReal) * (Real.sqrt t + Real.sqrt u)
      ≤ Real.sqrt (Real.pi * (volume (cxImage W W')).toReal) := by
  set M := (volume (cxImage W W')).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hst : 0 < Real.sqrt t + Real.sqrt u := by
    have := Real.sqrt_pos.mpr ht; have := Real.sqrt_nonneg u; linarith
  set R := Real.sqrt M / (Real.sqrt t + Real.sqrt u) with hR
  have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) hst.le
  have hball : K + -K' ⊆ Metric.closedBall (0 : ℂ) R := by
    rintro _ ⟨z, hz, v, hv, rfl⟩
    have hz1 := hKs hz
    have hz1' := hKs' hv
    have h1 := cx_step1 hW hW' (sec_nonempty_of_mem_lev ht hz1)
      (sec_nonempty_of_mem_lev hu hz1')
    simp only [lev, mem_setOf_eq, div_one] at hz1 hz1'
    have h2 : Real.sqrt t + Real.sqrt u
        ≤ Real.sqrt (secm W z) + Real.sqrt (secm W' (-v)) :=
      add_le_add (Real.sqrt_le_sqrt hz1) (Real.sqrt_le_sqrt hz1')
    have h3 : (‖z - -v‖ * (Real.sqrt t + Real.sqrt u)) ^ 2 ≤ M := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hst.le h2 2) (by positivity)).trans h1
    have h4 : ‖z - -v‖ * (Real.sqrt t + Real.sqrt u) ≤ Real.sqrt M :=
      Real.le_sqrt_of_sq_le h3
    rw [mem_closedBall_zero_iff, hR, le_div_iff₀ hst]
    simpa [sub_eq_add_neg] using h4
  have hbm := PartII.BM.brunnMinkowski_complex hK hK'.neg hKne hKne'.neg
  rw [Measure.measure_neg] at hbm
  have hvol : (volume (K + -K')).toReal ≤ Real.pi * R ^ 2 := by
    have h1 := ENNReal.toReal_mono (by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) (measure_mono (μ := volume) hball)
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR0] at h1
    simpa [mul_comm] using h1
  have h5 : Real.sqrt (volume K).toReal + Real.sqrt (volume K').toReal
      ≤ Real.sqrt (Real.pi * R ^ 2) := hbm.trans (Real.sqrt_le_sqrt hvol)
  have h6 : Real.sqrt (Real.pi * R ^ 2) * (Real.sqrt t + Real.sqrt u)
      = Real.sqrt (Real.pi * M) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR0, hR, Real.sqrt_mul Real.pi_pos.le]
    field_simp
  rw [← h6]
  exact mul_le_mul_of_nonneg_right h5 hst.le

/-- Inequality `nc:eq:cx1` (Step 2), in the form `nc:eq:cx3` used by `cx_oneDim`. -/
theorem cx_step2 {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') {s s' t u : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (ht : 0 < t) (hu : 0 < u)
    (hsα : ENNReal.ofReal s ≤ volume (lev W 1 t)) (hsβ : ENNReal.ofReal s' ≤ volume (lev W' 1 u)) :
    (Real.sqrt s + Real.sqrt s') * (Real.sqrt t + Real.sqrt u)
      ≤ Real.sqrt (Real.pi * (volume (cxImage W W')).toReal) := by
  set c := Real.sqrt (Real.pi * (volume (cxImage W W')).toReal) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set X := (Real.sqrt s + Real.sqrt s') * (Real.sqrt t + Real.sqrt u) with hX
  have hX0 : 0 < X := by
    have := Real.sqrt_pos.mpr hs; have := Real.sqrt_pos.mpr hs'
    have := Real.sqrt_pos.mpr ht; have := Real.sqrt_pos.mpr hu
    positivity
  by_contra hcon
  rw [not_le] at hcon
  -- a factor `ρ < 1` with `ρ X > c`
  set ρ := (c / X + 1) / 2 with hρ
  have hcX : c / X < 1 := (div_lt_one hX0).mpr hcon
  have hcX0 : 0 ≤ c / X := div_nonneg hc0 hX0.le
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρX : c < ρ * X := by
    have : c = c / X * X := by field_simp
    rw [hρ]; nlinarith
  have hlt : ∀ {r : ℝ}, 0 < r → ENNReal.ofReal (ρ ^ 2 * r) < ENNReal.ofReal r := fun {r} hr =>
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by nlinarith [mul_pos hr hρ0])
  obtain ⟨K, hKs, hK, hKlt⟩ :=
    (measurableSet_lev hW.measurableSet 1 t).exists_lt_isCompact ((hlt hs).trans_le hsα)
  obtain ⟨K', hKs', hK', hKlt'⟩ :=
    (measurableSet_lev hW'.measurableSet 1 u).exists_lt_isCompact ((hlt hs').trans_le hsβ)
  have hKne : K.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hKlt
  have hKne' : K'.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hKlt'
  have h1 := cx_step2_compact hW hW' ht hu hK hK' hKne hKne' hKs hKs'
  have hv : ρ * Real.sqrt s ≤ Real.sqrt (volume K).toReal := by
    have := ENNReal.toReal_mono hK.measure_lt_top.ne hKlt.le
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    calc ρ * Real.sqrt s = Real.sqrt (ρ ^ 2 * s) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
      _ ≤ _ := Real.sqrt_le_sqrt this
  have hv' : ρ * Real.sqrt s' ≤ Real.sqrt (volume K').toReal := by
    have := ENNReal.toReal_mono hK'.measure_lt_top.ne hKlt'.le
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    calc ρ * Real.sqrt s' = Real.sqrt (ρ ^ 2 * s') := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
      _ ≤ _ := Real.sqrt_le_sqrt this
  have hst : 0 ≤ Real.sqrt t + Real.sqrt u := by positivity
  have h2 : ρ * X ≤ c := by
    calc ρ * X = (ρ * Real.sqrt s + ρ * Real.sqrt s') * (Real.sqrt t + Real.sqrt u) := by
          rw [hX]; ring
      _ ≤ (Real.sqrt (volume K).toReal + Real.sqrt (volume K').toReal)
            * (Real.sqrt t + Real.sqrt u) :=
          mul_le_mul_of_nonneg_right (add_le_add hv hv') hst
      _ ≤ c := h1
  linarith

/-- **Proposition `nc:prop:geomean` (c)** in the form `|W| |W'| ≤ (π M / 6)²`. -/
theorem cx_mul_le_sq {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') :
    (volume W).toReal * (volume W').toReal
      ≤ (Real.pi * (volume (cxImage W W')).toReal / 6) ^ 2 := by
  set M := (volume (cxImage W W')).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have h := cx_oneDim (α := fun t => volume (lev W 1 t)) (β := fun t => volume (lev W' 1 t))
    (lev_antitone W 1).measurable (lev_antitone W' 1).measurable
    (c := Real.sqrt (Real.pi * M)) (fun t ht => cx_lev_ne_top hW ht)
    (fun t ht => cx_lev_ne_top hW' ht)
    (fun s s' t u hs hs' ht hu h1 h2 => cx_step2 hW hW' hs hs' ht hu h1 h2)
  rw [lintegral_lev hW.measurableSet (cx_sec_ne_top hW) one_pos,
    lintegral_lev hW'.measurableSet (cx_sec_ne_top hW') one_pos, ENNReal.ofReal_one, div_one,
    div_one, Real.sq_sqrt (by positivity)] at h
  have h2 := ENNReal.toReal_mono (by simp) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h2

/-- **Proposition `nc:prop:geomean` (c)**: for compact `W, W' ⊆ ℂ²`, the planar measure of
`{(z₁ - z₁')(z₂ - z₂') : z ∈ W, z' ∈ W'}` is at least `(6/π) √(|W| |W'|)`. -/
theorem prop_geomean_c {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') :
    6 / Real.pi * Real.sqrt ((volume W).toReal * (volume W').toReal)
      ≤ (volume (cxImage W W')).toReal := by
  have hpi := Real.pi_pos
  have h := Real.sqrt_le_sqrt (cx_mul_le_sq hW hW')
  rw [Real.sqrt_sq (by positivity)] at h
  calc 6 / Real.pi * Real.sqrt ((volume W).toReal * (volume W').toReal)
      ≤ 6 / Real.pi * (Real.pi * (volume (cxImage W W')).toReal / 6) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- **Theorem `nc:lem:twoset` (c)** (complex): for compact `W, W' ⊆ ℂ²`, the planar measure of
`{(z₁ - z₁')(z₂ - z₂') : z ∈ W, z' ∈ W'}` is at least `(6/π) min(|W|, |W'|)`. -/
theorem thm_twoset_c {W W' : Set (ℂ × ℂ)} (hW : IsCompact W) (hW' : IsCompact W') :
    6 / Real.pi * min (volume W).toReal (volume W').toReal
      ≤ (volume (cxImage W W')).toReal :=
  (mul_le_mul_of_nonneg_left (min_le_sqrt_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by positivity)).trans (prop_geomean_c hW hW')

end TwoSet

end PartIV

end ArithmeticRigidity

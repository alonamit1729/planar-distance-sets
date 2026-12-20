/-
Part IV, Section `nc:sub:twoset`: tools for the two-set inequalities.

* `sec`, `secm`, `lev`: sections of a set in a product, their measures, and the normalized level
  sets of the section measure (Lemma `nc:lem:sections`, in the form that the proofs use: the
  layer-cake formula `lintegral_lev`; upper semicontinuity of the section measure is not needed,
  because the supremum `hsup` of the section measure is used instead of its maximum).
* `bm_line`: Lemma `nc:lem:line` (i), Brunn–Minkowski on the line for compact sets.
* `line_two`: Lemma `nc:lem:line` (ii).
* `logMean_le`, `integral_inv_affine_le`: the integral of Step 3 of the proof of
  Theorem `nc:lem:twoset` (b), with the inequality `x ≤ sinh x` of Lemma `nc:lem:hyp`.

No `sorry`, no axioms beyond the standard three.
-/
import ArithmeticRigidity.PartII.BrunnMinkowski

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Sections -/

section Sections

variable {X Y : Type*}

/-- The section `W_x = {y : (x, y) ∈ W}`. -/
def sec (W : Set (X × Y)) (x : X) : Set Y := Prod.mk x ⁻¹' W

theorem mem_sec {W : Set (X × Y)} {x : X} {y : Y} : y ∈ sec W x ↔ (x, y) ∈ W := Iff.rfl

theorem isCompact_sec [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {W : Set (X × Y)} (hW : IsCompact W) (x : X) : IsCompact (sec W x) :=
  IsCompact.of_isClosed_subset (hW.image continuous_snd)
    (hW.isClosed.preimage (Continuous.prodMk_right x)) (fun y hy => ⟨(x, y), hy, rfl⟩)

variable [MeasureSpace X] [MeasureSpace Y]

/-- The measure `a(x) = |W_x|` of the section, as a real number. -/
noncomputable def secm (W : Set (X × Y)) (x : X) : ℝ := (volume (sec W x)).toReal

theorem secm_nonneg (W : Set (X × Y)) (x : X) : 0 ≤ secm W x := ENNReal.toReal_nonneg

/-- The normalized level set `{x : a(x) ≥ s h}`. -/
def lev (W : Set (X × Y)) (h s : ℝ) : Set X := {x | s ≤ secm W x / h}

theorem lev_antitone (W : Set (X × Y)) (h : ℝ) :
    Antitone fun s : ℝ => volume (lev W h s) :=
  fun _ _ hst => measure_mono fun _ hx => le_trans hst hx

/-- The supremum of the section measure. -/
noncomputable def hsup (W : Set (X × Y)) : ℝ := sSup (range (secm W))

variable [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]

theorem measurable_secm {W : Set (X × Y)} (hW : MeasurableSet W) : Measurable (secm W) :=
  (measurable_measure_prodMk_left hW).ennreal_toReal

theorem measurableSet_lev {W : Set (X × Y)} (hW : MeasurableSet W) (h s : ℝ) :
    MeasurableSet (lev W h s) :=
  measurableSet_le measurable_const ((measurable_secm hW).div_const h)

/-- Lemma `nc:lem:sections`, the layer-cake formula, normalized by `h > 0`:
`|W| / h = ∫₀^∞ |{x : a(x) ≥ s h}| ds`. -/
theorem lintegral_lev {W : Set (X × Y)} (hW : MeasurableSet W)
    (hfin : ∀ x, volume (sec W x) ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    ∫⁻ s in Ioi (0 : ℝ), volume (lev W h s) = volume W / ENNReal.ofReal h := by
  have h1 := lintegral_eq_lintegral_meas_le (volume : Measure X) (f := fun x => secm W x / h)
    (Filter.Eventually.of_forall fun x => div_nonneg (secm_nonneg W x) hh.le)
    ((measurable_secm hW).div_const h).aemeasurable
  have h2 : ∀ x, ENNReal.ofReal (secm W x / h)
      = volume (Prod.mk x ⁻¹' W) * (ENNReal.ofReal h)⁻¹ := by
    intro x
    rw [ENNReal.ofReal_div_of_pos hh, secm, ENNReal.ofReal_toReal (hfin x), div_eq_mul_inv]
    rfl
  simp only [h2] at h1
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hW)] at h1
  rw [Measure.volume_eq_prod, Measure.prod_apply hW, div_eq_mul_inv]
  exact h1.symm

theorem secm_le_hsup {W : Set (X × Y)} (hbd : BddAbove (range (secm W))) (x : X) :
    secm W x ≤ hsup W := le_csSup hbd ⟨x, rfl⟩

theorem lev_eq_empty {W : Set (X × Y)} (hbd : BddAbove (range (secm W))) (hpos : 0 < hsup W)
    {s : ℝ} (hs : 1 < s) : lev W (hsup W) s = ∅ := by
  ext x
  simp only [lev, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
  exact lt_of_le_of_lt ((div_le_one hpos).mpr (secm_le_hsup hbd x)) hs

theorem lev_nonempty [Nonempty X] {W : Set (X × Y)} (hpos : 0 < hsup W)
    {s : ℝ} (hs : s < 1) : (lev W (hsup W) s).Nonempty := by
  have h1 : s * hsup W < hsup W := by nlinarith
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty _) h1
  exact ⟨x, by simp only [lev, mem_setOf_eq]; rw [le_div_iff₀ hpos]; exact hx.le⟩

theorem hsup_pos {W : Set (X × Y)} (hW : MeasurableSet W)
    (hfin : ∀ x, volume (sec W x) ≠ ⊤) (hbd : BddAbove (range (secm W)))
    (hvol : volume W ≠ 0) : 0 < hsup W := by
  by_contra hcon
  apply hvol
  rw [Measure.volume_eq_prod, Measure.prod_apply hW]
  have : ∀ x, volume (Prod.mk x ⁻¹' W) = 0 := by
    intro x
    have h1 : secm W x ≤ 0 := (secm_le_hsup hbd x).trans (not_lt.mp hcon)
    have h2 : secm W x = 0 := le_antisymm h1 (secm_nonneg W x)
    rcases (ENNReal.toReal_eq_zero_iff _).mp h2 with h | h
    · exact h
    · exact absurd h (hfin x)
  simp [this]

end Sections

/-! ## The line -/

/-- **Lemma `nc:lem:line` (i)**: Brunn–Minkowski on the line, for compact sets. -/
theorem bm_line {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty)
    (hBne : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨b0, hb0, hb0min⟩ := hB.exists_isLeast hBne
  obtain ⟨a1, ha1, ha1max⟩ := hA.exists_isGreatest hAne
  have hsplit := measure_inter_add_diff (μ := (volume : Measure ℝ)) (A + B)
    (measurableSet_Iic (a := a1 + b0))
  have h1 : volume A ≤ volume ((A + B) ∩ Iic (a1 + b0)) := by
    have : (fun x => x + b0) '' A ⊆ (A + B) ∩ Iic (a1 + b0) := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha, b0, hb0, rfl⟩, by have := ha1max ha; simp only [mem_Iic]; linarith⟩
    calc volume A = volume ((fun x => x + b0) '' A) := by
          rw [image_add_right, measure_preimage_add_right]
      _ ≤ _ := measure_mono this
  have h2 : volume B ≤ volume ((A + B) \ Iic (a1 + b0)) := by
    have : (fun x => a1 + x) '' B \ {a1 + b0} ⊆ (A + B) \ Iic (a1 + b0) := by
      rintro _ ⟨⟨b, hb, rfl⟩, hne⟩
      refine ⟨⟨a1, ha1, b, hb, rfl⟩, ?_⟩
      have := hb0min hb
      simp only [mem_singleton_iff] at hne
      simp only [mem_Iic, not_le]
      rcases this.lt_or_eq with h | h
      · linarith
      · exact absurd (by rw [h]) hne
    calc volume B = volume ((fun x => a1 + x) '' B) := by
          rw [image_add_left, measure_preimage_add]
      _ = volume ((fun x => a1 + x) '' B \ {a1 + b0}) :=
          (measure_diff_null Real.volume_singleton).symm
      _ ≤ _ := measure_mono this
  calc volume A + volume B ≤ _ := add_le_add h1 h2
    _ = volume (A + B) := hsplit

/-- **Lemma `nc:lem:line` (ii)**: two nonempty sets of reals whose points are pairwise at distance
at most `D` have total measure at most `2D`. (No measurability is needed.) -/
theorem line_two {E E' : Set ℝ} (hE : E.Nonempty) (hE' : E'.Nonempty) {D : ℝ}
    (h : ∀ θ ∈ E, ∀ θ' ∈ E', |θ - θ'| ≤ D) : volume E + volume E' ≤ ENNReal.ofReal (2 * D) := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨e', he'⟩ := hE'
  have hb : BddAbove E' := ⟨e + D, fun θ' hθ' => by have := abs_le.mp (h e he θ' hθ'); linarith⟩
  have hb' : BddBelow E' := ⟨e - D, fun θ' hθ' => by have := abs_le.mp (h e he θ' hθ'); linarith⟩
  set m := sInf E'
  set m' := sSup E'
  have hmm : m ≤ m' := (csInf_le hb' he').trans (le_csSup hb he')
  have h1 : E ⊆ Icc (m' - D) (m + D) := by
    intro θ hθ
    constructor
    · have : m' ≤ θ + D := csSup_le ⟨e', he'⟩ fun θ' hθ' => by
        have := abs_le.mp (h θ hθ θ' hθ'); linarith
      linarith
    · have : θ - D ≤ m := le_csInf ⟨e', he'⟩ fun θ' hθ' => by
        have := abs_le.mp (h θ hθ θ' hθ'); linarith
      linarith
  have h2 : E' ⊆ Icc m m' := fun θ' hθ' => ⟨csInf_le hb' hθ', le_csSup hb hθ'⟩
  have h3 := h1 he
  calc volume E + volume E' ≤ volume (Icc (m' - D) (m + D)) + volume (Icc m m') :=
        add_le_add (measure_mono h1) (measure_mono h2)
    _ = ENNReal.ofReal (m + D - (m' - D)) + ENNReal.ofReal (m' - m) := by
        rw [Real.volume_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal (2 * D) := by
        rw [← ENNReal.ofReal_add (by linarith [h3.1, h3.2]) (by linarith)]
        congr 1; ring

/-! ## The integral of Step 3 -/

/-- The logarithmic mean is at least the geometric mean
(`x ≤ sinh x`, Lemma `nc:lem:hyp`, with `x = ½ log (p/q)`). -/
theorem logMean_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    (Real.log p - Real.log q) / (p - q) ≤ 1 / Real.sqrt (p * q) := by
  wlog hlt : q < p generalizing p q
  · have := this hq hp hpq.symm (lt_of_le_of_ne (not_lt.mp hlt) hpq)
    have e1 : (Real.log p - Real.log q) / (p - q) = (Real.log q - Real.log p) / (q - p) := by
      rw [← neg_sub (Real.log q), ← neg_sub q, neg_div_neg_eq]
    rw [e1, mul_comm]; exact this
  set r := Real.sqrt (p / q) with hr
  have hr1 : 1 < r := by
    rw [hr, Real.lt_sqrt (by norm_num)]; rw [one_pow, lt_div_iff₀ hq]; linarith
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = p / q := Real.sq_sqrt (div_pos hp hq).le
  have hpr : p = q * r ^ 2 := by rw [hr2]; field_simp
  have hx : 0 ≤ Real.log r := Real.log_nonneg hr1.le
  have hs := Real.self_le_sinh_iff.mpr hx
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hr0] at hs
  have hlog : Real.log p - Real.log q = 2 * Real.log r := by
    rw [← Real.log_div hp.ne' hq.ne', ← hr2, Real.log_pow]; norm_num
  have hsq : Real.sqrt (p * q) = q * r := by
    rw [hpr, show q * r ^ 2 * q = (q * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hlog, hsq, div_le_div_iff₀ (by linarith) (by positivity), hpr]
  have h4 : 2 * Real.log r * r ≤ r ^ 2 - 1 := by
    have : 2 * Real.log r ≤ r - r⁻¹ := by linarith
    calc 2 * Real.log r * r ≤ (r - r⁻¹) * r := mul_le_mul_of_nonneg_right this hr0.le
      _ = r ^ 2 - 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h4 hq.le]

/-- `∫₀¹ ds / (p s + q (1 - s)) ≤ 1/√(pq)`. -/
theorem integral_inv_affine_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ s in (0 : ℝ)..1, 1 / (p * s + q * (1 - s)) ≤ 1 / Real.sqrt (p * q) := by
  by_cases hpq : p = q
  · subst hpq
    have : ∀ s : ℝ, 1 / (p * s + p * (1 - s)) = 1 / p := fun s => by congr 1; ring
    simp only [this, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [Real.sqrt_mul_self hp.le]
  · have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < p * s + q * (1 - s) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      rcases hs.1.lt_or_eq with h | h
      · have := mul_pos hp h; nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hs.2)]
      · subst h; simpa using hq
    have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.log (p * s + q * (1 - s)) / (p - q))
          (1 / (p * s + q * (1 - s))) s := by
      intro s hs
      have h1 : HasDerivAt (fun s : ℝ => p * s + q * (1 - s)) (p - q) s := by
        have h0 : (fun s : ℝ => p * s + q * (1 - s)) = fun s => (p - q) * s + q := by
          funext s; ring
        rw [h0]
        simpa using ((hasDerivAt_id s).const_mul (p - q)).add_const q
      have h2 := (h1.log (hpos s hs).ne').div_const (p - q)
      convert h2 using 1
      field_simp
    have hint : IntervalIntegrable (fun s : ℝ => 1 / (p * s + q * (1 - s))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      have hc : Continuous fun s : ℝ => p * s + q * (1 - s) :=
        (continuous_const.mul continuous_id).add
          (continuous_const.mul (continuous_const.sub continuous_id))
      exact ContinuousOn.div continuousOn_const hc.continuousOn fun s hs => (hpos s hs).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have := logMean_le hp hq hpq
    have e : Real.log (p * 1 + q * (1 - 1)) / (p - q) - Real.log (p * 0 + q * (1 - 0)) / (p - q)
        = (Real.log p - Real.log q) / (p - q) := by
      rw [← sub_div]; congr 2 <;> congr 1 <;> ring
    rw [e]; exact this

end TwoSet

end PartIV

end ArithmeticRigidity

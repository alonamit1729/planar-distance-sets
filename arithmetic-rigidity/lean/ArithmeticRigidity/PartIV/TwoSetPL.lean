/-
Part IV, Section `nc:sub:twoset`: the Prékopa–Leindler inequality on the line (for the midpoint),
used in `TwoSetComplex.lean` for Theorem `nc:lem:twoset` (c) and Proposition `nc:prop:geomean` (c).

* `bm_line_meas`: Brunn–Minkowski on the line for measurable sets (Lemma `nc:lem:line` (i) with
  inner regularity).
* `pl_line`: if `F, G, H ≥ 0` are measurable, `F, G` bounded, and
  `F(x) G(y) ≤ H((x + y)/2)²` for all `x, y`, then `∫F ∫G ≤ (∫H)²`.

Mathlib (v4.37.1) does not have the Prékopa–Leindler inequality. The proof is the classical one:
normalize `F`, `G` by their suprema `f`, `g` and `H` by `√(fg)`; the level set `{H ≥ λ√(fg)}`
contains the half-sum of `{F ≥ λf}` and `{G ≥ λg}`; integrate over `λ ∈ (0, 1)`.

No `sorry`, no axioms beyond the standard three.
-/
import ArithmeticRigidity.PartIV.TwoSetLorentz

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal

set_option linter.deprecated false

/-- Brunn–Minkowski on the line for measurable sets. -/
theorem bm_line_meas {E E' : Set ℝ} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hne : E.Nonempty) (hne' : E'.Nonempty) : volume E + volume E' ≤ volume (E + E') := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨e', he'⟩ := hne'
  by_cases hfin : volume E = ⊤
  · have : volume E ≤ volume (E + E') := by
      calc volume E = volume ((fun x => x + e') '' E) := by
            rw [image_add_right, measure_preimage_add_right]
        _ ≤ _ := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, e', he', rfl⟩)
    rw [hfin] at this ⊢
    rw [top_le_iff.mp this]; exact le_top
  by_cases hfin' : volume E' = ⊤
  · have : volume E' ≤ volume (E + E') := by
      calc volume E' = volume ((fun x => e + x) '' E') := by
            rw [image_add_left, measure_preimage_add]
        _ ≤ _ := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨e, he, x, hx, rfl⟩)
    rw [hfin'] at this ⊢
    rw [top_le_iff.mp this]; exact le_top
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε2 : ((ε / 2 : NNReal) : ℝ≥0∞) ≠ 0 := by
    simpa using (half_pos hε).ne'
  obtain ⟨K, hKE, hK, hKlt⟩ := hE.exists_isCompact_lt_add hfin hε2
  obtain ⟨K', hKE', hK', hKlt'⟩ := hE'.exists_isCompact_lt_add hfin' hε2
  have h1 := bm_line (hK.union isCompact_singleton) (hK'.union isCompact_singleton)
    (A := K ∪ {e}) ⟨e, Or.inr rfl⟩ ⟨e', Or.inr rfl⟩
  have hs : K ∪ {e} ⊆ E := union_subset hKE (singleton_subset_iff.mpr he)
  have hs' : K' ∪ {e'} ⊆ E' := union_subset hKE' (singleton_subset_iff.mpr he')
  have h2 : volume ((K ∪ {e}) + (K' ∪ {e'})) ≤ volume (E + E') :=
    measure_mono (add_subset_add hs hs')
  have h3 : volume K ≤ volume (K ∪ {e}) := measure_mono subset_union_left
  have h3' : volume K' ≤ volume (K' ∪ {e'}) := measure_mono subset_union_left
  have hsum : ((ε / 2 : NNReal) : ℝ≥0∞) + ((ε / 2 : NNReal) : ℝ≥0∞) = (ε : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_halves]
  calc volume E + volume E'
      ≤ (volume K + ((ε / 2 : NNReal) : ℝ≥0∞)) + (volume K' + ((ε / 2 : NNReal) : ℝ≥0∞)) :=
        add_le_add hKlt.le hKlt'.le
    _ = (volume K + volume K') + ε := by rw [← hsum]; ring
    _ ≤ volume (E + E') + ε := by
        gcongr
        exact (add_le_add h3 h3').trans (h1.trans h2)

/-- Arithmetic and geometric means, in the form used twice. -/
theorem mul_le_sq_of_div_add_div_le {X Y Z : ℝ≥0∞} {f g : ℝ} (hf : 0 < f) (hg : 0 < g)
    (h : X / ENNReal.ofReal f + Y / ENNReal.ofReal g
      ≤ 2 * (Z / ENNReal.ofReal (Real.sqrt (f * g)))) : X * Y ≤ Z ^ 2 := by
  set r := Real.sqrt (f * g) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hf hg)
  have hr2 : r ^ 2 = f * g := Real.sq_sqrt (mul_pos hf hg).le
  by_cases hZ : Z = ⊤
  · rw [hZ]; simp
  have hRfin : 2 * (Z / ENNReal.ofReal r) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num)
      (ENNReal.div_lt_top hZ (by simpa using hr0)).ne
  have hX : X ≠ ⊤ := by
    intro hX
    rw [hX, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add, top_le_iff] at h
    exact hRfin h
  have hY : Y ≠ ⊤ := by
    intro hY
    rw [hY, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top, top_le_iff] at h
    exact hRfin h
  set x := X.toReal
  set y := Y.toReal
  set z := Z.toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hY, ← ENNReal.ofReal_toReal hZ,
    ← ENNReal.ofReal_div_of_pos hf, ← ENNReal.ofReal_div_of_pos hg,
    ← ENNReal.ofReal_div_of_pos hr0,
    ← ENNReal.ofReal_add (div_nonneg hx0 hf.le) (div_nonneg hy0 hg.le),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hY, ← ENNReal.ofReal_toReal hZ,
    ← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_pow hz0]
  apply ENNReal.ofReal_le_ofReal
  have hX' : 0 ≤ x / f := div_nonneg hx0 hf.le
  have hY' : 0 ≤ y / g := div_nonneg hy0 hg.le
  have h7 : 4 * (x / f) * (y / g) ≤ (2 * (z / r)) ^ 2 := by
    have : (x / f + y / g) ^ 2 ≤ (2 * (z / r)) ^ 2 := pow_le_pow_left₀ (add_nonneg hX' hY') h 2
    nlinarith [sq_nonneg (x / f - y / g)]
  have h8 : 4 * (x / f) * (y / g) = 4 * (x * y) / r ^ 2 := by
    rw [hr2]; field_simp
  have h9 : (2 * (z / r)) ^ 2 = 4 * z ^ 2 / r ^ 2 := by field_simp; ring
  rw [h8, h9, div_le_div_iff_of_pos_right (by positivity)] at h7
  linarith

/-- The layer-cake formula for a bounded nonnegative function, normalized by its supremum. -/
theorem lintegral_Ioo_level {F : ℝ → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {f : ℝ}
    (hf : 0 < f) (hle : ∀ x, F x ≤ f) :
    ∫⁻ l in Ioo (0 : ℝ) 1, volume {x | l ≤ F x / f}
      = (∫⁻ x, ENNReal.ofReal (F x)) / ENNReal.ofReal f := by
  have h1 := lintegral_eq_lintegral_meas_le (volume : Measure ℝ) (f := fun x => F x / f)
    (Filter.Eventually.of_forall fun x => div_nonneg (hF0 x) hf.le) (hF.div_const f).aemeasurable
  rw [← lintegral_Ioi_eq_Ioo (γ := fun l => volume {x | l ≤ F x / f}), ← h1]
  · have e : ∀ x, ENNReal.ofReal (F x / f) = ENNReal.ofReal (F x) * (ENNReal.ofReal f)⁻¹ :=
      fun x => by rw [ENNReal.ofReal_div_of_pos hf, div_eq_mul_inv]
    simp only [e]
    rw [lintegral_mul_const _ hF.ennreal_ofReal, div_eq_mul_inv]
  · intro s hs
    have : {x | s ≤ F x / f} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt ((div_le_one hf).mpr (hle x)) hs
    rw [this, measure_empty]

/-- **The Prékopa–Leindler inequality on the line**, for the midpoint. -/
theorem pl_line {F G H : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) (hH0 : ∀ x, 0 ≤ H x)
    (hbF : BddAbove (range F)) (hbG : BddAbove (range G))
    (h : ∀ x y, F x * G y ≤ H ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (F x)) * (∫⁻ x, ENNReal.ofReal (G x))
      ≤ (∫⁻ x, ENNReal.ofReal (H x)) ^ 2 := by
  set f := sSup (range F) with hfdef
  set g := sSup (range G) with hgdef
  have hFf : ∀ x, F x ≤ f := fun x => le_csSup hbF ⟨x, rfl⟩
  have hGg : ∀ x, G x ≤ g := fun x => le_csSup hbG ⟨x, rfl⟩
  by_cases hf : f ≤ 0
  · have : ∀ x, ENNReal.ofReal (F x) = 0 := fun x =>
      ENNReal.ofReal_eq_zero.mpr ((hFf x).trans hf)
    simp [this]
  by_cases hg : g ≤ 0
  · have : ∀ x, ENNReal.ofReal (G x) = 0 := fun x =>
      ENNReal.ofReal_eq_zero.mpr ((hGg x).trans hg)
    simp [this]
  rw [not_le] at hf hg
  set r := Real.sqrt (f * g) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hf hg)
  have hr2 : r ^ 2 = f * g := Real.sq_sqrt (mul_pos hf hg).le
  have hmF : ∀ l : ℝ, MeasurableSet {x | l ≤ F x / f} := fun l =>
    measurableSet_le measurable_const (hF.div_const f)
  have hmG : ∀ l : ℝ, MeasurableSet {x | l ≤ G x / g} := fun l =>
    measurableSet_le measurable_const (hG.div_const g)
  have hkey : ∀ l ∈ Ioo (0 : ℝ) 1,
      volume {x | l ≤ F x / f} + volume {x | l ≤ G x / g} ≤ 2 * volume {x | l ≤ H x / r} := by
    intro l hl
    have hneF : {x | l ≤ F x / f}.Nonempty := by
      have h1 : l * f < f := by nlinarith [hl.2]
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty F) h1
      exact ⟨x, by simp only [mem_setOf_eq]; rw [le_div_iff₀ hf]; exact hx.le⟩
    have hneG : {x | l ≤ G x / g}.Nonempty := by
      have h1 : l * g < g := by nlinarith [hl.2]
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty G) h1
      exact ⟨x, by simp only [mem_setOf_eq]; rw [le_div_iff₀ hg]; exact hx.le⟩
    have hsub : {x | l ≤ F x / f} + {x | l ≤ G x / g} ⊆ (2 : ℝ) • {x | l ≤ H x / r} := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨(x + y) / 2, ?_, by simp only [smul_eq_mul]; ring⟩
      simp only [mem_setOf_eq] at hx hy ⊢
      rw [le_div_iff₀ hf] at hx
      rw [le_div_iff₀ hg] at hy
      rw [le_div_iff₀ hr0]
      have h1 : (l * r) ^ 2 ≤ H ((x + y) / 2) ^ 2 := by
        calc (l * r) ^ 2 = (l * f) * (l * g) := by rw [mul_pow, hr2]; ring
          _ ≤ F x * G y := mul_le_mul hx hy (by nlinarith [hl.1]) (hF0 x)
          _ ≤ _ := h x y
      exact (pow_le_pow_iff_left₀ (by nlinarith [hl.1]) (hH0 _) two_ne_zero).mp h1
    calc volume {x | l ≤ F x / f} + volume {x | l ≤ G x / g}
        ≤ volume ({x | l ≤ F x / f} + {x | l ≤ G x / g}) :=
          bm_line_meas (hmF l) (hmG l) hneF hneG
      _ ≤ volume ((2 : ℝ) • {x | l ≤ H x / r}) := measure_mono hsub
      _ = 2 * volume {x | l ≤ H x / r} := by
          rw [Measure.addHaar_smul]; simp
  have hanti : Antitone fun l : ℝ => volume {x | l ≤ F x / f} :=
    fun _ _ hst => measure_mono fun _ hx => le_trans hst hx
  have hH1 : ∫⁻ l in Ioo (0 : ℝ) 1, volume {x | l ≤ H x / r}
      ≤ (∫⁻ x, ENNReal.ofReal (H x)) / ENNReal.ofReal r := by
    have h1 := lintegral_eq_lintegral_meas_le (volume : Measure ℝ) (f := fun x => H x / r)
      (Filter.Eventually.of_forall fun x => div_nonneg (hH0 x) hr0.le)
      (hH.div_const r).aemeasurable
    calc ∫⁻ l in Ioo (0 : ℝ) 1, volume {x | l ≤ H x / r}
        ≤ ∫⁻ l in Ioi (0 : ℝ), volume {x | l ≤ H x / r} :=
          lintegral_mono_set Ioo_subset_Ioi_self
      _ = ∫⁻ x, ENNReal.ofReal (H x / r) := h1.symm
      _ = _ := by
          have e : ∀ x, ENNReal.ofReal (H x / r)
              = ENNReal.ofReal (H x) * (ENNReal.ofReal r)⁻¹ :=
            fun x => by rw [ENNReal.ofReal_div_of_pos hr0, div_eq_mul_inv]
          simp only [e]
          rw [lintegral_mul_const _ hH.ennreal_ofReal, div_eq_mul_inv]
  apply mul_le_sq_of_div_add_div_le hf hg
  rw [← lintegral_Ioo_level hF hF0 hf hFf, ← lintegral_Ioo_level hG hG0 hg hGg,
    ← lintegral_add_left hanti.measurable]
  calc ∫⁻ l in Ioo (0 : ℝ) 1, (volume {x | l ≤ F x / f} + volume {x | l ≤ G x / g})
      ≤ ∫⁻ l in Ioo (0 : ℝ) 1, 2 * volume {x | l ≤ H x / r} :=
        setLIntegral_mono' measurableSet_Ioo hkey
    _ = 2 * ∫⁻ l in Ioo (0 : ℝ) 1, volume {x | l ≤ H x / r} :=
        lintegral_const_mul' _ _ (by norm_num)
    _ ≤ _ := by gcongr

end TwoSet

end PartIV

end ArithmeticRigidity

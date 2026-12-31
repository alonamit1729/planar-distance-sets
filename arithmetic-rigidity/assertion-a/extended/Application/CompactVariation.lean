module

public import Application.SmoothSlice
public import Application.GramVariation
public import Application.GramUniform
public import Application.SliceEnvelope
public import Application.SliceMeasurable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Realizing both signed variations by compact normalized tests
-/

@[expose] public section

open MeasureTheory Real Filter Topology

open scoped ContDiff

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- Truncate outside the perturbation support. Taking the truncation
sufficiently far gives a single admissible test with uniform error in the
direction. The support size of the perturbation can affect this choice. -/
theorem exists_variation_test {φ : Y → ℝ} (hd : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hb : ∀ y, |φ y| ≤ gramTest y)
    {t ε : ℝ} (ht : |t| ≤ 1 / 8) (hε : 0 < ε) :
    ∃ w : Y → ℝ, SmoothSliceTest w ∧ ∀ u : V, ‖u‖ = 1 →
      |log (sliceC u w) - log (β + 1) / 2 - 2 * t * (sliceLinear u φ - powerLinear φ)| ≤
        12 * t^2 + ε := by
  have hc := hd.continuous
  have hct : Continuous (t • φ) := continuous_const.mul hc
  have hst : HasCompactSupport (t • φ) := hs.mul_left (f := fun _ => t)
  have hbt (y : Y) : |(t • φ) y| ≤ gramTest y / 2 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    have hp := gramTest_pos y
    linarith only [hp, mul_le_mul ht (hb y) (abs_nonneg _) (by norm_num)]
  have hF : Continuous (frobSq (K := K)) :=
    (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
  obtain ⟨R,hR⟩ := (IsCompact.image (s := tsupport (t • φ)) hst hF).bddAbove
  have htop : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hg,hn⟩ := ((gram_log_uniform K hε).and (htop.eventually (eventually_ge_atTop R))).exists
  obtain ⟨_,hlog⟩ := hg (t • φ) hct.measurable hbt
  let w := cutGram n + t • φ
  have hp (y : Y) : 0 ≤ w y := by
    change 0 ≤ cutGram n y + (t • φ) y
    by_cases h : (t • φ) y = 0
    · rw [h,add_zero]
      exact (cutGram_bounds n y).1
    · have hle : frobSq y ≤ (n : ℝ)^2 :=
        le_trans (hR ⟨y,subset_tsupport _ h,rfl⟩) hn
      rw [cutGram,Pi.mul_apply,gramCutoff_eq_one hle,one_mul]
      linarith only [gramTest_pos y, (abs_le.mp (hbt y)).1]
  have hw : HasCompactSupport w :=
    ((compact_gramCutoff K n).mul_right (f' := gramTest)).add hst
  have hw0 : 0 < w 0 := by
    change 0 < cutGram n 0 + (t • φ) 0
    rw [cutGram_zero]
    linarith only [gramTest_pos (0 : Y), (abs_le.mp (hbt 0)).1]
  refine ⟨normalizeSliceTest w, smoothSliceTest_normalize
    ((contDiff_cutGram K n).add (hd.const_smul t)) hw hp hw0, ?_⟩
  intro u hu
  have ha := (gram_first_variation hu hc.measurable hb ht).2
  have hl := (hlog u hu).2
  unfold w
  exact abs_le.mpr (by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hl
    constructor <;> linarith only [h₁,h₂,h₃,h₄])

/-- The log score of every normalized test is integrable against any
probability law of unit representatives. -/
theorem IsSliceTest.integrable_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → V} {w : Y → ℝ} (h : IsSliceTest w)
    (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1) :
    Integrable (fun x => log (sliceC (U x) w)) μ := by
  obtain ⟨L,hL⟩ := bounded_log_sliceC_unit h.cont h.compact h.nonneg h.mass
  exact Integrable.of_bound (((measurable_sliceC h.cont.measurable).comp hm).log.aestronglyMeasurable)
    L (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hL _ (hu x)).2)

end PriceEntropy

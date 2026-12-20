/-
# Part IV, Section `nc:sub:twoset`: the two-set inequalities in the forms used later

1. `twoSetLorentzian : TwoSetLorentzian` and `twoSetComplex : TwoSetComplex`: the two `Prop`s of
   `SettingStatements.lean` (Theorem `nc:lem:twoset`(b), (c)) are discharged from
   `TwoSet.thm_twoset_b`, `TwoSet.thm_twoset_c`; the image sets agree by unfolding
   `lorImage`, `cxImage`. With `twoSetEuclidean` (already in `SettingStatements.lean`) all
   three two-set hypotheses of the skeleton are theorems.
2. The same three inequalities as `Arch.KneserTwo` statements (measures in `ℝ≥0∞`, the image
   written `N(W - W')`), the input of `Arch.KneserOne.prod`:
   `kneserTwo_euclidean` (`ℂ → ℝ`, `z ↦ |z|²`, constant `4/π`),
   `kneserTwo_lorentzian` (`ℝ² → ℝ`, `(x, y) ↦ xy`, constant `1`),
   `kneserTwo_complex` (`ℂ² → ℂ`, `(z₁, z₂) ↦ z₁ z₂`, constant `6/π`).

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SettingStatements
import ArithmeticRigidity.PartIV.TwoSet
import ArithmeticRigidity.PartIV.ArchLayerCake

open MeasureTheory Set

open scoped Pointwise ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV

/-- **Theorem `nc:lem:twoset`(b)**, the statement `TwoSetLorentzian` of
`SettingStatements.lean`. -/
theorem twoSetLorentzian : TwoSetLorentzian := fun _ _ hW hW' _ _ =>
  TwoSet.thm_twoset_b hW hW'

/-- **Theorem `nc:lem:twoset`(c)**, the statement `TwoSetComplex` of
`SettingStatements.lean`. -/
theorem twoSetComplex : TwoSetComplex := fun _ _ hW hW' _ _ =>
  TwoSet.thm_twoset_c hW hW'

namespace Arch

/-- The constants of Theorem `nc:lem:twoset`: `4/π` (Euclidean) and `6/π` (complex), as
elements of `ℝ≥0`. The Lorentzian constant is `1`. -/
noncomputable def cE : ℝ≥0 := Real.toNNReal (4 / Real.pi)

noncomputable def cS : ℝ≥0 := Real.toNNReal (6 / Real.pi)

theorem coe_cE : (cE : ℝ) = 4 / Real.pi := Real.coe_toNNReal _ (by positivity)

theorem coe_cS : (cS : ℝ) = 6 / Real.pi := Real.coe_toNNReal _ (by positivity)

/-- From an inequality between real numbers to one in `ℝ≥0∞`. -/
theorem ennreal_of_toReal {a b v : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hv : v ≠ ⊤) {c : ℝ}
    (hc : 0 ≤ c) (h : c * min a.toReal b.toReal ≤ v.toReal) :
    ((Real.toNNReal c : ℝ≥0) : ℝ≥0∞) * min a b ≤ v := by
  have hm : min a b ≠ ⊤ := by simp [ha]
  have h1 : ((Real.toNNReal c : ℝ≥0) : ℝ≥0∞) * min a b
      = ENNReal.ofReal (c * min a.toReal b.toReal) := by
    rw [ENNReal.ofReal_mul hc, ← ENNReal.toReal_min ha hb, ENNReal.ofReal_toReal hm]
    rfl
  rw [h1]
  exact (ENNReal.ofReal_le_iff_le_toReal hv).2 h

theorem image_sub_eq {Z T : Type*} [Sub Z] (N : Z → T) (W W' : Set Z) :
    N '' (W - W') = (fun p : Z × Z => N (p.1 - p.2)) '' (W ×ˢ W') := by
  ext t
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩

/-- **Theorem `nc:lem:twoset`(a)** as a `KneserTwo` statement: Euclidean place, `K_ρ = ℂ`,
`𝐍_ρ(z) = |z|²`, constant `4/π`. -/
theorem kneserTwo_euclidean :
    KneserTwo (volume : Measure ℂ) (volume : Measure ℝ) (fun z : ℂ => ‖z‖ ^ 2) cE := by
  intro W W' hW hW' hne hne'
  have himg : (fun z : ℂ => ‖z‖ ^ 2) '' (W - W') = PartII.NormKneser.distSq W W' :=
    image_sub_eq _ W W'
  rw [himg]
  refine ennreal_of_toReal hW.measure_lt_top.ne hW'.measure_lt_top.ne
    (PartII.NormKneser.isCompact_distSq hW hW').measure_lt_top.ne (by positivity) ?_
  exact twoSetEuclidean W W' hW hW' hne hne'

/-- **Theorem `nc:lem:twoset`(b)** as a `KneserTwo` statement: Lorentzian place,
`K_ρ = ℝ × ℝ`, `𝐍_ρ(x, y) = xy`, constant `1`. -/
theorem kneserTwo_lorentzian :
    KneserTwo (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ) (fun p : ℝ × ℝ => p.1 * p.2) 1 := by
  intro W W' hW hW' _ _
  have himg : (fun p : ℝ × ℝ => p.1 * p.2) '' (W - W') = TwoSet.lorImage W W' :=
    image_sub_eq _ W W'
  rw [himg]
  have h := ennreal_of_toReal hW.measure_lt_top.ne hW'.measure_lt_top.ne
    (TwoSet.isCompact_lorImage hW hW').measure_lt_top.ne (c := 1) zero_le_one
    (by simpa using TwoSet.thm_twoset_b hW hW')
  simpa using h

/-- **Theorem `nc:lem:twoset`(c)** as a `KneserTwo` statement: complex place of `F`,
`K_ρ = ℂ × ℂ`, `𝐍_ρ(z₁, z₂) = z₁ z₂`, constant `6/π`. -/
theorem kneserTwo_complex :
    KneserTwo (volume : Measure (ℂ × ℂ)) (volume : Measure ℂ) (fun p : ℂ × ℂ => p.1 * p.2) cS := by
  intro W W' hW hW' _ _
  have himg : (fun p : ℂ × ℂ => p.1 * p.2) '' (W - W') = TwoSet.cxImage W W' :=
    image_sub_eq _ W W'
  rw [himg]
  exact ennreal_of_toReal hW.measure_lt_top.ne hW'.measure_lt_top.ne
    (TwoSet.isCompact_cxImage hW hW').measure_lt_top.ne (by positivity)
    (TwoSet.thm_twoset_c hW hW')

end Arch

end PartIV
end ArithmeticRigidity

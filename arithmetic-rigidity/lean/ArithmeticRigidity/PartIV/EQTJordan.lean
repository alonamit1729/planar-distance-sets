/-
# Part IV, Lemma `nc:lem:G0`(b) in elementary form: Jordan measurable sets between continuous functions

Package `EQT*` (`EQW.WeakTrunc`; see the header of `EQTFinal.lean`). No number field in this file;
axioms `propext`, `Classical.choice`, `Quot.sound`.

For a bounded measurable set `s` with `μ(∂s) = 0` in a finite-dimensional normed space:

* `exists_outer`: open thickenings `T ⊇ s` with `μ(∂T) = 0` and `μ(T) ≤ μ(s) + η`, of arbitrarily
  small radius;
* `exists_inner`: closed sets `S = (thickening r sᶜ)ᶜ ⊆ s` with `μ(∂S) = 0`, `μ(S) ≥ μ(s) - η`;
* `exists_bump`: a continuous `φ` with `1_s ≤ φ ≤ 1_{thickening r s}`;
* `exists_dip`: a continuous `φ` with `1_{(thickening r sᶜ)ᶜ} ≤ φ ≤ 1_s`;
* `tendsto_of_squeeze`: the limit of a function squeezed, for every `η`, between two convergent
  functions with limits within `C η`.

This is "the indicator function of a set with null boundary is of Riemann type" (the paper: Lemma
`nc:lem:G0`(b) and the last paragraph of the proof of Lemma `nc:lem:weak`), with the sums of the
sandwiching functions controlled by lattice point counts of `T` and `S`.
-/
import Mathlib

open MeasureTheory Filter Topology Metric Bornology

namespace ArithmeticRigidity
namespace PartIV
namespace EQT

noncomputable section

/-- A function squeezed, for every `η > 0`, between two convergent functions whose limits are
within `C η` of `L`, tends to `L`. -/
theorem tendsto_of_squeeze {Y : ℝ → ℝ} {L C : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ (lo hi : ℝ → ℝ) (Llo Lhi : ℝ), Tendsto lo atTop (𝓝 Llo) ∧
      Tendsto hi atTop (𝓝 Lhi) ∧ (∀ᶠ x in atTop, lo x ≤ Y x ∧ Y x ≤ hi x) ∧
      L - C * η ≤ Llo ∧ Lhi ≤ L + C * η) : Tendsto Y atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨lo, hi, Llo, Lhi, hlo, hhi, hev, h1, h2⟩ := h (ε / (2 * (|C| + 1))) (by positivity)
  have hC : C * (ε / (2 * (|C| + 1))) ≤ ε / 2 := by
    have h3 : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
    have h4 : 0 < |C| + 1 := by positivity
    calc C * (ε / (2 * (|C| + 1))) ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ε / 2 := by field_simp
  filter_upwards [hev, Metric.tendsto_nhds.1 hlo (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 hhi (ε / 2) (by positivity)] with x hx h5 h6
  rw [Real.dist_eq, abs_lt] at h5 h6 ⊢
  constructor <;> linarith [hx.1, hx.2, h5.1, h5.2, h6.1, h6.2]

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous function between the indicator functions of `s` and of its open
`r`-thickening. -/
theorem exists_bump (s : Set E) {r : ℝ} (hr : 0 < r) :
    ∃ φ : E → ℝ, Continuous φ ∧ (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧ (∀ t ∈ s, φ t = 1) ∧
      ∀ t, φ t ≠ 0 → t ∈ thickening r s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun t ht => absurd ht (by simp),
      fun t ht => absurd rfl ht⟩
  refine ⟨fun t => max 0 (1 - infDist t s / r), ?_, fun t => ⟨le_max_left _ _, ?_⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact continuous_const.max (continuous_const.sub ((continuous_infDist_pt s).div_const r))
  · refine max_le zero_le_one ?_
    have : 0 ≤ infDist t s / r := div_nonneg infDist_nonneg hr.le
    linarith
  · show max 0 (1 - infDist t s / r) = 1
    rw [infDist_zero_of_mem ht, zero_div, sub_zero]
    exact max_eq_right zero_le_one
  · rw [mem_thickening_iff_infDist_lt hne]
    by_contra hcon
    apply ht
    have h1 : 1 ≤ infDist t s / r := by
      rw [le_div_iff₀ hr]; linarith [not_lt.1 hcon]
    show max 0 (1 - infDist t s / r) = 0
    exact max_eq_left (by linarith)

/-- A continuous function between the indicator functions of the complement of the open
`r`-thickening of `sᶜ` and of `s`. -/
theorem exists_dip (s : Set E) {r : ℝ} (hr : 0 < r) :
    ∃ φ : E → ℝ, Continuous φ ∧ (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧ (∀ t, t ∉ thickening r sᶜ → φ t = 1) ∧
      ∀ t, φ t ≠ 0 → t ∈ s := by
  obtain ⟨ψ, hc, h01, h1, h0⟩ := exists_bump sᶜ hr
  refine ⟨fun t => 1 - ψ t, continuous_const.sub hc, fun t => ⟨by linarith [(h01 t).2],
    by linarith [(h01 t).1]⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have : ψ t = 0 := by
      by_contra h; exact ht (h0 t h)
    show 1 - ψ t = 1
    rw [this, sub_zero]
  · by_contra hts
    apply ht
    show 1 - ψ t = 0
    rw [h1 t hts, sub_self]

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- Outer approximation of a Jordan measurable set by open thickenings with null frontier. -/
theorem exists_outer (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {s : Set E} (hs₁ : IsBounded s)
    (hs₃ : μ (frontier s) = 0) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ μ (frontier (thickening r s)) = 0 ∧
      μ.real (thickening r s) ≤ μ.real s + η := by
  have h1 : Tendsto (fun r => μ.real (cthickening r s)) (𝓝 0) (𝓝 (μ.real s)) := by
    have h := tendsto_measure_cthickening (μ := μ) (s := s)
      ⟨1, one_pos, hs₁.cthickening.measure_lt_top.ne⟩
    rw [measure_closure_of_null_frontier hs₃] at h
    exact (ENNReal.tendsto_toReal hs₁.measure_lt_top.ne).comp h
  obtain ⟨ρ', hρ', hρa⟩ := Metric.eventually_nhds_iff.1
    (h1.eventually (gt_mem_nhds (show μ.real s < μ.real s + η by linarith)))
  obtain ⟨r, ⟨hr0, hrρ⟩, hr⟩ := exists_null_frontier_thickening μ s (lt_min hρ hρ')
  refine ⟨r, hr0, lt_of_lt_of_le hrρ (min_le_left _ _), hr, ?_⟩
  refine (measureReal_mono (thickening_subset_cthickening r s)
    hs₁.cthickening.measure_lt_top.ne).trans (le_of_lt (hρa ?_))
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
  exact lt_of_lt_of_le hrρ (min_le_right _ _)

/-- Inner approximation of a Jordan measurable set by complements of open thickenings of its
complement, with null frontier. -/
theorem exists_inner (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {s : Set E} (hs₁ : IsBounded s)
    (hs₂ : MeasurableSet s) (hs₃ : μ (frontier s) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ μ (frontier (thickening r sᶜ)ᶜ) = 0 ∧
      μ.real s - η ≤ μ.real (thickening r sᶜ)ᶜ := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ s ⊆ closedBall 0 B := by
    obtain ⟨B, hB⟩ := hs₁.subset_closedBall (0 : E)
    exact ⟨max B 1, by positivity, hB.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hBs : ∀ {y : E}, y ∈ s → ‖y‖ ≤ B := fun hy => by simpa using hB hy
  set W : Set E := sᶜ ∩ closedBall 0 (B + 1) with hW
  have hWm : MeasurableSet W := hs₂.compl.inter measurableSet_closedBall
  have hWb : IsBounded W := isBounded_closedBall.subset Set.inter_subset_right
  have hclW : μ (closure W) = μ W := by
    apply le_antisymm _ (measure_mono subset_closure)
    have h1 : closure W ⊆ W ∪ frontier s := by
      intro y hy
      by_cases hys : y ∈ s
      · right
        rw [← frontier_compl]
        refine ⟨closure_mono Set.inter_subset_left hy, ?_⟩
        intro hint
        exact (interior_subset hint) hys
      · left
        refine ⟨hys, ?_⟩
        have : closure W ⊆ closedBall 0 (B + 1) :=
          closure_minimal Set.inter_subset_right isClosed_closedBall
        exact this hy
    calc μ (closure W) ≤ μ (W ∪ frontier s) := measure_mono h1
      _ ≤ μ W + μ (frontier s) := measure_union_le _ _
      _ = μ W := by rw [hs₃, add_zero]
  have h1 : Tendsto (fun r => μ.real (cthickening r W) - μ.real W) (𝓝 0) (𝓝 0) := by
    have h := tendsto_measure_cthickening (μ := μ) (s := W)
      ⟨1, one_pos, hWb.cthickening.measure_lt_top.ne⟩
    rw [hclW] at h
    have h' : Tendsto (fun r => μ.real (cthickening r W)) (𝓝 0) (𝓝 (μ.real W)) :=
      (ENNReal.tendsto_toReal hWb.measure_lt_top.ne).comp h
    simpa using h'.sub_const (μ.real W)
  obtain ⟨ρ, hρ, hρa⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hη))
  obtain ⟨r, ⟨hr0, hrρ⟩, hr⟩ := exists_null_frontier_thickening μ sᶜ (lt_min hρ one_pos)
  set S : Set E := (thickening r sᶜ)ᶜ with hS
  have hSs : S ⊆ s := fun y hy => by
    by_contra hys
    exact hy (self_subset_thickening hr0 _ hys)
  have hSb : IsBounded S := hs₁.subset hSs
  have hcov : s ⊆ S ∪ (cthickening r W \ W) := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inl hyS
    · right
      rw [hS, Set.mem_compl_iff, not_not, mem_thickening_iff] at hyS
      obtain ⟨z, hz, hyz⟩ := hyS
      refine ⟨thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨z, ⟨hz, ?_⟩, hyz⟩),
        fun h => h.1 hy⟩
      rw [mem_closedBall_zero_iff]
      have h3 : ‖z‖ ≤ ‖y‖ + dist y z := by
        rw [dist_comm, dist_eq_norm]
        calc ‖z‖ = ‖y + (z - y)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have := hBs hy
      have := lt_of_lt_of_le hrρ (min_le_right _ _)
      linarith
  refine ⟨r, hr0, by rw [frontier_compl]; exact hr, ?_⟩
  have hfinC : μ (cthickening r W) ≠ ⊤ := hWb.cthickening.measure_lt_top.ne
  have h3 : μ.real s ≤ μ.real (S ∪ (cthickening r W \ W)) :=
    measureReal_mono hcov ((measure_union_lt_top hSb.measure_lt_top
      ((measure_mono Set.sdiff_subset).trans_lt hfinC.lt_top)).ne)
  have h4 := measureReal_union_le (μ := μ) S (cthickening r W \ W)
  have h5 : μ.real (cthickening r W \ W) = μ.real (cthickening r W) - μ.real W :=
    measureReal_sdiff (self_subset_cthickening W) hWm hfinC
  have h6 : μ.real (cthickening r W) - μ.real W < η := by
    apply hρa
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact lt_of_lt_of_le hrρ (min_le_left _ _)
  linarith

end

end EQT
end PartIV
end ArithmeticRigidity

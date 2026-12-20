/-
# Lattice points in real dilates, from the count for integer dilates

Part of the package `EQLat*` (field `lattice` of `EQO.Chain`; see `EQLatCount.lean`).

`EQL.tendsto_real_of_nat`: let `L` be a set in a finite-dimensional real normed space with finitely
many points in every ball, `μ` a measure that is finite on compact sets, and suppose that for every
bounded measurable `s` with `μ(∂s) = 0`
`#{l ∈ L : l/n ∈ s}/n^d → μ(s) c` along the integers `n`. Then the same holds along the reals.

Proof: for `n = ⌊x⌋` the sets `x s` and `n s` differ by `O(1)`, so `x s ⊆ n T` and `n S ⊆ x s` for
an open thickening `T` of `s` and the complement `S` of an open thickening of the complement of
`s`; the thickening radii are chosen with null frontier
(`MeasureTheory.exists_null_frontier_thickening`), and `μ(T), μ(S) → μ(s)` because `μ(∂s) = 0`.
No hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open MeasureTheory Filter Topology Metric Bornology

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points `l` of `L` with `l/x ∈ s`. -/
def pts (L : Set E) (x : ℝ) (s : Set E) : Set E := {l | l ∈ L ∧ x⁻¹ • l ∈ s}

theorem pts_finite {L : Set E} (hfin : ∀ R : ℝ, {l | l ∈ L ∧ ‖l‖ ≤ R}.Finite) {x : ℝ} (hx : 0 < x)
    {s : Set E} (hs : IsBounded s) : (pts L x s).Finite := by
  obtain ⟨B, hB⟩ := hs.subset_closedBall (0 : E)
  refine (hfin (x * B)).subset fun l hl => ⟨hl.1, ?_⟩
  have h1 : ‖x⁻¹ • l‖ ≤ B := by simpa using hB hl.2
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hx, inv_mul_le_iff₀ hx] at h1
  exact h1

theorem pts_mono (L : Set E) (x : ℝ) {s t : Set E} (h : s ⊆ t) : pts L x s ⊆ pts L x t :=
  fun _ hl => ⟨hl.1, h hl.2⟩

/-- `l/n` and `l/x` are close when `n ≤ x ≤ n + 1` and `‖l‖ ≤ B x`. -/
theorem dist_inv_smul {l : E} {n x B : ℝ} (hn : 0 < n) (hnx : n ≤ x) (hx : x ≤ n + 1) (hB : 0 ≤ B)
    (hl : ‖l‖ ≤ B * x) : dist (n⁻¹ • l) (x⁻¹ • l) ≤ B / n := by
  have hx0 : 0 < x := hn.trans_le hnx
  have h0 : 0 ≤ n⁻¹ - x⁻¹ := sub_nonneg.2 (inv_anti₀ hn hnx)
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  calc (n⁻¹ - x⁻¹) * ‖l‖ ≤ (n⁻¹ - x⁻¹) * (B * x) := mul_le_mul_of_nonneg_left hl h0
    _ = B * (x - n) / n := by field_simp
    _ ≤ B / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      nlinarith

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- **Lattice points in real dilates from integer dilates.** -/
theorem tendsto_real_of_nat (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {L : Set E} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (hfin : ∀ R : ℝ, {l | l ∈ L ∧ ‖l‖ ≤ R}.Finite)
    (hnat : ∀ s : Set E, IsBounded s → MeasurableSet s → μ (frontier s) = 0 →
      Tendsto (fun n : ℕ => ((pts L n s).ncard : ℝ) / (n : ℝ) ^ d) atTop (𝓝 (μ.real s * c)))
    {s : Set E} (hs₁ : IsBounded s) (hs₂ : MeasurableSet s) (hs₃ : μ (frontier s) = 0) :
    Tendsto (fun x : ℝ => ((pts L x s).ncard : ℝ) / x ^ d) atTop (𝓝 (μ.real s * c)) := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ s ⊆ closedBall 0 B := by
    obtain ⟨B, hB⟩ := hs₁.subset_closedBall (0 : E)
    exact ⟨max B 1, by positivity, hB.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hBs : ∀ {y : E}, y ∈ s → ‖y‖ ≤ B := fun hy => by simpa using hB hy
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro a ha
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
    have h1 : Tendsto (fun r => (μ.real s - (μ.real (cthickening r W) - μ.real W)) * c) (𝓝 0)
        (𝓝 (μ.real s * c)) := by
      have h := tendsto_measure_cthickening (μ := μ) (s := W)
        ⟨1, one_pos, hWb.cthickening.measure_lt_top.ne⟩
      rw [hclW] at h
      have h' : Tendsto (fun r => μ.real (cthickening r W)) (𝓝 0) (𝓝 (μ.real W)) :=
        (ENNReal.tendsto_toReal hWb.measure_lt_top.ne).comp h
      have h'' := ((tendsto_const_nhds (x := μ.real s)).sub (h'.sub_const (μ.real W))).mul_const c
      simpa using h''
    obtain ⟨ρ, hρ, hρa⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (lt_mem_nhds ha))
    obtain ⟨r, ⟨hr0, hrρ⟩, hr⟩ := exists_null_frontier_thickening μ sᶜ (lt_min hρ one_pos)
    set S : Set E := (thickening r sᶜ)ᶜ with hS
    have hSs : S ⊆ s := fun y hy => by
      by_contra hys
      exact hy (self_subset_thickening hr0 _ hys)
    have hSb : IsBounded S := hs₁.subset hSs
    have hSm : MeasurableSet S := isOpen_thickening.measurableSet.compl
    have hSf : μ (frontier S) = 0 := by rw [hS, frontier_compl]; exact hr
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
    have hmeas : μ.real s - (μ.real (cthickening r W) - μ.real W) ≤ μ.real S := by
      have hfinC : μ (cthickening r W) ≠ ⊤ := hWb.cthickening.measure_lt_top.ne
      have h3 : μ.real s ≤ μ.real (S ∪ (cthickening r W \ W)) :=
        measureReal_mono hcov ((measure_union_lt_top hSb.measure_lt_top
          ((measure_mono Set.sdiff_subset).trans_lt hfinC.lt_top)).ne)
      have h4 := measureReal_union_le (μ := μ) S (cthickening r W \ W)
      have h5 : μ.real (cthickening r W \ W) = μ.real (cthickening r W) - μ.real W :=
        measureReal_sdiff (self_subset_cthickening W) hWm hfinC
      linarith
    have hm : a < μ.real S * c := by
      refine lt_of_lt_of_le (hρa ?_) (mul_le_mul_of_nonneg_right hmeas hc)
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact lt_of_lt_of_le hrρ (min_le_left _ _)
    have hlim : Tendsto (fun n : ℕ => ((pts L n S).ncard : ℝ) / (n : ℝ) ^ d *
        ((n : ℝ) / ((n : ℝ) + 1)) ^ d) atTop (𝓝 (μ.real S * c)) := by
      have h6 := (hnat S hSb hSm hSf).mul ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d)
      simpa using h6
    have hev := (tendsto_nat_floor_atTop (α := ℝ)).eventually (hlim.eventually (lt_mem_nhds hm))
    filter_upwards [hev, eventually_ge_atTop (B / r + 2)] with x hx hxge
    have hBr : 0 < B / r := div_pos hB0 hr0
    have hx0 : 0 < x := by linarith
    have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn0 : 0 < (⌊x⌋₊ : ℝ) := by linarith
    have hnB : B / (⌊x⌋₊ : ℝ) < r := by
      rw [div_lt_iff₀ hn0]
      have : B / r < (⌊x⌋₊ : ℝ) := by linarith
      rw [div_lt_iff₀ hr0] at this
      linarith
    have hsub : pts L (⌊x⌋₊ : ℝ) S ⊆ pts L x s := by
      intro l hl
      refine ⟨hl.1, ?_⟩
      by_contra hls
      apply hl.2
      refine mem_thickening_iff.2 ⟨_, hls, lt_of_le_of_lt (dist_inv_smul hn0 hnx hxn.le hB0.le ?_)
        hnB⟩
      have h7 : ‖(⌊x⌋₊ : ℝ)⁻¹ • l‖ ≤ B := hBs (hSs hl.2)
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn0, inv_mul_le_iff₀ hn0] at h7
      nlinarith
    have hcard : ((pts L (⌊x⌋₊ : ℝ) S).ncard : ℝ) ≤ ((pts L x s).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub (pts_finite hfin hx0 hs₁)
    refine lt_of_lt_of_le hx ?_
    have hpow : ((pts L (⌊x⌋₊ : ℝ) S).ncard : ℝ) / (⌊x⌋₊ : ℝ) ^ d *
        ((⌊x⌋₊ : ℝ) / ((⌊x⌋₊ : ℝ) + 1)) ^ d =
        ((pts L (⌊x⌋₊ : ℝ) S).ncard : ℝ) / ((⌊x⌋₊ : ℝ) + 1) ^ d := by
      rw [div_pow]; field_simp
    rw [hpow]
    calc ((pts L (⌊x⌋₊ : ℝ) S).ncard : ℝ) / ((⌊x⌋₊ : ℝ) + 1) ^ d
        ≤ ((pts L (⌊x⌋₊ : ℝ) S).ncard : ℝ) / x ^ d := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hx0 d)
          exact pow_le_pow_left₀ hx0.le hxn.le d
      _ ≤ _ := div_le_div_of_nonneg_right hcard (pow_pos hx0 d).le
  · -- upper bound
    intro a ha
    have h1 : Tendsto (fun r => μ.real (cthickening r s) * c) (𝓝 0) (𝓝 (μ.real s * c)) := by
      have h := tendsto_measure_cthickening (μ := μ) (s := s)
        ⟨1, one_pos, hs₁.cthickening.measure_lt_top.ne⟩
      rw [measure_closure_of_null_frontier hs₃] at h
      exact ((ENNReal.tendsto_toReal hs₁.measure_lt_top.ne).comp h).mul_const c
    obtain ⟨ρ, hρ, hρa⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds ha))
    obtain ⟨r, ⟨hr0, hrρ⟩, hr⟩ := exists_null_frontier_thickening μ s hρ
    set T : Set E := thickening r s with hT
    have hTb : IsBounded T := hs₁.thickening
    have hm : μ.real T * c < a := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (measureReal_mono
        (thickening_subset_cthickening r s) hs₁.cthickening.measure_lt_top.ne) hc) (hρa ?_)
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact hrρ
    have hev := (tendsto_nat_floor_atTop (α := ℝ)).eventually
      ((hnat T hTb isOpen_thickening.measurableSet hr).eventually (gt_mem_nhds hm))
    filter_upwards [hev, eventually_ge_atTop (B / r + 2)] with x hx hxge
    have hBr : 0 < B / r := div_pos hB0 hr0
    have hx0 : 0 < x := by linarith
    have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn0 : 0 < (⌊x⌋₊ : ℝ) := by linarith
    have hnB : B / (⌊x⌋₊ : ℝ) < r := by
      rw [div_lt_iff₀ hn0]
      have : B / r < (⌊x⌋₊ : ℝ) := by linarith
      rw [div_lt_iff₀ hr0] at this
      linarith
    have hsub : pts L x s ⊆ pts L (⌊x⌋₊ : ℝ) T := by
      intro l hl
      refine ⟨hl.1, mem_thickening_iff.2 ⟨_, hl.2, lt_of_le_of_lt
        (dist_inv_smul hn0 hnx hxn.le hB0.le ?_) hnB⟩⟩
      have h7 : ‖x⁻¹ • l‖ ≤ B := hBs hl.2
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hx0, inv_mul_le_iff₀ hx0] at h7
      linarith
    have hcard : ((pts L x s).ncard : ℝ) ≤ ((pts L (⌊x⌋₊ : ℝ) T).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub (pts_finite hfin hn0 hTb)
    refine lt_of_le_of_lt ?_ hx
    calc ((pts L x s).ncard : ℝ) / x ^ d ≤ ((pts L (⌊x⌋₊ : ℝ) T).ncard : ℝ) / x ^ d :=
          div_le_div_of_nonneg_right hcard (pow_pos hx0 d).le
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hn0 d)
          exact pow_le_pow_left₀ hn0.le hnx d

end

end EQL
end PartIV
end ArithmeticRigidity

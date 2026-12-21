import ArithmeticRigidity.PartII.Eis.Classical

/-!
# Prachar's theorem for `ℤ[ω]` from Delange's theorem, 1: square roots across the line `Re s = 1`

The only result of this file that is used later is `exists_sqrt_extension`: if `F` is analytic on
the open half-plane `Re s > 1` and `F² = Q` there, where `Q` is analytic and non-zero at every
point of the line `Re s = 1`, then `F` agrees on `Re s > 1` with a function that is analytic at
every point of the closed half-plane `Re s ≥ 1`.

Mathlib has holomorphic primitives (hence logarithms) only on discs, so the extension is glued
from local square roots: at a point `t` of the line take a disc on which `Q` has an analytic square
root `R_t`, with the sign for which `R_t = F` on the part of the disc in `Re s > 1` (that part is
convex, so the sign is constant). Two such discs, centred on the line, meet in a convex set that is
symmetric in the line, so it meets `Re s > 1`, and there both roots equal `F`; hence they agree on
the whole intersection.
-/

namespace ArithmeticRigidity.PartII.Eis.Prachar

open Complex Metric Set Filter Topology

/-- A non-vanishing analytic function has an analytic square root on a disc. -/
theorem exists_local_sqrt {Q : ℂ → ℂ} {t : ℂ} (hQ : AnalyticAt ℂ Q t) (h0 : Q t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (ball t r) ∧ ∀ z ∈ ball t r, R z ^ 2 = Q z := by
  have h1 : ∀ᶠ z in 𝓝 t, AnalyticAt ℂ Q z ∧ Q z / Q t ∈ slitPlane := by
    refine hQ.eventually_analyticAt.and ?_
    have hc : ContinuousAt (fun z => Q z / Q t) t := hQ.continuousAt.div_const _
    refine hc.eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    simp [div_self h0]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
  refine ⟨r, hr, fun z => (Q t) ^ ((2 : ℂ)⁻¹) * (Q z / Q t) ^ ((2 : ℂ)⁻¹), ?_, ?_⟩
  · intro z hz
    obtain ⟨hz1, hz2⟩ := hball z hz
    exact analyticAt_const.mul ((hz1.div analyticAt_const h0).cpow analyticAt_const hz2)
  · intro z _
    rw [mul_pow]
    have e1 : ((Q t) ^ ((2 : ℂ)⁻¹)) ^ 2 = Q t := Complex.cpow_ofNat_inv_pow (Q t) 2
    have e2 : ((Q z / Q t) ^ ((2 : ℂ)⁻¹)) ^ 2 = Q z / Q t := Complex.cpow_ofNat_inv_pow _ 2
    rw [e1, e2, mul_div_cancel₀ _ h0]

theorem isOpen_re_gt_one : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re

theorem convex_re_gt_one : Convex ℝ {s : ℂ | 1 < s.re} := convex_halfSpace_re_gt 1

/-- A local square root of `Q` at a point of the line that agrees with `F` to the right of the
line. -/
theorem exists_local_root {F Q : ℂ → ℂ} (hF : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ F s)
    (hFQ : ∀ s : ℂ, 1 < s.re → F s ^ 2 = Q s) {t : ℂ}
    (hQ : AnalyticAt ℂ Q t) (h0 : Q t ≠ 0) :
    ∃ r : ℝ, ∃ R : ℂ → ℂ, 0 < r ∧ AnalyticOnNhd ℂ R (ball t r) ∧ (∀ z ∈ ball t r, R z ^ 2 = Q z) ∧
      ∀ z ∈ ball t r, 1 < z.re → R z = F z := by
  obtain ⟨r, hr, R, hR, hRQ⟩ := exists_local_sqrt hQ h0
  set U : Set ℂ := ball t r ∩ {s : ℂ | 1 < s.re} with hU
  have hUc : IsPreconnected U := ((convex_ball t r).inter convex_re_gt_one).isPreconnected
  have hFU : AnalyticOnNhd ℂ F U := fun z hz => hF z hz.2
  have hRU : AnalyticOnNhd ℂ R U := fun z hz => hR z hz.1
  have hmul : ∀ z ∈ U, (F z - R z) * (F z + R z) = 0 := by
    intro z hz
    linear_combination hFQ z hz.2 - hRQ z hz.1
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hFU.sub hRU) (hFU.add hRU) hmul hUc
    with h | h
  · exact ⟨r, R, hr, hR, hRQ, fun z hz hz1 => (sub_eq_zero.mp (h z ⟨hz, hz1⟩)).symm⟩
  · refine ⟨r, fun z => -R z, hr, hR.neg, fun z hz => by rw [neg_sq]; exact hRQ z hz,
      fun z hz hz1 => ?_⟩
    have := h z ⟨hz, hz1⟩
    simp only [Pi.add_apply] at this
    linear_combination -this

/-- The intersection of two discs centred on the line `Re s = 1` contains, with each point, a
point to the right of the line. -/
theorem exists_right_point {t t' : ℂ} (ht : t.re = 1) (ht' : t'.re = 1) {r r' : ℝ} {s : ℂ}
    (hs : s ∈ ball t r) (hs' : s ∈ ball t' r') (hre : s.re ≤ 1) :
    ∃ w : ℂ, w ∈ ball t r ∧ w ∈ ball t' r' ∧ 1 < w.re := by
  -- the reflection of `s` in the line
  set s₁ : ℂ := ⟨2 - s.re, s.im⟩ with hs₁
  have hd : ∀ u : ℂ, u.re = 1 → dist s₁ u = dist s u := by
    intro u hu
    rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
    congr 1
    simp only [hs₁, hu]
    ring
  have h1 : s₁ ∈ ball t r ∩ ball t' r' := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, hd t ht]; exact hs
    · rw [mem_ball, hd t' ht']; exact hs'
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) s₁ h1
  have hw : s₁ + ((ε / 2 : ℝ) : ℂ) ∈ ball s₁ ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  refine ⟨s₁ + ((ε / 2 : ℝ) : ℂ), (hεs hw).1, (hεs hw).2, ?_⟩
  simp only [add_re, ofReal_re, hs₁]
  linarith

/-- **Square roots across the line.** If `F` is analytic on `Re s > 1` and `F² = Q` there, with
`Q` analytic and non-zero at every point of the line `Re s = 1`, then there is a function `G`,
analytic at every point of `Re s ≥ 1`, with `G = F` on `Re s > 1` (and `G² = Q` on the line). -/
theorem exists_sqrt_extension {F Q : ℂ → ℂ} (hF : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ F s)
    (hQ : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ Q s ∧ Q s ≠ 0)
    (hFQ : ∀ s : ℂ, 1 < s.re → F s ^ 2 = Q s) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ G s) ∧ (∀ s : ℂ, 1 < s.re → G s = F s) ∧
      ∀ s : ℂ, s.re = 1 → G s ^ 2 = Q s := by
  have key : ∀ t : ℂ, ∃ r : ℝ, ∃ R : ℂ → ℂ, t.re = 1 → (0 < r ∧ AnalyticOnNhd ℂ R (ball t r) ∧
      (∀ z ∈ ball t r, R z ^ 2 = Q z) ∧ ∀ z ∈ ball t r, 1 < z.re → R z = F z) := by
    intro t
    by_cases ht : t.re = 1
    · obtain ⟨r, R, h⟩ := exists_local_root hF hFQ (hQ t ht).1 (hQ t ht).2
      exact ⟨r, R, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose r R hrR using key
  classical
  set G : ℂ → ℂ := fun s =>
    if 1 < s.re then F s
    else if h : ∃ t : ℂ, t.re = 1 ∧ s ∈ ball t (r t) then R h.choose s else 0 with hG
  -- on the disc at `t`, `G` is the local root at `t`
  have claim : ∀ t : ℂ, t.re = 1 → ∀ s ∈ ball t (r t), G s = R t s := by
    intro t ht s hs
    by_cases hs1 : 1 < s.re
    · simp only [hG, hs1, ite_true]
      exact ((hrR t ht).2.2.2 s hs hs1).symm
    · have hex : ∃ t : ℂ, t.re = 1 ∧ s ∈ ball t (r t) := ⟨t, ht, hs⟩
      simp only [hG, hs1, ite_false, hex, dite_true]
      obtain ⟨ht', hs'⟩ := hex.choose_spec
      set t' := hex.choose
      obtain ⟨w, hw, hw', hw1⟩ := exists_right_point ht ht' hs hs' (not_lt.mp hs1)
      have hV : IsPreconnected (ball t' (r t') ∩ ball t (r t)) :=
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      have hev : R t' =ᶠ[𝓝 w] R t := by
        have hmem : ball t' (r t') ∩ ball t (r t) ∩ {s : ℂ | 1 < s.re} ∈ 𝓝 w :=
          ((isOpen_ball.inter isOpen_ball).inter isOpen_re_gt_one).mem_nhds ⟨⟨hw', hw⟩, hw1⟩
        filter_upwards [hmem] with z hz
        rw [(hrR t' ht').2.2.2 z hz.1.1 hz.2, (hrR t ht).2.2.2 z hz.1.2 hz.2]
      exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        ((hrR t' ht').2.1.mono inter_subset_left) ((hrR t ht).2.1.mono inter_subset_right) hV
        ⟨hw', hw⟩ hev ⟨hs', hs⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro s hs
    rcases hs.lt_or_eq with h | h
    · refine (hF s h).congr ?_
      filter_upwards [isOpen_re_gt_one.mem_nhds h] with z hz
      simp only [hG, show 1 < z.re from hz, ite_true]
    · have ht : s.re = 1 := h.symm
      refine ((hrR s ht).2.1 s (mem_ball_self (hrR s ht).1)).congr ?_
      filter_upwards [ball_mem_nhds s (hrR s ht).1] with z hz
      exact (claim s ht z hz).symm
  · intro s hs
    simp only [hG, hs, ite_true]
  · intro s hs
    rw [claim s hs s (mem_ball_self (hrR s hs).1)]
    exact (hrR s hs).2.2.1 s (mem_ball_self (hrR s hs).1)

end ArithmeticRigidity.PartII.Eis.Prachar

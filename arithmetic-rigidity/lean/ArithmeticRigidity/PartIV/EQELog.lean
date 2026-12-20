/-
# Part IV, Section `nc:sec:EQ`: a holomorphic logarithm near the closed half-plane `Re s ≥ 1`

See the header of `EQEFinal.lean`. Here `log_extend`: if `Φ` is analytic at every point of
`Re s ≥ 1`, without zeros on `Re s = 1`, and `Λ` is holomorphic on `Re s > 1` with
`exp Λ = Φ` there, then `Λ` extends to a function analytic at every point of `Re s ≥ 1`.

Proof: near `p` on the line, `log(Φ(s)/Φ(p)) + c_p` (principal branch) is a logarithm of `Φ` on a
disc `B_p`, and equals `Λ` on `B_p ∩ {Re > 1}` for a suitable constant `c_p` (the difference has
derivative `0` on a convex set). Two such local logarithms agree on `B_p ∩ B_q`: this set is
convex, and if it is not empty it meets `Re s > 1` (it is symmetric about the line `Re s = 1`),
where both equal `Λ`; the identity theorem applies.
-/
import Mathlib

open Filter Topology Complex Metric

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

/-- The local step of `log_extend`. -/
theorem log_extend_local (Φ Λ : ℂ → ℂ) (hΦ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ Φ s)
    (hΦ0 : ∀ s : ℂ, s.re = 1 → Φ s ≠ 0)
    (hΛ : DifferentiableOn ℂ Λ {s : ℂ | 1 < s.re})
    (hexp : ∀ s : ℂ, 1 < s.re → Complex.exp (Λ s) = Φ s) (p : ℂ) (hp : p.re = 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball p r) ∧
      ∀ s ∈ ball p r, 1 < s.re → L s = Λ s := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΦp := hΦ0 p hp
  have h1 : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ Φ z := (hΦ p hp.ge).eventually_analyticAt
  have h2 : ∀ᶠ z in 𝓝 p, Φ z / Φ p ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun z => Φ z / Φ p) p := (hΦ p hp.ge).continuousAt.div_const _
    have : Φ p / Φ p ∈ Complex.slitPlane := by rw [div_self hΦp]; exact Complex.one_mem_slitPlane
    exact hc.eventually (Complex.isOpen_slitPlane.mem_nhds this)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  set ℓ : ℂ → ℂ := fun s => Complex.log (Φ s / Φ p) with hℓ
  have hℓa : AnalyticOnNhd ℂ ℓ (ball p r) := fun s hs =>
    ((hball s hs).1.div_const).clog (hball s hs).2
  set B : Set ℂ := ball p r ∩ {s : ℂ | 1 < s.re} with hB
  have hBo : IsOpen B := isOpen_ball.inter hopen
  have hBc : Convex ℝ B := (convex_ball p r).inter (convex_halfSpace_re_gt 1)
  set h : ℂ → ℂ := fun s => Λ s - ℓ s with hh
  have hd : DifferentiableOn ℂ h B := fun s hs =>
    ((hΛ s hs.2).mono Set.inter_subset_right).sub
      ((hℓa s hs.1).differentiableAt.differentiableWithinAt)
  have hexph : ∀ s ∈ B, Complex.exp (h s) = Φ p := by
    intro s hs
    have hΦs : Φ s ≠ 0 := by rw [← hexp s hs.2]; exact Complex.exp_ne_zero _
    simp only [hh, hℓ]
    rw [Complex.exp_sub, hexp s hs.2, Complex.exp_log (div_ne_zero hΦs hΦp)]
    field_simp
  have hderiv : Set.EqOn (deriv h) 0 B := by
    intro s hs
    have hda : DifferentiableAt ℂ h s := (hd s hs).differentiableAt (hBo.mem_nhds hs)
    have h3 : HasDerivAt (fun z => Complex.exp (h z)) (Complex.exp (h s) * deriv h s) s :=
      hda.hasDerivAt.cexp
    have h4 : (fun z => Complex.exp (h z)) =ᶠ[𝓝 s] fun _ => Φ p := by
      filter_upwards [hBo.mem_nhds hs] with z hz using hexph z hz
    have h5 : HasDerivAt (fun z => Complex.exp (h z)) 0 s :=
      (hasDerivAt_const s (Φ p)).congr_of_eventuallyEq h4
    have h6 := h3.unique h5
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 (Complex.exp_ne_zero _)
    · simpa using h7
  set z1 : ℂ := p + (r / 2 : ℝ) with hz1
  have hz1B : z1 ∈ B := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, hz1, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    · show 1 < z1.re
      rw [hz1]; simp [hp]; positivity
  refine ⟨r, hr, fun s => ℓ s + h z1, fun s hs => (hℓa s hs).add analyticAt_const,
    fun s hs hs1 => ?_⟩
  have := hBo.is_const_of_deriv_eq_zero hBc.isPreconnected hd hderiv (show s ∈ B from ⟨hs, hs1⟩)
    hz1B
  rw [← this]
  simp [hh]

/-- **Holomorphic logarithm near the closed half-plane.** -/
theorem log_extend (Φ Λ : ℂ → ℂ) (hΦ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ Φ s)
    (hΦ0 : ∀ s : ℂ, s.re = 1 → Φ s ≠ 0)
    (hΛ : DifferentiableOn ℂ Λ {s : ℂ | 1 < s.re})
    (hexp : ∀ s : ℂ, 1 < s.re → Complex.exp (Λ s) = Φ s) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s) ∧ ∀ s : ℂ, 1 < s.re → L s = Λ s := by
  classical
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hloc := log_extend_local Φ Λ hΦ hΦ0 hΛ hexp
  choose! r hr Lp hLa hLΛ using hloc
  -- two local logarithms agree where both are defined
  have hagree : ∀ p q : ℂ, p.re = 1 → q.re = 1 → ∀ s ∈ ball p (r p) ∩ ball q (r q),
      Lp p s = Lp q s := by
    intro p q hp hq s hs
    set U : Set ℂ := ball p (r p) ∩ ball q (r q) with hU
    have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
    have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
    -- a point of `U` with real part `≥ 1`
    obtain ⟨w, hwU, hw1⟩ : ∃ w ∈ U, 1 ≤ w.re := by
      by_cases h1 : 1 ≤ s.re
      · exact ⟨s, hs, h1⟩
      · have hrefl : ∀ c : ℂ, c.re = 1 → dist (s + (2 * (1 - s.re) : ℝ)) c = dist s c := by
          intro c hc
          rw [dist_eq_norm, dist_eq_norm]
          have e : s + (2 * (1 - s.re) : ℝ) - c = -(starRingEnd ℂ) (s - c) := by
            apply Complex.ext <;> simp [hc] <;> ring
          rw [e, norm_neg, Complex.norm_conj]
        refine ⟨s + (2 * (1 - s.re) : ℝ), ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball, hrefl p hp]; exact hs.1
        · rw [mem_ball, hrefl q hq]; exact hs.2
        · simp; linarith
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo w hwU
    set z0 : ℂ := w + (ε / 2 : ℝ) with hz0
    have hz0U : z0 ∈ U := by
      apply hεU
      rw [mem_ball, hz0, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have hz01 : 1 < z0.re := by
      rw [hz0]; simp; linarith
    have hev : Lp p =ᶠ[𝓝 z0] Lp q := by
      filter_upwards [hUo.mem_nhds hz0U, hopen.mem_nhds hz01] with z hz hz1
      rw [hLΛ p hp z hz.1 hz1, hLΛ q hq z hz.2 hz1]
    exact ((hLa p hp).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hLa q hq).mono Set.inter_subset_right) hUc.isPreconnected hz0U hev hs
  set L : ℂ → ℂ := fun s => if 1 < s.re then Λ s else
    if h : ∃ p : ℂ, p.re = 1 ∧ s ∈ ball p (r p) then Lp h.choose s else 0 with hL
  refine ⟨L, fun s hs => ?_, fun s hs => ?_⟩
  · rcases hs.lt_or_eq with h1 | h1
    · have h2 : L =ᶠ[𝓝 s] Λ := by
        filter_upwards [hopen.mem_nhds h1] with z hz
        simp only [hL]; rw [if_pos hz]
      exact (hΛ.analyticAt (hopen.mem_nhds h1)).congr h2.symm
    · have hp : s.re = 1 := h1.symm
      have h2 : L =ᶠ[𝓝 s] Lp s := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hr s hp))] with z hz
        simp only [hL]
        by_cases hz1 : 1 < z.re
        · rw [if_pos hz1, hLΛ s hp z hz hz1]
        · have hex : ∃ p : ℂ, p.re = 1 ∧ z ∈ ball p (r p) := ⟨s, hp, hz⟩
          rw [if_neg hz1, dif_pos hex]
          exact hagree _ _ hex.choose_spec.1 hp z ⟨hex.choose_spec.2, hz⟩
      exact (hLa s hp s (mem_ball_self (hr s hp))).congr h2.symm
  · simp only [hL]; rw [if_pos hs]

end EQE
end PartIV
end ArithmeticRigidity

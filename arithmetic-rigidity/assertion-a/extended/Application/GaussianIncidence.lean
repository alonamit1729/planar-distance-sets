module

public import Application.BallBound
public import Application.GaussianTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrated incidence estimate for variable tests

At the scales in §4 the exact bound has order at most V³. Both scalar errors
are uniformly bounded. The explicit upper bound on the mass of
the floored reference tends to one.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {X G Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n C Q V J : ℝ}
  {S : Finset Y} {Z : Y → X} {W : X × X → ℝ}

omit [Fintype Y] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
    [BorelSpace X] in
private theorem outside_region (hQ : 4 ≤ Q) (hV : Q ^ 30 ≤ V)
    (hZ : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V)
    (hs : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ exp (Q ^ 8))
    (u : X × X) (ho : u.2 ∉ Metric.closedBall (0 : X) (exp (2 * V))) (a : Y) :
    shiftedTest S Z W u a = 0 := by
  by_cases ha : a ∈ S
  · rw [shiftedTest, ite_eq_left ha]
    by_contra hw
    have hq : 1 ≤ Q := by linarith
    have hv : 2 ≤ V := le_trans (by linarith : 2 ≤ Q)
      ((le_self_pow₀ hq (by decide : (30 : ℕ) ≠ 0)).trans hV)
    have h₁ : ‖u.2 - Z a‖ ≤ exp V := (hs (u.1, u.2 - Z a) hw).trans
      (exp_le_exp.mpr ((pow_le_pow_right₀ hq (by decide : 8 ≤ 30)).trans hV))
    have h₂ : 3 ≤ exp V := by linarith [add_one_le_exp V]
    apply ho
    rw [Metric.mem_closedBall, dist_zero_right, two_mul, exp_add]
    have h₃ := norm_sub_le_norm_sub_add_norm_sub u.2 (Z a) 0
    rw [sub_zero, sub_zero] at h₃
    linarith only [h₁, hZ a ha, h₃, mul_le_mul_of_nonneg_right h₂ (exp_pos V).le]
  · simp [shiftedTest, ha]

/-- Price (4.8), with all powers at their manuscript values. The hypothesis
on the tests allows arbitrary measurable dependence on the first coordinate.
The conclusion also controls the mass of the floored reference and proves
integrability before the weighted sum over motions is taken. -/
theorem MiddleGeometry.gaussian_incidence
    (h : MiddleGeometry M T n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (hQ : 4 ≤ Q) (hV : Q ^ 30 ≤ V) (hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hZ : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V)
    (hm : Measurable W) (hw : ∀ u, 0 ≤ W u) (hu : ∀ u, W u ≤ exp (Q ^ 11))
    (hs : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ exp (Q ^ 8))
    (h₁ : ∀ x, (∫ y, W (x,y) ^ (4 / 3 : ℝ)) = 1) :
    let δ := exp (-(V ^ (13 / 10 : ℝ)))
    let φ := (gaussianDifference (exp (J / 8)) : X × X → ℝ)
    let E : Set (X × X) := Prod.snd ⁻¹' Metric.closedBall (0 : X) (exp (2 * V))
    let w := shiftedTest S Z W
    let b₀ := floorPower n δ E w
    let ν := (volume : Measure X).prod volume
    (∀ u ∉ E, ∀ a, w u a = 0) ∧
    Integrable (fun u => b₀ u * φ u) ν ∧ (∫ u, b₀ u * φ u ∂ν) ≤ exp (exp (-Q)) + exp (-Q) ∧
    (∀ g, Integrable (motionTest n δ E w φ (M g ∩ S)) ν) ∧
    (∑ g, refMass n (M g ∩ S) *
      ∫ u, matchMean (M g ∩ S) (w u) ^ 2 / √(b₀ u) * φ u ∂ν) ≤
        testConstant C (V ^ (3 / 2 : ℝ)) * (4 * exp (exp (-Q)) + 1) := by
  intro δ φ E w b₀ ν
  let A := Metric.closedBall (0 : X) (exp (2 * V))
  have ha : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have he : MeasurableSet E := ha.preimage measurable_snd
  have hL : 0 ≤ log (2 * n) := zero_le_one.trans (one_le_log_twice h.size)
  have hn : 0 < n := by linarith [h.size]
  have hc := h.constant
  have hv : 0 < V := (pow_pos (by linarith : 0 < Q) 30).trans_le hV
  have ho : ∀ u ∉ E, ∀ a, w u a = 0 := fun u h => outside_region hQ hV hZ hs u h
  obtain ⟨hε,hR⟩ := gaussian_parameters hQ hJ hd
  obtain ⟨hi,hb⟩ := shifted_power_integral S Z h.area hn hm hw hs h₁ (exp_pos (J/8))
    (exp_pos (Q ^ 8)).le (exp_pos _) hε hR
  obtain ⟨hr,hv'⟩ := gaussianDifference_region (exp_pos (J / 8)) ha measure_closedBall_lt_top.ne
  obtain ⟨hua, hba, hah, hhk⟩ := floor_parameters hQ hV hL hVL
  obtain ⟨hx,hy⟩ := floor_scale (by positivity) (by linarith : 0 ≤ Q) hua hba hah (exp_pos _) hhk
    (hv'.trans (ball_volume hQ hV hd))
  have hwi (u) (a) : 0 ≤ w u a := by
    unfold w shiftedTest
    split
    · exact hw _
    · exact le_rfl
  have hwu (u) (a) : w u a ≤ exp (Q ^ 11) := by
    unfold w shiftedTest
    split
    · exact hu _
    · exact (exp_pos _).le
  have hvw (u) (a) (ha : a ∉ S) : w u a = 0 := by simp [w, shiftedTest, ha]
  obtain ⟨hg,hg'⟩ := h.integrated_test hk (exp_pos _) (by positivity : 0 ≤ V ^ (3 / 2 : ℝ))
    (exp_pos (-(V ^ (13 / 10 : ℝ)))) S hwi hwu hvw (measurable_shiftedTest S Z hm)
    (gaussianDifference_measurable _) (gaussianDifference_nonneg (exp_pos _)) he hi hr
  have heq : (fun u => b₀ u * φ u) = (fun u => testPower n (w u) * φ u) +
      (fun u => δ * E.indicator φ u) := by
    ext u
    by_cases hmem : u ∈ E
    · simp only [Pi.add_apply, b₀, floorPower, Set.indicator_of_mem hmem, add_mul]
    · simp [b₀, floorPower, hmem, testPower, ho u hmem]
  refine ⟨ho, heq.symm ▸ hi.add (hr.const_mul δ), ?_, hg, ?_⟩
  · rw [heq]
    refine (integral_add hi (hr.const_mul δ)).trans_le ?_
    rw [integral_const_mul]
    exact add_le_add hb hy
  · exact hg'.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)) hx)
      (by unfold testConstant; positivity))

end PriceEntropy

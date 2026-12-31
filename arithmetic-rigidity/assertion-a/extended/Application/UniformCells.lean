module

public import Application.GridData
public import Application.GridScale
public import Reusable.MeasureTheory.CellMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uniform-cell density estimate (4.7)

At each output we integrate the pointwise Lipschitz error on a single ball.
The cells in one group must be disjoint, but no covering property, counting
estimate near the output, or boundary event is needed.
-/

public section

open Real MeasureTheory Finset

namespace PriceEntropy

variable {A ι G X : Type*} [DecidableEq ι] [DecidableEq G]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The geometric inputs to the comparison. Regions can overlap across
different direction labels. The representative density only needs a
one-sided perturbation estimate at the same first output. For a genuine
grid use the full set of fine labels in each occurring group. -/
structure GridComparison (d : CellSampling A ι G X) (Q J : ℝ) where
  region : ι → Set X
  repr : G → X → X → ℝ
  count : ∀ j, ((d.cells.filter fun i => d.group i = j).card : ℝ) =
    (exp J ^ Module.finrank ℝ X) ^ 2
  meas : ∀ i ∈ d.cells, MeasurableSet (region i)
  vol : ∀ i ∈ d.cells, volume.real (region i) = (exp J ^ Module.finrank ℝ X)⁻¹
  disjoint : ∀ j, Set.PairwiseDisjoint
    (↑(d.cells.filter fun i => d.group i = j) : Set ι) region
  diameter : ∀ a ∈ d.atoms, ∀ x ∈ region (d.fine a), ‖d.center a - x‖ ≤ 80 * Q ^ 2 * exp (-J)
  nonneg : ∀ j y v, 0 ≤ repr j y v
  mass : ∀ j y, (∫ v, repr j y v) = 1
  noise_nonneg : ∀ a ∈ d.atoms, ∀ u, 0 ≤ d.noise a u
  support : ∀ a ∈ d.atoms, ∀ u, d.noise a u ≠ 0 → ‖u.2 - d.center a‖ ≤ exp (Q ^ 8)
  perturb : ∀ a ∈ d.atoms, ∀ u, d.noise a u ≠ 0 → ∀ v,
    d.noise a u ≤ repr (d.group (d.fine a)) u.1 v +
      exp (Q ^ 11) * (‖(u.2 - d.center a) - v‖ + exp (Q ^ 8) * exp (-J))

variable {d : CellSampling A ι G X} {Q J σ : ℝ}

namespace GridComparison

/-- Pointwise estimate (4.7) with log loss exp(−Q). The Gaussian shift
coefficient is exactly R/σ². Every fine cell contributes the same weight,
regardless of its actual probability. -/
theorem uniform_cells (h : GridComparison d Q J)
    (hQ : 32 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hs : 0 < σ) (j : G) (u : X × X) :
    let V := exp J ^ Module.finrank ℝ X
    (∑ i ∈ d.cells with d.group i = j, (V ^ 2)⁻¹ * d.kernel σ i u) ≤
      V⁻¹ * exp (gridExponent σ (exp (Q ^ 8)) (exp (-Q)) u) := by
  intro V
  let R := exp (Q ^ 8)
  let δ := exp (Q ^ 11) * ((80 * Q ^ 2 + R) * exp (-J))
  let B := Metric.closedBall (0 : X) (2 * R)
  let S := d.cells.filter fun i => d.group i = j
  let E := exp (gridExponent σ R 0 u)
  have hδ : 0 ≤ δ := by unfold δ R; positivity
  have he : 0 < E := exp_pos _
  have hv : 0 < V := by unfold V; positivity
  obtain ⟨hdiam,herr⟩ := grid_parameters X hQ hJ hd
  have hfin (i) (hi : i ∈ S) : volume (h.region i) ≠ ⊤ := by
    intro ht
    have hy := h.vol i (mem_filter.mp hi).1
    rw [measureReal_def, ht, ENNReal.toReal_top] at hy
    exact (inv_pos.mpr hv).ne hy
  have hb (i) (hi : i ∈ S) (x) (hx : x ∈ h.region i) :
      d.kernel σ i u / E ≤ h.repr j u.1 (u.2-x) + B.indicator (fun _ => δ) (u.2-x) := by
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    rw [div_le_iff₀ he, mul_comm _ E]
    refine d.kernel_le hs h.noise_nonneg h.support hi u
      (add_nonneg (h.nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => hδ) _)) ?_
    intro a ha hf hk
    have ha' := h.diameter a ha x (by rwa [hf])
    have hmem : u.2 - x ∈ B := by
      unfold B
      rw [Metric.mem_closedBall, dist_zero_right, two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (d.center a) _).trans
        (add_le_add (h.support a ha u hk) (ha'.trans hdiam))
    rw [Set.indicator_of_mem hmem]
    have hp := h.perturb a ha u hk (u.2-x)
    rw [hf,hg,sub_sub_sub_cancel_left,norm_sub_rev x] at hp
    refine hp.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) _)
    rw [add_mul]
    exact add_le_add_left ha' _
  have hl := sum_volume_mul_le_one_add_ball u.2 hδ (h.nonneg j u.1) (h.mass j u.1)
    (fun i hi => h.meas i (mem_filter.mp hi).1) hfin (h.disjoint j) hb
  have hu : (∑ i ∈ S, volume.real (h.region i) * (d.kernel σ i u / E)) ≤ exp (exp (-Q)) :=
    hl.trans ((add_le_add_right herr _).trans (by rw [add_comm]; exact add_one_le_exp _))
  calc
    _ = V⁻¹ * E * ∑ i ∈ S, volume.real (h.region i) * (d.kernel σ i u / E) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show volume.real (h.region i) = V⁻¹ from h.vol i (mem_filter.mp hi).1]
      field_simp
    _ ≤ V⁻¹ * E * exp (exp (-Q)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by
      unfold E gridExponent R
      rw [add_zero, mul_assoc, ← exp_add]

end GridComparison
end PriceEntropy

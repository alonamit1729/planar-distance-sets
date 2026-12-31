module

public import Application.GraphPerturbation
public import Application.BallBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative chart perturbation at the grid scale

The estimated changes in the squared normal marginal and in the normalized
noise law cost only a fixed polynomial in height and volume. Charge this to
the available exp(Q¹¹), including an exp(Q⁸) slack in the frame tolerance.
-/

public section

open Real MeasureTheory

namespace PriceEntropy

private theorem graph_cost {Q M V : ℝ} (hQ : 4096 ≤ Q) (hV : 0 ≤ V) (hM : 0 < M)
    (hV' : V ≤ exp (240 * Q ^ 10)) (hM' : M ≤ exp (240 * Q ^ 10)) :
    let K := (M ^ (1 / 3 : ℝ)) ^ 2 * (V + 1)
    (2 * V * M ^ 2 * K + 2 * V ^ 4 * M ^ 4 * K ^ 2) * exp (Q ^ 8) ≤ exp (Q ^ 11) ∧
    K * (2 * V ^ 3 * M ^ 2) * exp (Q ^ 8) ≤ exp (Q ^ 11) := by
  intro K
  let A := exp (240 * Q ^ 10)
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hqa := one_le_pow₀ hq (n:=10)
  have hA : 2 ≤ A := by
    unfold A
    linarith only [add_one_le_exp (240 * Q ^ 10), hqa]
  have hA₁ : 1 ≤ A := by linarith only [hA]
  have hA₀ := zero_le_one.trans hA₁
  have hA' : exp (Q ^ 8) ≤ A :=
    exp_le_exp.mpr (by linarith only [pow_le_pow_right₀ hq (by decide : 8 ≤ 10), hqa])
  have hK : K ≤ A^4 := by
    have h₁ : M ^ (1 / 3 : ℝ) ≤ A :=
      (rpow_le_rpow hM.le hM' (by norm_num : (0:ℝ) ≤ 1/3)).trans
        (rpow_le_self_of_one_le hA₁ (by norm_num))
    have h₂ : V + 1 ≤ A^2 := by
      have hvA : V ≤ A := hV'
      linarith only [hvA, hA₁, mul_le_mul_of_nonneg_right hA hA₀]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) h₂ (by positivity)
      (sq_nonneg _)).trans_eq (by ring)
  have hvA : V ≤ A := hV'
  have hmA : M ≤ A := hM'
  have hk₀ : 0 ≤ K := by unfold K; positivity
  have hbig : 4 * A ^ 17 ≤ exp (Q ^ 11) := by
    unfold A
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by norm_num) (by positivity),
      log_pow, log_exp, log_exp]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q^10 by positivity), hqa]
  constructor
  · refine le_trans (b := (2 * A * A ^ 2 * A ^ 4 + 2 * A ^ 4 * A ^ 4 * (A ^ 4) ^ 2) * A)
      (by gcongr) (le_trans ?_ hbig)
    linarith only [pow_le_pow_right₀ hA₁ (by decide : 8 ≤ 17)]
  · refine le_trans (b := A ^ 4 * (2 * A ^ 3 * A ^ 2) * A) (by gcongr) (le_trans ?_ hbig)
    linarith only [pow_le_pow_right₀ hA₁ (by decide : 10 ≤ 17), pow_nonneg hA₀ 17]

/-- At the smoothing scale, inverse charts that agree to within exp(Q⁸−J)
in operator norm give the error needed for the grid comparison and nearly
identical log normalizations. Obtaining aligned charts from a projector
bound and computing the product normalization are separate tasks. -/
theorem graph_perturbation_scale {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
    {Q J M : ℝ} {W : X → ℝ} {e e' : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)}
    (hQ : 4096 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ T : ℝ) ≤ 80 * Q ^ 2)
    (hM : 0 < M) (hM' : M ≤ exp (240 * Q ^ 10))
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x) (hu : ∀ x, W x ≤ M)
    (hs : ∀ x, W x ≠ 0 → ‖x‖ ≤ exp (Q ^ 8)) (hl : ∀ x y, |W x - W y| ≤ M * ‖x-y‖)
    (h₁ : (∫ x, W x ^ (4 / 3 : ℝ)) = 1)
    (he : ∀ v, ‖e.symm v - e'.symm v‖ ≤ exp (Q ^ 8) * exp (-J) * ‖v‖) :
    let ρ := fun (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) =>
      ∫ t, W (a.symm (WithLp.toLp 2 (t,s)))
    let c := fun a => ∫ s, ρ a s ^ 2
    let q := fun a z => W z * ρ a (a z).snd / c a
    |log (c e) - log (c e')| ≤ exp (-Q) ∧
      ∀ x y, |q e x - q e' y| ≤ exp (Q ^ 11) * (‖x-y‖ + exp (Q ^ 8) * exp (-J)) := by
  intro ρ c q
  let R := exp (Q ^ 8)
  let V := volume.real (Metric.closedBall (0:T) R)
  let K := (M ^ (1 / 3 : ℝ)) ^ 2 * (V + 1)
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h₈ := one_le_pow₀ hq (n:=8)
  have hR : 1 ≤ R := one_le_exp_iff.mpr (by positivity)
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hv : 0 ≤ V := measureReal_nonneg
  have hk : 0 ≤ K := by unfold K; positivity
  have hε : 0 ≤ R * exp (-J) := by positivity
  have hv' : V ≤ exp (240 * Q ^ 10) := by
    have ht : R ≤ exp (2 * Q ^ 8) := exp_le_exp.mpr (by linarith only [h₈])
    refine (measureReal_mono (Metric.closedBall_subset_closedBall ht)
      measure_closedBall_lt_top.ne).trans ?_
    exact (ball_volume_of_one_le h₈ hd).trans_eq (by congr 1; ring)
  obtain ⟨hC, hL⟩ := graph_cost hQ hv hM hv' hM'
  constructor
  · refine (graph_normalizer_perturbation hr hM hε hm hw hu hs hl h₁ he).2.trans ?_
    calc
      _ = K * (2 * V ^ 3 * M ^ 2) * R * (R * exp (-J)) := by unfold K V R; ring
      _ ≤ exp (Q ^ 11) * (R * exp (-J)) := mul_le_mul_of_nonneg_right hL hε
      _ ≤ exp (-Q) := by
        unfold R
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith only [hJ, mul_le_mul_of_nonneg_right hQ (pow_nonneg (zero_le_one.trans hq) 11),
          le_self_pow₀ hq (by decide : (11:ℕ) ≠ 0),
          pow_le_pow_right₀ hq (by decide : 8 ≤ 11), h₈]
  · intro x y
    refine (graph_noise_perturbation hr hM hε hm hw hu hs hl h₁ he x y).trans ?_
    let B := 2 * V * M ^ 2 * K + 2 * V ^ 4 * M ^ 4 * K ^ 2
    have hB : 0 ≤ B := by unfold B; positivity
    have h₀ : ‖x-y‖ ≤ R * ‖x-y‖ := le_mul_of_one_le_left (norm_nonneg _) hR
    calc
      _ ≤ B * (R * ‖x-y‖ + R * exp (-J) * R) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h₀ _) hB
      _ = B * R * (‖x-y‖ + R * exp (-J)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end PriceEntropy

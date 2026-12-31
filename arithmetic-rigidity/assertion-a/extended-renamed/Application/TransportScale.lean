module

public import Application.BlockScale
public import Reusable.Analysis.BlockTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous quotient changes followed by the final block scaling

Both implications choose a single expanding map before the quantifier
over motions. The first allows a prior refinement of the blocks, the
second takes the orthogonal decomposition and quotient maps directly.
-/

public section

open Real PiLp Filter

namespace PriceEntropy

private theorem norm_scale_input {W : ℝ} (hw : 10000 ≤ W) :
    2 * √(40 * W^2) ≤ exp (2 * W^400) := by
  have h₁ : 1 ≤ W := by linarith only [hw]
  have h₂ : 10000 * W^2 ≤ W^400 := by
    refine (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  linarith only [Real.sq_sqrt (show 0 ≤ 40 * W^2 by positivity),
    sq_nonneg (√(40 * W^2) - 1), h₂, sq_nonneg W, add_one_le_exp (2*W^400)]

set_option maxHeartbeats 1000000 in
/-- A chart already providing approximate lower triangularity can be
rescaled uniformly for all actions. The initial chart may include a
subdivision of each quotient, allowing small entries above the diagonal. -/
theorem eventually_scale_chart :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Fin r → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
      (A T δ C : ℝ) (R : E ≃L[ℝ] PiLp 2 X),
      let W := log L
      let u := exp (3000 * W^3)
      1 ≤ (r:ℝ) → (r:ℝ) ≤ 10 * W^2 → 0 ≤ δ →
      ((A = L ^ (3/10000:ℝ) ∧ T = L ^ (1/1000:ℝ) ∧ δ = 0) ∨
       (A = W^3000 ∧ T = L ^ (1/20000:ℝ) ∧ δ ≤ exp (-(L^(1/10000:ℝ))/2))) →
      0 ≤ C → C * exp (2 * W^400) ≤ exp (A/4) →
      (∀ x, ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ C * ‖x‖) →
      W^5100 ≤ T ∧ T ≤ L^(1/100:ℝ) ∧ 10 * r * A ≤ T ∧
      ∃ F : E ≃L[ℝ] PiLp 2 X,
        (∀ x i, F x i = exp (((r:ℝ) - i.val)*A) • R x i) ∧
        (∀ x, ‖x‖ ≤ ‖F x‖) ∧
        (∀ x, ‖x‖ ≤ 2 * √(40 * W^2) → ‖F x‖ ≤ exp (10*r*A)) ∧
        ∀ (N : E →L[ℝ] E) (M P : PiLp 2 X →L[ℝ] PiLp 2 X),
          (∀ x, M (R x) = R (N x)) →
          (∀ x i, ‖P x i‖ ≤ u * ‖x i‖ ∧ ‖x i‖ ≤ u * ‖P x i‖) →
          (∀ i j : Fin r, j < i → ∀ v, ‖(M-P) (single 2 j v) i‖ ≤ exp (A/4) * ‖v‖) →
          (∀ i j : Fin r, i ≤ j → ∀ v, ‖(M-P) (single 2 j v) i‖ ≤ δ * ‖v‖) →
          ∃ B H : PiLp 2 X →L[ℝ] PiLp 2 X,
            (∀ x, F (N x) = (P + B + H) (F x)) ∧
            (∀ i j : Fin r, i ≤ j → ∀ v, B (single 2 j v) i = 0) ∧
            ‖B‖ ≤ exp (-A/2) ∧ ‖H‖ ≤ exp (-10*T) ∧
            ‖P + B + H‖ ≤ exp (W^5) ∧ ∀ x, ‖x‖ ≤ exp (W^5) * ‖(P + B + H) x‖ := by
  filter_upwards [eventually_block_scale, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (10000:ℝ))] with L hscale hL hw
  intro r E _ _ X _ _ A T δ C R W u hr hr' hδ h hC hcost hR
  change 10000 ≤ W at hw
  obtain ⟨h₁,h₂,h₃,hexp,hpt,hops⟩ := hscale (r := r) (E := X) A T δ hr hr' hδ h
  let S := blockScale X (fun i => ((r:ℝ) - i.val)*A)
  refine ⟨h₁,h₂,h₃,R.trans S,fun x i => blockScale_apply _ (R x) i,
    fun x => (hR x).1.trans (hexp (R x)), ?_, ?_⟩
  · intro x hx
    apply hpt (R x)
    refine ((hR x).2.trans (mul_le_mul_of_nonneg_left
      (hx.trans (norm_scale_input hw)) hC)).trans (hcost.trans (exp_le_exp.mpr ?_))
    have hA : 0 ≤ A := by
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> positivity
    linarith only [hA, le_mul_of_one_le_left hA hr]
  · intro N M P hM hP hlo hhi
    obtain ⟨B,H,hact,hzero,hB,hH,hf,hi⟩ := hops M P hP hlo hhi
    refine ⟨B,H,fun x => ?_,hzero,hB,hH,hf,hi⟩
    change S (R (N x)) = (P + B + H) (S (R x))
    rw [← hM]
    exact hact (R x)

set_option maxHeartbeats 1400000 in
/-- Obtain (8.2) from a single isometric decomposition and expanding
quotient identifications. The reference blocks may vary with the motion,
and the final chart is fixed in advance. The two-sided action bounds are
on the exact transformed operators, including both perturbations. -/
theorem eventually_transport_scale :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {Y : Fin r → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
      {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (A T δ C : ℝ) (U : E ≃ₗᵢ[ℝ] PiLp 2 Y) (S : ∀ i, Y i ≃ₗ[ℝ] X),
      let W := log L
      let u := exp (3000 * W^3)
      1 ≤ (r:ℝ) → (r:ℝ) ≤ 10 * W^2 → 0 ≤ δ →
      ((A = L ^ (3/10000:ℝ) ∧ T = L ^ (1/1000:ℝ) ∧ δ = 0) ∨
       (A = W^3000 ∧ T = L ^ (1/20000:ℝ) ∧ δ ≤ exp (-(L^(1/10000:ℝ))/2))) →
      0 ≤ C → C * exp (2 * W^400) ≤ exp (A/4) →
      (∀ i x, ‖x‖ ≤ ‖S i x‖ ∧ ‖S i x‖ ≤ C * ‖x‖) →
      W^5100 ≤ T ∧ T ≤ L^(1/100:ℝ) ∧ 10 * r * A ≤ T ∧
      ∃ F : E ≃L[ℝ] PiLp 2 (fun _ : Fin r => X),
        (∀ x i, F x i = exp (((r:ℝ) - i.val)*A) • S i (U x i)) ∧
        (∀ x, ‖x‖ ≤ ‖F x‖) ∧
        (∀ x, ‖x‖ ≤ 2 * √(40 * W^2) → ‖F x‖ ≤ exp (10*r*A)) ∧
        ∀ (N : E →L[ℝ] E) (B : ∀ i j, Y j →L[ℝ] Y i) (D : Fin r → X →L[ℝ] X),
          ‖N‖ ≤ exp (2 * W^400) → (∀ i j, i < j → B i j = 0) →
          (∀ x i, U (N x) i = ∑ j, B i j (U x j)) →
          (∀ i x, ‖S i (B i i x) - D i (S i x)‖ ≤ δ * ‖S i x‖) →
          (∀ i v, ‖D i v‖ ≤ u * ‖v‖ ∧ ‖v‖ ≤ u * ‖D i v‖) →
          ∃ P K H : PiLp 2 (fun _ : Fin r => X) →L[ℝ] PiLp 2 (fun _ : Fin r => X),
            (∀ x i, P x i = D i (x i)) ∧
            (∀ x, F (N x) = (P + K + H) (F x)) ∧
            (∀ i j : Fin r, i ≤ j → ∀ v, K (single 2 j v) i = 0) ∧
            ‖K‖ ≤ exp (-A/2) ∧ ‖H‖ ≤ exp (-10*T) ∧
            ‖P + K + H‖ ≤ exp (W^5) ∧ ∀ x, ‖x‖ ≤ exp (W^5) * ‖(P + K + H) x‖ := by
  filter_upwards [eventually_scale_chart] with L hscale
  intro r E _ _ Y _ _ X _ _ A T δ C U S W u hr hr' hδ h hC hcost hS
  obtain ⟨R, hcoord, hR, htransport⟩ :=
    U.exists_block_transport (X := fun _ => X) S hC hS
  obtain ⟨h₁,h₂,h₃,F,hF,hexp,hpt,hops⟩ :=
    hscale A T δ C R hr hr' hδ h hC hcost hR
  refine ⟨h₁,h₂,h₃,F,fun x i => ?_,hexp,hpt,?_⟩
  · rw [hF, hcoord]
  intro N B D hN htri hact herr hD
  obtain ⟨M,P,hM,hP,_,_,hlo,hhi⟩ := htransport N B D hδ htri hact herr
  have hlow : C * ‖N‖ ≤ exp (A/4) :=
    (mul_le_mul_of_nonneg_left hN hC).trans hcost
  refine ⟨P, ?_⟩
  obtain ⟨K,H,hresult⟩ := hops N M P hM (fun x i => by rw [hP]; exact hD i (x i))
    (fun i j hij v => (hlo i j hij v).trans
      (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))) hhi
  exact ⟨K,H,hP,hresult⟩

end PriceEntropy

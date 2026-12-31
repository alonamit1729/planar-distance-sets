module

public import Application.ConditionedFlag
public import Application.TransportScale
import Reusable.Analysis.BlockRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From conditioned quotients to the real action at the test scale

All estimates hold on one choice of point coordinates. The resulting
affine identities can use the original translations transformed by
the same map in both comparison orders.
-/

public section
open Real Filter PiLp
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

variable {E F κ J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field F] {m : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The expanding coordinates and the linear conclusions of (8.2) for a
fixed diagonal family, including the inverse estimate on the whole range. -/
@[expose] def ScaledFlag (t : E →ₗ[ℝ] (κ → ℂ)) (σ : κ ↪ (F →+* ℂ))
    (a : J → F) (G' : Finset J) (L A T : ℝ) (D : Fin m → J → X →L[ℝ] X) : Prop :=
  let W := log L
  let V := PiLp 2 (fun _ : Fin m => X)
  W^5100 ≤ T ∧ T ≤ L^(1/100:ℝ) ∧ 10*m*A ≤ T ∧
  ∃ R : E ≃L[ℝ] V,
    (∀ x, ‖x‖ ≤ ‖R x‖) ∧
    (∀ x, ‖x‖ ≤ 2 * √(40*W^2) → ‖R x‖ ≤ exp (10*m*A)) ∧
    ∀ j ∈ G', ∀ N : E →L[ℝ] E, ‖N‖ ≤ exp (2*W^400) →
      (∀ x l, t (N x) l = σ l (a j) * t x l) →
      ∃ P B H : V →L[ℝ] V,
        (∀ x i, P x i = D i j (x i)) ∧
        (∀ x, R (N x) = (P+B+H) (R x)) ∧
        (∀ i k : Fin m, i ≤ k → ∀ v, B (single 2 k v) i = 0) ∧
        ‖B‖ ≤ exp (-A/2) ∧ ‖H‖ ≤ exp (-10*T) ∧
        ‖P+B+H‖ ≤ exp (W^5) ∧ ∀ x, ‖x‖ ≤ exp (W^5)*‖(P+B+H) x‖

/-- Transfer a pointwise diagonal error estimate without weakening it. -/
theorem eventually_scale_conditioned :
    ∀ᶠ L : ℝ in atTop, ∀ {E F κ J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [Field F] {m : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {t : E →ₗ[ℝ] (κ → ℂ)} {σ : κ ↪ (F →+* ℂ)} {a : J → F} {G' : Finset J}
      (A T δ C : ℝ) (D : Fin m → J → X →L[ℝ] X),
      let W := log L
      let u := exp (3000 * W^3)
      1 ≤ (m:ℝ) → (m:ℝ) ≤ 10 * W^2 → 0 ≤ δ →
      ((A = L ^ (3/10000:ℝ) ∧ T = L ^ (1/1000:ℝ) ∧ δ = 0) ∨
       (A = W^3000 ∧ T = L ^ (1/20000:ℝ) ∧ δ ≤ exp (-(L^(1/10000:ℝ))/2))) →
      0 ≤ C → C * exp (2 * W^400) ≤ exp (A/4) →
      (∀ j ∈ G', ∀ i x, ‖D i j x‖ ≤ u * ‖x‖ ∧ ‖x‖ ≤ u * ‖D i j x‖) →
      ConditionedFlag t σ a G' C
        (fun i j (B : X → X) => ∀ x, ‖B x - D i j x‖ ≤ δ * ‖x‖) →
      ScaledFlag t σ a G' L A T D := by
  filter_upwards [eventually_transport_scale] with L h
  intro E F κ J _ _ _ m X _ _ t σ a G' A T δ C D W u hr hr' hδ he hc hcost hd hb
  obtain ⟨Y,U,S,hS,hb⟩ := hb
  obtain ⟨h1,h2,h3,R,_,hR,hbnd,hop⟩ := h A T δ C U S hr hr' hδ he hc hcost hS
  refine ⟨h1,h2,h3,R,hR,hbnd,?_⟩
  intro j hj N hn ha
  obtain ⟨B,htri,hact,ht⟩ := hb j hj N ha
  refine hop N B (fun i => D i j) hn htri hact ?_ (hd j hj)
  intro i x
  simpa only [LinearEquiv.symm_apply_apply] using ht i (S i x)

/-- Refining each orbit into two consecutive blocks preserves the
upper error. The possibly large entry between them is treated as lower. -/
theorem eventually_scale_refined :
    ∀ᶠ L : ℝ in atTop, ∀ {E F κ J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [Field F] {m : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {t : E →ₗ[ℝ] (κ → ℂ)} {σ : κ ↪ (F →+* ℂ)} {a : J → F} {G' : Finset J}
      (A T δ C : ℝ) (D : Fin m → J → X →L[ℝ] X),
      let W := log L
      let u := exp (3000 * W^3)
      1 ≤ ((m*2:ℕ):ℝ) → ((m*2:ℕ):ℝ) ≤ 10 * W^2 → 0 ≤ δ →
      ((A = L ^ (3/10000:ℝ) ∧ T = L ^ (1/1000:ℝ) ∧ δ = 0) ∨
       (A = W^3000 ∧ T = L ^ (1/20000:ℝ) ∧ δ ≤ exp (-(L^(1/10000:ℝ))/2))) →
      0 ≤ C → C * exp (2 * W^400) ≤ exp (A/4) →
      (∀ j ∈ G', ∀ i x, ‖D i j x‖ ≤ u * ‖x‖ ∧ ‖x‖ ≤ u * ‖D i j x‖) →
      ConditionedFlag t σ a G' C (m := m)
        (fun i j (B : PiLp 2 (fun _ : Fin 2 => X) → PiLp 2 (fun _ : Fin 2 => X)) =>
          ∀ p q : Fin 2, p ≤ q → ∀ v : X, let x : PiLp 2 (fun _ : Fin 2 => X) := single 2 q v
          ‖B x p - D i j (x p)‖ ≤ δ*‖v‖) →
      ScaledFlag t σ a G' L A T (m := m*2)
        (fun i => D (((finProdFinEquiv (m := m) (n := 2)).symm i).1)) := by
  filter_upwards [eventually_scale_chart] with L h
  intro E F κ J _ _ _ m X _ _ t σ a G' A T δ C D W u hr hr' hδ he hc hcost hd hb
  obtain ⟨Y,U,S,hS,hb⟩ := hb
  obtain ⟨R,_,hR,htr⟩ := U.exists_refined_block_transport S hc hS
  obtain ⟨h1,h2,h3,Z,_,hZ,hbnd,hop⟩ := h A T δ C R hr hr' hδ he hc hcost hR
  refine ⟨h1,h2,h3,Z,hZ,hbnd,?_⟩
  intro j hj N hn ha
  obtain ⟨B,htri,hact,ht⟩ := hb j hj N ha
  obtain ⟨M,P,hM,hP,_,_,hl,hu⟩ := htr N B (fun i => D i j) hδ htri hact ht
  have hlim := (mul_le_mul_of_nonneg_left hn hc).trans hcost
  obtain ⟨B',H,hy,hy',hb',hh,hs,hs'⟩ := hop N M P hM
    (fun x i => by rw [hP]; exact hd j hj _ _)
    (fun i k hk v => (hl i k hk v).trans (mul_le_mul_of_nonneg_right hlim (norm_nonneg _))) hu
  exact ⟨P,B',H,hP,hy,hy',hb',hh,hs,hs'⟩

end PriceEntropy

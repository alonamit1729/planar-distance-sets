module

public import Application.MixtureBlock
public import Application.NormalPrediction
public import Application.SelectedStrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of the affine obstruction with the complete motion label

The current law has arbitrary positive posterior weights on the occupied
atoms. Endpoint references may use different weights, e.g. after observing
only their respective endpoint histories. All conditional integrals in
the conclusion are finite. The choice sees the past and the current
observation, and is independent of the predictor.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

universe u v w

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

set_option maxHeartbeats 1200000 in
/-- Conditional obstruction for the actual Gaussian channels of §4.4.
The selected slice term and conditional log likelihoods are those in
(4.10). The only penalties are the endpoint divergence and the mean
squared error of the normal predictor on noiseless centers. -/
theorem gaussian_step {W : ℕ → Finset (Y → ℝ)} (hW : SliceLists W) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ j ≥ N, ∀ D : ℝ, N ≤ D →
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (u : ι → V), (∀ i, ‖u i‖ = 1) →
      ∃ (n : ℕ) (w : Fin n → Y → ℝ) (B : Fin n → Mat),
        (∀ k, w k ∈ W j ∧ (B k).det = 1 ∧
          ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {α : Type w} [Fintype α]
        (z : α → Y) (t : α → ι), Function.Surjective t →
      ∀ (X C : EndPt) (σ M : ℝ), 0 < σ → M - D ≤ -(N : ℝ) →
        (∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) →
        (∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|) →
        (∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) C)|) →
      ∀ (p v r : Ω → α → ℝ), Measurable p →
        (∀ x a, 0 < p x a) → (∀ x, ∑ a, p x a = 1) →
        (∀ x a, 0 < v x a) → (∀ x, ∑ a, v x a = 1) →
        (∀ x a, 0 < r x a) → (∀ x, ∑ a, r x a = 1) →
      ∃ g : Ω × Y → Fin n, Measurable g ∧
        Measurable (fun a : (Ω × Y) × Y => w (g a.1) (leftColumns (B (g a.1)) a.2)) ∧
        ∀ (x : Ω) (b : ι → V),
          let m := fun i => ∑ a with t a = i, p x a
          let q := fun i y => ∑ a with t a = i, p x a * gaussianColumns σ (z a) y
          let f := fun y => ∑ a, p x a * gaussianColumns σ (z a) y
          let L := fun y => ∑ a, v x a * gaussianColumn σ (X (z a)) (X y)
          let R := fun y => ∑ a, r x a * gaussianColumn σ (C (z a)) (C y)
          let A := fun y => ∑ i, q i y *
            log (sliceC (u i) (w (g (x,y)) ∘ leftColumns (B (g (x,y)))))
          let H := (Module.finrank ℝ V : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
          (∀ i, Integrable (fun y => q i y * log (q i y / m i))) ∧
          Integrable A ∧ Integrable (fun y => f y * log (f y)) ∧
          Integrable (fun y => f y * log (f y / (L y * R y))) ∧
          δ ≤ (∑ i, ∫ y, q i y * log (q i y / m i)) + (∫ y, A y) + H -
            (∫ y, f y * log (f y)) / 2 + (∫ y, f y * log (f y / (L y * R y))) +
            ∑ a, p x a * ((‖offset (u (t a)) (z a) - b (t a)‖ / σ) ^ 2 / 2) := by
  obtain ⟨N,δ,hδ,h⟩ := BlockLaw.uniform_strict_selection.{u,_} hW
  refine ⟨N + 1,δ / 2,half_pos hδ,?_⟩
  intro j hj D hD ι _ _ _ u hu
  have hNt : (N : ℝ) ≤ ↑(N + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ N)
  have hD1 : 1 ≤ D := by
    rw [Nat.cast_add, Nat.cast_one] at hD
    exact (le_add_of_nonneg_left (Nat.cast_nonneg N)).trans hD
  obtain ⟨n,w,B,hB,hs⟩ := h j (Nat.le_of_succ_le hj) D (hNt.trans hD) u hu
  refine ⟨n,w,B,hB,?_⟩
  intro Ω _ α _ z t ht X C σ M hσ hM ho hl hr p v r hp hp0 hp1 hv0 hv1 hr0 hr1
  let F := fun (x : Ω) y => ∑ a, p x a * gaussianColumns σ (z a) y
  let Q := fun (x : Ω) i y => ∑ a with t a = i, p x a * gaussianColumns σ (z a) y
  let U := fun (x : Ω) s => ∑ a, v x a * gaussianColumn σ (X (z a)) s
  let T := fun (x : Ω) s => ∑ a, r x a * gaussianColumn σ (C (z a)) s
  have hP (x : Ω) : ∃ P : BlockLaw K ι,
      P.M = M ∧ P.D = D ∧ P.u = u ∧ P.X = X ∧ P.C = C ∧
      P.b = U x ∧ P.c = T x ∧ P.f = F x ∧ ∀ i y, P.f y * P.p y i = Q x i y := by
    obtain ⟨hb,hc,hb1,hc1,κ,hdom⟩ := gaussianColumns_cover hσ ho z (hp0 x) (hv0 x)
      (hr0 x) (hv1 x) (hr1 x)
    exact exists_gaussianBlock (p x) z t u X C (U x) (T x) (hp0 x) (hp1 x) ht hσ hD1
      hu ho hl hr hb hc hb1 hc1 hdom
  choose P hM' hD' hu' hX hC hb hc hf hq using hP
  let π' := fun a : Ω × Y => (P a.1).p a.2
  have hπ : Measurable π' := by
    have hker (i : α) : Measurable (fun a : Ω × Y => p a.1 i * gaussianColumns σ (z i) a.2) := by
      refine ((hp.eval (a := i)).comp measurable_fst).mul ?_
      unfold gaussianColumns gaussianColumn radialGaussian
      fun_prop
    refine Measurable.of_eval fun i => ?_
    have he : (fun a : Ω × Y => π' a i) = fun a => Q a.1 i a.2 / F a.1 a.2 := by
      funext a
      rw [← hf, ← hq, mul_div_cancel_left₀ _ ((P a.1).pos a.2).ne']
    rw [he]
    exact (Finset.measurable_fun_sum _ fun i _ => hker i).div
      (Finset.measurable_fun_sum _ fun i _ => hker i)
  obtain ⟨g,hg,hm,hA,he⟩ := hs π' hπ (fun a => (P a.1).nonneg a.2)
    (fun a => (P a.1).prob a.2)
  refine ⟨g,hg,hm,?_⟩
  intro x b m q f L R A H
  obtain ⟨hi,hg'⟩ := he (P x) (fun y => (x,y)) (measurable_const.prodMk measurable_id)
    (hD' x) (hu' x) (by rw [hM',hD']; exact hM.trans (neg_le_neg hNt)) (fun _ => rfl)
  have hn := (P x).normal_prediction (z := z) (hp0 x) (hp1 x) ht hσ b (hq x)
  have hii := (P x).endpointLog
  have hj := (P x).pointLog
  dsimp only [π',BlockLaw.endpointCost] at hi hg' hn
  simp_rw [mul_sum, ← mul_assoc, hq x] at hi hg'
  simp_rw [hq x, hu' x] at hn
  simp only [hf x,hX x,hC x,hb x,hc x,hu' x] at hj hii hg' hn
  refine ⟨hn.1,hi,hj,hii,?_⟩
  change δ / 2 ≤ (∑ i, ∫ y, Q x i y * log (Q x i y / m i)) + (∫ y, A y) + H -
    (∫ y, F x y * log (F x y)) / 2 +
    (∫ y, F x y * log (F x y / (U x (X y) * T x (C y)))) +
    ∑ a, p x a * ((‖offset (u (t a)) (z a) - b (t a)‖ / σ) ^ 2 / 2)
  dsimp only [m,H,A,q,Q] at hn hg' ⊢
  linarith only [hn.2,hg']

end PriceEntropy

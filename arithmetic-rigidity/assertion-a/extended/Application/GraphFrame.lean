module

public import Application.GraphPerturbationScale
public import Reusable.MeasureTheory.OrthogonalFibers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Comparing the graph kernels in arbitrary orthogonal frames

The normal marginal evaluated at a displacement is intrinsic to the
affine fiber, and so is the normalization. We can therefore align frames
separately for each comparison. No simultaneous choice of bases is needed.
-/

@[expose] public section

open MeasureTheory Real

namespace PriceEntropy

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  {Q J : ℝ} {W : X × X → ℝ}

local notation "Chart" => X ≃ₗᵢ[ℝ] WithLp 2 (T × T)

/-- Test assumptions used for comparing graph kernels. No regularity in the
first observation beyond joint measurability is imposed. -/
structure GraphTest (W : X × X → ℝ) (Q : ℝ) : Prop where
  measurable : Measurable W
  nonneg : ∀ u, 0 ≤ W u
  height : ∀ u, W u ≤ exp (240 * Q ^ 10)
  supp : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ exp (Q ^ 8)
  lip : ∀ y v w, |W (y,v) - W (y,w)| ≤ exp (240 * Q ^ 10) * ‖v-w‖
  power : ∀ y, (∫ v, W (y,v) ^ (4 / 3 : ℝ)) = 1

/-- The normal marginal of the test in (4.4). -/
noncomputable def graphRho (W : X × X → ℝ) (e : Chart) (y : X) (s : T) :=
  ∫ t, W (y, e.symm (WithLp.toLp 2 (t,s)))

/-- The integral of the squared normal marginal. -/
noncomputable def graphC (W : X × X → ℝ) (e : Chart) (y : X) :=
  ∫ s, graphRho W e y s ^ 2

/-- Actual density of the displacement in (4.4). -/
noncomputable def graphNoise (W : X × X → ℝ) (e : Chart) (y v : X) :=
  W (y,v) * graphRho W e y (e v).snd / graphC W e y

namespace GraphTest

/-- Positivity of the normalizer, and normalization, measurability, height
and support of the shifted adaptive density at every center. -/
theorem channel (h : GraphTest W Q) (e : Chart) (z : X) :
    let V := volume.real (Metric.closedBall (0 : T) (exp (Q ^ 8)))
    let M := exp (240 * Q ^ 10)
    let k := fun u : X × X => graphNoise W e u.1 (u.2 - z)
    (∀ y, 0 < graphC W e y) ∧ Measurable k ∧ (∀ u, 0 ≤ k u) ∧
      (∀ u, k u ≤ M * (V*M) / (1 / ((M ^ (1/3 : ℝ)) ^ 2 * (V + 1)))) ∧
      (∀ u, k u ≠ 0 → ‖u.2 - z‖ ≤ exp (Q ^ 8)) ∧
      (∀ y, (∫ v, k (y,v)) = 1) := by
  intro V M k
  have hV : 0 ≤ V := measureReal_nonneg
  have hM : 0 < M := exp_pos _
  have hb := graph_factor_bounds hM e W h.measurable h.nonneg h.height h.supp h.power
  have hl : 0 < 1 / ((M ^ (1/3 : ℝ)) ^ 2 * (V + 1)) := by positivity
  have hc (y) : 0 < graphC W e y := hl.trans_le (hb y).2.1
  obtain ⟨hm,hn,hm',h₁,-⟩ := graph_sections (show (0:ℝ) < 1 from one_pos)
    e (e z).snd W (graphRho W e) (graphC W e) h.measurable h.nonneg h.height h.supp
    (fun _ _ => rfl) (fun _ => rfl) hc
  have he (u : X × X) : k u = W (u.1,u.2-z) *
      normalFactor e (e z).snd (graphRho W e) u / graphC W e u.1 := by
    unfold k graphNoise normalFactor
    rw [map_sub]
    rfl
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · rw [funext he]
    exact ((h.measurable.comp (measurable_fst.prodMk (measurable_snd.sub_const z))).mul hm).div
      (hm'.comp measurable_fst)
  · intro u
    rw [he]
    exact div_nonneg (mul_nonneg (h.nonneg _) (hn u)) (hc _).le
  · intro u
    rw [he]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul (h.height _) ((hb u.1).1 _) (hn u) hM.le) (hc _).le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hl (hb _).2.1
  · intro u hu
    exact h.supp (u.1,u.2-z) (fun hz => hu (by rw [he,hz,zero_mul,zero_div]))
  · intro y
    simp_rw [he]
    exact h₁ z rfl y

private theorem intrinsic (h : GraphTest W Q) (e f : Chart)
    (he : e.firstSubspace = f.firstSubspace) (y : X) :
    graphC W e y = graphC W f y ∧ graphNoise W e y = graphNoise W f y := by
  have hr (x : X) : graphRho W e y (e x).snd = graphRho W f y (f x).snd :=
    e.integral_orthogonal_fiber_eq f he (fun v => W (y,v)) x
  have hi (a : Chart) : (∫ x, W (y,x) * graphRho W a y (a x).snd) = graphC W a y := by
    obtain ⟨hc,-,-,-,-,hm⟩ := h.channel a 0
    have ht := hm y
    simp only [sub_zero, graphNoise, integral_div] at ht
    exact (div_eq_one_iff_eq (hc y).ne').mp ht
  have hc : graphC W e y = graphC W f y := by
    rw [← hi e, ← hi f]
    simp_rw [hr]
  exact ⟨hc, funext fun v => by rw [graphNoise, graphNoise, hr, hc]⟩

/-- Kernel and log-normalizer estimates from the projector hypothesis,
for arbitrary choices of both frames. The tolerance exp(Q⁸−J)/2 absorbs
any fixed multiple of exp(−J) eventually. -/
theorem projector (h : GraphTest W Q) (e f : Chart)
    (hQ : 4096 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (he : ‖e.firstSubspace.starProjection - f.firstSubspace.starProjection‖ ≤
      exp (Q ^ 8) * exp (-J) / 2) (y : X) :
    |log (graphC W e y) - log (graphC W f y)| ≤ exp (-Q) ∧
      ∀ x z, |graphNoise W e y x - graphNoise W f y z| ≤
        exp (Q ^ 11) * (‖x-z‖ + exp (Q ^ 8) * exp (-J)) := by
  have hd' : (Module.finrank ℝ T : ℝ) ≤ 80 * Q ^ 2 := by
    rw [e.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 2 ℝ (T × T)).finrank_eq,
      Module.finrank_prod, Nat.cast_add] at hd
    linarith only [hd, Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ T)]
  have h₁ : exp (Q ^ 8) * exp (-J) / 2 < 1 := by
    have ht := (pow_le_pow_right₀ (by linarith only [hQ] : 1 ≤ Q) (by decide : 8 ≤ 12)).trans hJ
    rw [← exp_add]
    linarith only [exp_le_one_iff.mpr (by linarith only [ht] : Q^8 + -J ≤ 0)]
  obtain ⟨g,hg,hclose⟩ := e.exists_aligned_split f h₁ he
  have hg' (v) : ‖e.symm v - g.symm v‖ ≤ exp (Q ^ 8) * exp (-J) * ‖v‖ := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using hclose v
  obtain ⟨hc,hk⟩ := h.intrinsic g f hg y
  rw [← hc, ← hk]
  exact graph_perturbation_scale (W := fun v => W (y,v)) hQ hJ hd'
    (exp_pos (240 * Q ^ 10)) le_rfl (h.measurable.comp (measurable_const.prodMk measurable_id))
    (fun _ => h.nonneg _) (fun _ => h.height _) (fun v => h.supp (y,v))
    (h.lip y) (h.power y) hg'

end GraphTest
end PriceEntropy

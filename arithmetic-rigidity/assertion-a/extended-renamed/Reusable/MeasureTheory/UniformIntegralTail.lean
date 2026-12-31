module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform error from truncating on eventually exhaustive sets
-/

public section

open Filter Topology Set

namespace MeasureTheory

/-- All pairs of integrands bounded in norm by one integrable function and
agreeing on the nth set have uniformly close integrals as n tends to infinity.
The measurable sets need not be nested. -/
theorem eventually_norm_integral_sub_lt_of_eqOn
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {g : X → ℝ} {s : ℕ → Set X} (hi : Integrable g μ)
    (hn : ∀ x, 0 ≤ g x) (hs : ∀ n, MeasurableSet (s n))
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f k : X → E, AEStronglyMeasurable f μ → AEStronglyMeasurable k μ →
      (∀ x, ‖f x‖ ≤ g x) → (∀ x, ‖k x‖ ≤ g x) → EqOn f k (s n) →
      ‖(∫ x, f x ∂μ) - ∫ x, k x ∂μ‖ < ε := by
  let G := fun x => (2 : ℝ) * g x
  have hiG : Integrable G μ := hi.const_mul 2
  have hp (x) : 0 ≤ G x := mul_nonneg zero_le_two (hn _)
  let F := fun n => (s n)ᶜ.indicator G
  have hF (n) : Integrable (F n) μ := hiG.indicator (hs n).compl
  have ht : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence G
      (fun n => (hF n).aestronglyMeasurable) hiG (fun n => ae_of_all _ fun x => ?_) ?_
    · by_cases hx : x ∈ (s n)ᶜ
      · rw [show F n x = G x from indicator_of_mem hx G, Real.norm_of_nonneg (hp x)]
      · rw [show F n x = 0 from indicator_of_notMem hx G, norm_zero]
        exact hp x
    · filter_upwards [he] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun n hn' =>
        (indicator_of_notMem (notMem_compl_iff.mpr hn') G).symm)
  rw [integral_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn'
  intro f k hf hk hfg hkg heq
  rw [← integral_sub (hi.mono' hf (ae_of_all _ hfg)) (hi.mono' hk (ae_of_all _ hkg))]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hF n) (ae_of_all _ fun x => ?_)) hn'
  by_cases hx : x ∈ s n
  · rw [heq hx, sub_self, norm_zero]
    exact (indicator_of_notMem (notMem_compl_iff.mpr hx) G).symm.le
  · rw [show F n x = G x from indicator_of_mem (mem_compl hx) G]
    exact (norm_sub_le _ _).trans ((add_le_add (hfg x) (hkg x)).trans_eq (two_mul _).symm)

end MeasureTheory

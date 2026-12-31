module

public import Reusable.MeasureTheory.FiberNormalization
public import Application.TangentAverage

/-!
# The two normalized sections in orthogonal graph coordinates

The same normal coordinate works at every center on the affine graph.
The test can depend measurably on the observed first coordinate.
-/

@[expose] public section

open MeasureTheory Real

namespace PriceEntropy

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The marginal density evaluated at the normal displacement from the graph. -/
noncomputable def normalFactor (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (b : T)
    (r : X → T → ℝ) (u : X × X) := r u.1 ((e u.2).snd - b)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

/-- In Price (4.4), both the displaced noise density at each graph point and
the tangent Gaussian times the squared normal marginal are normalized.
Bounded support and bounded height ensure all fiber integrals exist.
Joint measurability of the normal factor and measurability of the normalizer
follow from the test itself. -/
theorem graph_sections {σ M R : ℝ} (hs : 0 < σ)
    (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (b : T) (W : X × X → ℝ) (r : X → T → ℝ)
    (c : X → ℝ) (hm : Measurable W) (hw : ∀ u, 0 ≤ W u) (hu : ∀ u, W u ≤ M)
    (hsupp : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ R)
    (hr : ∀ x s, r x s = ∫ t, W (x, e.symm (WithLp.toLp 2 (t,s))))
    (hc : ∀ x, c x = ∫ s, r x s ^ 2) (hp : ∀ x, 0 < c x) :
    Measurable (normalFactor e b r) ∧ (∀ u, 0 ≤ normalFactor e b r u) ∧ Measurable c ∧
    (∀ z, (e z).snd = b → ∀ x, (∫ y, W (x,y-z) * normalFactor e b r (x,y) / c x) = 1) ∧
    ∀ x, (∫ y, gaussianDifference σ (tangentMap e x, tangentMap e y) *
      normalFactor e b r (x,y) ^ 2 / c x) = 1 := by
  let a (v : T × T) := e.symm (WithLp.toLp 2 v)
  have ha : Measurable a :=
    e.symm.measurePreserving.measurable.comp (WithLp.volume_preserving_toLp T T).measurable
  have he : MeasurePreserving (fun y => (e y).ofLp) volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp T T).comp e.measurePreserving
  have hmr : Measurable (fun u : X × T => r u.1 u.2) := by
    have h : Measurable (fun u : (X × T) × T => W (u.1.1, a (u.2, u.1.2))) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk
        (ha.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    simp_rw [hr]
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hrn (x : X) (s : T) : 0 ≤ r x s := by
    rw [hr]
    exact integral_nonneg fun _ => hw _
  refine ⟨hmr.comp (measurable_fst.prodMk
    ((measurable_snd.comp (he.measurable.comp measurable_snd)).sub measurable_const)),
    fun u => hrn _ _, ?_, ?_, ?_⟩
  · rw [funext hc]
    exact (hmr.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  · intro z hz x
    let f (v : T × T) := W (x, a v)
    have hf : Measurable f := hm.comp (measurable_const.prodMk ha)
    have hi (s : T) : Integrable (fun t => f (t, s)) volume := by
      let B := Metric.closedBall (0 : T) R
      have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
      have hI : Integrable (B.indicator (fun _ => M)) volume :=
        (integrable_indicator_iff hB).mpr (integrableOn_const measure_closedBall_lt_top.ne)
      refine hI.mono_nonneg (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun _ => hw _) (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht]
        exact hu _
      rw [Set.indicator_of_notMem ht]
      by_contra! h
      have hR : ‖a (t, s)‖ ≤ R := hsupp (x,a (t, s)) h.ne'
      unfold a at hR
      rw [e.symm.norm_map] at hR
      apply ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (WithLp.norm_fst_le T (WithLp.toLp 2 (t,s))).trans hR
    have hez : MeasurePreserving (fun y => (e (y - z)).ofLp) volume (volume.prod volume) :=
      he.comp (measurePreserving_sub_right volume z)
    have hW : (fun y => W (x,y-z)) =ᵐ[volume] f ∘ (fun y => (e (y-z)).ofLp) := by
      filter_upwards with y
      simp only [f, a, Function.comp_apply, WithLp.toLp_ofLp, e.symm_apply_apply]
    have h := hez.integral_mul_snd_marginal_div (ρ := r x) hW hf.aestronglyMeasurable
      (ae_of_all _ fun _ => hw _) (ae_of_all _ hi) (ae_of_all _ (hr x)) (hc x).symm (hp x)
    simp only [map_sub, WithLp.ofLp_sub, Prod.snd_sub] at h
    rw [← hz]
    exact h
  · intro x
    let τ (t : T) := gaussianDifference σ (tangentMap e x, t)
    have hτ : (∫ t, τ t) = 1 := by
      simp only [τ, gaussianDifference, norm_sub_rev (tangentMap e x)]
      exact integral_radialGaussian_sub (tangentMap e x) hs
    have hρ : (∫ s, r x (s - b) ^ 2) = c x :=
      (integral_sub_right_eq_self (fun s => r x s ^ 2) b).trans (hc x).symm
    exact he.integral_fst_mul_snd_sq_div (ρ := fun s => r x (s-b)) hτ hρ (hp x)

end PriceEntropy

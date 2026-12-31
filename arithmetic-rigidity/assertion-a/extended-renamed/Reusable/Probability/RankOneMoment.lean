module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rank-one second moments of random functions

An almost-everywhere cross moment identity does not immediately control the diagonal.
Use support on the graph of a measurable normalizer, followed by Fatou's lemma,
to obtain an upper bound on the diagonal without any uniform integrability assumption.
-/

public section

open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- Almost every observation of a measurable map can be approximated by
observations from any conull set, even one chosen after fixing the observation. -/
theorem ae_exists_seq_tendsto_of_ae {A B : Type*} [MeasurableSpace A]
    [TopologicalSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    [OpensMeasurableSpace B] (μ : Measure A) {g : A → B} (hg : Measurable g) :
    ∀ᵐ u ∂μ, ∀ p : A → Prop, (∀ᵐ v ∂μ, p v) →
      ∃ w : ℕ → A, (∀ n, p (w n)) ∧ Tendsto (fun n => g (w n)) atTop (𝓝 (g u)) := by
  have hs : ∀ᵐ u ∂μ, g u ∈ (μ.map g).support :=
    ae_of_ae_map (p := fun y => y ∈ (μ.map g).support) hg.aemeasurable support_mem_ae
  filter_upwards [hs] with u hu
  intro p hp
  have hc : g u ∈ closure (g '' {v | p v}) := by
    apply mem_closure_iff.mpr
    intro o ho hgu
    have hpos := (mem_support_iff_forall _).mp hu o (ho.mem_nhds hgu)
    rw [Measure.map_apply hg ho.measurableSet] at hpos
    by_contra hem
    have hnull : μ (g ⁻¹' o) = 0 := by
      apply measure_mono_null (t := {v | ¬p v}) _ (ae_iff.mp hp)
      exact fun v hvo hv => hem ⟨g v, hvo, v, hv, rfl⟩
    exact hpos.ne' hnull
  obtain ⟨s, hs', ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose w hw he using hs'
  exact ⟨w, hw, by simpa only [he] using ht⟩

end MeasureTheory

namespace ProbabilityTheory

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {μ : Measure U}

/-- Two nonnegative random variables with cross moment at least both second moments
are equal almost surely, provided the cross moment is finite. -/
theorem ae_eq_of_cross_moment {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hn : ∀ᵐ x ∂P, 0 ≤ f x * g x)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x * g x) ∂P) ≠ ∞)
    (h₁ : ∫⁻ x, ENNReal.ofReal (f x * f x) ∂P ≤ ∫⁻ x, ENNReal.ofReal (f x * g x) ∂P)
    (h₂ : ∫⁻ x, ENNReal.ofReal (g x * g x) ∂P ≤ ∫⁻ x, ENNReal.ofReal (f x * g x) ∂P) :
    f =ᵐ[P] g := by
  let a (x : Ω) := ENNReal.ofReal (f x * g x)
  let b (x : Ω) := ENNReal.ofReal (f x * f x)
  let c (x : Ω) := ENNReal.ofReal (g x * g x)
  have ha : Measurable a := (hf.mul hg).ennreal_ofReal
  have hb : Measurable b := (hf.mul hf).ennreal_ofReal
  have hc : Measurable c := (hg.mul hg).ennreal_ofReal
  have he : (fun x => a x + a x) =ᵐ[P] fun x => b x + c x := by
    apply ae_eq_of_ae_le_of_lintegral_le (g := fun x => b x + c x) _ _ (hb.add hc).aemeasurable
    · rw [lintegral_add_left hb, lintegral_add_left ha]
      exact add_le_add h₁ h₂
    · filter_upwards [hn] with x hx
      unfold a b c
      rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (f x - g x)]
    · rw [lintegral_add_left ha]
      exact ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩
  filter_upwards [hn, he] with x hx heq
  unfold a b c at heq
  rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff (add_nonneg hx hx)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))] at heq
  nlinarith [sq_nonneg (f x - g x)]

variable [TopologicalSpace U] [SecondCountableTopology U] [OpensMeasurableSpace U]

/-- Fatou's lemma recovers a diagonal bound from almost-everywhere cross moment
bounds. The paths need only be continuous after multiplication by a common
measurable weight which is nonzero almost everywhere. -/
theorem ae_diagonal_le_of_cross_moment_le {X : U → Ω → ℝ} {r : U → ℝ} {c : ℝ≥0∞}
    (hr : Measurable r) (hr' : ∀ᵐ u ∂μ, r u ≠ 0)
    (hm : ∀ u, Measurable (X u)) (hc : ∀ᵐ ω ∂P, Continuous fun u => X u ω * r u)
    (he : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ ω, ENNReal.ofReal (X u ω * X v ω) ∂P ≤ c) :
    ∀ᵐ u ∂μ, ∫⁻ ω, ENNReal.ofReal (X u ω * X u ω) ∂P ≤ c := by
  have hs := ae_exists_seq_tendsto_of_ae μ (measurable_id.prodMk hr)
  filter_upwards [hs, hr', he] with u hu hru hrow
  obtain ⟨w, hw, ht⟩ := hu _ hrow
  have ht₁ : Tendsto w atTop (𝓝 u) := (continuous_fst.tendsto _).comp ht
  have ht₂ : Tendsto (fun n => r (w n)) atTop (𝓝 (r u)) := (continuous_snd.tendsto _).comp ht
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (X u ω * X (w n) ω)
  have hmF (n : ℕ) : Measurable (F n) := ((hm u).mul (hm _)).ennreal_ofReal
  have hh : (fun ω => ENNReal.ofReal (X u ω * X u ω)) =ᵐ[P]
      fun ω => liminf (fun n => F n ω) atTop := by
    filter_upwards [hc] with ω hω
    have ht' : Tendsto (fun n => X (w n) ω * r (w n) / r (w n)) atTop
        (𝓝 (X u ω * r u / r u)) := ((hω.tendsto u).comp ht₁).div ht₂ hru
    rw [mul_div_cancel_right₀ _ hru] at ht'
    have hx : Tendsto (fun n => X (w n) ω) atTop (𝓝 (X u ω)) := by
      apply ht'.congr'
      filter_upwards [ht₂.eventually_ne hru] with n hn
      exact mul_div_cancel_right₀ _ hn
    exact (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hx)).liminf_eq.symm
  rw [lintegral_congr_ae hh]
  apply (lintegral_liminf_le hmF).trans
  exact liminf_le_of_frequently_le' (.of_forall hw)

variable [NeZero μ] [SFinite μ] [SFinite P]

private theorem normalized_rigidity {X : U → Ω → ℝ} {r : U → ℝ} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hr : Measurable r) (hr' : ∀ u, 0 < r u)
    (hm : Measurable (Function.uncurry X))
    (hcont : ∀ᵐ ω ∂P, Continuous fun u => X u ω * r u)
    (hn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ X u ω)
    (he : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ ω, ENNReal.ofReal (X u ω * X v ω) ∂P = c) :
    ∃ u, ∀ᵐ ω ∂P, ∀ᵐ v ∂μ, X v ω = X u ω := by
  have hm' (u) : Measurable (X u) := hm.comp measurable_prodMk_left
  have hd := ae_diagonal_le_of_cross_moment_le hr (ae_of_all μ fun u => (hr' u).ne')
    hm' hcont (he.mono fun _ hu => hu.mono fun _ hv => hv.le)
  obtain ⟨u, hu, hrw⟩ := (hd.and he).exists
  use u
  rw [ae_ae_comm]
  · filter_upwards [hrw, hd] with v huv hv
    exact (ae_eq_of_cross_moment (hf := hm' u) (hg := hm' v)
      (hn.mono fun _ h => mul_nonneg (h u) (h v)) (huv ▸ hc)
      (hu.trans_eq huv.symm) (hv.trans_eq huv.symm)).symm
  · exact measurableSet_eq_fun (hm.comp measurable_swap) ((hm' u).comp measurable_fst)

/-- For a nonnegative random continuous function, if the second moment kernel is a
finite constant times a product of measurable positive weights almost everywhere,
almost every sample is proportional to the weight almost everywhere.
The scalar is evaluation at a common anchor divided by the weight there. -/
theorem ae_proportional_of_rank_one_moment {X : U → Ω → ℝ} {r : U → ℝ} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hr : Measurable r) (hr' : ∀ᵐ u ∂μ, 0 < r u)
    (hm : Measurable (Function.uncurry X))
    (hcont : ∀ᵐ ω ∂P, Continuous fun u => X u ω)
    (hn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ X u ω)
    (he : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ ω, ENNReal.ofReal (X u ω * X v ω) ∂P =
      c * ENNReal.ofReal (r u * r v)) :
    ∃ a : Ω → ℝ, Measurable a ∧ ∀ᵐ ω ∂P, ∀ᵐ u ∂μ, X u ω = a ω * r u := by
  let s (u : U) := if 0 < r u then r u else 1
  have hs : Measurable s := Measurable.ite (measurableSet_lt measurable_const hr) hr measurable_const
  have hp (u) : 0 < s u := by unfold s; split <;> positivity
  let Y (u : U) (ω : Ω) := X u ω / s u
  have hy : Measurable (Function.uncurry Y) := hm.div (hs.comp measurable_fst)
  have hyc : ∀ᵐ ω ∂P, Continuous fun u => Y u ω * s u := by
    filter_upwards [hcont] with ω hω
    simpa only [Y, div_mul_cancel₀ _ (hp _).ne'] using hω
  have hyn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ Y u ω :=
    hn.mono fun _ h u => div_nonneg (h u) (hp u).le
  have hyk : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ ω, ENNReal.ofReal (Y u ω * Y v ω) ∂P = c := by
    filter_upwards [he, hr'] with u hu hru
    filter_upwards [hu, hr'] with v huv hrv
    have hpos := mul_pos (hp u) (hp v)
    have hval : ∫⁻ ω, ENNReal.ofReal (X u ω * X v ω) ∂P =
        c * ENNReal.ofReal (s u * s v) := by simpa only [s, ite_eq_left hru, ite_eq_left hrv] using huv
    simp only [Y, div_mul_div_comm, ENNReal.ofReal_div_of_pos hpos]
    simp only [div_eq_mul_inv]
    have hm' (u) : Measurable (X u) := hm.comp measurable_prodMk_left
    rw [lintegral_mul_const (f := fun ω => ENNReal.ofReal (X u ω * X v ω)) _ ((hm' u).mul (hm' v)).ennreal_ofReal, hval, ← div_eq_mul_inv]
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  obtain ⟨u, hu⟩ := normalized_rigidity hc hs hp hy hyc hyn hyk
  refine ⟨Y u, hy.comp measurable_prodMk_left, ?_⟩
  filter_upwards [hu] with ω hω
  filter_upwards [hω, hr'] with v hv hrv
  rw [← hv]
  simp only [Y, s, ite_eq_left hrv, div_mul_cancel₀ _ hrv.ne']

end ProbabilityTheory

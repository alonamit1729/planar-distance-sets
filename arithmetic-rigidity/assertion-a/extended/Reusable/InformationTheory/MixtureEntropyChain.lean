module

public import Reusable.InformationTheory.MixturePosterior
import Reusable.MeasureTheory.EntropyMixture
import Mathlib.Tactic.Ring

/-!
# Chain rule for the entropy contribution of a finite submixture

Condition on a first observation drawn from the full mixture. For a
subfamily, update by the full posterior before dividing by its mass
on that subfamily. The resulting entropy is weighted by the density of
the full past. No lower bound on the posterior mass is needed.
-/

public section

open MeasureTheory Finset Real

namespace InformationTheory

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {s u : Finset ι} {w : ι → ℝ}
  {k : ι → X → ℝ} {l : ι → Y → ℝ}

private theorem integrable_mixture_log_div (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) (hk : ∀ i ∈ s, ∀ x, 0 < k i x)
    (hi : ∀ i ∈ s, Integrable (k i) μ)
    (he : ∀ i ∈ s, Integrable (fun x => k i x * log (k i x)) μ)
    {m : ℝ} (hm : 0 < m) :
    let F := mixtureDensity s w k
    Integrable F μ ∧ Integrable (fun x => F x * log (F x / m)) μ := by
  intro F
  have h i hi' := (hi i hi').const_mul (w i)
  have hf : Integrable F μ := integrable_finsetSum _ h
  have hp (x) : 0 < F x := sum_pos (fun i h => mul_pos (hw i h) (hk i h x)) hs
  have hl : Integrable (fun x => F x * log (F x)) μ :=
    integrable_mul_log_finsetSum (f := fun i x => w i * k i x) h
      (fun i h => ae_of_all _ fun x => (mul_pos (hw i h) (hk i h x)).le)
      (fun i h => integrable_mul_log_const_mul (hi i h) (he i h) _)
  refine ⟨hf, (hl.sub' (hf.mul_const (log m))).congr (ae_of_all _ fun x => ?_)⟩
  dsimp only
  rw [log_div (hp x).ne' hm.ne', mul_sub]

/-- A chain rule for any nonempty subfamily of a finite mixture of products.
The subfamily has initial mass `m` and posterior mass `r x`. In the last
term `P` denotes the density of the full mixture on the first coordinate.
The identity also applies to the full family by taking `s = u`. The
integrability assertions include every conditional log score, the joint
weighted log score, and the integrand of each outer integral. -/
theorem mixture_entropy_chain [SFinite μ] [SFinite ν]
    (hs : s.Nonempty) (hsub : s ⊆ u) (hw : ∀ i ∈ u, 0 < w i)
    (hk : ∀ i ∈ u, ∀ x, 0 < k i x) (hl : ∀ i ∈ s, ∀ y, 0 < l i y)
    (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1) (hl₁ : ∀ i ∈ s, (∫ y, l i y ∂ν) = 1)
    (hklog : ∀ i ∈ s, Integrable (fun x => k i x * log (k i x)) μ)
    (hllog : ∀ i ∈ s, Integrable (fun y => l i y * log (l i y)) ν) :
    let P := mixtureDensity u w k
    let p := mixturePosterior u w k
    let H := mixtureDensity s w (fun i (z : X × Y) => k i z.1 * l i z.2)
    let F := mixtureDensity s w k
    let m := ∑ i ∈ s, w i
    let q := fun x => mixtureDensity s (p x) l
    let r := fun x => ∑ i ∈ s, p x i
    let C := fun x y => q x y * log (q x y / r x)
    Integrable (fun z => H z * log (H z / m)) (μ.prod ν) ∧
    Integrable (fun x => F x * log (F x / m)) μ ∧
    (∀ x, Integrable (C x) ν) ∧
    Integrable (fun z : X × Y => P z.1 * C z.1 z.2) (μ.prod ν) ∧
    Integrable (fun x => P x * ∫ y, C x y ∂ν) μ ∧
    (∫ z, H z * log (H z / m) ∂μ.prod ν) =
      (∫ x, F x * log (F x / m) ∂μ) + ∫ x, P x * (∫ y, C x y ∂ν) ∂μ := by
  intro P p H F m q r C
  have hws i hi := hw i (hsub hi)
  have hks i hi := hk i (hsub hi)
  have hki i hi := integrable_of_integral_eq_one (hk₁ i hi)
  have hli i hi := integrable_of_integral_eq_one (hl₁ i hi)
  have hm : 0 < m := sum_pos hws hs
  have hP (x) : 0 < P x := sum_pos (fun i h => mul_pos (hw i h) (hk i h x)) (hs.mono hsub)
  have hF (x) : 0 < F x := sum_pos (fun i h => mul_pos (hws i h) (hks i h x)) hs
  have hH (x y) : 0 < H (x, y) :=
    sum_pos (fun i h => mul_pos (hws i h) (mul_pos (hks i h x) (hl i h y))) hs
  have hp x i hi : 0 < p x i := div_pos (mul_pos (hws i hi) (hks i hi x)) (hP x)
  have hr (x) : 0 < r x := sum_pos (hp x) hs
  have hc (x) : Integrable (C x) ν :=
    (integrable_mixture_log_div hs (hp x) hl hli hllog (hr x)).2
  obtain ⟨hFi, hFe⟩ := integrable_mixture_log_div hs hws hks hki hklog hm
  obtain ⟨hHi, hHe⟩ := integrable_mixture_log_div
    (k := fun i (z : X × Y) => k i z.1 * l i z.2) hs hws
    (fun i h z => mul_pos (hks i h z.1) (hl i h z.2))
    (fun i h => (hki i h).mul_prod (hli i h))
    (fun i h => integrable_mul_log_mul_prod (hki i h) (hli i h) (hklog i h) (hllog i h)) hm
  have hfib (x) : Integrable (fun y => H (x,y)) ν ∧ (∫ y, H (x,y) ∂ν) = F x := by
    have hi i h := ((hli i h).const_mul (k i x)).const_mul (w i)
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    unfold H F mixtureDensity
    rw [integral_finsetSum _ hi]
    refine sum_congr rfl fun i h => ?_
    rw [integral_const_mul, integral_const_mul, hl₁ i h, mul_one]
  let A := fun z : X × Y => H z * log (F z.1 / m)
  have hA : Integrable A (μ.prod ν) := by
    have hmA : AEStronglyMeasurable A (μ.prod ν) :=
      (hHi.aemeasurable.mul (((hFi.aemeasurable.div_const m).log).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).aestronglyMeasurable
    refine (integrable_prod_iff hmA).mpr ⟨ae_of_all _ fun x => (hfib x).1.mul_const (log (F x / m)), ?_⟩
    refine hFe.norm.congr (ae_of_all _ fun x => ?_)
    change ‖F x * log (F x / m)‖ = ∫ y, ‖H (x, y) * log (F x / m)‖ ∂ν
    simp only [norm_mul, norm_of_nonneg (hF x).le, norm_of_nonneg (hH x _).le]
    rw [integral_mul_const, (hfib x).2]
  have heq : (fun z => H z * log (H z / m) - A z) =
      fun z : X × Y => P z.1 * C z.1 z.2 := by
    funext ⟨x, y⟩
    have hq : q x y = H (x,y) / P x := by
      unfold q p H P mixtureDensity
      simp only [mixturePosterior, mixtureDensity, sum_div, div_mul_eq_mul_div, mul_assoc]
    have hr' : r x = F x / P x := by
      unfold r p F P mixtureDensity
      rw [sum_div]
      rfl
    change H (x,y) * log (H (x,y) / m) - H (x,y) * log (F x / m) =
      P x * (q x y * log (q x y / r x))
    rw [hq, hr', div_div_div_cancel_right₀ (hP x).ne', ← mul_assoc, mul_div_cancel₀ _ (hP x).ne',
      log_div (hH x y).ne' hm.ne', log_div (hF x).ne' hm.ne',
      log_div (hH x y).ne' (hF x).ne']
    ring
  have hC : Integrable (fun z : X × Y => P z.1 * C z.1 z.2) (μ.prod ν) :=
    heq ▸ hHe.sub' hA
  refine ⟨hHe, hFe, hc, hC, ?_, ?_⟩
  · simpa only [integral_const_mul] using hC.integral_prod_left
  have hA' : (∫ z, A z ∂μ.prod ν) = ∫ x, F x * log (F x / m) ∂μ := by
    rw [integral_prod _ hA]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only [A]
      rw [integral_mul_const, (hfib x).2])
  rw [← hA', ← sub_eq_iff_eq_add', ← integral_sub hHe hA, heq, integral_prod _ hC]
  simp only [integral_const_mul]

end InformationTheory


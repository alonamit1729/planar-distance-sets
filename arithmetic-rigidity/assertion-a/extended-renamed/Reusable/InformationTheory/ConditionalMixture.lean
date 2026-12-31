module

public import Reusable.InformationTheory.MixtureKL
public import Reusable.InformationTheory.LogComparison
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Conditional entropy from an upper envelope for a reference mixture

A reference on the first coordinate alone suffices. No integrability of its
logarithm is assumed. The second coordinate may depend on the first.
-/

public section

open MeasureTheory Real Finset

namespace InformationTheory

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {s : Finset ι} {p q : ι → ℝ} {k : ι → X × Y → ℝ}

/-- If the reference mixture is at most a normalized first-coordinate
density times an exponential factor, the conditional differential entropy
of the actual mixture is bounded below by the negative expected exponent
minus the input divergence. All integrals in the conclusion converge
absolutely. The bound is only needed on the support of the actual mixture. -/
theorem conditional_entropy_mixture_ge {d : X → ℝ} {f : X × Y → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1) (hq : ∀ i ∈ s, 0 < q i)
    (hk : ∀ i ∈ s, ∀ u, 0 ≤ k i u) (hk₁ : ∀ i ∈ s, (∫ u, k i u ∂μ.prod ν) = 1)
    (hd : ∀ x, 0 < d x) (hd₁ : (∫ x, d x ∂μ) = 1) :
    let P := mixtureDensity s p k
    let Q := mixtureDensity s q k
    let L := fun x => ∫ y, P (x,y) ∂ν
    (∀ᵐ u ∂μ.prod ν, 0 < P u → Q u ≤ d u.1 * exp (f u)) →
    Integrable (fun u => P u * log (P u)) (μ.prod ν) →
    Integrable (fun u => P u * f u) (μ.prod ν) →
    Integrable (fun x => L x * log (L x)) μ →
    -(∫ u, P u * f u ∂μ.prod ν) - (∑ i ∈ s, p i * log (p i / q i)) ≤
      -(∫ u, P u * log (P u) ∂μ.prod ν) + ∫ x, L x * log (L x) ∂μ := by
  intro P Q L hbound hi hf hl
  obtain ⟨hP,hP₁,hn,hac,hKL,hcost⟩ := mixture_kl hp hq hk hk₁
  have hiL : Integrable L μ := hP.integral_prod_left
  have hL₁ : (∫ x, L x ∂μ) = 1 := (integral_prod P hP).symm.trans (hP₁.trans hp₁)
  have hiD := integrable_of_integral_eq_one hd₁
  let A := fun u => P u * log (P u) - P u * f u - P u * log (P u / Q u)
  have hA : Integrable A (μ.prod ν) := (hi.sub hf).sub hKL
  have hpt : ∀ᵐ u ∂μ.prod ν, A u ≤ P u * log (d u.1) := by
    filter_upwards [hbound] with u hu
    rcases (hn u).eq_or_lt with h | h
    · change 0 = P u at h
      simp [A, ← h]
    have hq' : 0 < Q u := hac u h
    have H := log_le_log hq' (hu h)
    rw [log_mul (hd _).ne' (exp_pos _).ne', log_exp] at H
    change 0 < P u at h
    unfold A
    rw [log_div h.ne' hq'.ne']
    linarith only [mul_le_mul_of_nonneg_left H h.le]
  have hs : ∀ᵐ x ∂μ, (∫ y, A (x,y) ∂ν) ≤ L x * log (L x) + d x - L x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpt, hA.prod_right_ae, hP.prod_right_ae]
      with x hx hxa hxp
    have h := integral_mono_ae hxa (hxp.mul_const (log (d x))) hx
    rw [integral_mul_const] at h
    have hln : 0 ≤ L x := integral_nonneg fun _ => hn _
    have hg := mul_log_sub_log_le hln (hd x).le one_pos (fun _ => hd x)
    rw [log_one, inv_one] at hg
    change (∫ y, A (x,y) ∂ν) ≤ L x * log (d x) at h
    linarith only [hg,h]
  have h := integral_mono_ae hA.integral_prod_left ((hl.add hiD).sub hiL) hs
  rw [← integral_prod _ hA, integral_sub' (hl.add hiD) hiL, integral_add' hl hiD,
    hd₁, hL₁] at h
  have h' : (∫ u, A u ∂μ.prod ν) = (∫ u, P u * log (P u) ∂μ.prod ν) -
      (∫ u, P u * f u ∂μ.prod ν) - (∫ u, P u * log (P u / Q u) ∂μ.prod ν) := by
    exact (integral_sub' (hi.sub hf) hKL).trans (by rw [integral_sub' hi hf])
  rw [h'] at h
  change (∫ u, P u * log (P u / Q u) ∂μ.prod ν) ≤ _ at hcost
  linarith only [h,hcost]

end InformationTheory

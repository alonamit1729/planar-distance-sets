module

public import Reusable.InformationTheory.ProductChannel
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Chain rule for finite priors observed through a common density kernel

Averaging the relative entropy of two posterior laws gives exactly the
decrease in the relative entropy of the priors after observing the output.
The output need not be discrete, and neither a strictly positive observation
density nor a positive lower bound on probabilities is required.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace InformationTheory

variable {ι Ω : Type*} {s : Finset ι} {p q : ι → ℝ} {k : ι → Ω → ℝ}

/-- Posterior weights of a finite mixture, given an observation. Use the
zero vector on a null observation. Only coordinates in `s` are considered. -/
noncomputable def mixturePosterior (s : Finset ι) (p : ι → ℝ) (k : ι → Ω → ℝ) (x : Ω) (i : ι) :=
  p i * k i x / mixtureDensity s p k x

/-- The density of the observation times the divergence of the posteriors.
It is zero if the observation is null under the first mixture. -/
noncomputable def posteriorKLWeight (s : Finset ι) (p q : ι → ℝ) (k : ι → Ω → ℝ) (x : Ω) :=
  mixtureDensity s p k x * ∑ i ∈ s, mixturePosterior s p k x i *
    log (mixturePosterior s p k x i / mixturePosterior s q k x i)

/-- At each observation, the log ratio for the original discrete priors
splits into the log ratio of the observations and the posterior divergence.
The original weights need not be normalized. -/
theorem mixture_kl_chain_pointwise (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (x : Ω) :
    let P := mixtureDensity s p k x
    let Q := mixtureDensity s q k x
    P * log (P / Q) + posteriorKLWeight s p q k x =
      mixtureDensity s (fun i => p i * log (p i / q i)) k x := by
  intro P Q
  have hP i hi := mul_nonneg (hp i hi) (hk i hi x)
  have hQ i hi := mul_nonneg (hq i hi) (hk i hi x)
  change (∑ i ∈ s, p i * k i x) * log (P / Q) +
    P * (∑ i ∈ s, (p i * k i x / P) * log ((p i * k i x / P) / (q i * k i x / Q))) =
    ∑ i ∈ s, p i * log (p i / q i) * k i x
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rcases (hp i hi).eq_or_lt with hi₀ | hi₀
  · simp [← hi₀]
  rcases (hk i hi x).eq_or_lt with hk₀ | hk₀
  · simp [← hk₀]
  have hp₀ := mul_pos hi₀ hk₀
  have hq₀ := mul_pos (hac i hi hi₀) hk₀
  have hP₀ : 0 < P := hp₀.trans_le (single_le_sum hP hi)
  have hQ₀ : 0 < Q := hq₀.trans_le (single_le_sum hQ hi)
  rw [← mul_assoc P, mul_div_cancel₀ _ hP₀.ne',
    log_div (div_pos hp₀ hP₀).ne' (div_pos hq₀ hQ₀).ne',
    log_div hp₀.ne' hP₀.ne', log_div hq₀.ne' hQ₀.ne', log_div hP₀.ne' hQ₀.ne',
    log_div hi₀.ne' (hac i hi hi₀).ne', log_mul hi₀.ne' hk₀.ne', log_mul (hac i hi hi₀).ne' hk₀.ne']
  ring

/-- The unnormalized posterior divergence is nonnegative pointwise, even at
observations where some of the conditional densities vanish. -/
theorem posteriorKLWeight_nonneg (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (x : Ω) :
    0 ≤ posteriorKLWeight s p q k x := by
  let P := mixtureDensity s p k x
  let Q := mixtureDensity s q k x
  have hP i hi := mul_nonneg (hp i hi) (hk i hi x)
  have hQ i hi := mul_nonneg (hq i hi) (hk i hi x)
  rcases (show 0 ≤ P from sum_nonneg hP).eq_or_lt with h₀ | h₀
  · exact (congrArg (· * _) h₀.symm |>.trans (zero_mul _)).ge
  have h₁ : 0 < Q := by
    by_contra! hh
    have hz := (sum_eq_zero_iff_of_nonneg hQ).mp (le_antisymm hh (sum_nonneg hQ))
    apply h₀.ne'
    refine sum_eq_zero fun i hi => ?_
    rcases (hp i hi).eq_or_lt with hi₀ | hi₀
    · rw [← hi₀, zero_mul]
    rw [(mul_eq_zero.mp (hz i hi)).resolve_left (hac i hi hi₀).ne', mul_zero]
  refine mul_nonneg h₀.le (sum_mul_log_div_nonneg
    (q := mixturePosterior s q k x) (p := mixturePosterior s p k x)
    (fun i hi => div_nonneg (hP i hi) h₀.le) ?_
    (fun i hi => div_nonneg (hQ i hi) h₁.le) ?_ ?_)
  · simp only [mixturePosterior, ← sum_div]
    exact div_self h₀.ne'
  · simp only [mixturePosterior, ← sum_div]
    exact (div_self h₁.ne').le
  · intro i hi h
    have hy : 0 < k i x := (hk i hi x).lt_of_ne fun he => by
      simp [mixturePosterior, ← he] at h
    have hi₀ : 0 < p i := (hp i hi).lt_of_ne fun he => by
      simp [mixturePosterior, ← he] at h
    exact div_pos (mul_pos (hac i hi hi₀) hy) h₁

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exact chain rule at one observation, with absolute integrability of
both costs. Iterating with the posterior pair as the next priors telescopes
the output divergences. Zero weights in either prior and vanishing kernels
are allowed, subject to support inclusion. Only component densities need
unit mass. -/
theorem mixture_kl_chain (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1) :
    let P := mixtureDensity s p k
    let Q := mixtureDensity s q k
    Integrable (fun x => P x * log (P x / Q x)) μ ∧
    Integrable (posteriorKLWeight s p q k) μ ∧
      (∫ x, P x * log (P x / Q x) ∂μ) + (∫ x, posteriorKLWeight s p q k x ∂μ) =
        ∑ i ∈ s, p i * log (p i / q i) := by
  intro P Q
  have hi := (mixture_kl_of_support hp hq hac hk hk₁).1
  let w (i : ι) := p i * log (p i / q i)
  have hw : ∀ i ∈ s, Integrable (fun x => w i * k i x) μ := fun i h =>
    (Integrable.of_integral_ne_zero ((hk₁ i h).trans_ne one_ne_zero)).const_mul _
  have he : (fun x => P x * log (P x / Q x)) + posteriorKLWeight s p q k =
      mixtureDensity s w k := funext (mixture_kl_chain_pointwise hp hq hac hk)
  have hr : Integrable (posteriorKLWeight s p q k) μ := by
    rw [eq_sub_of_add_eq' he]
    exact (integrable_finsetSum s hw).sub hi
  refine ⟨hi, hr, ?_⟩
  rw [← integral_add' hi hr, he]
  exact (integral_finsetSum s hw).trans (sum_congr rfl fun i h => by
    rw [integral_const_mul, hk₁ i h, mul_one])

variable {Ψ : Type*} {l : ι → Ψ → ℝ}

omit [MeasurableSpace Ω] in
private theorem posterior_prod_density (hp : ∀ i ∈ s, 0 ≤ p i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (x : Ω) (y : Ψ) :
    let t (i : ι) (u : Ω × Ψ) := k i u.1 * l i u.2
    mixtureDensity s p k x * mixtureDensity s (mixturePosterior s p k x) l y =
      mixtureDensity s p t (x, y) ∧
      ∀ i ∈ s, mixturePosterior s (mixturePosterior s p k x) l y i =
        mixturePosterior s p t (x, y) i := by
  intro t
  let P := mixtureDensity s p k x
  let d := mixtureDensity s (mixturePosterior s p k x) l y
  have hP i hi := mul_nonneg (hp i hi) (hk i hi x)
  have h i (hi : i ∈ s) : P * (mixturePosterior s p k x i * l i y) = p i * t i (x, y) := by
    change P * (p i * k i x / P * l i y) = p i * (k i x * l i y)
    rw [← mul_assoc, ← mul_assoc (p i)]
    by_cases h₀ : P = 0
    · have hz := (sum_eq_zero_iff_of_nonneg hP).mp h₀ i hi
      rw [hz, zero_div, mul_zero]
    rw [mul_div_cancel₀ _ h₀]
  have he : P * d = mixtureDensity s p t (x, y) :=
    (mul_sum _ _ _).trans (sum_congr rfl h)
  refine ⟨he, fun i hi => ?_⟩
  change mixturePosterior s p k x i * l i y / d = p i * t i (x, y) / mixtureDensity s p t (x, y)
  rw [← h i hi, ← he]
  by_cases h₀ : P = 0
  · have hz : mixturePosterior s p k x i = 0 := div_eq_zero_iff.mpr (.inr h₀)
    simp [hz]
  rw [mul_div_mul_left _ _ h₀]

omit [MeasurableSpace Ω] in
private theorem posterior_support (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (x : Ω) :
    ∀ i ∈ s, 0 < mixturePosterior s p k x i → 0 < mixturePosterior s q k x i := by
  intro i hi h
  have hy : 0 < k i x := (hk i hi x).lt_of_ne fun he => by
    simp [mixturePosterior, ← he] at h
  have hi₀ : 0 < p i := (hp i hi).lt_of_ne fun he => by
    simp [mixturePosterior, ← he] at h
  have hi₁ := mul_pos (hac i hi hi₀) hy
  exact div_pos hi₁ (hi₁.trans_le (single_le_sum
    (fun j hj => mul_nonneg (hq j hj) (hk j hj x)) hi))

/-- Observing a second output through a conditionally independent channel
decreases the expected posterior divergence by exactly the expected
divergence of the two predictive densities. The two priors are updated
separately. This is a telescoping step for arbitrarily long histories. -/
theorem mixture_kl_chain_step [MeasurableSpace Ψ] {ν : Measure Ψ} [SFinite μ] [SFinite ν]
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1)
    (hl : ∀ i ∈ s, ∀ y, 0 ≤ l i y) (hl₁ : ∀ i ∈ s, (∫ y, l i y ∂ν) = 1) :
    let t (i : ι) (u : Ω × Ψ) := k i u.1 * l i u.2
    let P x := mixtureDensity s (mixturePosterior s p k x) l
    let Q x := mixtureDensity s (mixturePosterior s q k x) l
    let cost x := mixtureDensity s p k x * ∫ y, P x y * log (P x y / Q x y) ∂ν
    Integrable cost μ ∧
      (∫ x, cost x ∂μ) + (∫ u, posteriorKLWeight s p q t u ∂μ.prod ν) =
        ∫ x, posteriorKLWeight s p q k x ∂μ := by
  intro t P Q cost
  have ht i hi (u : Ω × Ψ) : 0 ≤ t i u := mul_nonneg (hk i hi u.1) (hl i hi u.2)
  have ht₁ i (hi : i ∈ s) : (∫ u, t i u ∂μ.prod ν) = 1 := by
    simp only [t, integral_prod_mul, hk₁ i hi, hl₁ i hi, one_mul]
  have hiT := (mixture_kl_chain hp hq hac ht ht₁).2.1
  have hiK := (mixture_kl_chain hp hq hac hk hk₁).2.1
  have he : cost + (fun x => ∫ y, posteriorKLWeight s p q t (x, y) ∂ν) =
      posteriorKLWeight s p q k := by
    funext x
    have hP i hi : 0 ≤ mixturePosterior s p k x i :=
      div_nonneg (mul_nonneg (hp i hi) (hk i hi x))
        (sum_nonneg fun j hj => mul_nonneg (hp j hj) (hk j hj x))
    have hQ i hi : 0 ≤ mixturePosterior s q k x i :=
      div_nonneg (mul_nonneg (hq i hi) (hk i hi x))
        (sum_nonneg fun j hj => mul_nonneg (hq j hj) (hk j hj x))
    let R := posteriorKLWeight s (mixturePosterior s p k x) (mixturePosterior s q k x) l
    have e y : posteriorKLWeight s p q t (x, y) = mixtureDensity s p k x * R y := by
      obtain ⟨he, ep⟩ := posterior_prod_density (l := l) hp hk x y
      have eq := (posterior_prod_density (l := l) hq hk x y).2
      unfold R posteriorKLWeight
      rw [← mul_assoc, he]
      exact congrArg (_ * ·) (sum_congr rfl fun i hi => by rw [ep i hi, eq i hi])
    simp only [Pi.add_apply, cost, e, integral_const_mul, ← mul_add]
    exact congrArg (mixtureDensity s p k x * ·)
      (mixture_kl_chain hP hQ (posterior_support hp hq hac hk x) hl hl₁).2.2
  have hi : Integrable cost μ := by
    rw [eq_sub_of_add_eq he]
    exact hiK.sub hiT.integral_prod_left
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hiT, ← integral_add' hi hiT.integral_prod_left, he]

/-- Relative entropy budget along a finite sequence of observations, possibly
in different spaces. A prefix law `k n` is extended by an independent
observation `l n` given the atom. The two initial output laws agree. The
reference model uses its own posterior on the same observed history.
The conclusion identifies the exact terminal remainder and bounds the
cumulative cost. Only the initial and individual kernels need normalization. -/
theorem mixture_kl_chain_sum {A B : ℕ → Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    {ρ : ∀ n, Measure (A n)} {ν : ∀ n, Measure (B n)}
    [∀ n, SFinite (ρ n)] [∀ n, SFinite (ν n)]
    {f : ∀ n, ι → A n → ℝ} {g : ∀ n, ι → B n → ℝ}
    {N : ℕ} (e : ∀ n, n < N → A n × B n ≃ᵐ A (n+1))
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ f 0 i x) (hf₁ : ∀ i ∈ s, (∫ x, f 0 i x ∂ρ 0) = 1)
    (hinit : ∀ x, mixtureDensity s p (f 0) x = mixtureDensity s q (f 0) x)
    (hg : ∀ n < N, ∀ i ∈ s, ∀ y, 0 ≤ g n i y)
    (hg₁ : ∀ n < N, ∀ i ∈ s, (∫ y, g n i y ∂ν n) = 1)
    (he : ∀ n (hn : n < N), MeasurePreserving (e n hn) ((ρ n).prod (ν n)) (ρ (n+1)))
    (hstep : ∀ n (hn : n < N) i u, f (n+1) i (e n hn u) = f n i u.1 * g n i u.2) :
    let P n x := mixtureDensity s (mixturePosterior s p (f n) x) (g n)
    let Q n x := mixtureDensity s (mixturePosterior s q (f n) x) (g n)
    let cost n x := mixtureDensity s p (f n) x * ∫ y, P n x y * log (P n x y / Q n x y) ∂ν n
    let total := ∑ n ∈ range N, ∫ x, cost n x ∂ρ n
    (∀ n < N, Integrable (cost n) (ρ n)) ∧
      total = (∫ x, mixtureDensity s p (f N) x *
        log (mixtureDensity s p (f N) x / mixtureDensity s q (f N) x) ∂ρ N) ∧
      total + (∫ x, posteriorKLWeight s p q (f N) x ∂ρ N) = ∑ i ∈ s, p i * log (p i / q i) ∧
      total ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  intro P Q cost total
  let R n := ∫ x, posteriorKLWeight s p q (f n) x ∂ρ n
  have H (n : ℕ) (hn : n ≤ N) :
      (∀ i ∈ s, ∀ x, 0 ≤ f n i x) ∧ (∀ i ∈ s, (∫ x, f n i x ∂ρ n) = 1) := by
    induction n with
    | zero => exact ⟨hf, hf₁⟩
    | succ n ih =>
      have hlt : n < N := hn
      obtain ⟨h₀, h₁⟩ := ih hlt.le
      constructor
      · intro i hi x
        obtain ⟨u, rfl⟩ := (e n hlt).surjective x
        rw [hstep]
        exact mul_nonneg (h₀ i hi u.1) (hg n hlt i hi u.2)
      · intro i hi
        rw [← (he n hlt).integral_comp' (f (n+1) i)]
        simp only [hstep, integral_prod_mul, h₁ i hi, hg₁ n hlt i hi, one_mul]
  have H₀ : R 0 = ∑ i ∈ s, p i * log (p i / q i) := by
    have h := (mixture_kl_chain hp hq hac hf hf₁).2.2
    have hzero x : mixtureDensity s p (f 0) x *
        log (mixtureDensity s p (f 0) x / mixtureDensity s q (f 0) x) = 0 := by
      rw [hinit]
      by_cases hz : mixtureDensity s q (f 0) x = 0
      · rw [hz, zero_mul]
      rw [div_self hz, log_one, mul_zero]
    simpa only [hzero, integral_zero, zero_add] using h
  have Hstep n (hn : n < N) :
      Integrable (cost n) (ρ n) ∧ (∫ x, cost n x ∂ρ n) = R n - R (n+1) := by
    obtain ⟨h₀, h₁⟩ := H n hn.le
    obtain ⟨hi, h⟩ := mixture_kl_chain_step hp hq hac h₀ h₁ (hg n hn) (hg₁ n hn)
    refine ⟨hi, eq_sub_of_add_eq ?_⟩
    have hw : R (n+1) = ∫ u, posteriorKLWeight s p q
        (fun i (v : A n × B n) => f n i v.1 * g n i v.2) u ∂(ρ n).prod (ν n) := by
      unfold R
      rw [← (he n hn).integral_comp']
      simp only [posteriorKLWeight, mixturePosterior, mixtureDensity, hstep]
    rw [hw]
    exact h
  have hsum : total = R 0 - R N := (sum_congr rfl fun n h =>
    (Hstep n (mem_range.mp h)).2).trans (sum_range_sub' R N)
  rw [H₀] at hsum
  have hterm := (mixture_kl_chain hp hq hac (H N le_rfl).1 (H N le_rfl).2).2.2
  have htotal := (sub_eq_iff_eq_add.mp hsum.symm).symm
  exact ⟨fun n hn => (Hstep n hn).1, add_right_cancel (htotal.trans hterm.symm), htotal,
    hsum.le.trans (sub_le_self _ (integral_nonneg
      (posteriorKLWeight_nonneg hp hq hac (H N le_rfl).1)))⟩

end InformationTheory

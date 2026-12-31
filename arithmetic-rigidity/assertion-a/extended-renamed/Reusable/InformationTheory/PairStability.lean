module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite Pinsker inequality and stability under positive reweighting

A scalar remainder bound for the logarithm gives a finite Pinsker inequality
by Cauchy–Schwarz. Applied on a product, it controls the change in a bounded
weighted pair measure in terms of the log Jensen gap of a single coordinate.
-/

public section

open Real Finset

namespace Real

/-- A rational lower bound for the logarithmic tangent error.
The denominator is affine so it averages exactly under a change of law. -/
theorem sq_sub_one_le_mul_sub_log {t : ℝ} (ht : 0 < t) :
    (t - 1) ^ 2 ≤ (2 + 4 * t) / 3 * (t - 1 - log t) := by
  let f := fun x : ℝ => x - 1 - log x - 3 * (x - 1) ^ 2 / (2 * (1 + 2 * x))
  let g := fun x : ℝ => (x - 1) ^ 3 / (x * (1 + 2 * x) ^ 2)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hid := hasDerivAt_id' x
    have h := (hid.sub_const 1).sub (hasDerivAt_log hx.ne')
    have hn := ((hid.sub_const 1).pow 2).const_mul (3:ℝ)
    have hk := ((hid.const_mul 2).const_add 1).const_mul (2:ℝ)
    apply (h.sub (hn.div hk (show 2 * (1 + 2*x) ≠ 0 by positivity))).congr_deriv
    simp only [g, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hc (a b : ℝ) (ha : 0 < a) : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hmin : f 1 ≤ f t := by
    rcases lt_trichotomy t 1 with h | rfl | h
    · obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g h (hc t 1 ht)
        (fun x hx => hd x (ht.trans hx.1))
      have hx₀ := ht.trans hx.1
      have hg₀ : g x ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hx.2.le)
      rw [hg, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hg₀
      exact sub_nonpos.mp hg₀
    · exact le_rfl
    · obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g h (hc 1 t one_pos)
        (fun x hx => hd x (one_pos.trans hx.1))
      have hx₀ := one_pos.trans hx.1
      have hg₀ : 0 ≤ g x := div_nonneg (pow_nonneg (sub_nonneg.mpr hx.1.le) _) (by positivity)
      rw [hg, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hg₀
      exact sub_nonneg.mp hg₀
  rw [show f 1 = 0 by simp [f]] at hmin
  have h := (div_le_iff₀ (show 0 < 2 * (1 + 2 * t) by positivity)).mp
    (sub_nonneg.mp hmin)
  linarith only [h]

/-- Distance to one controlled by the logarithmic tangent error. -/
theorem abs_sub_one_le_sqrt_mul_sub_log {t : ℝ} (ht : 0 < t) :
    |t - 1| ≤ √((2 + 4 * t) / 3 * (t - 1 - log t)) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact sq_sub_one_le_mul_sub_log ht

end Real

namespace InformationTheory

variable {ι : Type*}

/-- The pointwise estimate used to obtain Pinsker's inequality.
The first weight may vanish even when the second weight is positive. -/
theorem sq_sub_le_mul_relEntropy {p q : ℝ} (hp : 0 ≤ p)
    (hac : 0 < p → 0 < q) :
    (p - q)^2 ≤ (2 / 3 * p + 4 / 3 * q) * (p * log (p / q) + q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [zero_mul, mul_zero, zero_add, zero_sub, sub_zero, neg_sq]
    linarith only [sq_nonneg q]
  have hq' := hac hp
  have h := sq_sub_one_le_mul_sub_log (div_pos hq' hp)
  rw [log_div hq'.ne' hp.ne'] at h
  rw [log_div hp.ne' hq'.ne']
  field_simp at h
  linarith only [h]

/-- A finite Pinsker inequality including the correction for unequal masses.
The fitting coefficient of the divergence is twice the common mass when the
masses are equal. The support condition is only imposed on the first law. -/
theorem sq_sum_abs_sub_le_mul_relEntropy {p q : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    (∑ i ∈ s, |p i - q i|)^2 ≤ (2 / 3 * ∑ i ∈ s, p i + 4 / 3 * ∑ i ∈ s, q i) *
      ((∑ i ∈ s, p i * log (p i / q i)) + ∑ i ∈ s, q i - ∑ i ∈ s, p i) := by
  let a i := 2 / 3 * p i + 4 / 3 * q i
  let b i := p i * log (p i / q i) + q i - p i
  have ha (i) (hi : i ∈ s) : 0 ≤ a i :=
    add_nonneg (mul_nonneg (by norm_num) (hp i hi)) (mul_nonneg (by norm_num) (hq i hi))
  have hb (i) (hi : i ∈ s) : 0 ≤ b i := by
    rcases (hp i hi).eq_or_lt with h | h
    · simpa [b, ← h] using hq i hi
    have hi' : 0 < a i := add_pos_of_pos_of_nonneg (mul_pos (by norm_num) h)
      (mul_nonneg (by norm_num) (hq i hi))
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans
      (sq_sub_le_mul_relEntropy h.le (hac i hi))) hi'
  have h : ∑ i ∈ s, |p i - q i| ≤ ∑ i ∈ s, √(a i) * √(b i) := by
    refine sum_le_sum fun i hi => ?_
    rw [← sqrt_mul (ha i hi)]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact sq_sub_le_mul_relEntropy (hp i hi) (hac i hi)
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq s (fun i => √(a i)) (fun i => √(b i))).trans_eq ?_
  have he (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
      ∑ i ∈ s, √(f i) ^ 2 = ∑ i ∈ s, f i :=
    sum_congr rfl fun i hi => sq_sqrt (hf i hi)
  rw [he a ha, he b hb]
  simp only [a, b, sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- Pinsker's inequality for finite probability distributions with natural logs.
The distance on the left is twice the total variation distance. -/
theorem sum_abs_sub_le_sqrt_two_mul_relEntropy {p q : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i = 1)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    (∑ i ∈ s, |p i - q i|) ≤ √(2 * ∑ i ∈ s, p i * log (p i / q i)) := by
  apply le_sqrt_of_sq_le
  have h := sq_sum_abs_sub_le_mul_relEntropy hp hq hac
  rw [hp₁,hq₁] at h
  linarith only [h]

variable [Fintype ι] {p w : ι → ℝ} {b : ℝ}

private lemma mean_pos (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hw : ∀ i, 0 < w i)
    (hb : ∑ i, p i * w i = b) : 0 < b := by
  obtain ⟨i, hi, h⟩ := exists_lt_of_sum_lt
    (show ∑ _ : ι, (0 : ℝ) < ∑ i, p i by rw [sum_const_zero, hp₁]; exact one_pos)
  rw [← hb]
  exact sum_pos' (fun j _ => mul_nonneg (hp j) (hw j).le) ⟨i, hi, mul_pos h (hw i)⟩

/-- A probability reweighted by a positive function is close to the original
law when the logarithm nearly has equality in Jensen's inequality. -/
theorem sum_abs_sub_reweight_le (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hw : ∀ i, 0 < w i) (hb : ∑ i, p i * w i = b) :
    0 ≤ log b - ∑ i, p i * log (w i) ∧
    (∑ i, |p i - p i * w i / b|) ≤ √(2 * (log b - ∑ i, p i * log (w i))) := by
  have hb₀ := mean_pos hp hp₁ hw hb
  let q i := p i * w i / b
  have hq (i) (_ : i ∈ univ) : 0 ≤ q i :=
    div_nonneg (mul_nonneg (hp i) (hw i).le) hb₀.le
  have hq₁ : ∑ i, q i = 1 := by
    simp only [q, div_eq_mul_inv, ← sum_mul, hb, mul_inv_cancel₀ hb₀.ne']
  have hac (i) (_ : i ∈ univ) (h : 0 < p i) : 0 < q i :=
    div_pos (mul_pos h (hw i)) hb₀
  have hkl : ∑ i, p i * log (p i / q i) = log b - ∑ i, p i * log (w i) := by
    calc
      _ = ∑ i, (p i * log b - p i * log (w i)) := by
        refine sum_congr rfl fun i _ => ?_
        rcases (hp i).eq_or_lt with h | h
        · simp [← h]
        have hdiv : p i / q i = b / w i := by
          unfold q
          have hwi := hw i
          field_simp
        rw [hdiv,log_div hb₀.ne' (hw i).ne', mul_sub]
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hp₁, one_mul]
  have h := sq_sum_abs_sub_le_mul_relEntropy (fun i _ => hp i) hq hac
  rw [hkl,hp₁,hq₁] at h
  refine ⟨?_, le_sqrt_of_sq_le ?_⟩
  · linarith only [h, sq_nonneg (∑ i, |p i - q i|)]
  · linarith only [h]

/-- The change of a bounded pair kernel under a common coordinate reweighting.
The mass error is separate from the distance between the normalized laws.
Applying Pinsker directly on the product uses twice the single-coordinate
Jensen gap as the divergence. No symmetry of the kernel is needed. -/
theorem sum_abs_weighted_pair_sub_le {k : ι → ι → ℝ} {c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hw : ∀ i, 0 < w i)
    (hb : ∑ i, p i * w i = b) (hk : ∀ i j, 0 ≤ k i j) (hk₁ : ∀ i j, k i j ≤ 1)
    (hc : 0 ≤ c) :
    (∑ i, ∑ j, |w i * w j * k i j * p i * p j - c * k i j * p i * p j|) ≤
      |b ^ 2 - c| + 2 * c * √(log b - ∑ i, p i * log (w i)) := by
  let P (x : ι × ι) := p x.1 * p x.2
  let W (x : ι × ι) := w x.1 * w x.2
  let Q (x : ι × ι) := P x * W x / b ^ 2
  have hb₀ := mean_pos hp hp₁ hw hb
  have hP (x) : 0 ≤ P x := mul_nonneg (hp _) (hp _)
  have hW (x) : 0 < W x := mul_pos (hw _) (hw _)
  have hP₁ : ∑ x, P x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [P, ← mul_sum, hp₁, mul_one]
  have hB : ∑ x, P x * W x = b ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [P, W, mul_mul_mul_comm (p _) (p _) (w _) (w _), ← mul_sum, ← sum_mul, hb, sq]
  have hQ (x) : 0 ≤ Q x :=
    div_nonneg (mul_nonneg (hP x) (hW x).le) (sq_nonneg _)
  have hQ₁ : ∑ x, Q x = 1 := by
    simp only [Q, div_eq_mul_inv, ← sum_mul, hB, mul_inv_cancel₀ (pow_ne_zero 2 hb₀.ne')]
  have hlog : ∑ x, P x * log (W x) = 2 * ∑ i, p i * log (w i) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, ∑ j, (p i * log (w i) * p j + p i * (p j * log (w j))) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [P,W,log_mul (hw i).ne' (hw j).ne']
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hp₁, one_mul, mul_one, two_mul]
  have hTV : (∑ x, |P x - Q x|) ≤ 2 * √(log b - ∑ i, p i * log (w i)) := by
    have h := (sum_abs_sub_reweight_le hP hP₁ hW hB).2
    rw [hlog, log_pow, Nat.cast_ofNat, ← mul_sub, ← mul_assoc, sqrt_mul (by norm_num : (0:ℝ) ≤ 2 * 2),
      sqrt_mul_self (by norm_num : (0:ℝ) ≤ 2)] at h
    exact h
  have hpt (i j : ι) :
      |w i * w j * k i j * p i * p j - c * k i j * p i * p j| ≤
        |b ^ 2 - c| * Q (i,j) + c * |P (i,j) - Q (i,j)| := by
    let x := (i,j)
    have hfirst : w i * w j * k i j * p i * p j - c * k i j * p i * p j =
        k i j * (b ^ 2 * Q x - c * P x) := by
      unfold Q
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hb₀.ne')]
      simp only [x,P,W]
      ring
    rw [hfirst, abs_mul, abs_of_nonneg (hk i j)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hk₁ i j)).trans ?_
    refine (abs_sub_le _ (c * Q x) _).trans_eq ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (hQ x), ← mul_sub,
        abs_mul, abs_of_nonneg hc, abs_sub_comm (Q x)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j).trans ?_
  rw [← Fintype.sum_prod_type (fun x => |b ^ 2 - c| * Q x + c * |P x - Q x|),
    sum_add_distrib, ← mul_sum, hQ₁, mul_one, ← mul_sum]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left hTV hc).trans_eq (by ring)) _

end InformationTheory

module

public import Reusable.InformationTheory.MeasurableScaling
public import Reusable.InformationTheory.PairStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the finite dual value to quantitative stability of the pair law

A change of coordinates rescales the kernel by a positive factor on each
index. Its only geometric input here is an upper bound for the square of
the rescaled mass in terms of the original pair mass.
-/

public section

open Real InformationTheory Finset

namespace PriceEntropy

variable {ι : Type*} [Fintype ι] {D c ε : ℝ} {p x v : ι → ℝ} {k k' : ι → ι → ℝ}

private theorem scalar_stability {t J R : ℝ} (ht : 0 < t) (ht' : t ≤ 4)
    (hJ : 0 ≤ J) (h : 2 * J + (t - 1 - log t) ≤ R) :
    0 ≤ R ∧ |t - 1| + 2 * √J ≤ 4 * √R := by
  have hz : 0 ≤ t - 1 - log t := sub_nonneg.mpr (log_le_sub_one_of_pos ht)
  have ha := (sq_sub_one_le_mul_sub_log ht).trans
    (mul_le_mul_of_nonneg_right (show (2 + 4 * t) / 3 ≤ 6 by linarith only [ht']) hz)
  have hr : 0 ≤ R := le_trans (by positivity) h
  have hb := Real.sq_sqrt hJ
  have hc : (|t - 1| + 2 * √J) ^ 2 ≤ (4 * √R) ^ 2 := by
    nlinarith only [ha, hb, h, hr, Real.sq_sqrt hr, sq_abs (t-1),
      sq_nonneg (|t-1| - 6 * √J)]
  exact ⟨hr,le_of_sq_le_sq hc (by positivity)⟩

/-- Quantitative version of the dual decomposition in (3.5) and of the
pair comparison preceding (3.7). Here v is the full positive kernel scale
on each coordinate. The distance is the sum of absolute differences,
without a factor one half. -/
theorem pair_deficit (hx : CappedScaling D p k x)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, k i j = k j i)
    (hv : ∀ i, 0 < v i) (hk' : ∀ i j, 0 ≤ k' i j) (hu : ∀ i j, k' i j ≤ 1)
    (htrans : ∀ i j, k' i j * v i * v j = k i j)
    (hc : 0 < c) (he : ε ≤ 3)
    (hbal : (∑ i, p i * (exp (x i) * v i)) ^ 2 / c ≤
      (∑ i, ∑ j, scaledPair p k x i j) + ε) :
    let γ := scaledPair p k x
    let b := ∑ i, p i * (exp (x i) * v i)
    let J := log b - ∑ i, p i * log (exp (x i) * v i)
    let t := b ^ 2 / c
    let R := pairValue D p k γ + log c - 2 * (∑ i, p i * log (v i)) + ε
    0 < t ∧ 0 ≤ J ∧ 2 * J + (t - 1 - log t) ≤ R ∧ 0 ≤ R ∧
      (∑ i, ∑ j, |γ i j - c * k' i j * p i * p j|) ≤ 4 * c * √R := by
  intro γ b J t R
  let w := fun i => exp (x i) * v i
  have hw (i) : 0 < w i := mul_pos (exp_pos _) (hv i)
  have hb : 0 < b := by
    obtain ⟨i,hi,h⟩ := exists_lt_of_sum_lt
      (show ∑ _ : ι, (0 : ℝ) < ∑ i, p i by rw [sum_const_zero,h1]; exact one_pos)
    exact sum_pos' (fun j _ => mul_nonneg (hp j) (hw j).le) ⟨i,hi,mul_pos h (hw i)⟩
  have ht : 0 < t := div_pos (by positivity) hc
  have hm : (∑ i, ∑ j, scaledPair p k x i j) ≤ 1 :=
    (sum_le_sum fun i _ => hx.row i).trans_eq h1
  have ht' : t ≤ 4 := hbal.trans (by linarith only [hm, he])
  have hJ : 0 ≤ J := (sum_abs_sub_reweight_le hp h1 hw rfl).1
  have hj : J = log b - ((∑ i, p i * x i) + ∑ i, p i * log (v i)) := by
    unfold J
    rw [← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [log_mul (exp_pos _).ne' (hv i).ne',log_exp,mul_add]
  have hlog : log t = 2 * log b - log c := by
    unfold t
    rw [log_div (by positivity) hc.ne',log_pow,Nat.cast_ofNat]
  have hR : 2 * J + (t - 1 - log t) ≤ R := by
    unfold R γ
    rw [hx.value_eq_cost hp h1 hk hs,scalingCost,hlog,hj]
    change t ≤ _ at hbal
    linarith only [hbal]
  obtain ⟨hR₀,hclose⟩ := scalar_stability ht ht' hJ hR
  refine ⟨ht,hJ,hR,hR₀,?_⟩
  have heq (i j) : γ i j = w i * w j * k' i j * p i * p j := by
    simp only [γ,w,scaledPair,exp_add]
    rw [← htrans i j]
    ring
  simp_rw [heq]
  have hbc : |b ^ 2 - c| = c * |t - 1| := by
    have h : b ^ 2 - c = c * (t - 1) := by unfold t; rw [mul_sub,mul_one,mul_div_cancel₀ _ hc.ne']
    rw [h,abs_mul,abs_of_pos hc]
  refine (sum_abs_weighted_pair_sub_le hp h1 hw (b := b) rfl hk' hu hc.le).trans ?_
  change |b ^ 2 - c| + 2 * c * √J ≤ _
  rw [hbc]
  linarith only [mul_le_mul_of_nonneg_left hclose hc.le]

end PriceEntropy

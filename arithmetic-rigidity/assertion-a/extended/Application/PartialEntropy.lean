module

public import Application.PairSplit
public import Reusable.InformationTheory.Subdensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A direct unnormalized entropy comparison for a single observation

The two endpoint reference densities pay for the unpaired labels. Neither
the unpaired law nor the paired law needs to be normalized. A bounded test
on the pair keeps track of the exact discrepancy from the product law.
-/

@[expose] public section

open Real Finset InformationTheory

namespace PriceEntropy

variable {ι : Type*} [Fintype ι] {p g : ι → ℝ} {k γ H : ι → ι → ℝ}
  {f b c D : ℝ}

/-- Integrand of twice the conditional tangent entropy minus observation
entropy minus endpoint mutual information. Here g is evaluated at the
observed offsets, and b and c at the observed endpoints. -/
noncomputable def blockScore (f b c : ℝ) (p g : ι → ℝ) : ℝ :=
  (∑ i, f * p i * (2 * (log (g i) - log (f * p i)) + log f)) - f * log (f / (b*c))

private theorem unpaired_one {l q a : ℝ} (hl : 0 ≤ l) (hlq : l ≤ q)
    (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (D : ℝ) :
    l * (2 * (log a - log q) + log f) - l * log (f / (b*c)) ≤
      (exp (-D) * (a*b) + exp (-D) * (a*c)) + (2*D-2)*l := by
  rcases hq.eq_or_lt with he | hq
  · rw [le_antisymm (hlq.trans_eq he.symm) hl,zero_mul,zero_mul,sub_self,mul_zero,add_zero]
    positivity
  have h (v : ℝ) (hv : 0 < v) := subdensity_mul_log_le hl hlq hq
    (mul_pos (exp_pos (-D)) (mul_pos ha hv))
  have h₁ := h b hb
  have h₂ := h c hc
  rw [log_div (by positivity) hq.ne', log_mul (exp_pos _).ne' (by positivity),
    log_mul ha.ne' hb.ne',log_exp] at h₁
  rw [log_div (by positivity) hq.ne', log_mul (exp_pos _).ne' (by positivity),
    log_mul ha.ne' hc.ne',log_exp] at h₂
  rw [log_div hf.ne' (by positivity),log_mul hb.ne' hc.ne']
  linarith only [h₁,h₂]

private theorem unpaired_sum (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hg : ∀ i, 0 < g i) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hγ : PartialPair p k γ) (D : ℝ) :
    (∑ i, (f * (p i - ∑ j, γ i j)) * (2 * (log (g i) - log (f * p i)) + log f)) -
        (f * (1 - ∑ i, ∑ j, γ i j)) * log (f / (b*c)) ≤
      ((∑ i, exp (-D) * (g i*b)) + (∑ i, exp (-D) * (g i*c))) +
        (2*D-2)*(f * (1 - ∑ i, ∑ j, γ i j)) := by
  have hl i := mul_nonneg hf.le (sub_nonneg.mpr (hγ.row i))
  have hq (i : ι) : f * (p i - ∑ j, γ i j) ≤ f * p i :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun j _ => hγ.nonneg i j)) hf.le
  have hs := sum_le_sum (s := univ) (fun i _ => unpaired_one (hl i) (hq i)
    (mul_nonneg hf.le (hp i)) (hg i) hb hc hf D)
  have he : ∑ i, f * (p i - ∑ j, γ i j) = f * (1 - ∑ i, ∑ j, γ i j) := by
    rw [← mul_sum,sum_sub_distrib,h1]
  rw [sum_sub_distrib,← sum_mul,he,sum_add_distrib,sum_add_distrib,← mul_sum _ _ (2*D-2),he] at hs
  exact hs

private theorem paired_sum (hg : ∀ i, 0 < g i) (hf : 0 < f)
    (hk : ∀ i j, 0 ≤ k i j) (hγ : PartialPair p k γ) (hh : ∀ i j, |H i j| ≤ 1) (t : ℝ) :
    t * (∑ i, ∑ j, (f * γ i j) * H i j) -
      (∑ i, ∑ j, (f * γ i j) * log ((f * γ i j) / (k i j * (g i * g j)))) ≤
    (∑ i, ∑ j, k i j * (g i * g j) * (1 + t ^ 2 / 3 + t * H i j)) +
      (t ^ 2 / 6 - 1) * (f * ∑ i, ∑ j, γ i j) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    test_mul_sub_le_relEntropy (mul_nonneg hf.le (hγ.nonneg i j))
      (mul_nonneg (hk i j) (mul_pos (hg i) (hg j)).le) ?_ (hh i j) t
  intro h
  have hpos := hγ.support i j (pos_of_mul_pos_right h hf.le)
  have hk' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hpos.ne').1).1
  exact mul_pos (lt_of_le_of_ne (hk i j) (Ne.symm hk')) (mul_pos (hg i) (hg j))

/-- Pointwise estimate with the missing mass retained on the left. The
term with coefficient t is the actual paired test, still unnormalized.
The reference on the right has a nonnegative quadratic tilt. -/
theorem block_score_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hg : ∀ i, 0 < g i) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hk : ∀ i j, 0 ≤ k i j) (hγ : PartialPair p k γ) (hh : ∀ i j, |H i j| ≤ 1)
    (D t : ℝ) :
    blockScore f b c p g + f * pairValue D p k γ +
      f * (1 - ∑ i, ∑ j, γ i j) + t * (∑ i, ∑ j, (f * γ i j) * H i j) ≤
    (∑ i, ∑ j, k i j * (g i * g j) * (1 + t ^ 2 / 3 + t * H i j)) +
      b*c + ((∑ i, exp (-D) * (g i*b)) + (∑ i, exp (-D) * (g i*c))) +
        (t ^ 2 / 6 - 2) * f := by
  have hr : (∑ i, ∑ j, γ i j) ≤ 1 := (sum_le_sum fun i _ => hγ.row i).trans_eq h1
  have hl := mul_nonneg hf.le (sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => hγ.nonneg i j)
  have hu := mul_le_of_le_one_right hf.le hr
  have h := subdensity_mul_log_le hl hu hf (mul_pos hb hc)
  rw [log_div (mul_pos hb hc).ne' hf.ne'] at h
  have hm : -(f * ∑ i, ∑ j, γ i j) * log (f / (b*c)) ≤ b*c - f * ∑ i, ∑ j, γ i j := by
    rw [log_div hf.ne' (mul_pos hb hc).ne']
    linarith only [h]
  unfold blockScore
  linarith only [pair_split_of_support (D := D) (fun i _ => (hg i).ne') hf.ne' hγ,
    paired_sum hg hf hk hγ hh t, unpaired_sum hp h1 hg hb hc hf hγ D, hm,
    mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end PriceEntropy

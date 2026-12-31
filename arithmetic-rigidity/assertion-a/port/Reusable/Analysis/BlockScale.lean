module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential changes of scale on finite sums of real normed spaces

Approximate lower triangularity suffices for these estimates. The diagonal
reference operator may have different actions on different summands. The
error above the diagonal can grow, while all terms strictly below it shrink.
-/

public section
open Finset WithLp Real

namespace PiLp
variable {r : ℕ} {E : Fin r → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]

private noncomputable def weighted (E : Fin r → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (a : Fin r → ℝ) : PiLp 2 E →L[ℝ] PiLp 2 E :=
  (continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (.pi fun i => exp (a i) • proj 2 E i)

/-- Act on each summand by the exponential of its log weight. -/
noncomputable def blockScale (E : Fin r → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (a : Fin r → ℝ) : PiLp 2 E ≃L[ℝ] PiLp 2 E :=
  ContinuousLinearEquiv.equivOfInverse (weighted E a) (weighted E (-a))
    (by
      intro x
      apply PiLp.ext
      intro i
      change exp (-a i) • exp (a i) • x i = x i
      rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul])
    (by
      intro x
      apply PiLp.ext
      intro i
      change exp (a i) • exp (-a i) • x i = x i
      rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul])

theorem blockScale_apply (a : Fin r → ℝ) (x : PiLp 2 E) (i : Fin r) :
    blockScale E a x i = exp (a i) • x i := by rfl

omit [∀ i, NormedSpace ℝ (E i)] in
private theorem norm_le_mul_of_block_le {x y : PiLp 2 E} {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖x i‖ ≤ u * ‖y i‖) : ‖x‖ ≤ u * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    norm_sq_eq_of_L2, norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

/-- Nonnegative log weights give an expanding map with controlled norm. -/
theorem blockScale_bounds {a : Fin r → ℝ} {b : ℝ} (h : ∀ i, 0 ≤ a i ∧ a i ≤ b)
    (x : PiLp 2 E) : ‖x‖ ≤ ‖blockScale E a x‖ ∧ ‖blockScale E a x‖ ≤ exp b * ‖x‖ := by
  constructor
  · refine (norm_le_mul_of_block_le (y := blockScale E a x) zero_le_one ?_).trans_eq
      (one_mul _)
    intro i
    rw [one_mul, blockScale_apply, norm_smul, norm_of_nonneg (exp_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (h i).1)
  · apply norm_le_mul_of_block_le (exp_pos _).le
    intro i
    rw [blockScale_apply, norm_smul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (h i).2) (norm_nonneg _)

omit [∀ i, NormedSpace ℝ (E i)] in
private theorem sum_single_eq (x : PiLp 2 E) : ∑ i, single 2 i (x i) = x := by
  apply PiLp.ext
  intro j
  rw [ofLp_sum, Finset.sum_apply, sum_eq_single j]
  · exact single_eq_same _ _ _
  · intro i _ hi
    exact single_eq_of_ne _ hi.symm _
  · simp

omit [∀ i, NormedSpace ℝ (E i)] in
private theorem norm_le_sum (x : PiLp 2 E) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  calc
    _ = ‖∑ i, single 2 i (x i)‖ := by rw [sum_single_eq]
    _ ≤ _ := by simpa only [norm_single] using norm_sum_le univ (fun i => single 2 i (x i))

/-- Crude uniform bound for the operator norm from all individual block estimates. -/
theorem opNorm_le_of_blocks (M : PiLp 2 E →L[ℝ] PiLp 2 E) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j v, ‖M (single 2 j v) i‖ ≤ b * ‖v‖) :
    ‖M‖ ≤ (r : ℝ)^2 * b := by
  refine M.opNorm_le_bound (by positivity) fun x => (norm_le_sum _).trans ?_
  have hrow (i : Fin r) (_hi : i ∈ univ) : ‖M x i‖ ≤ (r:ℝ) * (b * ‖x‖) := by
    conv_lhs => rw [← sum_single_eq x, map_sum, ofLp_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hj (j : Fin r) (_ : j ∈ univ) : ‖M (single 2 j (x j)) i‖ ≤ b * ‖x‖ :=
      (h i j _).trans (mul_le_mul_of_nonneg_left (norm_apply_le x j) hb)
    simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hj
  refine (sum_le_card_nsmul _ _ _ hrow).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private noncomputable def lowerPart (M : PiLp 2 E →L[ℝ] PiLp 2 E) :
    PiLp 2 E →L[ℝ] PiLp 2 E :=
  let put := fun j => (continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (.single ℝ E j)
  (continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (.pi fun i => ∑ j ∈ univ.filter (· < i),
      (proj 2 E i).comp (M.comp ((put j).comp (proj 2 E j))))

private theorem lowerPart_single (M : PiLp 2 E →L[ℝ] PiLp 2 E) (i j : Fin r) (v : E j) :
    lowerPart M (single 2 j v) i = if j < i then M (single 2 j v) i else 0 := by
  simp only [lowerPart, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coe_symm_continuousLinearEquiv, ofLp_toLp, ContinuousLinearMap.pi_apply,
    _root_.sum_apply]
  rw [sum_filter, sum_eq_single j]
  · split
    · change M (single 2 j (single 2 (β := E) j v j)) i = _
      rw [single_eq_same]
    · rfl
  · intro k _ hk
    have h : proj 2 E k (𝕜 := ℝ) (single 2 j v) = 0 := single_eq_of_ne 2 (β := E) hk v
    simp [h]
  · simp

private theorem act_single (a : Fin r → ℝ) (M : PiLp 2 E →L[ℝ] PiLp 2 E)
    (i j : Fin r) (v : E j) :
    blockScale E a (M ((blockScale E a).symm (single 2 j v))) i =
      exp (a i - a j) • M (single 2 j v) i := by
  have hs : (blockScale E a).symm (single 2 j v) = exp (-a j) • single 2 j v := by
    apply PiLp.ext
    intro k
    change exp (-a k) • single 2 j v k = _
    rw [smul_apply]
    by_cases he : k = j
    · rw [he]
    · rw [single_eq_of_ne _ he, smul_zero, smul_zero]
  rw [hs, map_smul, blockScale_apply, smul_apply, smul_smul, ← exp_add, sub_eq_add_neg]

private theorem block_perturbation (D X : PiLp 2 E →L[ℝ] PiLp 2 E)
    {u b : ℝ} (hu : 1 ≤ u)
    (hd : ∀ x : PiLp 2 E, ∀ i, ‖D x i‖ ≤ u * ‖x i‖ ∧ ‖x i‖ ≤ u * ‖D x i‖)
    (hx : ‖X‖ ≤ b) (hb : 2 * u * b ≤ 1) :
    ‖D + X‖ ≤ 2 * u ∧ ∀ x, ‖x‖ ≤ 2 * u * ‖(D + X) x‖ := by
  have hp := zero_le_one.trans hu
  have hD := D.opNorm_le_bound hp fun x => norm_le_mul_of_block_le hp fun i => (hd x i).1
  have hX : b ≤ u := by
    linarith only [hb, hu, le_mul_of_one_le_left ((norm_nonneg _).trans hx) hu]
  refine ⟨(norm_add_le D X).trans ((add_le_add hD (hx.trans hX)).trans_eq (two_mul _).symm),
    fun x => ?_⟩
  have h₁ : ‖x‖ ≤ u * (‖(D + X) x‖ + b * ‖x‖) := by
    refine (norm_le_mul_of_block_le hp fun i => (hd x i).2).trans ?_
    apply mul_le_mul_of_nonneg_left _ hp
    rw [_root_.add_apply]
    exact (norm_le_norm_add_norm_sub (D x + X x) (D x)).trans
      (add_le_add le_rfl (by
        rw [add_sub_cancel_left]
        exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))))
  linarith only [h₁, mul_le_mul_of_nonneg_right hb (norm_nonneg x)]

set_option maxHeartbeats 900000 in
/-- Conjugating by increasing scales toward the first summands suppresses
all the strictly lower blocks. The comparison operator only needs
two-sided estimates in each component. The second estimate on the
rescaled action controls its inverse on its range. -/
theorem exists_blockScale_decomposition (M D : PiLp 2 E →L[ℝ] PiLp 2 E)
    {A u B δ : ℝ} (hA : 0 ≤ A) (hu : 1 ≤ u) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hd : ∀ x : PiLp 2 E, ∀ i, ‖D x i‖ ≤ u * ‖x i‖ ∧ ‖x i‖ ≤ u * ‖D x i‖)
    (hl : ∀ i j : Fin r, j < i → ∀ v, ‖(M-D) (single 2 j v) i‖ ≤ B * ‖v‖)
    (hh : ∀ i j : Fin r, i ≤ j → ∀ v, ‖(M-D) (single 2 j v) i‖ ≤ δ * ‖v‖)
    (hs : 2 * u * ((r:ℝ)^2 * (exp (-A) * B) + (r:ℝ)^2 * (exp (r*A) * δ)) ≤ 1) :
    let W := blockScale E (fun i => ((r:ℝ)-i.val)*A)
    ∃ N R : PiLp 2 E →L[ℝ] PiLp 2 E,
      (∀ x, W (M x) = (D + N + R) (W x)) ∧
      (∀ i j : Fin r, i ≤ j → ∀ v, N (single 2 j v) i = 0) ∧
      ‖N‖ ≤ (r:ℝ)^2 * (exp (-A) * B) ∧ ‖R‖ ≤ (r:ℝ)^2 * (exp (r*A) * δ) ∧
      ‖D + N + R‖ ≤ 2 * u ∧ ∀ x, ‖x‖ ≤ 2 * u * ‖(D + N + R) x‖ := by
  intro W
  let a := fun i : Fin r => ((r:ℝ)-i.val)*A
  let Z := (W.toContinuousLinearMap.comp (M.comp W.symm.toContinuousLinearMap)) - D
  have he (i j : Fin r) (v : E j) :
      Z (single 2 j v) i = exp (a i - a j) • (M-D) (single 2 j v) i := by
    have hz : D (single 2 j v) i = exp (a i - a j) • D (single 2 j v) i := by
      by_cases hij : i = j
      · simp [hij]
      have h := (hd (single 2 j v) i).1
      rw [single_eq_of_ne _ hij, norm_zero, mul_zero] at h
      replace h := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      rw [h, smul_zero]
    simp only [Z, _root_.sub_apply, PiLp.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [act_single a M, smul_sub, ← hz]
  let N := lowerPart Z
  let R := Z - N
  have hn (i j : Fin r) (h : i ≤ j) (v : E j) : N (single 2 j v) i = 0 := by
    simp [N, lowerPart_single, not_lt.mpr h]
  have h1 : ‖N‖ ≤ (r:ℝ)^2 * (exp (-A) * B) := by
    apply opNorm_le_of_blocks N (by positivity)
    intro i j v
    rw [show N = lowerPart Z from rfl, lowerPart_single]
    split
    next h =>
      have hv : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      have hw : a i - a j ≤ -A := by
        unfold a
        linarith only [mul_le_mul_of_nonneg_right hv hA]
      rw [he, norm_smul, norm_of_nonneg (exp_pos _).le, mul_assoc]
      exact mul_le_mul (exp_le_exp.mpr hw) (hl i j h v) (norm_nonneg _) (exp_pos _).le
    next => rw [norm_zero]; positivity
  have h2 : ‖R‖ ≤ (r:ℝ)^2 * (exp (r*A) * δ) := by
    apply opNorm_le_of_blocks R (by positivity)
    intro i j v
    rw [show R = Z - lowerPart Z from rfl, _root_.sub_apply, PiLp.sub_apply,
      lowerPart_single]
    split
    next => rw [sub_self, norm_zero]; positivity
    next h =>
      have hj : (j.val:ℝ) ≤ r := by exact_mod_cast j.isLt.le
      have hw : a i - a j ≤ r*A := by
        unfold a
        linarith only [mul_le_mul_of_nonneg_right hj hA,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hA]
      rw [sub_zero, he, norm_smul, norm_of_nonneg (exp_pos _).le, mul_assoc]
      exact mul_le_mul (exp_le_exp.mpr hw) (hh i j (le_of_not_gt h) v)
        (norm_nonneg _) (exp_pos _).le
  refine ⟨N,R,?_,hn,h1,h2,?_⟩
  · intro x
    rw [add_assoc, show N + R = Z from add_sub_cancel _ _, show Z = _ - D from rfl,
      add_sub_cancel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  · rw [add_assoc]
    exact block_perturbation D (N + R) hu hd
      ((norm_add_le N R).trans (add_le_add h1 h2)) hs

end PiLp

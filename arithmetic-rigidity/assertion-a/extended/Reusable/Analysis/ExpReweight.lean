module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reweighting a finite complex operator

If every nonzero off-diagonal entry runs downhill in log weight, an
exponential diagonal change makes the operator close to its diagonal.
The estimates use the supremum norm.
-/

public section
open Finset Real
namespace ContinuousLinearMap
variable {ι : Type*} [Fintype ι]
local notation "E" => ι → ℂ

/-- Multiply each coordinate by the exponential of its log weight. -/
@[expose] noncomputable def expWeight (a : ι → ℝ) : (E) →L[ℂ] (E) :=
  ContinuousLinearMap.mul ℂ (ι → ℂ) (fun i => (exp (a i) : ℂ))

theorem expWeight_apply (a : ι → ℝ) (x : E) (i : ι) :
    expWeight a x i = (exp (a i) : ℂ) * x i := rfl

theorem expWeight_neg_cancel (a : ι → ℝ) (x : E) :
    expWeight (-a) (expWeight a x) = x := by
  funext i
  rw [expWeight_apply,expWeight_apply,← mul_assoc,← Complex.ofReal_mul,
    ← exp_add, Pi.neg_apply,neg_add_cancel,exp_zero,Complex.ofReal_one,one_mul]

/-- A uniform upper bound on the log weights bounds the rescaling. -/
theorem norm_expWeight_apply_le (a : ι → ℝ) {A : ℝ} (ha : ∀ i, a i ≤ A) (x : E) :
    ‖expWeight a x‖ ≤ exp A * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [expWeight_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (exp_le_exp.mpr (ha i)) (norm_le_pi_norm x i) (norm_nonneg _) (exp_pos _).le

/-- Transport a complex operator by exponential reweighting. -/
@[expose] noncomputable def reweight (a : ι → ℝ) (M : (E) →L[ℂ] (E)) : (E) →L[ℂ] (E) :=
  (expWeight a).comp (M.comp (expWeight (-a)))

theorem reweight_expWeight (a : ι → ℝ) (M : (E) →L[ℂ] (E)) (x : E) :
    reweight a M (expWeight a x) = expWeight a (M x) := by
  change expWeight a (M (expWeight (-a) (expWeight a x))) = _
  rw [expWeight_neg_cancel]

variable [DecidableEq ι]

private theorem apply_reweight_eq_sum (a : ι → ℝ) (M : (E) →L[ℂ] (E)) (x : E) (i : ι) :
    reweight a M x i =
      ∑ j, (exp (a i - a j) : ℂ) * M (Pi.single j 1) i * x j := by
  have hx : expWeight (-a) x = ∑ j, (expWeight (-a) x j) • (Pi.single j 1 : E) := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  change expWeight a (M (expWeight (-a) x)) i = _
  rw [expWeight_apply,hx,map_sum,Finset.sum_apply,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,expWeight_apply,Pi.neg_apply,sub_eq_add_neg,
    exp_add,Complex.ofReal_mul]
  ring

/-- Approximation by the diagonal in a single row. Only nonzero
off-diagonal entries require weight separation. -/
theorem norm_reweight_sub_diag_le (a : ι → ℝ) (M : (E) →L[ℂ] (E)) {B F : ℝ}
    (hM : ‖M‖ ≤ exp B)
    (hsep : ∀ i j, j ≠ i → M (Pi.single j 1) i ≠ 0 → a i + F ≤ a j)
    (x : E) (i : ι) :
    ‖reweight a M x i - M (Pi.single i 1) i * x i‖ ≤
      Fintype.card ι * exp (B - F) * ‖x‖ := by
  let f j := (exp (a i - a j) : ℂ) * M (Pi.single j 1) i * x j
  have h (j) (hj : j ∈ univ.erase i) : ‖f j‖ ≤ exp (B - F) * ‖x‖ := by
    by_cases hz : M (Pi.single j 1) i = 0
    · simp only [f,hz,mul_zero,zero_mul,norm_zero]
      positivity
    have h₁ := hsep i j (mem_erase.mp hj).1 hz
    have h₂ : ‖M (Pi.single j 1) i‖ ≤ exp B := by
      refine (norm_le_pi_norm _ _).trans ((M.le_opNorm _).trans ?_)
      simpa only [Pi.norm_single,norm_one,mul_one] using hM
    unfold f
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul ?_ (norm_le_pi_norm x j) (norm_nonneg _) (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans
      (by rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [h₁]))
  rw [apply_reweight_eq_sum]
  change ‖∑ j, f j - _‖ ≤ _
  rw [← sum_erase_add _ _ (mem_univ i), show f i = M (Pi.single i 1) i * x i by simp [f],
    add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul,← mul_assoc]
  gcongr
  exact card_erase_le.trans (le_of_eq card_univ)

/-- Two-sided control after a diagonal change of coordinates. -/
theorem reweight_bounds (a : ι → ℝ) (M : (E) →L[ℂ] (E)) {B F u : ℝ}
    (hu : 1 ≤ u) (hsmall : 2*u*(Fintype.card ι * exp (B-F)) ≤ 1)
    (hM : ‖M‖ ≤ exp B)
    (hsep : ∀ i j, j ≠ i → M (Pi.single j 1) i ≠ 0 → a i + F ≤ a j)
    (hd : ∀ i, ‖M (Pi.single i 1) i‖ ≤ u ∧ 1 ≤ u * ‖M (Pi.single i 1) i‖)
    (x : E) :
    ‖reweight a M x‖ ≤ 2*u*‖x‖ ∧ ‖x‖ ≤ 2*u*‖reweight a M x‖ := by
  let r := (Fintype.card ι:ℝ) * exp (B-F)
  have hr : 0 ≤ r := by unfold r; positivity
  have hu₀ := zero_le_one.trans hu
  have hr₁ : r ≤ u := by
    have h : 2*u*r ≤ 1 := hsmall
    linarith only [h,hu,hr,le_mul_of_one_le_left hr hu]
  have he := norm_reweight_sub_diag_le a M hM hsep x
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h := norm_le_norm_sub_add (reweight a M x i) (M (Pi.single i 1) i * x i)
    rw [norm_mul] at h
    exact h.trans ((add_le_add ((he i).trans (mul_le_mul_of_nonneg_right hr₁ (norm_nonneg _)))
      (mul_le_mul (hd i).1 (norm_le_pi_norm x i) (norm_nonneg _) hu₀)).trans_eq (by ring))
  have hx : ‖x‖ ≤ u * (‖reweight a M x‖ + r * ‖x‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h := norm_le_norm_sub_add (M (Pi.single i 1) i * x i) (reweight a M x i)
    rw [norm_sub_rev,norm_mul] at h
    calc
      _ ≤ u * ‖M (Pi.single i 1) i‖ * ‖x i‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (hd i).2
      _ ≤ _ := by
        rw [mul_assoc,add_comm]
        exact mul_le_mul_of_nonneg_left
          (h.trans (add_le_add (he i) (norm_le_pi_norm _ i))) hu₀
  have h : 2*u*r*‖x‖ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  linarith only [h,hx]

end ContinuousLinearMap

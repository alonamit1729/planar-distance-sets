module

public import Application.ReciprocalBlock
public import Reusable.Analysis.DiagonalPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Conditioning the real and separated quotients of §8.2

The reciprocal diagonal actions below use the same Euclidean columns as
the endpoint comparison maps. A single radial witness controls the splitting.
In the separated case a different motion can witness both imaginary gaps.
-/

public section
open Real EuclideanSpace
namespace PriceEntropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : Type} [RCLike k]

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000

/-- The diagonal reference action controls norms in both directions,
including for the approximating real multiplier in a nearly real pair. -/
theorem Reciprocal.norm_action_bounds {a : k} (ha : a ≠ 0) {R : ℝ}
    (h : |log ‖a‖| ≤ R) (x : BlockCol k) :
    ‖action a x‖ ≤ exp R * ‖x‖ ∧ ‖x‖ ≤ exp R * ‖action a x‖ := by
  have hp := norm_pos_iff.mpr ha
  have hu := (log_le_iff_le_exp hp).mp (abs_le.mp h).2
  have hl := (log_le_iff_le_exp (inv_pos.mpr hp)).mp
    (show log ‖a‖⁻¹ ≤ R by rw [log_inv]; linarith only [(abs_le.mp h).1])
  have hm (b : k) (h₁ : ‖b‖ ≤ exp R) (h₂ : ‖b⁻¹‖ ≤ exp R) (y : BlockCol k) :
      ‖action b y‖ ≤ exp R * ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [action_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_add]
    change ‖b * y 0‖^2 + ‖b⁻¹ * y 1‖^2 ≤ _
    rw [norm_mul,norm_mul,mul_pow,mul_pow]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₂ _) (sq_nonneg _))
  rw [← norm_inv] at hl
  refine ⟨hm a hu hl x, ?_⟩
  have he : action a⁻¹ (action a x) = x := by
    rw [action_apply,action_apply,inv_inv]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact inv_mul_cancel_left₀ ha _
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact mul_inv_cancel_left₀ ha _
  simpa only [he] using hm a⁻¹ hl (by rwa [inv_inv]) (action a x)

private theorem abs_recip_gap {x : ℝ} (hx : 0 < x) :
    |x-1| ≤ |x-x⁻¹| := by
  rcases le_total 1 x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (sub_le_sub_left (inv_le_one_of_one_le₀ h) x) (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (sub_le_sub_right (one_le_inv₀ hx |>.mpr h) x) (le_abs_self _)

/-- The common scale and distortion budget for all reciprocal quotients. -/
theorem pair_rates {W Q : ℝ} (hw : 10000 ≤ W) (hq : W^500 ≤ Q) :
    192 ≤ Q ∧ 2071*W^3 ≤ Q ∧ 2*W^400 ≤ Q ∧
    192 * exp (2*Q)^10 ≤ exp (21*Q) := by
  have hw' : 1 ≤ W := by linarith
  have h0 := zero_le_one.trans hw'
  have h (n : ℕ) (hn : n < 500) : 10000 * W^n ≤ Q := by
    apply (mul_le_mul_of_nonneg_right hw (pow_nonneg h0 _)).trans
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hw' hn).trans hq
  have hq' : 192 ≤ Q := by linarith only [h 0 (by decide)]
  refine ⟨hq',?_,?_,?_⟩
  · linarith only [h 3 (by decide),pow_nonneg h0 3]
  · linarith only [h 400 (by decide),pow_nonneg h0 400]
  · have ht : 192 ≤ exp Q := by linarith only [hq',add_one_le_exp Q]
    apply (mul_le_mul_of_nonneg_right ht (pow_nonneg (exp_pos _).le 10)).trans
    rw [← exp_nat_mul,← exp_add]
    exact exp_le_exp.mpr (by norm_num; linarith)

/-- A radial gap separates the moduli of the reciprocal eigenvalues. -/
theorem pair_radial_bounds {Q : ℝ} (hq : 0 ≤ Q)
    {z : ℂ} (hz : z ≠ 0) (hl : |log ‖z‖| ≤ Q) (hg : exp (-(2*Q)) ≤ |‖z‖-1|) :
    ‖z‖ ≤ exp (2*Q) ∧ ‖z⁻¹‖ ≤ exp (2*Q) ∧
    1 ≤ exp (2*Q) * |‖z‖ - ‖z⁻¹‖| := by
  have hp := norm_pos_iff.mpr hz
  rw [norm_inv]
  refine ⟨(log_le_iff_le_exp hp).mp (by linarith only [(abs_le.mp hl).2,hq]),
    (log_le_iff_le_exp (inv_pos.mpr hp)).mp ?_,?_⟩
  · rw [log_inv]; linarith only [(abs_le.mp hl).1,hq]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (hg.trans (abs_recip_gap hp)) (exp_pos _).le)
    rw [← exp_add,add_neg_cancel,exp_zero]

/-- The two distinct tests in the separated class give one well-conditioned
basis for all motions, even when their two witnesses are different. -/
theorem exists_separated_quotient [FiniteDimensional ℝ E] {W Q : ℝ}
    (hw : 10000 ≤ W) (hq : W^500 ≤ Q) (e : E ≃ₗ[ℝ] ℂ × ℂ)
    (M N : E →L[ℝ] E) {z u : ℂ}
    (hM : ‖M‖ ≤ exp (2*W^400)) (hN : ‖N‖ ≤ exp (2*W^400))
    (hm : ∀ x, e (M x) = (z * (e x).1, z⁻¹ * (e x).2))
    (hn : ∀ x, e (N x) = (u * (e x).1, u⁻¹ * (e x).2))
    (hz : z ≠ 0) (hl : |log ‖z‖| ≤ 2071*W^3)
    (hg : exp (-Q) ≤ |‖z‖-1|) (hi : exp (-Q) ≤ |u.im|)
    (hi' : exp (-(2*Q)) ≤ |(u⁻¹).im|) :
    ∃ S : E ≃ₗ[ℝ] BlockCol ℂ,
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ exp (21*Q)*‖x‖) ∧
      ∀ (B : E →L[ℝ] E) (c : ℂ), (∀ x, e (B x) = (c * (e x).1, c⁻¹ * (e x).2)) →
        ∀ x, S (B x) = Reciprocal.action c (S x) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pair_rates hw hq
  have hh : exp (-(2*Q)) ≤ exp (-Q) := exp_le_exp.mpr (by linarith only [h₁])
  obtain ⟨hb,hb',hd⟩ := pair_radial_bounds (by linarith only [h₁] : 0 ≤ Q) hz
    (hl.trans h₂) (hh.trans hg)
  have he : exp (2*W^400) ≤ exp (2*Q) := exp_le_exp.mpr (by linarith only [h₁,h₃])
  have ht (t : ℝ) (ha : exp (-(2*Q)) ≤ t) : 1 ≤ exp (2*Q)*t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
    rw [← exp_add,add_neg_cancel,exp_zero]
  obtain ⟨S,hS,hact⟩ := e.exists_controlled_complex_pair M N hm hn (hM.trans he)
    hb hb' hd (hN.trans he) (ht _ (hh.trans hi)) (ht _ hi')
  exact ⟨S,fun x => ⟨(hS x).1,(hS x).2.trans (mul_le_mul_of_nonneg_right h₄
    (norm_nonneg x))⟩, fun B c h x => (hact B c c⁻¹ h x).trans
      (Reciprocal.action_apply c (S x)).symm⟩

/-- The square-gap witness suffices for a uniform real reciprocal chart. -/
theorem exists_real_quotient {W : ℝ} (hw : 10000 ≤ W) (e : E ≃ₗ[ℝ] ℝ × ℝ)
    (M : E →L[ℝ] E) {z : ℝ} (hM : ‖M‖ ≤ exp (2*W^400))
    (hm : ∀ x, e (M x) = (z * (e x).1, z⁻¹ * (e x).2))
    (hz : z ≠ 0) (hl : |log ‖z‖| ≤ 2071*W^3)
    (hg : exp (-W^500) ≤ ‖z^2-1‖) :
    ∃ S : E ≃ₗ[ℝ] BlockCol ℝ,
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ exp (21*W^500)*‖x‖) ∧
      ∀ (B : E →L[ℝ] E) (c : ℝ), (∀ x, e (B x) = (c * (e x).1, c⁻¹ * (e x).2)) →
        ∀ x, S (B x) = Reciprocal.action c (S x) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pair_rates hw le_rfl
  have hp := norm_pos_iff.mpr hz
  have he : exp (W^500) ≤ exp (2*W^500) := exp_le_exp.mpr (by linarith only [h₁])
  have hu := (log_le_iff_le_exp hp).mp ((abs_le.mp hl).2.trans h₂)
  have hv := (log_le_iff_le_exp (inv_pos.mpr hp)).mp
    (show log ‖z‖⁻¹ ≤ W^500 by rw [log_inv]; linarith only [(abs_le.mp hl).1,h₂])
  rw [← norm_inv] at hv
  have hd : 1 ≤ exp (2*W^500) * |‖z‖-‖z⁻¹‖| := by
    have hh : ‖z^2-1‖ = ‖z‖ * |‖z‖ - ‖z⁻¹‖| := by
      rw [norm_inv, ← abs_of_nonneg hp.le, ← abs_mul]
      simp only [abs_of_nonneg hp.le]
      rw [mul_sub,mul_inv_cancel₀ hp.ne',← sq,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs]
    rw [hh] at hg
    have hb := hg.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    rw [two_mul,exp_add,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
    rw [← exp_add,add_neg_cancel,exp_zero]
  obtain ⟨S,hS,hact⟩ := e.exists_controlled_real_pair M hm
    (hM.trans ((exp_le_exp.mpr h₃).trans he)) (hu.trans he) (hv.trans he) hd
  have hc : 192 * exp (2*W^500)^8 ≤ exp (21*W^500) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (one_le_exp_iff.mpr (by linarith only [h₁])) (by decide : 8 ≤ 10)) (by norm_num)) h₄
  exact ⟨S,fun x => ⟨(hS x).1,(hS x).2.trans (mul_le_mul_of_nonneg_right hc
    (norm_nonneg x))⟩, fun B c h x => (hact B c c⁻¹ h x).trans
      (Reciprocal.action_apply c (S x)).symm⟩

end PriceEntropy

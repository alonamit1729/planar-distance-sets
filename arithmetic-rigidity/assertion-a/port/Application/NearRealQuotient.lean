module

public import Application.PairQuotient
public import Reusable.Analysis.SkewPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Two successive real reciprocal blocks for a nearly real orbit

The strictly lower entry within each plane can be large. Reordering
the axes puts both entries in a strictly lower block. For a single
input block, the diagonal error and the upper error never add.
-/

public section
open Real EuclideanSpace PiLp
namespace PriceEntropy

local notation "V" => BlockCol ℝ
local notation "H" => PiLp 2 (fun _ : Fin 2 => V)

private theorem pair_norm {x y δ : ℝ} (hδ : 0 ≤ δ) (hx : |x| ≤ δ) (hy : |y| ≤ δ)
    (v : V) : ‖(!₂[x*v 0,y*v 1] : V)‖ ≤ δ*‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,mul_add]
  change ‖x*v 0‖^2 + ‖y*v 1‖^2 ≤ _
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Real.norm_eq_abs x,Real.norm_eq_abs y]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (sq_nonneg _))

private theorem upper_error {a b : ℝ} (x y : H) (u v : ℂ)
    (h₀ : y 0 = !₂[u.re * x 0 0 - u.im/a * x 1 0, v.re * x 0 1 - v.im/b * x 1 1])
    (h₁ : y 1 = !₂[u.im*a * x 0 0 + u.re * x 1 0, v.im*b * x 0 1 + v.re * x 1 1])
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : |u.im / a| ≤ δ) (hv : |v.im / b| ≤ δ)
    (hr : |v.re - u.re⁻¹| ≤ δ)
    (i j : Fin 2) (hij : i ≤ j) (t : V) (ht : x = single 2 j t) :
    ‖y i - Reciprocal.action u.re (x i)‖ ≤ δ * ‖t‖ := by
  subst x
  have zero_le : |(0:ℝ)| ≤ δ := by rwa [abs_zero]
  have err := pair_norm hδ zero_le hr t
  have off := pair_norm hδ (show |-(u.im / a)| ≤ δ by rwa [abs_neg])
    (show |-(v.im / b)| ≤ δ by rwa [abs_neg]) t
  rw [Reciprocal.action_apply]
  fin_cases i <;> fin_cases j
  · convert err using 2
    ext k
    fin_cases k <;> simp [h₀]
    ring
  · convert off using 2
    ext k
    fin_cases k <;> simp [h₀]
  · exact False.elim (by revert hij; decide)
  · convert err using 2
    ext k
    fin_cases k <;> simp [h₁]
    ring


set_option maxHeartbeats 1500000 in
/-- One nearly real quotient becomes two ordered real reciprocal blocks.
For each column the two diagonal errors and the upper block are bounded
at the required scale. The remaining lower block can be large. -/
theorem exists_near_real_quotient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : ℝ} (hw : 10000 ≤ W)
    (e : E ≃ₗ[ℝ] ℂ × ℂ) (M : E →L[ℝ] E) {z : ℂ}
    (hM : ‖M‖ ≤ exp (2*W^400))
    (hm : ∀ x, e (M x) = (z * (e x).1, z⁻¹ * (e x).2))
    (hz : z ≠ 0) (hl : |log ‖z‖| ≤ 2071*W^3) (hg : exp (-(2*W^500)) ≤ |‖z‖-1|) :
    ∃ S : E ≃ₗ[ℝ] H,
      (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ exp (21*W^500)*‖x‖) ∧
      ∀ (B : E →L[ℝ] E) (u : ℂ) (Q : ℝ), (∀ x, e (B x) = (u * (e x).1, u⁻¹ * (e x).2)) →
        0 ≤ Q → |u.im| ≤ exp (-Q) → ‖u⁻¹ - ((u.re⁻¹:ℝ):ℂ)‖ ≤ exp (-Q/2) →
        ∀ (i j : Fin 2) (t : V),
          let x : H := single 2 j t
          ‖S (B (S.symm x)) i‖ ≤ exp (21*W^500) * ‖B‖ * ‖t‖ ∧
          (i ≤ j → ‖S (B (S.symm x)) i - Reciprocal.action u.re (x i)‖ ≤ exp (-Q/2) * ‖t‖) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pair_rates hw le_rfl
  obtain ⟨hb,hb',hd⟩ := pair_radial_bounds (by linarith only [h₁] : 0 ≤ W^500) hz
    (hl.trans h₂) hg
  have he : exp (2*W^400) ≤ exp (2*W^500) := exp_le_exp.mpr (by linarith only [h₁,h₃])
  obtain ⟨S,a,b,_,_,hS,hact⟩ := e.exists_skew_pair M hm (hM.trans he) hb hb' hd
  have hc : 192 * exp (2*W^500)^8 ≤ exp (21*W^500) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (one_le_exp_iff.mpr (by linarith only [h₁])) (by decide : 8 ≤ 10)) (by norm_num)) h₄
  have hs (x) : ‖S x‖ ≤ exp (21*W^500)*‖x‖ := (hS x).2.trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg x))
  refine ⟨S,fun x => ⟨(hS x).1,hs x⟩,?_⟩
  intro B u Q hB hQ hi hr i j t x
  have hy : S (S.symm x) = x := S.apply_symm_apply x
  constructor
  · apply (PiLp.norm_apply_le _ _).trans
    apply (hs _).trans
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (exp_pos _).le
    apply (hS _).1.trans
    rw [hy]
    unfold x; rw [PiLp.norm_single]
  · intro hij
    obtain ⟨_,_,hu,hv,hxy⟩ := hact B u u⁻¹ hB
    have hr' := (Complex.abs_re_le_norm _).trans hr
    have hi' := (Complex.abs_im_le_norm _).trans hr
    rw [Complex.sub_re, Complex.ofReal_re] at hr'
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi'
    have hh := hxy (S.symm x)
    rw [hy] at hh
    exact upper_error x _ u u⁻¹ hh.1 hh.2 (exp_pos _).le
      (hu.trans (hi.trans (exp_le_exp.mpr (by linarith)))) (hv.trans hi') hr' i j hij t rfl

end PriceEntropy

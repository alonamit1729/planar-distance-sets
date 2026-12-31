module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Small diameter under a functional on a complex product

Split according to the coefficient of the last coordinate. A large
coefficient gives an affine approximation for that coordinate. Otherwise
the restriction to the first factor can be normalized with bounded loss.
-/

public section
namespace Finset

/-- Suppose a unit functional on the product has diameter at most `d`
on a nonempty sample, whose last coordinate has norm at most `b`.
Either some unit functional on the first factor takes values in a disk
of radius `r`, or the last coordinate admits an affine approximation on
the whole sample with error at most `d / a`. -/
theorem exists_disk_or_affine_of_prod_diameter {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Finset Y) (v : Y → E) (w : Y → ℂ)
    {d a b r : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (ha' : a ≤ 1/2) (hb : 0 ≤ b)
    (hsmall : 2*(d+a*(2*b)) ≤ r) (hw : ∀ x ∈ S, ‖w x‖ ≤ b) (hS : S.Nonempty)
    (g : (E × ℂ) →L[ℂ] ℂ) (hg : ‖g‖ = 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖g (v x,w x) - g (v y,w y)‖ ≤ d) :
    (∃ (f : E →L[ℂ] ℂ) (c : ℂ), ‖f‖ = 1 ∧ ∀ x ∈ S, ‖f (v x)-c‖ ≤ r) ∨
      (∃ (f : E →L[ℂ] ℂ) (c : ℂ), ∀ x ∈ S, ‖w x-(f (v x)+c)‖ ≤ d/a) := by
  let F := g.comp (ContinuousLinearMap.inl ℂ E ℂ)
  let u := g (0,1)
  have split (z : E) (t : ℂ) : g (z,t) = F z + u*t := by
    have he : (z,t) = (z,(0:ℂ)) + t • ((0:E),(1:ℂ)) := by ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul, mul_comm t]
    rfl
  obtain ⟨y,hy⟩ := hS
  by_cases hu : a ≤ ‖u‖
  · right
    have hu' := norm_pos_iff.mp (ha.trans_le hu)
    refine ⟨(-u⁻¹) • F, u⁻¹ * g (v y,w y), ?_⟩
    intro x hx
    have he : w x - (((-u⁻¹) • F) (v x) + u⁻¹ * g (v y,w y)) =
        u⁻¹ * (g (v x,w x) - g (v y,w y)) := by
      rw [smul_apply, smul_eq_mul, neg_mul, sub_add_eq_sub_sub,
        sub_neg_eq_add, split (v x), mul_sub, mul_add, inv_mul_cancel_left₀ hu', add_comm]
    rw [he, norm_mul, norm_inv, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (h x hx y hy) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hd ha hu)
  left
  have hu' := le_of_not_ge hu
  have hsum : ‖g‖ ≤ ‖F‖ + ‖u‖ := by
    refine g.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun z => ?_
    rw [show g z = F z.1 + u*z.2 from split z.1 z.2, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((F.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _)
  have hF : 1/2 ≤ ‖F‖ := by linarith only [hu',ha',hsum,hg]
  have hp : 0 < ‖F‖ := by linarith only [hF]
  have hr : 0 ≤ r := le_trans (mul_nonneg zero_le_two
    (add_nonneg hd (mul_nonneg ha.le (mul_nonneg zero_le_two hb)))) hsmall
  let f := (‖F‖:ℂ)⁻¹ • F
  refine ⟨f, f (v y), ?_, ?_⟩
  · unfold f
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  intro x hx
  have he : F (v x) - F (v y) = g (v x,w x) - g (v y,w y) - u*(w x-w y) := by
    rw [split, split, add_sub_add_comm, mul_sub, add_sub_cancel_right]
  have hw' : ‖u*(w x-w y)‖ ≤ a*(2*b) := by
    rw [norm_mul, two_mul]
    exact mul_le_mul hu' (norm_sub_le_of_le (hw x hx) (hw y hy)) (norm_nonneg _) ha.le
  unfold f
  rw [smul_apply, smul_apply, ← smul_sub,
    norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, he]
  exact (norm_sub_le_of_le (h x hx y hy) hw').trans
    ((show d+a*(2*b) ≤ 1/2*r by linarith only [hsmall]).trans
      (mul_le_mul_of_nonneg_right hF hr))

end Finset

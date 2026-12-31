module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Separating two pairs of eigenspaces with a bounded operator
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An operator separating two pairs of eigenspaces with a bound involving
only cross separations. No gap within a pair is required. When the four
eigenspaces span, this is the projection onto the sum of the first pair
along the sum of the second pair.

The numerator is the product of q(X) = (X−c)(X−d) and the affine
function q(b) − (a+b−c−d)(X−a), which exchanges q(a) and q(b)
when evaluated on a and b. This avoids any division by a−b or c−d. -/
theorem exists_separating_operator_two_pairs (f : E →L[𝕜] E) {a b c d : 𝕜}
    {B g : ℝ} (hf : ‖f‖ ≤ B) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B)
    (hg : 0 < g) (hac : g ≤ ‖a - c‖) (had : g ≤ ‖a - d‖)
    (hbc : g ≤ ‖b - c‖) (hbd : g ≤ ‖b - d‖) :
    ∃ P : E →L[𝕜] E, ‖P‖ ≤ 48 * B ^ 4 / g ^ 4 ∧
      (∀ x, f x = a • x ∨ f x = b • x → P x = x) ∧
      (∀ x, f x = c • x ∨ f x = d • x → P x = 0) := by
  let I := ContinuousLinearMap.id 𝕜 E
  let F (s : 𝕜) := f - s • I
  let u := (a - c) + (b - d)
  let q (s : 𝕜) := (s - c) * (s - d)
  let D := q a * q b
  let L := q b • I - u • F a
  let P := D⁻¹ • (L.comp ((F c).comp (F d)))
  have hB := (norm_nonneg _).trans hf
  have hI : ‖I‖ ≤ 1 := norm_id_le
  have hF (s : 𝕜) (hs : ‖s‖ ≤ B) : ‖F s‖ ≤ 2 * B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    linarith only [hf,hs,mul_le_of_le_one_right (norm_nonneg s) hI]
  have hu : ‖u‖ ≤ 4 * B := by
    apply (norm_add_le _ _).trans
    linarith only [norm_sub_le a c,norm_sub_le b d,ha,hb,hc,hd]
  have hq : ‖q b‖ ≤ (2*B) * (2*B) := by
    dsimp only [q]
    rw [norm_mul]
    exact mul_le_mul (by linarith only [norm_sub_le b c,hb,hc])
      (by linarith only [norm_sub_le b d,hb,hd]) (norm_nonneg _) (by positivity)
  have hD : g ^ 4 ≤ ‖D‖ := by
    dsimp only [D,q]
    rw [norm_mul,norm_mul,norm_mul,show g ^ 4 = g * g * (g * g) by ring]
    gcongr
  have hD₀ := norm_pos_iff.mp ((pow_pos hg _).trans_le hD)
  have hL : ‖L‖ ≤ 12 * B ^ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul]
    linarith only [hq,mul_le_of_le_one_right (norm_nonneg (q b)) hI,
      mul_le_mul hu (hF a ha) (norm_nonneg _) (by positivity)]
  have he (s : 𝕜) (x : E) (hx : f x = s • x) :
      P x = (D⁻¹ * ((q b - u * (s - a)) * q s)) • x := by
    have h (t : 𝕜) : F t x = (s - t) • x := by
      simp [F,I,hx,sub_smul]
    have hh : L x = (q b - u * (s - a)) • x := by
      simp only [L,sub_apply,smul_apply,h,sub_smul,mul_smul]
      rfl
    simp only [P,smul_apply,comp_apply,h,map_smul,hh,←mul_smul]
    congr 1
    dsimp only [q]
    ring
  refine ⟨P,?_,?_,?_⟩
  · dsimp only [P]
    rw [norm_smul,norm_inv,inv_mul_eq_div]
    apply div_le_div₀ (by positivity) _ (pow_pos hg 4) hD
    apply (opNorm_comp_le _ _).trans
    apply (mul_le_mul hL ((opNorm_comp_le _ _).trans
      (mul_le_mul (hF c hc) (hF d hd) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  · intro x hx
    rcases hx with h|h
    · rw [he a x h,show (q b - u * (a - a)) * q a = D by dsimp [D]; ring,
        inv_mul_cancel₀ hD₀,one_smul]
    · rw [he b x h,show (q b - u * (b - a)) * q b = D by dsimp [D,u,q]; ring,
        inv_mul_cancel₀ hD₀,one_smul]
  · intro x hx
    rcases hx with h|h
    · rw [he c x h]; simp [q]
    · rw [he d x h]; simp [q]

end ContinuousLinearMap


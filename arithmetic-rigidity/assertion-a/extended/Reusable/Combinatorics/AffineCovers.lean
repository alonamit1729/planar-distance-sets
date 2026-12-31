module

public import Reusable.Analysis.BallCenters
public import Reusable.Combinatorics.MatchedCover
public import Reusable.Combinatorics.DifferenceCover
public import Reusable.Combinatorics.ThickDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two rich affine maps give simultaneous covers of a thickened difference set
-/

public section

open scoped Pointwise
namespace Finset

/-- Two possibly unrelated sets of source points admit approximate
affine matches in X. Assume that the difference of the linear parts
is a contraction. Cover the double sum of the thickened differences
and their image under that contraction, controlling both costs.
Repeated target values are allowed. -/
theorem exists_thickDifference_covers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (X Y Z : Finset E)
    (M L : E →ₗ[ℝ] E) (b c : E) {K J ε ρ : ℝ}
    (hY : Y.Nonempty) (hZ : Z.Nonempty) (hy : Y ⊆ X) (hz : Z ⊆ X)
    (hK : ((X-X).card : ℝ) ≤ K * X.card)
    (hJ : (X.card : ℝ) ≤ J * Y.card) (hJ' : (X.card : ℝ) ≤ J * Z.card)
    (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hm : ∀ y ∈ Y, ∃ x ∈ X, ‖M y + b - x‖ ≤ ε)
    (hl : ∀ z ∈ Z, ∃ x ∈ X, ‖L z + c - x‖ ≤ ε)
    (hd : ∀ v, ‖(M-L) v‖ ≤ ‖v‖) :
    let C := X.thickDifference ρ
    ∃ A B : Finset E, (∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C) ∧
      (∀ x ∈ C, ∃ b ∈ B, (M-L) x - b ∈ C) ∧
      ((A.card ^ 2 * B.card : ℕ) : ℝ) ≤
        (K * J)^4 * (K^9 * (1 + 4 * (2 * ρ + 8 * ε) / ρ) ^ Module.finrank ℝ E)^3 := by
  intro C
  obtain ⟨F,hF,hf⟩ := exists_approx_image_cover X Y M b hY hy hK hJ hm
  obtain ⟨G,hG,hg⟩ := exists_approx_image_cover X Z L c hZ hz hK hJ' hl
  obtain ⟨U,hU,hu⟩ := exists_cover_iterated_difference X (hY.mono hy) hK 4
  obtain ⟨W,hW,hw⟩ := Metric.exists_closedBall_centers (E := E)
    (by positivity : 0 ≤ 2 * ρ + 8 * ε) hρ
  obtain ⟨ha,hb⟩ := covers_thickDifference X F G U W M L (hY.mono hy) hρ.le hε hf hg hd hu hw
  let A := U + W
  let P := (F-F)-(G-G)
  refine ⟨A,P+A,ha,hb,?_⟩
  have hP : (P.card : ℝ) ≤ (K * J)^4 := by
    refine (Nat.cast_le.mpr (card_sub_le.trans (Nat.mul_le_mul card_sub_le card_sub_le))).trans ?_
    push_cast
    have hr := (Nat.cast_nonneg _).trans hF
    refine (mul_le_mul (mul_self_le_mul_self (by positivity) hF)
      (mul_self_le_mul_self (by positivity) hG) (by positivity) (by positivity)).trans_eq ?_
    ring
  have hA : (A.card : ℝ) ≤ K ^ 9 * (1 + 4 * (2 * ρ + 8 * ε) / ρ) ^ Module.finrank ℝ E := by
    refine (Nat.cast_le.mpr card_add_le).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hU hW (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)
  refine (Nat.cast_le.mpr (Nat.mul_le_mul_left _ card_add_le)).trans ?_
  push_cast
  rw [show (A.card : ℝ)^2 * (P.card * (A.card : ℝ)) = P.card * (A.card : ℝ)^3 by ring]
  exact mul_le_mul hP (pow_le_pow_left₀ (Nat.cast_nonneg _) hA _) (by positivity) (by positivity)

end Finset

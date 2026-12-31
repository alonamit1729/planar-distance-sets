module

public import Application.BoxScalar
public import Application.TangentFrame
import Mathlib.Tactic.Linarith

/-!
# The simultaneous point and comparison maps for the archimedean boxes

The real and complex factors need not have a common field. Restricting the
extended family back to its finite word preserves the total dimension,
the point separation in each block and one translation per comparison.
-/

public section

open Real Finset
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

/-- Assemble a finite word of real and complex point blocks into the auxiliary
space, controlling dimension and radius and retaining all affine matches. -/
theorem box_word_estimates {r : ℕ} [NeZero r] {Y γ : Type} {q : ℝ}
    (hq : 4 ≤ q) (hr : (r : ℝ) ≤ q) (f : Fin r → Bool) :
    letI : ∀ b, RCLike (boxScalar b) := boxRCLike
    ∀ (p : ∀ i, PointBlock (boxScalar (f i)) Y γ q)
    (t : ∀ i, γ → BlockCol (boxScalar (f i))),
    (∀ i y, ‖(p i).point y‖ ≤ 2) →
    let K := fun n => boxScalar (f (blockIndex r n))
    let P := fun n => p (blockIndex r n)
    Module.finrank ℝ (TangentSum K r) = ∑ i, Module.finrank ℝ (BlockCol (boxScalar (f i))) ∧
    (∀ y, ‖pointPrefix P r y‖ ≤ exp (q^12)) ∧
    (∀ i y z, ‖(p i).point y - (p i).point z‖ ≤ ‖pointPrefix P r y - pointPrefix P r z‖) ∧
    ∃ b : γ → TangentSum K r, ∀ j y z,
      (∀ i, (p i).point z = (p i).comparisonMap j ((p i).point y) + t i j) →
      pointPrefix P r z = comparisonSlope P r j (pointPrefix P r y) + b j := by
  intro p t hp K P
  let : ∀ b, RCLike (boxScalar b) := boxRCLike
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(WithLp.linearEquiv 2 ℝ (∀ i : Fin r, BlockCol (K i.val))).finrank_eq,
      Module.finrank_pi_fintype]
    refine sum_congr rfl fun i _ => ?_
    exact congrArg (fun a : Fin r => Module.finrank ℝ (BlockCol (boxScalar (f a))))
      (blockIndex_val i)
  · intro y
    have he : q ≤ exp (q^12) :=
      (le_self_pow₀ (by linarith : 1 ≤ q) (by decide : 12 ≠ 0)).trans
        (by linarith only [add_one_le_exp (q^12)])
    apply (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin r, (2:ℝ)^2 := sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hp (blockIndex r i.val) y) 2
      _ = (r : ℝ) * 4 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ exp (q^12)^2 := by
        rw [sq]
        exact mul_le_mul (hr.trans he) (hq.trans he) (by norm_num) (exp_pos _).le
  · intro i y z
    have h := PiLp.norm_apply_le (pointPrefix P r y - pointPrefix P r z) i
    change ‖(p (blockIndex r i.val)).point y - (p (blockIndex r i.val)).point z‖ ≤ _ at h
    rw [blockIndex_val] at h
    exact h
  · refine ⟨fun j => WithLp.toLp 2 fun i => t (blockIndex r i.val) j, ?_⟩
    intro j y z h
    exact PiLp.ext fun i => h (blockIndex r i.val)

end PriceEntropy

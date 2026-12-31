module

public import Application.NormalTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# From the triangular structure in (8.2) to the predictors in (4.1)
-/

@[expose] public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ} {Y γ : Type}
    {L : ℕ} (p : ∀ n, PointBlock (K n) Y γ Q)

/-- Construct the normal predictor from a strictly lower block operator.
No bound on the translation or on the size of the past vector is needed.
An arbitrary error operator contributes at most its norm times the full
source norm. The first block automatically has a zero slope. -/
theorem exists_lower_predictor (i : Fin L) (j : γ)
    (N E : TangentSum K L →L[ℝ] TangentSum K L) (b : TangentSum K L)
    (hN : ∀ h : Fin L, i ≤ h → ∀ v, N (PiLp.single 2 h v) i = 0) :
    ∃ (c : BlockCol (K i.val)) (A : Past K i.val →L[ℝ] BlockCol (K i.val)),
      ‖A‖ ≤ ‖N‖ ∧ ∀ a : Y × Y,
        pointPrefix p L a.2 =
          (comparisonSlope p L j + N + E) (pointPrefix p L a.1) + b →
        ‖offset ((p i.val).u j) ((p i.val).pair a) -
          (c + A (pairPrefix p i.val a))‖ ≤ ‖E‖ * ‖pointPrefix p L a.1‖ := by
  let R := (PiLp.proj 2 (𝕜 := ℝ) (fun h : Fin L => BlockCol (K h.val)) i).comp N
  have hr : ‖R‖ ≤ ‖N‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N)
    fun x => (PiLp.norm_apply_le (N x) i).trans (N.le_opNorm x)
  obtain ⟨U,hU,hu⟩ := PiLp.exists_factor_prefix (E := fun n => BlockCol (K n)) i.isLt.le
    R (fun h hh => hN h hh)
  let D := (p i.val).normalTarget j
  let A := D.comp (U.comp (pastSource p i.val))
  refine ⟨D (b i), A, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact ((p i.val).normalTarget_contract j _).trans
      ((U.le_opNorm (pastSource p i.val x)).trans
        (mul_le_mul (hU.trans hr) (pastSource_contract p i.val x)
          (norm_nonneg _) (norm_nonneg _)))
  intro a ha
  let x := pointPrefix p L a.1
  have hx : (p i.val).point a.2 = (p i.val).comparisonMap j ((p i.val).point a.1) +
      N x i + E x i + b i := congrArg (fun v : TangentSum K L => v i) ha
  have hA : A (pairPrefix p i.val a) = D (N x i) := by
    change D (U (pastSource p i.val (pairPrefix p i.val a))) = _
    rw [pastSource_pair]
    exact congrArg D (hu x)
  rw [(p i.val).offset_pair j a,hA,hx]
  have hc : (p i.val).comparisonMap j ((p i.val).point a.1) +
      N x i + E x i + b i - (p i.val).comparisonMap j ((p i.val).point a.1) =
      b i + N x i + E x i := by abel
  rw [hc,map_add,map_add,add_sub_cancel_left]
  exact ((p i.val).normalTarget_contract j _).trans
    ((PiLp.norm_apply_le (E x) i).trans (E.le_opNorm x))

end PriceEntropy


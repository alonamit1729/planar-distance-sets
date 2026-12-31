module

public import Application.TangentFrame
public import Reusable.Analysis.BlockPrefix
import Mathlib.Tactic.Choose

/-!
# Normal offsets for strictly lower triangular perturbations of graphs

The predictor is an actual continuous linear map on the noisy history
space. Only the error operator acts on coordinates outside the past.
-/

@[expose] public section

open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000

namespace PointBlock

variable {k : Type} [RCLike k] {Q : ℝ} {Y γ : Type} (p : PointBlock k Y γ Q)
local notation "V" => BlockCol k
local notation "E" => WithLp 2 (BlockPair k)

/-- Normal coordinates of a change to the second endpoint only, in the
same frame as the single-block entropy calculation. -/
noncomputable def normalTarget (j : γ) : V →L[ℝ] V :=
  let i : V →ₗ[ℝ] E := {
    toFun y := toLp 2 (0,y)
    map_add' x y := by apply WithLp.ofLp_injective; simp
    map_smul' c x := by apply WithLp.ofLp_injective; simp
  }
  ((WithLp.sndL 2 ℝ V V).comp
    ((p.basis.symm.trans (sliceSplit (p.unit j))).toContinuousLinearEquiv.toContinuousLinearMap)).comp
      i.toContinuousLinearMap

theorem normalTarget_contract (j : γ) (y : V) : ‖p.normalTarget j y‖ ≤ ‖y‖ := by
  change ‖(sliceSplit (p.unit j) (p.basis.symm (toLp 2 (0,y)))).snd‖ ≤ _
  exact (WithLp.norm_snd_le V _).trans_eq (by
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,WithLp.norm_toLp_snd])

/-- The normal offset is the image of the error in the comparison
graph equation, including any affine translation. -/
theorem offset_pair (j : γ) (a : Y × Y) :
    offset (p.u j) (p.pair a) =
      p.normalTarget j (p.point a.2 - p.comparisonMap j (p.point a.1)) := by
  let y := p.basis.symm (toLp 2 (p.point a.1, p.comparisonMap j (p.point a.1)))
  have h : (sliceSplit (p.unit j) y).snd = 0 := by
    rw [sliceSplit_snd, p.offset_eq_zero_iff]
    change (p.basis y).snd = p.comparisonMap j (p.basis y).fst
    rw [show p.basis y = _ from p.basis.apply_symm_apply _]
    rfl
  have hs : toLp 2 (p.point a.1,p.point a.2) =
      (toLp 2 (p.point a.1,p.comparisonMap j (p.point a.1)) : E) +
      toLp 2 (0, p.point a.2 - p.comparisonMap j (p.point a.1)) := by
    apply WithLp.ofLp_injective
    simp
  unfold pair
  rw [← sliceSplit_snd (p.unit j),hs,map_add,map_add]
  change (sliceSplit (p.unit j) y).snd + p.normalTarget j _ = _
  rw [h,zero_add]

end PointBlock

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ} {Y γ : Type}
    {L : ℕ} (p : ∀ n, PointBlock (K n) Y γ Q)

/-- Recover the source from a paired history without increasing its norm. -/
noncomputable def pastSource (n : ℕ) : Past K n →L[ℝ] TangentSum K n :=
  (WithLp.fstL 2 ℝ (TangentSum K n) (TangentSum K n)).comp
    (pairedEndpoints p n).toContinuousLinearEquiv.toContinuousLinearMap

theorem pastSource_contract (n : ℕ) (x : Past K n) : ‖pastSource p n x‖ ≤ ‖x‖ :=
  (WithLp.norm_fst_le _ (pairedEndpoints p n x)).trans_eq ((pairedEndpoints p n).norm_map _)

theorem pastSource_pair (n : ℕ) (a : Y × Y) :
    pastSource p n (pairPrefix p n a) = pointPrefix p n a.1 := by
  change (pairedEndpoints p n (pairPrefix p n a)).fst = _
  rw [pairedEndpoints_pairPrefix]
  rfl

end PriceEntropy


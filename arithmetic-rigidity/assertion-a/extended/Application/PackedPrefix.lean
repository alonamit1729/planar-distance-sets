module

public import Application.GaussianHistory
public import Application.ProjectiveLists
import Mathlib.Tactic.Ring

/-!
# Reading an initial segment of the observed matrix history

Use Hilbert norms for the full observation, the predictors and the product test.
The test in a single coordinate still receives a pair of raw columns.
-/

@[expose] public section
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

/-- A complex or real column in a block. -/
abbrev BlockCol (K : Type) := EuclideanSpace K (Fin 2)
/-- The unbundled pair used in the slice calculation. -/
abbrev BlockPair (K : Type) := BlockCol K × BlockCol K
/-- Hilbert-space realization of an observed prefix of paired blocks. -/
abbrev Past (K : ℕ → Type) (n : ℕ) := PiLp 2 fun i : Fin n => WithLp 2 (BlockPair (K i.val))

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1800000

variable (K : ℕ → Type) [∀ n, RCLike (K n)]

/-- Assemble a finite sequence of pairs, with the sum-of-squares norm. -/
noncomputable def packBlocks (n : ℕ) : (∀ i : Fin n, BlockPair (K i.val)) ≃ᵐ Past K n :=
  piProdL2 (fun i : Fin n => BlockCol (K i.val)) (fun i : Fin n => BlockCol (K i.val))

/-- Packing the history preserves real volume. -/
theorem volume_packBlocks (n : ℕ) : MeasurePreserving (packBlocks K n) volume volume :=
  volume_preserving_piProdL2 (fun i : Fin n => BlockCol (K i.val))
    (fun i : Fin n => BlockCol (K i.val))

/-- Past observation and current pair at a fixed index of the full observation. -/
noncomputable def readBlock {L : ℕ} (n : Fin L) (x : Past K L) :
    Past K n.val × BlockPair (K n.val) :=
  (packBlocks K n.val (fun b => (packBlocks K L).symm x ⟨b.val,b.isLt.trans n.isLt⟩),
    (packBlocks K L).symm x n)

/-- The response uses only a measurable prefix of the full observation. -/
theorem measurable_readBlock {L : ℕ} (n : Fin L) : Measurable (readBlock K n) := by
  exact ((packBlocks K n.val).measurable.comp (Measurable.of_eval fun i : Fin n.val =>
    (measurable_pi_apply (⟨i.val,i.isLt.trans n.isLt⟩ : Fin L)).comp (packBlocks K L).symm.measurable)).prodMk
      ((measurable_pi_apply n).comp (packBlocks K L).symm.measurable)

/-- Sum of the noise entropy allowances in the convention of (4.10). -/
theorem past_noise_entropy (L : ℕ) (σ : ℝ) :
    (∑ n ∈ range L, (Module.finrank ℝ (BlockCol (K n)) : ℝ) / 2 *
        (log (2 * π) + 2 * log σ + 1)) =
      (Module.finrank ℝ (Past K L) : ℝ) / 4 * (log (2 * π) + 2 * log σ + 1) := by
  have hd : Module.finrank ℝ (Past K L) = ∑ i : Fin L, (Module.finrank ℝ (BlockCol (K i.val))
      + Module.finrank ℝ (BlockCol (K i.val))) := by
    rw [(WithLp.linearEquiv 2 ℝ (∀ i : Fin L, WithLp 2 (BlockPair (K i.val)))).finrank_eq,
      Module.finrank_pi_fintype]
    exact sum_congr rfl fun i _ =>
      (WithLp.linearEquiv 2 ℝ (BlockPair (K i.val))).finrank_eq.trans (Module.finrank_prod ..)
  rw [hd, Finset.sum_range, Nat.cast_sum, sum_div, sum_mul]
  exact sum_congr rfl fun i _ => by push_cast; ring

section Regularity
variable {k : Type} [RCLike k]

/-- For a single test its support, height and Lipschitz bounds can all
be taken below exp Q after packing and for all sufficiently large Q. -/
theorem SmoothSliceTest.packed_bounds {w : BlockPair k → ℝ} (h : SmoothSliceTest w) :
    ∀ᶠ Q : ℝ in atTop,
      (∀ z : WithLp 2 (BlockPair k), w z.ofLp ≤ exp Q) ∧
      (∀ z : WithLp 2 (BlockPair k), w z.ofLp ≠ 0 → ‖z‖ ≤ exp Q) ∧
      (∀ z z' : WithLp 2 (BlockPair k), |w z.ofLp - w z'.ofLp| ≤ exp Q * ‖z-z'‖) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (BlockCol k) (BlockCol k)
  obtain ⟨U,hU⟩ := h.compact.exists_bound_of_continuous h.cont
  obtain ⟨R,hR⟩ := (h.compact.comp_homeomorph e.toHomeomorph).isCompact.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := h.regularity.1
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop U),
    tendsto_exp_atTop.eventually (eventually_ge_atTop R),
    tendsto_exp_atTop.eventually (eventually_ge_atTop ((M * ‖e.toContinuousLinearMap‖₊ : NNReal) : ℝ))]
    with Q hu hr hm
  refine ⟨fun z => (le_abs_self _).trans ((hU z.ofLp).trans hu),fun z hz => ?_,fun z z' => ?_⟩
  · exact (hR z (subset_closure (show z ∈ Function.support (w ∘ e) from hz))).trans hr
  · exact ((hM.comp e.toContinuousLinearMap.lipschitzWith).norm_sub_le z z').trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
end Regularity

end PriceEntropy

module

public import Application.SingleBlockStrict
public import Application.UniformWeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform strict gap for single blocks

A single positive gap for the signed deficit plus one additional endpoint
cost allows integration directly even when the conditioning space varies.
-/

public section

open Filter Topology

namespace PriceEntropy.BlockLaw

universe u

variable {K : Type*} [RCLike K]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}

/-- Uniform strict form of (3.1). The constants depend only on the field
and list family. They are independent of all block laws, reference
densities, label cardinalities and endpoint maps. -/
theorem uniform_strict_gap (hw : SliceLists W) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ j ≥ N,
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] (P : BlockLaw K ι),
        (N : ℝ) ≤ P.D → P.M - P.D ≤ -(N : ℝ) →
        δ ≤ P.deficit (W j) + P.endpointCost := by
  by_contra! h
  have bad (n : ℕ) := h n (1 / (n + 1 : ℝ)) (by positivity)
  choose j hj ι fint non P hbad using bad
  let : ∀ n, Fintype (ι n) := fint
  let : ∀ n, Nonempty (ι n) := non
  have ht : NearEquality P W j atTop := by
    refine ⟨hw, tendsto_atTop_mono hj tendsto_id, ?_, ?_, ?_⟩
    · exact tendsto_atTop_mono (fun n => (hbad n).1) tendsto_natCast_atTop_atTop
    · exact tendsto_atBot_mono (fun n => (hbad n).2.1) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    · intro r hr
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hr)] with n hn
      exact (le_add_of_nonneg_right (P n).endpointCost_nonneg).trans
        ((hbad n).2.2.le.trans hn.le)
  apply ht.not_tendsto_endpointCost
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_deficit_lower hw hp
  filter_upwards [eventually_ge_atTop N, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hp)] with n hn he
  have hnm : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hlo := hN _ (hn.trans (hj n)) (P n) (hnm.trans (hbad n).1)
    ((hbad n).2.1.trans (neg_le_neg hnm))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (P n).endpointCost_nonneg]
  change (1:ℝ) / (n + 1 : ℝ) < ε/2 at he
  linarith only [hlo, (hbad n).2.2, he]

end PriceEntropy.BlockLaw

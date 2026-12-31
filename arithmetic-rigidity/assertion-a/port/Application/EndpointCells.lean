module

public import Application.PlanarComparison
public import Reusable.InformationTheory.CellEntropy

/-!
# Endpoint cell entropy for planar comparisons

Pass from (2.5) to the grid entropy input in Sections 8 and 29. The cell
mass hypothesis concerns a single uniform point of the ambient finite set.
The comparison law need not have uniform marginals, and the cells may
be empty. The external geometric input remains the spatial incidence bound.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι] {z : X → ℂ}

local notation "Pairs" => ((X × X) × (X × X))

/-- Cell entropy for the pair `(x,x')` in the first ordered match of a
middle-range comparison. The cell type need not be finite. The loss is the
same explicit ambient entropy deficit as for the original point pair. -/
theorem planar_endpoint_cell_entropy {s : Finset Pairs} {K C A pmax : ℝ} {P : ↥s → ℝ}
    (hz : Function.Injective z) (hn : (2 : ℝ) ≤ Fintype.card X)
    (hc : ∀ q ∈ s, IsComparison z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ Fintype.card X / K)
    (hSS : SpatialBound C)
    (hp : ∀ i, 0 ≤ P i) (hp₁ : ∑ i, P i = 1)
    (hsq : ∑ i, P i ^ 2 ≤ exp A / ((Fintype.card X : ℝ) ^ 3 * log (2 * (Fintype.card X : ℝ))))
    (ha : 1 ≤ A) (hA : A ≤ log K / 6)
    (hL : 12 * log (2 * log (2 * (Fintype.card X : ℝ))) ≤ log K)
    (cell : X → ι)
    (hmax : ∀ c, ((univ.filter fun x => cell x = c).card : ℝ) / Fintype.card X ≤ pmax) :
    let D := (8 * C) ^ 2
    (-2) * log pmax - (4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)) * A ≤
      finsetLabelEntropy univ P (fun i => (cell i.val.1.1,cell i.val.1.2)) := by
  have h := planar_comparison_entropy hz hn hc hK hC hr hSS univ (by simp)
    hp hp₁ hsq ha hA hL
  exact (sub_le_sub_left h.2.2.2.2.2.2.2 _).trans
    (neg_two_mul_log_sub_kl_le_finsetLabelEntropy_pair (fun i : ↥s => i.val.1)
      cell (fun i _ => hp i) hp₁ hmax)

end PriceEntropy

/-
The statements that the Lean development takes as inputs. Each is a `Prop`; the three
theorems at the end of the file assert them with `sorry`, tagged by where the proof is:

* `GOEL`  : Theorem 6.1 of D. Goel, Hexagon 2612.04101v1 (rests on Price's manuscript,
            Hexagon 2612.03581v1; to be replaced by the formalization of Price/Goel).
* `PAPER` : proved in the paper (Parts I to IV), not formalized here.
-/
import ArithmeticRigidity.Defs

namespace ArithmeticRigidity

/-- Hypothesis 3.x (`qr:hyp:G`) of the paper: Theorem 6.1 of Goel, with the finite list of
fields of his Theorem 4.10. -/
def GoelHypothesis : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ 𝒦 : Set CField, 𝒦.Finite ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₂ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₂ ≤ P.card → FewDistances C P →
        ∃ K ∈ 𝒦, ∃ a b : ℂ, a ≠ 0 ∧ ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
          ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ)))

/-- Theorem A of the paper (dense subsets of boxes), in the case of the ideal `𝒪_K` and
equal radii, for a function `κ` of the field: every subset of density at least `δ` of a
box of integers has at least `(1 - τ) κ_K |S| / √(log |S|)` distances. -/
def DenseSubsetBound (κ : CField → ℝ) : Prop :=
  ∀ (K : CField) (δ τ : ℝ), 0 < δ → 0 < τ → ∃ n₁ : ℕ, ∀ (R : ℝ) (S : Finset ℂ), 0 < R →
    (S : Set ℂ) ⊆ intBox K.K R → n₁ ≤ S.card → δ * R ^ K.degree ≤ S.card →
      (1 - τ) * κ K * S.card / Real.sqrt (Real.log S.card) ≤ D S

/-- Theorem B of the paper (the gap), together with the numerical facts
`c_△ < c_□ < 1.066` (certified by `hexagon/anc/constants.py`). -/
def Gap (κ : CField → ℝ) : Prop :=
  (∀ K : CField, K.K = Qω → κ K = cTri) ∧
  (∀ K : CField, K.K = Qi → κ K = cSq) ∧
  (∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → 1.066 ≤ κ K) ∧
  0 < cTri ∧ cTri < cSq ∧ cSq < 1.066

/-- The lower bound for the extremal function with exactly `k` distances (paper,
Lemma `qr:lem:exactk`: truncated discs of the triangular lattice with a few added points):
for every `η > 0` and all large `k` there is a set with exactly `k` distances and at least
`(1/c_△ - η) k √(log k)` points. -/
def ExactKConstruction : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ Q : Finset ℂ, D Q = k ∧
    (1 / cTri - η) * k * Real.sqrt (Real.log k) ≤ Q.card

/-- GOEL: Theorem 6.1 of Goel's manuscript. Not proved here. -/
theorem goel_structure_theorem : GoelHypothesis := by
  sorry

/-- PAPER: Theorems A and B (Parts II to IV, and Section 4 of Part I). Not formalized. -/
theorem paper_dense_subsets_and_gap : ∃ κ : CField → ℝ, DenseSubsetBound κ ∧ Gap κ := by
  sorry

/-- PAPER: Lemma `qr:lem:exactk` of Part I. Not formalized. -/
theorem paper_exact_k_construction : ExactKConstruction := by
  sorry

end ArithmeticRigidity

/-
Arithmetic rigidity of planar sets with few distinct distances: definitions.

Paper: `arithmetic-rigidity/hexagon/arithmetic-rigidity.tex` in this repository.
This file only contains definitions; nothing here is assumed.
-/
import Mathlib

open Complex

namespace ArithmeticRigidity

/-- The set of distances `|p - q|`, `p ≠ q`, determined by a finite set of the plane `ℂ`. -/
noncomputable def distSet (P : Finset ℂ) : Finset ℝ :=
  P.offDiag.image fun pq => dist pq.1 pq.2

/-- `D P` is the number of distinct distances of `P` (paper, Section 1.1). -/
noncomputable def D (P : Finset ℂ) : ℕ := (distSet P).card

/-- `ω = e^{2πi/3}`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The triangular lattice `ℤ[ω]`. -/
def triLattice : Set ℂ := {z | ∃ a b : ℤ, z = a + b * ω}

/-- `P` is similar to a subset of the triangular lattice. Only direct similarities
`z ↦ a z + b` are needed, because `ℤ[ω]` is stable under complex conjugation. -/
def SimilarToSubsetOfTriLattice (P : Finset ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∈ P, a * z + b ∈ triLattice

/-- The Euler product `∏ (1 - p⁻²)⁻¹` over the primes `p ≡ r (mod m)`. -/
noncomputable def eulerProd (m r : ℕ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ p % m = r}, (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ))⁻¹

/-- The constant of the triangular lattice, `c_△ = (2√3/π) C₃ = 0.70449843…`
(paper, equation (1.1) and Theorem "The gap" (a)); `c_△² = 2√3 P₃ / π²`. -/
noncomputable def cTri : ℝ :=
  Real.sqrt (2 * Real.sqrt 3 / Real.pi ^ 2 * eulerProd 3 2)

/-- The constant of the square lattice, `c_□ = (4/π) b = 0.97303977…`,
`b` the Landau–Ramanujan constant; `c_□² = 8 P₄ / π²`. -/
noncomputable def cSq : ℝ :=
  Real.sqrt (8 / Real.pi ^ 2 * eulerProd 4 3)

/-- A number field inside `ℂ` that is stable under complex conjugation and not contained
in `ℝ` (the fields `K` of the paper). -/
structure CField where
  K : IntermediateField ℚ ℂ
  finite : FiniteDimensional ℚ K
  conj_mem : ∀ z ∈ K, (starRingEnd ℂ) z ∈ K
  not_real : ∃ z ∈ K, z.im ≠ 0

/-- The degree `[K : ℚ]`. -/
noncomputable def CField.degree (K : CField) : ℕ := Module.finrank ℚ K.K

/-- The box of algebraic integers of `K` all of whose conjugates have absolute value at most
`R`: the model set `M(𝒪_K, R)` with all radii equal (Goel's `B_K`). -/
def intBox (K : IntermediateField ℚ ℂ) (R : ℝ) : Set ℂ :=
  {z | ∃ h : z ∈ K, IsIntegral ℤ z ∧ ∀ σ : K →+* ℂ, ‖σ ⟨z, h⟩‖ ≤ R}

/-- The field `ℚ(ω) = ℚ(√-3)` inside `ℂ`. -/
noncomputable def Qω : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}

/-- The field `ℚ(i)` inside `ℂ`. -/
noncomputable def Qi : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Complex.I}

/-- The hypothesis `n ≥ n₀` and `D(P) ≤ c n / √(log 2n)` of the rigidity theorems. -/
def FewDistances (c : ℝ) (P : Finset ℂ) : Prop :=
  (D P : ℝ) ≤ c * P.card / Real.sqrt (Real.log (2 * P.card))

end ArithmeticRigidity

/-
The elimination estimate (19.1) of Price's manuscript (Hexagon 2612.03581v1), as a statement, and
its use over a number field `k` through the Weil restriction of Section 20.1, with and without
parameter.

"19.1. Elimination estimates. Take at most `m` affine unknowns (pad to `m` by adding variables set
to zero), `O((m + 1)⁴)` equations of degree at most four in the unknowns, and coefficients
integral in a number field `k` with log size `≤ h`, clearing integer 1. Allow polynomial
dependence of degree at most four on one parameter `T`, with the same coefficient bound. For each
unknown `y_j` there is a nonzero polynomial `F_j(T, Y)` over the integers of `k` of degree and
coefficient log size at most `e^{O(m)}`, `e^{O(m)} (1 + h)` (19.1) respectively, vanishing at
`(T, y_j)` for every isolated affine complex solution in that fiber. A specialization to the
identically zero polynomial in `Y` is permitted. There is also the version without parameters."

"Write the coordinates in the rational basis of `k` from §19.2, using separate rational variables
for each basis coefficient, with one common `T`. The resulting rational equations have `O(m′)`
variables other than `T`, `O((m′)⁴)` equations of degrees at most four, and integral coefficients
of log size `(m′)^{O(1)} h` after clearing. This follows from the basis and projection bounds and
`log(2N) ≤ h`. In each complexified fiber the embedding matrix effects an invertible change of
variables to the product of systems (20.4), one for each embedding of `k`. Indeed it takes
multiplication in the rational basis to coordinatewise multiplication. Each embedded system has
finite fibers by §19.4 and independence in (20.1). Thus all solutions in each fiber are
isolated." (Section 20.1)

"It has log size `≤ e^{O((m′)²)} h` by (19.1) for a prescribed affine product with this first
factor normalization, using the elementary root bounds as in §19.1." (Section 20)

The estimate (19.1) is a statement here, `EliminationEstimate`, not a theorem: its proof needs
Bézout's inequality, which Mathlib does not have. It is stated only for what Section 20 uses, so
it is weaker than the manuscript's: integer coefficients (Section 20 applies (19.1) to the
rational equations), equations of degree at most two in the unknowns, the parameter `T` only in
the constant terms, and vanishing asked only in fibers with finitely many complex solutions
(where every solution is isolated).

* `EliminationEstimate`: **(19.1)**, as a statement.
* `eq_zero_of_forall_embedding`: the embedding matrix `(σ(ω_β))` of a basis is invertible.
* `quadEvalσ`, `weilVec`, `weilQ`, `weilL`, `weilC`, `sum_quadEval_weil`: **the Weil
  restriction**: the rational equations, combined with the weights `σ(ω_γ)`, give the system
  through `σ` at the point `∑_β U_{i,β} σ(ω_β)`.
* `intCoord_spec`: the integer coordinates of `Δ D₀ x` in the basis, at most
  `d² discrBound(d, G) G X` (Section 19.2: "Cramer's rule in the embedding matrix").
* `finite_weil_fibre`: finite fibers of all embedded systems give finite fibers of the rational
  model.
* `exists_weil_elimination`: **(19.1) over `k`**: one polynomial `F(T, Y)` for each rational
  coordinate of the unknowns, vanishing at every solution in `k` at an integer parameter where all
  embedded systems have finite fibers, of degrees at most `exp(C(νd + 1))` and coefficients at
  most `exp(exp(C(νd + 1))(1 + log B))`, `B = weilBound d G X`.
* `exists_rat_roots_bound`: the elementary root bound and the rational root theorem for the
  specialization at one integer.
* `exists_small_solutions`: **the version without parameters**: the solutions in `k` of a system
  whose embedded systems have finite fibers number at most `elimCount C (νd) = exp(C(νd + 1)²)`,
  and one integer of size `elimBound C (νd) B` clears all of them to integers with conjugates of
  that size.
-/
import ArithmeticRigidity.AssertionB.IntegralBasis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Discriminant

open Finset Polynomial Module
open scoped Polynomial.Bivariate

namespace ArithmeticRigidity.AssertionB

/-! ### Quadratic systems and the elimination estimate (19.1) -/

section Statement

variable {ν Λ : Type*} [Fintype ν]

/-- A system of quadratic equations with integer coefficients in unknowns `z_i`, `i ∈ ν`, whose
constant terms are polynomials in a parameter `T`: equation `e` reads
`∑_{i,j} q_{e,i,j} z_i z_j + ∑_i l_{e,i} z_i + c_e(T) = 0`. This is its value at complex `t`,
`z`. -/
def quadEval (q : Λ → ν → ν → ℤ) (l : Λ → ν → ℤ) (c : Λ → ℤ[X]) (t : ℂ) (z : ν → ℂ) (e : Λ) :
    ℂ :=
  ∑ i, ∑ j, (q e i j : ℂ) * (z i * z j) + ∑ i, (l e i : ℂ) * z i +
    (c e).eval₂ (Int.castRingHom ℂ) t

end Statement

/-- **The elimination estimate (19.1) of the manuscript**, for the quadratic systems over `ℚ` that
Section 20 uses, as a statement: "Take at most `m` affine unknowns [...], `O((m + 1)⁴)`
equations of degree at most four in the unknowns, and coefficients integral in a number field
`k` with log size `≤ h`, clearing integer 1. Allow polynomial dependence of degree at most four
on one parameter `T`, with the same coefficient bound. For each unknown `y_j` there is a nonzero
polynomial `F_j(T, Y)` over the integers of `k` of degree and coefficient log size at most
`e^{O(m)}`, `e^{O(m)}(1 + h)` respectively, vanishing at `(T, y_j)` for every isolated affine
complex solution in that fiber." Here `k = ℚ`, the equations have degree at most two in the
unknowns, the parameter enters only the constant terms, and the vanishing is asked only in
fibers that are finite, all of whose points are isolated; so this is a special case of (19.1).
It is not proved in this library. -/
def EliminationEstimate : Prop :=
  ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (ν Λ : Type) [Fintype ν] [Fintype Λ] (q : Λ → ν → ν → ℤ)
    (l : Λ → ν → ℤ) (c : Λ → ℤ[X]) (h : ℝ), 0 ≤ h →
    (Fintype.card Λ : ℝ) ≤ C₀ * (Fintype.card ν + 1) ^ 4 → (∀ e, (c e).natDegree ≤ 4) →
    (∀ e i j, (|q e i j| : ℝ) ≤ Real.exp h) → (∀ e i, (|l e i| : ℝ) ≤ Real.exp h) →
    (∀ e n, (|(c e).coeff n| : ℝ) ≤ Real.exp h) →
    ∀ i₀ : ν, ∃ F : ℤ[X][Y], F ≠ 0 ∧
      (F.natDegree : ℝ) ≤ Real.exp (C * (Fintype.card ν + 1)) ∧
      (∀ n, ((F.coeff n).natDegree : ℝ) ≤ Real.exp (C * (Fintype.card ν + 1))) ∧
      (∀ n n', (|(F.coeff n).coeff n'| : ℝ) ≤
        Real.exp (Real.exp (C * (Fintype.card ν + 1)) * (1 + h))) ∧
      ∀ t : ℂ, {z : ν → ℂ | ∀ e, quadEval q l c t z e = 0}.Finite →
        ∀ z : ν → ℂ, (∀ e, quadEval q l c t z e = 0) →
          (F.map (mapRingHom (Int.castRingHom ℂ))).evalEval t (z i₀) = 0

/-! ### The embedding matrix -/

/-- **The embedding matrix of a rational basis is invertible**: if `∑_j v_j σ(ω_j) = 0` for
every embedding `σ` of the number field `k`, then `v = 0`. -/
theorem eq_zero_of_forall_embedding {k : Type*} [Field k] [NumberField k] {J : Type*} [Fintype J]
    [DecidableEq J] (ω : Basis J ℚ k) (v : J → ℂ) (h : ∀ σ : k →+* ℂ, ∑ j, v j * σ (ω j) = 0) :
    v = 0 := by
  have hcard : Fintype.card J = Fintype.card (k →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis ω]
  let e : J ≃ (k →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have hdet : (Algebra.embeddingsMatrixReindex ℚ ℂ ω e).det ≠ 0 := by
    intro h0
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ ω e
    rw [h0, zero_pow two_ne_zero] at h1
    exact Algebra.discr_not_zero_of_basis ℚ ω
      ((algebraMap ℚ ℂ).injective (h1.trans (map_zero _).symm))
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => ?_)
  have h2 := h (e j).toRingHom
  simpa [Matrix.vecMul, dotProduct, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
    using h2

/-! ### The Weil restriction of a quadratic system over a number field -/

section Weil

variable {k : Type*} [Field k] {J : Type*} [Fintype J]
variable {ν Λ : Type*} [Fintype ν]

/-- The value of a quadratic system over `k` through an embedding `σ` of `k`. -/
def quadEvalσ (σ : k →+* ℂ) (qk : Λ → ν → ν → k) (lk : Λ → ν → k) (ck : Λ → k[X]) (t : ℂ)
    (z : ν → ℂ) (e : Λ) : ℂ :=
  ∑ i, ∑ j, σ (qk e i j) * (z i * z j) + ∑ i, σ (lk e i) * z i + (ck e).eval₂ σ t

/-- The point of `ℂ^ν` with coordinates `∑_β U(i, β) σ(ω_β)`. -/
def weilVec (ω : J → k) (σ : k →+* ℂ) (U : ν × J → ℂ) (i : ν) : ℂ := ∑ β, U (i, β) * σ (ω β)

variable [CharZero k]

/-- The rational coordinates of `x` in the basis `ω`, multiplied by `D`, as integers (rounded
down; they are integers in all uses). -/
noncomputable def intCoord (ω : Basis J ℚ k) (D : ℤ) (x : k) (γ : J) : ℤ :=
  ⌊(D : ℚ) * ω.coord γ x⌋

/-- The coefficients of the rational model of a quadratic system over `k`, cleared by `D`. -/
noncomputable def weilQ (ω : Basis J ℚ k) (D : ℤ) (qk : Λ → ν → ν → k) :
    Λ × J → ν × J → ν × J → ℤ :=
  fun e a b => intCoord ω D (qk e.1 a.1 b.1 * ω a.2 * ω b.2) e.2

noncomputable def weilL (ω : Basis J ℚ k) (D : ℤ) (lk : Λ → ν → k) : Λ × J → ν × J → ℤ :=
  fun e a => intCoord ω D (lk e.1 a.1 * ω a.2) e.2

noncomputable def weilC (ω : Basis J ℚ k) (D : ℤ) (n₀ : ℕ) (ck : Λ → k[X]) : Λ × J → ℤ[X] :=
  fun e => ∑ n ∈ range (n₀ + 1), C (intCoord ω D ((ck e.1).coeff n) e.2) * X ^ n

/-- Integer coordinates recombine to `D x`. -/
theorem sum_intCoord (ω : Basis J ℚ k) {D : ℤ} {x : k}
    (hx : ∀ γ, ((intCoord ω D x γ : ℤ) : ℚ) = (D : ℚ) * ω.coord γ x) (σ : k →+* ℂ) :
    ∑ γ, (intCoord ω D x γ : ℂ) * σ (ω γ) = D * σ x := by
  have h1 : ∀ γ, (intCoord ω D x γ : ℂ) * σ (ω γ) = σ (((D : ℚ) * ω.coord γ x) • ω γ) := by
    intro γ
    rw [map_rat_smul, ← hx γ, Rat.smul_def]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun γ _ => h1 γ, ← map_sum]
  have h2 : ∑ γ, ((D : ℚ) * ω.coord γ x) • ω γ = (D : ℚ) • x := by
    rw [← ω.sum_repr x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Basis.coord_apply, ω.sum_repr, mul_smul]
  rw [h2, map_rat_smul, Rat.smul_def]
  push_cast
  rfl

omit [Fintype J] in
theorem weilC_eval₂ (ω : Basis J ℚ k) (D : ℤ) (n₀ : ℕ) (ck : Λ → k[X]) (t : ℂ) (e : Λ × J) :
    (weilC ω D n₀ ck e).eval₂ (Int.castRingHom ℂ) t =
      ∑ n ∈ range (n₀ + 1), (intCoord ω D ((ck e.1).coeff n) e.2 : ℂ) * t ^ n := by
  simp only [weilC, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [eq_intCast]

/-- **The Weil restriction (Section 20.1)**: "Write the coordinates in the rational basis of `k`
[...]. In each complexified fiber the embedding matrix effects an invertible change of variables
to the product of systems [...], one for each embedding of `k`." The equations of the rational
model, combined with the weights `σ(ω_γ)`, give `D` times the equations of the system through
`σ` at the point `∑_β U(i, β) σ(ω_β)`. -/
theorem sum_quadEval_weil (ω : Basis J ℚ k) (D : ℤ) (qk : Λ → ν → ν → k) (lk : Λ → ν → k)
    (ck : Λ → k[X]) (n₀ : ℕ) (hck : ∀ e, (ck e).natDegree < n₀ + 1)
    (hq : ∀ e i j β β' γ, ((intCoord ω D (qk e i j * ω β * ω β') γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (qk e i j * ω β * ω β'))
    (hl : ∀ e i β γ, ((intCoord ω D (lk e i * ω β) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (lk e i * ω β))
    (hc : ∀ e n γ, ((intCoord ω D ((ck e).coeff n) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ ((ck e).coeff n))
    (σ : k →+* ℂ) (t : ℂ) (U : ν × J → ℂ) (e : Λ) :
    ∑ γ, quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D n₀ ck) t U (e, γ) * σ (ω γ) =
      D * quadEvalσ σ qk lk ck t (weilVec ω σ U) e := by
  -- the quadratic part
  have hQ : ∑ γ, (∑ a, ∑ b, (weilQ ω D qk (e, γ) a b : ℂ) * (U a * U b)) * σ (ω γ) =
      D * ∑ i, ∑ j, σ (qk e i j) * (weilVec ω σ U i * weilVec ω σ U j) := by
    have h1 : ∀ a b : ν × J, ∑ γ, (weilQ ω D qk (e, γ) a b : ℂ) * σ (ω γ) =
        D * (σ (qk e a.1 b.1) * σ (ω a.2) * σ (ω b.2)) := by
      intro a b
      rw [← map_mul, ← map_mul]
      exact sum_intCoord ω (hq e a.1 b.1 a.2 b.2) σ
    calc ∑ γ, (∑ a, ∑ b, (weilQ ω D qk (e, γ) a b : ℂ) * (U a * U b)) * σ (ω γ)
        = ∑ a, ∑ b, (∑ γ, (weilQ ω D qk (e, γ) a b : ℂ) * σ (ω γ)) * (U a * U b) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun γ _ => ?_
          ring
      _ = ∑ a, ∑ b, D * (σ (qk e a.1 b.1) * σ (ω a.2) * σ (ω b.2)) * (U a * U b) := by
          simp only [h1]
      _ = D * ∑ i, ∑ j, σ (qk e i j) * (weilVec ω σ U i * weilVec ω σ U j) := by
          simp only [weilVec, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun β _ => by ring))
  -- the linear part
  have hL : ∑ γ, (∑ a, (weilL ω D lk (e, γ) a : ℂ) * U a) * σ (ω γ) =
      D * ∑ i, σ (lk e i) * weilVec ω σ U i := by
    have h1 : ∀ a : ν × J, ∑ γ, (weilL ω D lk (e, γ) a : ℂ) * σ (ω γ) =
        D * (σ (lk e a.1) * σ (ω a.2)) := by
      intro a
      rw [← map_mul]
      exact sum_intCoord ω (hl e a.1 a.2) σ
    calc ∑ γ, (∑ a, (weilL ω D lk (e, γ) a : ℂ) * U a) * σ (ω γ)
        = ∑ a, (∑ γ, (weilL ω D lk (e, γ) a : ℂ) * σ (ω γ)) * U a := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun γ _ => ?_
          ring
      _ = ∑ a, D * (σ (lk e a.1) * σ (ω a.2)) * U a := by simp only [h1]
      _ = D * ∑ i, σ (lk e i) * weilVec ω σ U i := by
          simp only [weilVec, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
          ring
  -- the constant part
  have hC : ∑ γ, (weilC ω D n₀ ck (e, γ)).eval₂ (Int.castRingHom ℂ) t * σ (ω γ) =
      D * (ck e).eval₂ σ t := by
    simp only [weilC_eval₂]
    rw [eval₂_eq_sum_range' σ (hck e), Finset.mul_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 := sum_intCoord ω (hc e n) σ
    calc ∑ γ, (intCoord ω D ((ck e).coeff n) γ : ℂ) * t ^ n * σ (ω γ)
        = (∑ γ, (intCoord ω D ((ck e).coeff n) γ : ℂ) * σ (ω γ)) * t ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ => ?_
          ring
      _ = D * (σ ((ck e).coeff n) * t ^ n) := by rw [h1]; ring
  simp only [quadEval, add_mul, Finset.sum_add_distrib]
  rw [hQ, hL, hC, quadEvalσ]
  ring


omit [Fintype J] in
theorem weilC_coeff (ω : Basis J ℚ k) (D : ℤ) (n₀ : ℕ) (ck : Λ → k[X]) (e : Λ × J) (n : ℕ) :
    (weilC ω D n₀ ck e).coeff n = if n ≤ n₀ then intCoord ω D ((ck e.1).coeff n) e.2 else 0 := by
  simp only [weilC, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (n₀ + 1)) n]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

omit [Fintype J] in
theorem natDegree_weilC_le (ω : Basis J ℚ k) (D : ℤ) (n₀ : ℕ) (ck : Λ → k[X]) (e : Λ × J) :
    (weilC ω D n₀ ck e).natDegree ≤ n₀ := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [weilC_coeff, ite_eq_right_iff]
  intro h
  exact absurd h (not_le.2 (by exact_mod_cast hn))

/-- The value of a quadratic system over `k` at a point of `k^ν`. -/
def quadEvalk (qk : Λ → ν → ν → k) (lk : Λ → ν → k) (ck : Λ → k[X]) (t : k) (z : ν → k)
    (e : Λ) : k :=
  ∑ i, ∑ j, qk e i j * (z i * z j) + ∑ i, lk e i * z i + (ck e).eval t

theorem quadEvalσ_map (σ : k →+* ℂ) (qk : Λ → ν → ν → k) (lk : Λ → ν → k) (ck : Λ → k[X])
    (t : k) (z : ν → k) (e : Λ) :
    quadEvalσ σ qk lk ck (σ t) (fun i => σ (z i)) e = σ (quadEvalk qk lk ck t z e) := by
  simp only [quadEvalσ, quadEvalk, map_add, map_sum, map_mul, eval₂_at_apply]

omit [Fintype ν] in
theorem weilVec_coord (ω : Basis J ℚ k) (σ : k →+* ℂ) (z : ν → k) :
    weilVec ω σ (fun a => ((ω.coord a.2 (z a.1) : ℚ) : ℂ)) = fun i => σ (z i) := by
  funext i
  simp only [weilVec]
  conv_rhs => rw [← ω.sum_repr (z i)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_rat_smul, Rat.smul_def, Basis.coord_apply]

theorem quadEval_weil_eq_zero [NumberField k] [DecidableEq J] (ω : Basis J ℚ k) (D : ℤ)
    (qk : Λ → ν → ν → k) (lk : Λ → ν → k)
    (ck : Λ → k[X]) (n₀ : ℕ) (hck : ∀ e, (ck e).natDegree < n₀ + 1)
    (hq : ∀ e i j β β' γ, ((intCoord ω D (qk e i j * ω β * ω β') γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (qk e i j * ω β * ω β'))
    (hl : ∀ e i β γ, ((intCoord ω D (lk e i * ω β) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (lk e i * ω β))
    (hc : ∀ e n γ, ((intCoord ω D ((ck e).coeff n) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ ((ck e).coeff n))
    (t : ℂ) (U : ν × J → ℂ)
    (hall : ∀ (σ : k →+* ℂ) e, quadEvalσ σ qk lk ck t (weilVec ω σ U) e = 0) (e' : Λ × J) :
    quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D n₀ ck) t U e' = 0 := by
  have h := eq_zero_of_forall_embedding ω
    (fun γ => quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D n₀ ck) t U (e'.1, γ))
    (fun σ => by rw [sum_quadEval_weil ω D qk lk ck n₀ hck hq hl hc σ t U e'.1, hall σ e'.1,
      mul_zero])
  exact congrFun h e'.2

theorem quadEvalσ_weil_eq_zero (ω : Basis J ℚ k) {D : ℤ} (hD : D ≠ 0)
    (qk : Λ → ν → ν → k) (lk : Λ → ν → k)
    (ck : Λ → k[X]) (n₀ : ℕ) (hck : ∀ e, (ck e).natDegree < n₀ + 1)
    (hq : ∀ e i j β β' γ, ((intCoord ω D (qk e i j * ω β * ω β') γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (qk e i j * ω β * ω β'))
    (hl : ∀ e i β γ, ((intCoord ω D (lk e i * ω β) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (lk e i * ω β))
    (hc : ∀ e n γ, ((intCoord ω D ((ck e).coeff n) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ ((ck e).coeff n))
    (t : ℂ) (U : ν × J → ℂ)
    (hU : ∀ e', quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D n₀ ck) t U e' = 0)
    (σ : k →+* ℂ) (e : Λ) : quadEvalσ σ qk lk ck t (weilVec ω σ U) e = 0 := by
  have h := sum_quadEval_weil ω D qk lk ck n₀ hck hq hl hc σ t U e
  simp only [hU, zero_mul, Finset.sum_const_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hD)

omit [Fintype ν] in
theorem weilVec_injective [NumberField k] [DecidableEq J] (ω : Basis J ℚ k) {U U' : ν × J → ℂ}
    (h : ∀ σ : k →+* ℂ, weilVec ω σ U = weilVec ω σ U') : U = U' := by
  funext a
  have h1 := eq_zero_of_forall_embedding ω (fun β => U (a.1, β) - U' (a.1, β)) (fun σ => by
    have h2 := congrFun (h σ) a.1
    simp only [weilVec] at h2
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    simpa [sub_mul] using h2)
  exact sub_eq_zero.1 (congrFun h1 a.2)

theorem finite_weil_fibre [NumberField k] [DecidableEq J] (ω : Basis J ℚ k) {D : ℤ}
    (hD : D ≠ 0) (qk : Λ → ν → ν → k) (lk : Λ → ν → k)
    (ck : Λ → k[X]) (n₀ : ℕ) (hck : ∀ e, (ck e).natDegree < n₀ + 1)
    (hq : ∀ e i j β β' γ, ((intCoord ω D (qk e i j * ω β * ω β') γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (qk e i j * ω β * ω β'))
    (hl : ∀ e i β γ, ((intCoord ω D (lk e i * ω β) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (lk e i * ω β))
    (hc : ∀ e n γ, ((intCoord ω D ((ck e).coeff n) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ ((ck e).coeff n)) (t : ℂ)
    (hfin : ∀ σ : k →+* ℂ, {z : ν → ℂ | ∀ e, quadEvalσ σ qk lk ck t z e = 0}.Finite) :
    {U : ν × J → ℂ |
      ∀ e', quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D n₀ ck) t U e' = 0}.Finite := by
  have hmaps : (fun U => fun σ : k →+* ℂ => weilVec ω σ U) ''
      {U : ν × J → ℂ | ∀ e', quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D n₀ ck) t U e' = 0} ⊆
      Set.pi Set.univ (fun σ => {z : ν → ℂ | ∀ e, quadEvalσ σ qk lk ck t z e = 0}) := by
    rintro _ ⟨U, hU, rfl⟩ σ _
    exact fun e => quadEvalσ_weil_eq_zero ω hD qk lk ck n₀ hck hq hl hc t U hU σ e
  refine Set.Finite.of_finite_image ((Set.Finite.pi fun σ => hfin σ).subset hmaps) ?_
  intro U _ U' _ h
  exact weilVec_injective ω fun σ => congrFun h σ


omit [Fintype ν] in
/-- If `D₀ x` is integral with conjugates at most `X`, then `Δ D₀ x` has integer coordinates in
the basis `ω`, of absolute value at most `d² discrBound(d, G) G X`. -/
theorem intCoord_spec [NumberField k] [DecidableEq J] (ω : Basis J ℚ k)
    (hint : ∀ j, IsIntegral ℤ (ω j)) {G : ℝ} (hG1 : 1 ≤ G) (hG : ∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G)
    {Δ : ℤ} (hΔ : (Δ : ℚ) = Algebra.discr ℚ ω) {D₀ : ℤ} {x : k} (hx : IsIntegral ℤ ((D₀ : k) * x))
    {X : ℝ} (hX : ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * x)‖ ≤ X) (γ : J) :
    ((intCoord ω (Δ * D₀) x γ : ℤ) : ℚ) = ((Δ * D₀ : ℤ) : ℚ) * ω.coord γ x ∧
      (|intCoord ω (Δ * D₀) x γ| : ℝ) ≤
        (Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G * X := by
  obtain ⟨a, ha, hab⟩ := exists_int_coords ω hint hG1 hG hΔ hx hX
  have h1 : ((Δ * D₀ : ℤ) : ℚ) * ω.coord γ x = a γ := by
    have h2 : ((Δ * D₀ : ℤ) : ℚ) • x = ∑ j, (a j : ℚ) • ω j := by
      rw [Rat.smul_def]
      simp only [Rat.smul_def]
      push_cast
      rw [mul_assoc, ha]
    have h3 := congrArg (ω.coord γ) h2
    rw [map_smul, smul_eq_mul] at h3
    rw [h3, map_sum]
    simp [Basis.coord_apply, Finsupp.single_apply]
  have h4 : intCoord ω (Δ * D₀) x γ = a γ := by
    unfold intCoord
    rw [h1, Int.floor_intCast]
  exact ⟨by rw [h4, h1], by rw [h4]; exact hab γ⟩

end Weil

/-- A rational root `y` of the coordinate polynomial at the integer `t`, read over `ℂ`. -/
theorem aeval_eq_zero_of_evalEval {F : ℤ[X][Y]} {t : ℤ} {y : ℚ}
    (h : (F.map (mapRingHom (Int.castRingHom ℂ))).evalEval (t : ℂ) (y : ℂ) = 0) :
    aeval y (F.map (evalRingHom t)) = 0 := by
  have hφ : (evalRingHom (t : ℂ)).comp (mapRingHom (Int.castRingHom ℂ)) =
      (Rat.castHom ℂ).comp ((algebraMap ℤ ℚ).comp (evalRingHom t)) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  have key : (F.map (mapRingHom (Int.castRingHom ℂ))).evalEval (t : ℂ) (y : ℂ) =
      Rat.castHom ℂ (aeval y (F.map (evalRingHom t))) := by
    rw [Polynomial.evalEval, eval_map, ← coe_evalRingHom, hom_eval₂, aeval_def, eval₂_map,
      hom_eval₂, hφ]
    simp
  rw [key] at h
  exact (map_eq_zero_iff (Rat.castHom ℂ) (Rat.castHom ℂ).injective).1 h


/-- The bound `16 C₀ (a d + 1)^4` for the number of equations of the rational model. -/
theorem card_weil_le {a d l : ℕ} {C₀ : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hl : (l : ℝ) ≤ C₀ * (a + 1) ^ 4) : ((l * d : ℕ) : ℝ) ≤ 16 * C₀ * ((a * d : ℕ) + 1) ^ 4 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC₀ : 0 ≤ C₀ := by
    by_contra h
    have h1 : C₀ * ((a : ℝ) + 1) ^ 4 < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have h1 : ((a : ℝ) + 1) ^ 4 ≤ 16 * (a : ℝ) ^ 4 := by
    have h2 : (a : ℝ) + 1 ≤ 2 * a := by linarith
    calc ((a : ℝ) + 1) ^ 4 ≤ (2 * a) ^ 4 := by gcongr
      _ = 16 * (a : ℝ) ^ 4 := by ring
  have h3 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc (d : ℝ) = d ^ 1 := (pow_one _).symm
      _ ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
  have h4 : ((a : ℝ) * d) ^ 4 ≤ ((a : ℝ) * d + 1) ^ 4 := by
    gcongr
    linarith
  push_cast
  calc (l : ℝ) * d ≤ C₀ * ((a : ℝ) + 1) ^ 4 * d := by gcongr
    _ ≤ C₀ * (16 * (a : ℝ) ^ 4) * d ^ 4 := by gcongr
    _ = 16 * C₀ * ((a : ℝ) * d) ^ 4 := by ring
    _ ≤ 16 * C₀ * ((a : ℝ) * d + 1) ^ 4 := by gcongr

/-- **Elimination over a number field (Section 20.1)**: "Write the coordinates in the rational
basis of `k` [...]. In each complexified fiber the embedding matrix effects an invertible change
of variables to the product of systems [...], one for each embedding of `k`." From the
elimination estimate over `ℚ` (`EliminationEstimate`, a special case of (19.1)): for a quadratic
system over `k` whose coefficients times `D₀` are integral with conjugates at most `X`, each
rational coordinate `(i, β)` of the unknowns has a nonzero `F(T, Y)` over `ℤ` with degrees at
most `exp(C(ν d + 1))` and coefficients at most `exp(exp(C(ν d + 1))(1 + log B))`, which vanishes at
`(t, ω-coordinate β of z_i)` for every solution `z ∈ k^ν` at an integer `t` where the systems
through all embeddings of `k` have finite complex fibers. -/
theorem exists_weil_elimination (hE : EliminationEstimate) (C₀ : ℝ) : ∃ C : ℝ,
    ∀ {k : Type} [Field k] [NumberField k] {J : Type} [Fintype J] [DecidableEq J]
    (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) → ∀ {G : ℝ}, 1 ≤ G →
    (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G) →
    ∀ {ν Λ : Type} [Fintype ν] [Fintype Λ] [Nonempty ν] (qk : Λ → ν → ν → k) (lk : Λ → ν → k)
    (ck : Λ → k[X]) (D₀ : ℤ) (X : ℝ), D₀ ≠ 0 → 1 ≤ X →
    (Fintype.card Λ : ℝ) ≤ C₀ * (Fintype.card ν + 1) ^ 4 → (∀ e, (ck e).natDegree ≤ 4) →
    (∀ e i j, IsIntegral ℤ ((D₀ : k) * qk e i j) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * qk e i j)‖ ≤ X) →
    (∀ e i, IsIntegral ℤ ((D₀ : k) * lk e i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * lk e i)‖ ≤ X) →
    (∀ e n, IsIntegral ℤ ((D₀ : k) * (ck e).coeff n) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * (ck e).coeff n)‖ ≤ X) →
    ∀ (i : ν) (β : J), ∃ F : ℤ[X][Y], F ≠ 0 ∧
      (F.natDegree : ℝ) ≤ Real.exp (C * (Fintype.card ν * Fintype.card J + 1)) ∧
      (∀ n, ((F.coeff n).natDegree : ℝ) ≤
        Real.exp (C * (Fintype.card ν * Fintype.card J + 1))) ∧
      (∀ n n', (|(F.coeff n).coeff n'| : ℝ) ≤
        Real.exp (Real.exp (C * (Fintype.card ν * Fintype.card J + 1)) *
          (1 + Real.log ((Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G *
            (X * G ^ 2))))) ∧
      ∀ t : ℤ, (∀ σ : k →+* ℂ, {z : ν → ℂ | ∀ e, quadEvalσ σ qk lk ck t z e = 0}.Finite) →
        ∀ z : ν → k, (∀ e, quadEvalk qk lk ck t z e = 0) →
          aeval (ω.coord β (z i)) (F.map (evalRingHom t)) = 0 := by
  obtain ⟨C, hC⟩ := hE (16 * C₀)
  refine ⟨C, fun {k} _ _ {J} _ _ ω hint G hG1 hG {ν Λ} _ _ _ qk lk ck D₀ X hD₀ hX1 hcard hdeg
    hq hl hc i β => ?_⟩
  obtain ⟨Δ, hΔ0, hΔ, hΔb⟩ := exists_discr_int ω hint hG
  set D : ℤ := Δ * D₀ with hD
  have hD0 : D ≠ 0 := mul_ne_zero hΔ0 hD₀
  have hX0 : 0 ≤ X := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hJ : 1 ≤ Fintype.card J := by
    have : Nonempty J := ω.index_nonempty
    exact Fintype.card_pos
  have hν : 1 ≤ Fintype.card ν := Fintype.card_pos
  set B : ℝ := (Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G * (X * G ^ 2)
    with hB
  have hdisc : 1 ≤ discrBound (Fintype.card J) G := by
    unfold discrBound
    have h1 : (1 : ℝ) ≤ (Fintype.card J).factorial := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ (Fintype.card J : ℝ) * G ^ 2 := by
      have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
      nlinarith
    calc (1 : ℝ) = 1 * 1 ^ Fintype.card J := by ring
      _ ≤ _ := by gcongr
  have hB1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (Fintype.card J : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
      nlinarith
    have h2 : (1 : ℝ) ≤ X * G ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ (Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G * (X * G ^ 2) := by
          gcongr
  set h : ℝ := Real.log B with hh
  have hexp : Real.exp h = B := Real.exp_log (by linarith)
  have hGG : X ≤ X * G ^ 2 := le_mul_of_one_le_right hX0 (by nlinarith)
  have hGG' : X * G ≤ X * G ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hG1
  -- the integer coordinates of all coefficients
  have hqc : ∀ e i j β β' γ, ((intCoord ω D (qk e i j * ω β * ω β') γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (qk e i j * ω β * ω β') ∧
      (|intCoord ω D (qk e i j * ω β * ω β') γ| : ℝ) ≤ B := by
    intro e i j β β' γ
    have heq : (D₀ : k) * (qk e i j * ω β * ω β') = (D₀ : k) * qk e i j * ω β * ω β' := by ring
    have hx : IsIntegral ℤ ((D₀ : k) * (qk e i j * ω β * ω β')) := by
      rw [heq]
      exact ((hq e i j).1.mul (hint β)).mul (hint β')
    have hXb : ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * (qk e i j * ω β * ω β'))‖ ≤ X * G ^ 2 := by
      intro σ
      rw [heq, map_mul, map_mul, norm_mul, norm_mul]
      have h1 := (hq e i j).2 σ
      have h2 := hG β σ
      have h3 := hG β' σ
      calc ‖σ ((D₀ : k) * qk e i j)‖ * ‖σ (ω β)‖ * ‖σ (ω β')‖ ≤ X * G * G := by gcongr
        _ = X * G ^ 2 := by ring
    exact intCoord_spec ω hint hG1 hG hΔ hx hXb γ
  have hlc : ∀ e i β γ, ((intCoord ω D (lk e i * ω β) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ (lk e i * ω β) ∧ (|intCoord ω D (lk e i * ω β) γ| : ℝ) ≤ B := by
    intro e i β γ
    have heq : (D₀ : k) * (lk e i * ω β) = (D₀ : k) * lk e i * ω β := by ring
    have hx : IsIntegral ℤ ((D₀ : k) * (lk e i * ω β)) := by
      rw [heq]
      exact (hl e i).1.mul (hint β)
    have hXb : ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * (lk e i * ω β))‖ ≤ X * G ^ 2 := by
      intro σ
      rw [heq, map_mul, norm_mul]
      have h1 := (hl e i).2 σ
      have h2 := hG β σ
      calc ‖σ ((D₀ : k) * lk e i)‖ * ‖σ (ω β)‖ ≤ X * G := by gcongr
        _ ≤ X * G ^ 2 := hGG'
    exact intCoord_spec ω hint hG1 hG hΔ hx hXb γ
  have hcc : ∀ e n γ, ((intCoord ω D ((ck e).coeff n) γ : ℤ) : ℚ) =
      (D : ℚ) * ω.coord γ ((ck e).coeff n) ∧
      (|intCoord ω D ((ck e).coeff n) γ| : ℝ) ≤ B := by
    intro e n γ
    exact intCoord_spec ω hint hG1 hG hΔ (hc e n).1 (fun σ => ((hc e n).2 σ).trans hGG) γ
  have hck : ∀ e, (ck e).natDegree < 4 + 1 := fun e => Nat.lt_succ_of_le (hdeg e)
  have hcard' : (Fintype.card (Λ × J) : ℝ) ≤ 16 * C₀ * (Fintype.card (ν × J) + 1) ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact card_weil_le hν hJ hcard
  obtain ⟨F, hF0, hFdeg, hFcdeg, hFc, hFvan⟩ := hC (ν × J) (Λ × J) (weilQ ω D qk) (weilL ω D lk)
    (weilC ω D 4 ck) h (Real.log_nonneg hB1) hcard' (fun e => natDegree_weilC_le ω D 4 ck e)
    (fun e a b => by rw [hexp]; exact (hqc e.1 a.1 b.1 a.2 b.2 e.2).2)
    (fun e a => by rw [hexp]; exact (hlc e.1 a.1 a.2 e.2).2)
    (fun e n => by
      rw [hexp, weilC_coeff]
      split_ifs
      · exact (hcc e.1 n e.2).2
      · simp only [abs_zero, Int.cast_zero]
        linarith)
    (i, β)
  rw [Fintype.card_prod] at hFdeg hFcdeg hFc
  push_cast at hFdeg hFcdeg hFc
  refine ⟨F, hF0, hFdeg, hFcdeg, hFc, ?_⟩
  intro t hfin z hz
  set U : ν × J → ℂ := fun a => ((ω.coord a.2 (z a.1) : ℚ) : ℂ) with hU
  have hsol : ∀ e', quadEval (weilQ ω D qk) (weilL ω D lk) (weilC ω D 4 ck) (t : ℂ) U e' = 0 := by
    refine quadEval_weil_eq_zero ω D qk lk ck 4 hck (fun e i j β β' γ => (hqc e i j β β' γ).1)
      (fun e i β γ => (hlc e i β γ).1) (fun e n γ => (hcc e n γ).1) (t : ℂ) U (fun σ e => ?_)
    rw [hU, weilVec_coord]
    have h1 := quadEvalσ_map σ qk lk ck (t : k) z e
    rw [map_intCast] at h1
    rw [h1, hz e, map_zero]
  have hfinU := finite_weil_fibre ω hD0 qk lk ck 4 hck (fun e i j β β' γ => (hqc e i j β β' γ).1)
    (fun e i β γ => (hlc e i β γ).1) (fun e n γ => (hcc e n γ).1) (t : ℂ) hfin
  exact aeval_eq_zero_of_evalEval (hFvan (t : ℂ) hfinU U hsol)


/-! ### Systems without parameter -/

/-- A nonzero integer polynomial is nonzero at one of `0, 1, …, natDegree`. -/
theorem exists_nat_eval_ne_zero {A : ℤ[X]} (hA : A ≠ 0) :
    ∃ t₀ : ℕ, t₀ ≤ A.natDegree ∧ A.eval (t₀ : ℤ) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (range (A.natDegree + 1)).image (fun n : ℕ => (n : ℤ)) ⊆ A.roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hA]
    exact h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
  have h2 := (Multiset.toFinset_card_le A.roots).trans (card_roots' A)
  omega

/-- The elementary root bound at a rational root of an integer polynomial. -/
theorem abs_rat_root_le {p : ℤ[X]} (hp : p ≠ 0) {W : ℝ} (hW : ∀ j, |(p.coeff j : ℝ)| ≤ W) {y : ℚ}
    (hy : aeval y p = 0) : |(y : ℝ)| ≤ W + 1 := by
  set P : ℝ[X] := p.map (Int.castRingHom ℝ) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hp
  have hroot : P.IsRoot (y : ℝ) := by
    have h1 : aeval ((y : ℝ)) p = ((aeval y p : ℚ) : ℝ) := by
      simpa using aeval_algebraMap_apply ℝ y p
    rw [hy, Rat.cast_zero] at h1
    rw [IsRoot.def, hP, eval_map, ← h1, aeval_def, algebraMap_int_eq]
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  have h2 := hroot.norm_lt_cauchyBound hP0
  have hlc : (1 : ℝ) ≤ ‖P.leadingCoeff‖ := by
    rw [hP, leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast, Real.norm_eq_abs,
      ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hp)
  set sp : NNReal := (range P.natDegree).sup (fun j => ‖P.coeff j‖₊) with hsp
  have h4 : (sp : ℝ) ≤ W := by
    have h5 : sp ≤ W.toNNReal := by
      refine Finset.sup_le fun j _ => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hW0, hP, coeff_map, eq_intCast,
        Real.norm_eq_abs]
      exact hW j
    have := NNReal.coe_le_coe.2 h5
    rwa [Real.coe_toNNReal _ hW0] at this
  have h3 : (cauchyBound P : ℝ) ≤ W + 1 := by
    rw [cauchyBound, ← hsp, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnNorm]
    gcongr
    calc (sp : ℝ) / ‖P.leadingCoeff‖ ≤ (sp : ℝ) / 1 := by gcongr
      _ ≤ W := by rw [div_one]; exact h4
  have h6 : ‖(y : ℝ)‖ < W + 1 := by
    have := NNReal.coe_lt_coe.2 h2
    rw [coe_nnNorm] at this
    exact this.trans_le h3
  rw [Real.norm_eq_abs] at h6
  exact h6.le

/-- A rational root of an integer polynomial, times the leading coefficient, is an integer. -/
theorem exists_int_mul_rat_root {p : ℤ[X]} (hp : p ≠ 0) {y : ℚ} (hy : aeval y p = 0) :
    ∃ n : ℤ, (n : ℚ) = (p.leadingCoeff : ℚ) * y := by
  have h1 := integralNormalization_aeval_eq_zero hy
    (fun x hx => RingHom.injective_int (algebraMap ℤ ℚ) (hx.trans (map_zero _).symm))
  obtain ⟨r, hr, -⟩ := exists_integer_of_is_root_of_monic (monic_integralNormalization hp) h1
  exact ⟨r, by simpa using hr.symm⟩


/-- The value of an integer polynomial at a natural number. -/
theorem abs_eval_nat_le {G : ℤ[X]} {H : ℝ} (hH : ∀ i, |(G.coeff i : ℝ)| ≤ H) (t : ℕ) :
    |((G.eval (t : ℤ) : ℤ) : ℝ)| ≤ (G.natDegree + 1) * H * ((t : ℝ) + 1) ^ G.natDegree := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  rw [eval_eq_sum_range]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range (G.natDegree + 1), |(G.coeff i : ℝ) * (t : ℝ) ^ i|
      ≤ ∑ _i ∈ range (G.natDegree + 1), H * ((t : ℝ) + 1) ^ G.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_pow, Nat.abs_cast]
        have hi' : i ≤ G.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have ht : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
        have h1 : (t : ℝ) ^ i ≤ ((t : ℝ) + 1) ^ G.natDegree :=
          (pow_le_pow_left₀ (Nat.cast_nonneg t) (by linarith) i).trans
            (pow_le_pow_right₀ ht hi')
        exact mul_le_mul (hH i) h1 (by positivity) hH0
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Rational roots of all specializations** (Section 19.1, "the elementary root bound"): for
`F ≠ 0` with degrees at most `E ≥ 1` and coefficients at most `exp(E(1 + h))`, the rational `y`
with `F(t, y) = 0` for all integers `t` lie in a set of at most `E` numbers, of absolute value
at most `exp(4E²(1 + h))`, and one nonzero integer `A` of the same size makes all `A y`
integers (specialize at an integer `t₀ ≤ E` where the leading coefficient does not vanish). -/
theorem exists_rat_roots_bound {F : ℤ[X][Y]} (hF : F ≠ 0) {E h : ℝ} (hE1 : 1 ≤ E) (hh : 0 ≤ h)
    (hdeg : (F.natDegree : ℝ) ≤ E) (hcdeg : ∀ n, ((F.coeff n).natDegree : ℝ) ≤ E)
    (hc : ∀ n n', (|(F.coeff n).coeff n'| : ℝ) ≤ Real.exp (E * (1 + h))) :
    ∃ (A : ℤ) (R : Finset ℚ), A ≠ 0 ∧ (|A| : ℝ) ≤ Real.exp (4 * E ^ 2 * (1 + h)) ∧
      (#R : ℝ) ≤ E ∧ ∀ y : ℚ, (∀ t : ℤ, aeval y (F.map (evalRingHom t)) = 0) →
        y ∈ R ∧ (∃ n : ℤ, (n : ℚ) = A * y) ∧ |(y : ℝ)| ≤ Real.exp (4 * E ^ 2 * (1 + h)) := by
  set A₀ := F.leadingCoeff with hA₀def
  have hA₀ : A₀ ≠ 0 := leadingCoeff_ne_zero.2 hF
  obtain ⟨t₀, ht₀, hAt⟩ := exists_nat_eval_ne_zero hA₀
  set p : ℤ[X] := F.map (evalRingHom (t₀ : ℤ)) with hp
  have hpc : ∀ n, p.coeff n = (F.coeff n).eval (t₀ : ℤ) := fun n => by
    rw [hp, coeff_map, coe_evalRingHom]
  have hplc : p.coeff F.natDegree = A₀.eval (t₀ : ℤ) := hpc _
  have hp0 : p ≠ 0 := fun h0 => hAt (by rw [← hplc, h0, coeff_zero])
  have hpdeg : p.natDegree = F.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le (hplc ▸ hAt)
  have hlc : p.leadingCoeff = A₀.eval (t₀ : ℤ) := by rw [leadingCoeff, hpdeg, hplc]
  have hE0 : 0 ≤ E := by linarith
  have hEE : E ≤ E ^ 2 := by nlinarith
  have hW : ∀ n, |(p.coeff n : ℝ)| ≤ Real.exp (3 * E ^ 2 * (1 + h)) := by
    intro n
    rw [hpc]
    have ht₀E : (t₀ : ℝ) ≤ E := (Nat.cast_le.2 ht₀).trans (hcdeg _)
    refine (abs_eval_nat_le (hc n) t₀).trans ?_
    set d := (F.coeff n).natDegree with hd
    have hdE : (d : ℝ) ≤ E := hcdeg n
    have h1 : (d : ℝ) + 1 ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
    have h2 : ((t₀ : ℝ) + 1) ^ d ≤ Real.exp (E ^ 2) := by
      calc ((t₀ : ℝ) + 1) ^ d ≤ (Real.exp E) ^ d := by
            gcongr
            linarith [Real.add_one_le_exp E]
        _ = Real.exp (d * E) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (E ^ 2) := by
            gcongr
            nlinarith
    calc ((d : ℝ) + 1) * Real.exp (E * (1 + h)) * ((t₀ : ℝ) + 1) ^ d
        ≤ Real.exp E * Real.exp (E * (1 + h)) * Real.exp (E ^ 2) := by gcongr
      _ = Real.exp (E + E * (1 + h) + E ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (3 * E ^ 2 * (1 + h)) := by
          gcongr
          nlinarith
  have h34 : Real.exp (3 * E ^ 2 * (1 + h)) + 1 ≤ Real.exp (4 * E ^ 2 * (1 + h)) := by
    have h1 : 1 ≤ Real.exp (3 * E ^ 2 * (1 + h)) := Real.one_le_exp (by positivity)
    have h2 : Real.exp (4 * E ^ 2 * (1 + h)) = Real.exp (3 * E ^ 2 * (1 + h)) *
        Real.exp (E ^ 2 * (1 + h)) := by rw [← Real.exp_add]; ring_nf
    have h3 : 2 ≤ Real.exp (E ^ 2 * (1 + h)) := by
      have : 1 ≤ E ^ 2 * (1 + h) := by nlinarith
      linarith [Real.add_one_le_exp (E ^ 2 * (1 + h))]
    rw [h2]
    nlinarith
  refine ⟨A₀.eval (t₀ : ℤ), (p.map (Int.castRingHom ℚ)).roots.toFinset, hAt, ?_, ?_, ?_⟩
  · have h1 := hW F.natDegree
    rw [hplc] at h1
    exact h1.trans (by linarith [h34])
  · have h1 := (Multiset.toFinset_card_le (p.map (Int.castRingHom ℚ)).roots).trans
      ((card_roots' _).trans (natDegree_map_le.trans hpdeg.le))
    exact (Nat.cast_le.2 h1).trans hdeg
  · intro y hy
    have hy0 : aeval y p = 0 := hy t₀
    refine ⟨?_, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots ((Polynomial.map_ne_zero_iff
        (RingHom.injective_int _)).2 hp0), IsRoot.def, eval_map, ← hy0, aeval_def,
        algebraMap_int_eq]
    · obtain ⟨n, hn⟩ := exists_int_mul_rat_root hp0 hy0
      exact ⟨n, by rw [hn, hlc]⟩
    · exact (abs_rat_root_le hp0 hW hy0).trans h34


/-- The size `d² discrBound(d, G) G X G²` of the integer coefficients of the rational model. -/
noncomputable def weilBound (d : ℕ) (G X : ℝ) : ℝ := (d : ℝ) ^ 2 * discrBound d G * G * (X * G ^ 2)

/-- The bound `exp(exp(C (N + 1)) (1 + log B))` of the elimination estimates. -/
noncomputable def elimBound (C : ℝ) (N : ℕ) (B : ℝ) : ℝ :=
  Real.exp (Real.exp (C * (N + 1)) * (1 + Real.log B))

/-- The count `exp(C (N + 1)²)` of the solutions in the version without parameters. -/
noncomputable def elimCount (C : ℝ) (N : ℕ) : ℝ := Real.exp (C * ((N : ℝ) + 1) ^ 2)

/-- The arithmetic of the count in `exists_small_solutions`. -/
theorem elim_count_arith {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    Real.exp (c * (N + 1)) ^ N ≤ elimCount (2 * c + 4) N := by
  rw [elimCount, ← Real.exp_natCast_mul, Real.exp_le_exp]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) * (c * (N + 1)) ≤ c * ((N : ℝ) + 1) ^ 2 := by
    have : (N : ℝ) * (c * (N + 1)) = c * (N * (N + 1)) := by ring
    rw [this, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hc
  have h2 : c * ((N : ℝ) + 1) ^ 2 ≤ (2 * c + 4) * ((N : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem one_le_weilBound {d : ℕ} (hd : 1 ≤ d) {G X : ℝ} (hG : 1 ≤ G) (hX : 1 ≤ X) :
    1 ≤ weilBound d G X := by
  unfold weilBound
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc : 1 ≤ discrBound d G := by
    unfold discrBound
    have h1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ (d : ℝ) * G ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 ^ d := by ring
      _ ≤ _ := by gcongr
  have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ X * G ^ 2 := by nlinarith
  calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

theorem le_weilBound {d : ℕ} (hd : 1 ≤ d) {G X : ℝ} (hG : 1 ≤ G) (hX : 1 ≤ X) :
    G ≤ weilBound d G X := by
  have h := one_le_weilBound hd hG hX
  unfold weilBound at h ⊢
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc : 0 ≤ discrBound d G := discrBound_nonneg d G
  have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * discrBound d G := by
    have h3 : 1 ≤ discrBound d G := by
      unfold discrBound
      have h4 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos _
      have h5 : (1 : ℝ) ≤ (d : ℝ) * G ^ 2 := by nlinarith
      calc (1 : ℝ) = 1 * 1 ^ d := by ring
        _ ≤ _ := by gcongr
    nlinarith
  have h2 : (1 : ℝ) ≤ X * G ^ 2 := by nlinarith
  calc G = 1 * G * 1 := by ring
    _ ≤ ((d : ℝ) ^ 2 * discrBound d G) * G * (X * G ^ 2) := by gcongr

/-- The arithmetic of the final bounds of `exists_small_solutions`. -/
theorem small_solutions_arith {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (N : ℕ) :
    Real.exp (c * (N + 1)) ^ N ≤ Real.exp (Real.exp ((2 * c + 4) * (N + 1)) * (1 + h)) ∧
    Real.exp (4 * Real.exp (c * (N + 1)) ^ 2 * (1 + h)) ^ N ≤
      Real.exp (Real.exp ((2 * c + 4) * (N + 1)) * (1 + h)) ∧
    Real.exp (N + 4 * (N + 1) * Real.exp (c * (N + 1)) ^ 2 * (1 + h) + h) ≤
      Real.exp (Real.exp ((2 * c + 4) * (N + 1)) * (1 + h)) := by
  set y : ℝ := (N : ℝ) + 1 with hy
  have hy1 : 1 ≤ y := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
  have hE2 : Real.exp (c * y) ^ 2 = Real.exp (2 * c * y) := by
    rw [← Real.exp_natCast_mul]; ring_nf
  have hF : Real.exp ((2 * c + 4) * y) = Real.exp (2 * c * y) * Real.exp (4 * y) := by
    rw [← Real.exp_add]; ring_nf
  have h4y : 5 * y ≤ Real.exp (4 * y) := by
    have h1 := Real.add_one_le_exp (2 * y)
    have h2 : Real.exp (4 * y) = Real.exp (2 * y) ^ 2 := by
      rw [← Real.exp_natCast_mul]; ring_nf
    rw [h2]
    nlinarith
  have hcy : c * y ≤ Real.exp (2 * c * y) := by
    have h1 := Real.add_one_le_exp (2 * c * y)
    nlinarith
  have hE1 : 1 ≤ Real.exp (2 * c * y) := Real.one_le_exp (by positivity)
  have hyexp : y ≤ Real.exp (4 * y) := by linarith
  have h1h : 1 ≤ 1 + h := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.exp_natCast_mul, Real.exp_le_exp, hF]
    have hN : (N : ℝ) ≤ y := by linarith
    calc (N : ℝ) * (c * y) ≤ y * (c * y) := by gcongr
      _ ≤ Real.exp (4 * y) * Real.exp (2 * c * y) := by
          rw [mul_comm y]
          exact mul_le_mul hcy hyexp (by linarith) (by positivity) |>.trans_eq (mul_comm _ _)
      _ = Real.exp (2 * c * y) * Real.exp (4 * y) * 1 := by ring
      _ ≤ _ := by gcongr
  · rw [← Real.exp_natCast_mul, Real.exp_le_exp, hF, hE2]
    have hN : 4 * (N : ℝ) ≤ Real.exp (4 * y) := by linarith
    calc (N : ℝ) * (4 * Real.exp (2 * c * y) * (1 + h))
        = (4 * N) * (Real.exp (2 * c * y) * (1 + h)) := by ring
      _ ≤ Real.exp (4 * y) * (Real.exp (2 * c * y) * (1 + h)) := by gcongr
      _ = _ := by ring
  · rw [Real.exp_le_exp, hF, hE2]
    have hN : (N : ℝ) + h ≤ y * Real.exp (2 * c * y) * (1 + h) := by
      have : (N : ℝ) + h ≤ y * (1 + h) := by nlinarith
      calc (N : ℝ) + h ≤ y * (1 + h) := this
        _ = y * 1 * (1 + h) := by ring
        _ ≤ y * Real.exp (2 * c * y) * (1 + h) := by gcongr
    calc (N : ℝ) + 4 * y * Real.exp (2 * c * y) * (1 + h) + h
        ≤ 5 * y * (Real.exp (2 * c * y) * (1 + h)) := by nlinarith
      _ ≤ Real.exp (4 * y) * (Real.exp (2 * c * y) * (1 + h)) := by gcongr
      _ = _ := by ring


section Const

variable {k : Type*} [Field k] {ν Λ : Type*} [Fintype ν]

theorem quadEvalσ_C (σ : k →+* ℂ) (qk : Λ → ν → ν → k) (lk : Λ → ν → k) (ck : Λ → k)
    (t t' : ℂ) (z : ν → ℂ) (e : Λ) :
    quadEvalσ σ qk lk (fun e => Polynomial.C (ck e)) t z e =
      quadEvalσ σ qk lk (fun e => Polynomial.C (ck e)) t' z e := by
  simp only [quadEvalσ, eval₂_C]

theorem quadEvalk_C (qk : Λ → ν → ν → k) (lk : Λ → ν → k) (ck : Λ → k) (t t' : k) (z : ν → k)
    (e : Λ) :
    quadEvalk qk lk (fun e => Polynomial.C (ck e)) t z e =
      quadEvalk qk lk (fun e => Polynomial.C (ck e)) t' z e := by
  simp only [quadEvalk, eval_C]

end Const

/-- **Systems without parameter (Sections 19.1, 19.4, 20)**: "There is also the version without
parameters." From the elimination estimate over `ℚ`, the solutions in `k^ν` of a quadratic system
over `k` whose embedded systems all have finite complex solution sets number at most
`exp(C(ν d + 1)²)` (the product of the degrees of the eliminants), and one positive integer `D` at
most `exp(exp(C(ν d + 1))(1 + log B))` makes all their coordinates integral with conjugates of
that size: `B = d² discrBound(d, G) G X G²`, where
`ω` is a basis of integral elements with conjugates at most `G` and the coefficients times `D₀`
are integral with conjugates at most `X`. -/
theorem exists_small_solutions (hE : EliminationEstimate) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k : Type} [Field k] [NumberField k] {J : Type} [Fintype J] [DecidableEq J]
    (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) → ∀ {G : ℝ}, 1 ≤ G →
    (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G) →
    ∀ {ν Λ : Type} [Fintype ν] [Fintype Λ] [Nonempty ν] [DecidableEq ν]
    (qk : Λ → ν → ν → k) (lk : Λ → ν → k) (ck : Λ → k) (D₀ : ℤ) (X : ℝ), D₀ ≠ 0 → 1 ≤ X →
    (Fintype.card Λ : ℝ) ≤ C₀ * (Fintype.card ν + 1) ^ 4 →
    (∀ e i j, IsIntegral ℤ ((D₀ : k) * qk e i j) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * qk e i j)‖ ≤ X) →
    (∀ e i, IsIntegral ℤ ((D₀ : k) * lk e i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * lk e i)‖ ≤ X) →
    (∀ e, IsIntegral ℤ ((D₀ : k) * ck e) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * ck e)‖ ≤ X) →
    (∀ σ : k →+* ℂ,
      {z : ν → ℂ | ∀ e, quadEvalσ σ qk lk (fun e => Polynomial.C (ck e)) 0 z e = 0}.Finite) →
    ∃ (S : Finset (ν → k)) (D : ℕ), 1 ≤ D ∧
      (#S : ℝ) ≤ elimCount C (Fintype.card ν * Fintype.card J) ∧
      (D : ℝ) ≤ elimBound C (Fintype.card ν * Fintype.card J) (weilBound (Fintype.card J) G X) ∧
      ∀ z : ν → k, (∀ e, quadEvalk qk lk (fun e => Polynomial.C (ck e)) 0 z e = 0) →
        z ∈ S ∧ ∀ i, IsIntegral ℤ ((D : k) * z i) ∧ ∀ σ : k →+* ℂ, ‖σ ((D : k) * z i)‖ ≤
          elimBound C (Fintype.card ν * Fintype.card J) (weilBound (Fintype.card J) G X) := by
  obtain ⟨C, hC⟩ := exists_weil_elimination hE C₀
  set Cp := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  refine ⟨2 * Cp + 4, by positivity, fun {k} _ _ {J} _ _ ω hint G hG1 hG {ν Λ} _ _ _ _ qk lk ck
    D₀ X hD₀ hX1 hcard hq hl hc hfin => ?_⟩
  have hJ : 1 ≤ Fintype.card J := by
    have : Nonempty J := ω.index_nonempty
    exact Fintype.card_pos
  have hν : 1 ≤ Fintype.card ν := Fintype.card_pos
  set N := Fintype.card ν * Fintype.card J with hN
  set Bw := weilBound (Fintype.card J) G X with hBw
  have hBw1 : 1 ≤ Bw := one_le_weilBound hJ hG1 hX1
  have hGB : G ≤ Bw := le_weilBound hJ hG1 hX1
  set h := Real.log Bw with hh
  have hh0 : 0 ≤ h := Real.log_nonneg hBw1
  have hGh : G ≤ Real.exp h := by rw [hh, Real.exp_log (by linarith)]; exact hGB
  set E : ℝ := Real.exp (Cp * (N + 1)) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hCE : Real.exp (C * ((Fintype.card ν : ℝ) * Fintype.card J + 1)) ≤ E := by
    rw [hEdef, Real.exp_le_exp, hN]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hX0 : 0 ≤ X := by linarith
  -- one coordinate at a time
  have hcoord : ∀ a : ν × J, ∃ (A : ℤ) (R : Finset ℚ), A ≠ 0 ∧
      (|A| : ℝ) ≤ Real.exp (4 * E ^ 2 * (1 + h)) ∧ (#R : ℝ) ≤ E ∧
      ∀ z : ν → k, (∀ e, quadEvalk qk lk (fun e => Polynomial.C (ck e)) 0 z e = 0) →
        ω.coord a.2 (z a.1) ∈ R ∧ (∃ n : ℤ, (n : ℚ) = A * ω.coord a.2 (z a.1)) ∧
        |((ω.coord a.2 (z a.1) : ℚ) : ℝ)| ≤ Real.exp (4 * E ^ 2 * (1 + h)) := by
    intro a
    have hck : ∀ e n, IsIntegral ℤ ((D₀ : k) * (Polynomial.C (ck e)).coeff n) ∧
        ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * (Polynomial.C (ck e)).coeff n)‖ ≤ X := by
      intro e n
      rw [coeff_C]
      split_ifs
      · exact hc e
      · rw [mul_zero]
        exact ⟨isIntegral_zero, fun σ => by rw [map_zero, norm_zero]; exact hX0⟩
    obtain ⟨F, hF0, hFdeg, hFcdeg, hFc, hFvan⟩ := hC ω hint hG1 hG qk lk
      (fun e => Polynomial.C (ck e)) D₀ X hD₀ hX1 hcard
      (fun e => by rw [natDegree_C]; omega) hq hl hck a.1 a.2
    have hlogeq : Real.log ((Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G *
        (X * G ^ 2)) = h := rfl
    have hFc' : ∀ n n', (|(F.coeff n).coeff n'| : ℝ) ≤ Real.exp (E * (1 + h)) := by
      intro n n'
      refine (hFc n n').trans (Real.exp_le_exp.2 ?_)
      rw [hlogeq]
      exact mul_le_mul_of_nonneg_right hCE (by linarith)
    obtain ⟨A, R, hA0, hAb, hRc, hR⟩ := exists_rat_roots_bound hF0 hE1 hh0 (hFdeg.trans hCE)
      (fun n => (hFcdeg n).trans hCE) hFc'
    refine ⟨A, R, hA0, hAb, hRc, fun z hz => hR _ fun t => hFvan t (fun σ => ?_) z (fun e => ?_)⟩
    · convert hfin σ using 3 with w
      exact forall_congr' fun e => by rw [quadEvalσ_C σ qk lk ck (t : ℂ) 0 w e]
    · rw [quadEvalk_C qk lk ck (t : k) 0 z e]
      exact hz e
  choose A R hA0 hAb hRc hR using hcoord
  set M : ℝ := Real.exp (4 * E ^ 2 * (1 + h)) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set D : ℕ := ∏ a, (A a).natAbs with hD
  have hDpos : 1 ≤ D := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ =>
    Int.natAbs_ne_zero.2 (hA0 a))
  have hDM : (D : ℝ) ≤ M ^ N := by
    rw [hD, Nat.cast_prod]
    calc ∏ a, ((A a).natAbs : ℝ) ≤ ∏ _a : ν × J, M :=
          Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => by
            rw [Nat.cast_natAbs, Int.cast_abs]; exact hAb a
      _ = M ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod]
  -- the integer coordinates of `D z`
  have hDint : ∀ a : ν × J, ∀ y : ℚ, (∃ n : ℤ, (n : ℚ) = A a * y) →
      ∃ n : ℤ, (n : ℚ) = (D : ℚ) * y := by
    intro a y ⟨n, hn⟩
    set P : ℕ := ∏ a' ∈ Finset.univ.erase a, (A a').natAbs with hP
    have h1 : D = P * (A a).natAbs := (Finset.prod_erase_mul _ _ (Finset.mem_univ a)).symm
    have h3 : ∃ m : ℤ, (m : ℚ) = ((A a).natAbs : ℚ) * y := by
      rcases le_or_gt 0 (A a) with h | h
      · refine ⟨n, ?_⟩
        rw [hn, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]
      · refine ⟨-n, ?_⟩
        rw [Int.cast_neg, hn, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
        ring
    obtain ⟨m, hm⟩ := h3
    refine ⟨P * m, ?_⟩
    rw [h1]
    push_cast
    rw [hm]
    ring
  -- the candidate set
  classical
  set S : Finset (ν → k) := (Fintype.piFinset R).image
    (fun (V : ν × J → ℚ) (i : ν) => ∑ β, V (i, β) • ω β) with hS
  have hScard : (#S : ℝ) ≤ E ^ N := by
    have h1 : #S ≤ ∏ a, #(R a) := (Finset.card_image_le).trans (Fintype.card_piFinset R).le
    calc (#S : ℝ) ≤ ∏ a, (#(R a) : ℝ) := by exact_mod_cast h1
      _ ≤ ∏ _a : ν × J, E := Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hRc a
      _ = E ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod]
  obtain ⟨-, har2, har3⟩ := small_solutions_arith hCp0 hh0 N
  have hJN : (Fintype.card J : ℝ) ≤ Real.exp N := by
    have h1 : Fintype.card J ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hν
    have h2 := Real.add_one_le_exp (N : ℝ)
    have h3 : (Fintype.card J : ℝ) ≤ N := by exact_mod_cast h1
    linarith
  refine ⟨S, D, hDpos, hScard.trans (elim_count_arith hCp0 N), hDM.trans har2,
    fun z hz => ⟨?_, fun i => ?_⟩⟩
  · refine Finset.mem_image.2 ⟨fun a => ω.coord a.2 (z a.1),
      Fintype.mem_piFinset.2 fun a => (hR a z hz).1, ?_⟩
    funext i
    simp only [Basis.coord_apply]
    exact ω.sum_repr (z i)
  · have hn : ∀ β, ∃ n : ℤ, (n : ℚ) = (D : ℚ) * ω.coord β (z i) :=
      fun β => hDint (i, β) _ (hR (i, β) z hz).2.1
    choose n hn using hn
    have hz_eq : (D : k) * z i = ∑ β, (n β : k) * ω β := by
      conv_lhs => rw [← ω.sum_repr (z i)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Rat.smul_def, ← mul_assoc]
      congr 1
      have h1 := congrArg (fun q : ℚ => (q : k)) (hn β)
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h1
      rw [h1, Basis.coord_apply]
    refine ⟨?_, fun σ => ?_⟩
    · rw [hz_eq]
      refine IsIntegral.sum _ fun β _ => ?_
      have h1 : IsIntegral ℤ ((n β : ℤ) : k) := by
        simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ k (n β)))
      exact h1.mul (hint β)
    · rw [hz_eq, map_sum]
      have hnb : ∀ β, |(n β : ℝ)| ≤ D * M := by
        intro β
        have h1 : ((n β : ℤ) : ℝ) = (D : ℝ) * ((ω.coord β (z i) : ℚ) : ℝ) := by
          have := congrArg (fun q : ℚ => (q : ℝ)) (hn β)
          push_cast at this
          exact this
        have h2 := (hR (i, β) z hz).2.2
        rw [h1, abs_mul, Nat.abs_cast]
        gcongr
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      calc ‖∑ β, σ ((n β : k) * ω β)‖ ≤ ∑ β, ‖σ ((n β : k) * ω β)‖ := norm_sum_le _ _
        _ ≤ ∑ _β : J, (D * M) * G := by
            refine Finset.sum_le_sum fun β _ => ?_
            rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
            exact mul_le_mul (hnb β) (hG β σ) (norm_nonneg _) (by positivity)
        _ = Fintype.card J * (D * M) * G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ Real.exp N * (M ^ N * M) * Real.exp h := by gcongr
        _ = Real.exp (N + 4 * (N + 1) * E ^ 2 * (1 + h) + h) := by
            rw [hM, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
        _ ≤ _ := har3

end ArithmeticRigidity.AssertionB

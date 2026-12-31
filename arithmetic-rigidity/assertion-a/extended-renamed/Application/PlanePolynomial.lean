module

public import Reusable.Analysis.Matrix.QuadraticField

/-!
# Polynomial restrictions and the tangent direction obstruction

The determinant of the quadratic field has subquartic growth on every
translated rank-one line. The proof only uses positivity and the exact
translation invariance of the tangent form, without a normal form for
the quadratic part of the matrix field.
-/

public section

open Function Matrix Filter RCLike Topology
open scoped ComplexOrder

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- On each real affine line the real determinant is a polynomial. -/
theorem plane_det_polynomial {C : (Y) → Mat}
    (hq : ∀ i j, (fun y => re (C y i j)) ∈ quadraticAffine (Y) ∧
      (fun y => im (C y i j)) ∈ quadraticAffine (Y)) (z w : Y) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = re (C (z + t • w)).det :=
  Matrix.exists_polynomial_eval_re_det_fin_two hq z w

/-- The quartic leading coefficient vanishes in every direction of the
form of two multiples of a common vector, including the zero direction. -/
theorem plane_det_subquartic {C : (Y) → Mat}
    (hq : ∀ i j, (fun y => re (C y i j)) ∈ quadraticAffine (Y) ∧
      (fun y => im (C y i j)) ∈ quadraticAffine (Y))
    (hpos : ∀ y, (C y).PosDef)
    (hinv : ∀ (u : V) (y : Y) (a b : K),
      re (star u.ofLp ⬝ᵥ (C (y + (a • u, b • u)) *ᵥ u.ofLp)) =
        re (star u.ofLp ⬝ᵥ (C y *ᵥ u.ofLp)))
    (z : Y) (u : V) (a b : K) :
    Tendsto (fun t : ℝ => re (C (z + t • (a • u, b • u))).det / t ^ 4) atTop (𝓝 0) := by
  by_cases hu : u = 0
  · have ht : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [hu, div_eq_mul_inv, show ((0 : V), (0 : V)) = (0 : Y) from rfl] using
      (tendsto_const_nhds (x := re (C z).det)).mul (ht.pow 4)
  have hn : u.ofLp ≠ 0 := fun h => hu (WithLp.ofLp_injective 2 h)
  apply Matrix.tendsto_re_det_div_of_const_form hq z (a • u, b • u)
    (fun t => (hpos _).posSemidef) hn
  intro t
  simpa only [Prod.smul_mk, ← smul_assoc] using hinv u z (t • a) (t • b)

end PriceEntropy

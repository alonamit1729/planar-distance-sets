module

public import Reusable.MeasureTheory.OrthogonalPair
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mass of the independent endpoint reference

Use real orthogonal coordinates. The projections need not be complex-linear.
-/

public section

namespace PriceEntropy

open MeasureTheory

variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- The product of the two endpoint densities pulls back to a reference
on a pair of columns whose mass is the product of their masses. -/
theorem endpoint_product_mass {X C : (V × V) →ₗ[ℝ] V} {a b : V → ℝ}
    (h : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun y => a (X y) * b (C y)) ∧
      (∫ y, a (X y) * b (C y)) = (∫ s, a s) * (∫ t, b t) :=
  integrable_mul_prod_of_norm_sq h ha hb

end PriceEntropy

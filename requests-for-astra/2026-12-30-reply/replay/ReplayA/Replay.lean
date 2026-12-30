import ReplayA.Statement
import ReplayA.OurStatement
import ReplayA.Bridge
import Application.PriceDegree
import Application.PriceObstruction
import Application.BoxPrimeCover

/-!
# The replay: what the complete project PriceEntropy24 proves

Written by Claude, 30 December 2026. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

`ReplayA.PriceAssertionA` and `ArithmeticRigidity.PriceP1` are stated in files that import Mathlib
alone. Here the archived theorems prove them.
-/

namespace ReplayA

/-- The archived theorem is Price's Assertion A as stated in `Statement.lean`. -/
theorem assertion_A : PriceAssertionA := PriceEntropy.assertion_A

/-- The archived normalized theorem gives the statement (P1) that our Lean project assumes. -/
theorem priceP1 : ArithmeticRigidity.PriceP1 :=
  priceP1_of_normalized_degree PriceEntropy.normalized_degree

end ReplayA

#print axioms ReplayA.assertion_A
#print axioms ReplayA.priceP1
#print axioms PriceEntropy.assertion_A
#print axioms PriceEntropy.normalized_degree
#print axioms PriceEntropy.box_degree
#print axioms PriceEntropy.box_degree_of_prime_cover
#print axioms PriceEntropy.cubical_obstruction
#print axioms PriceEntropy.exists_spatial_bound
#print axioms PriceEntropy.eventually_restore_stage
#check @PriceEntropy.assertion_A
#check @PriceEntropy.normalized_degree

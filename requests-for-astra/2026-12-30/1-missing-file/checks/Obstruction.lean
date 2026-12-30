import Application.GraphObstruction
import Application.FiniteAffine
import Application.WholeCauchy
import Application.ComparisonEnds

/-!
# The entropy obstruction is in the part of PriceEntropy24 that builds

Written by Claude, 30 December 2026. `Application/PriceObstruction.lean` cannot be built without
`Application/RestoreStage.lean`, because it imports `Application.PriceDegree`. Its theorem
`cubical_obstruction` is `affine_graph_obstruction` with the spatial constant supplied, and
`affine_graph_obstruction` is in a module that builds. This file prints its statement and axioms.
-/

#check @PriceEntropy.affine_graph_obstruction
#print axioms PriceEntropy.affine_graph_obstruction
#print axioms PriceEntropy.finite_affine_obstruction
#print axioms PriceEntropy.whole_cauchy
#print axioms PriceEntropy.eventually_comparison_ends

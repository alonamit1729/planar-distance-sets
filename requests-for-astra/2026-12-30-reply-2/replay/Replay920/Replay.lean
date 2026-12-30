import Replay920.Statement
import Target
import RequestProof
import Application.PriceDegree
import Application.PriceObstruction

/-!
# The replay of the extended project: Assertion A at the exponent 9/20

Written by Claude, 30 December 2026. Lean 4.37.1, Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

`Replay920.AssertionA920` and `Replay920.AssertionAEveryConstant` are stated in a file that imports
Mathlib alone. Here the theorem `PriceEntropy.assertion_A_nine_twentieths` of the extended project
proves them. `Target.lean` is our file of the morning of 30 December, and `RequestProof.lean` is Astra's.
-/

namespace Replay920

/-- The extended project proves Assertion A with the exponent 9/20. -/
theorem assertionA920 : AssertionA920 := PriceEntropy.assertion_A_nine_twentieths

/-- Hence Assertion A for every constant, by the Mathlib-only step of `Statement.lean`. -/
theorem assertionAEveryConstant : AssertionAEveryConstant := everyConstant_of_920 assertionA920

/-- The same from Astra's wrapper `Requests.allConstants`, which unfolds to the same statement. -/
example : AssertionAEveryConstant := fun C => Requests.allConstants C

/-- Our request 2b of the morning, at the exponent 9/20, with the coefficient 100. -/
example : Requests.Request2b (9/20) := Requests.answer2b

/-- Our request 2a of the morning. -/
example : Requests.Request2a := Requests.answer2a

end Replay920

#print axioms Replay920.assertionA920
#print axioms Replay920.assertionAEveryConstant
#print axioms Requests.atNineTwentieths
#print axioms Requests.answer2b
#print axioms Requests.answer2a
#print axioms Requests.allConstants
#print axioms Requests.original
#print axioms PriceEntropy.assertion_A_nine_twentieths
#print axioms PriceEntropy.normalized_degree_nine_twentieths
#print axioms PriceEntropy.assertion_A
#print axioms PriceEntropy.normalized_degree
#check @PriceEntropy.assertion_A_nine_twentieths
#check @PriceEntropy.normalized_degree_nine_twentieths

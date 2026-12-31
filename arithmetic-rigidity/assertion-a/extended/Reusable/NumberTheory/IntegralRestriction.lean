module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Restricting a ring automorphism to a specified integral model

The integral model need not be defined as a subtype of its fraction field.
-/
@[expose] public noncomputable section

namespace RingEquiv

variable (R : Type*) [CommRing R] [IsIntegrallyClosed R] [Algebra.IsIntegral ℤ R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Transport the automorphism on the integral closure back to a chosen
integrally closed model that is integral over the integers. -/
def onIntegralModel (τ : K ≃+* K) : R ≃+* R :=
  let toC := IsIntegralClosure.equiv ℤ R K (integralClosure ℤ K)
  let fromC := IsIntegralClosure.equiv ℤ (integralClosure ℤ K) K R
  ((toC.trans τ.toIntAlgEquiv.mapIntegralClosure).trans fromC).toRingEquiv

/-- The transported automorphism acts on the fraction field as the original one. -/
theorem algebraMap_onIntegralModel (τ : K ≃+* K) (a : R) :
    algebraMap R K ((τ.onIntegralModel R) a) = τ (algebraMap R K a) := by
  let e := IsIntegralClosure.equiv ℤ R K (integralClosure ℤ K)
  change algebraMap R K (IsIntegralClosure.equiv ℤ (integralClosure ℤ K) K R
    (τ.toIntAlgEquiv.mapIntegralClosure (e a))) = _
  rw [IsIntegralClosure.algebraMap_equiv]
  change (↑(τ.toIntAlgEquiv.mapIntegralClosure (e a)) : K) = _
  rw [AlgEquiv.coe_mapIntegralClosure]
  exact congrArg τ (IsIntegralClosure.algebraMap_equiv ℤ R K (integralClosure ℤ K) a)

end RingEquiv

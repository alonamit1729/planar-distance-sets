module

public import Application.JointPosterior
public import Application.MarginalBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Block laws with fixed routes

We make a single choice of the routing before choosing the test list
and tolerance. This order of quantifiers matters when the label sets
and the input laws vary in §3.3.
-/

@[expose] public section

open MeasureTheory Real Filter Topology Metric InformationTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
local notation "EndPt" => (V × V) →ₗ[ℝ] V
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Analytical hypotheses for one instance of the single-block argument.
There is no near-equality hypothesis here. -/
structure BlockLaw (K ι : Type*) [RCLike K] [Fintype ι] where
  M : ℝ
  D : ℝ
  u : ι → EuclideanSpace K (Fin 2)
  X : (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) →ₗ[ℝ] EuclideanSpace K (Fin 2)
  C : (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) →ₗ[ℝ] EuclideanSpace K (Fin 2)
  b : EuclideanSpace K (Fin 2) → ℝ
  c : EuclideanSpace K (Fin 2) → ℝ
  f : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ
  p : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ι → ℝ
  ref : BlockReference M u X C (graphMarginal u f p) b c
  int : Integrable f
  pos : ∀ y, 0 < f y
  mass : (∫ y, f y) = 1
  nonneg : ∀ y i, 0 ≤ p y i
  prob : ∀ y, ∑ i, p y i = 1
  meas : Measurable p
  jointLog : ∀ i, Integrable (fun y => (f y * p y i) * log (f y * p y i))
  graphLog : ∀ i, Integrable (fun s => graphMarginal u f p i s * log (graphMarginal u f p i s))
  pointLog : Integrable (fun y => f y * log (f y))
  endpointLog : Integrable (fun y => f y * log (f y / (b (X y) * c (C y))))
  cap : 1 ≤ D

namespace BlockLaw

variable {ι : Type*} [Fintype ι] (P : BlockLaw K ι)

/-- The signed slack in (3.1), prior to any asymptotic error terms. -/
noncomputable def deficit (S : Finset (Y → ℝ)) :=
  2 * (∫ y, P.f y * sliceEnvelope P.D P.u S (P.p y)) -
    (2 * tangentEntropy P.u P.f P.p + (∫ y, P.f y * log (P.f y)) -
      ∫ y, P.f y * log (P.f y / (P.b (P.X y) * P.c (P.C y))))

/-- Allow the truncation errors, with no calibration tolerance. -/
noncomputable def slack (S : Finset (Y → ℝ)) :=
  P.deficit S + 2 * exp (P.M - P.D) + 3 * exp (-2 * P.D)

/-- A measurable direction route, independent of test lists. -/
structure Route where
  x : Y → ι → ℝ
  B : Y → Mat
  mx : Measurable x
  mB : ∀ i j, Measurable (fun y => B y i j)
  mγ : Measurable (fun y => scaledPair (P.p y) (directionKernel P.u) (x y))
  valid : ∀ y, DirectionRoute P.D P.u (P.p y) (x y) (B y)

/-- Every block admits a single route usable at all tolerances. -/
theorem route_nonempty [Nonempty ι] : Nonempty P.Route := by
  obtain ⟨x,B,hx,hB,hγ,hr⟩ := measurable_direction_route P.cap P.ref.unit P.meas P.nonneg P.prob
  exact ⟨⟨x,B,hx,hB,hγ,hr⟩⟩

variable {P} (R : P.Route)

/-- The partial coupling before pushing forward to projective directions. -/
noncomputable def Route.weights (y : Y) := scaledPair (P.p y) (directionKernel P.u) (R.x y)

/-- The missing mass in (3.10). -/
noncomputable def Route.missing := ∫ y, missingDensity P.f R.weights y

/-- Discrepancy of a graph-pair test against the product of the graph marginals. -/
noncomputable def Route.discrepancy (H : ι → ι → Y → ℝ) :=
  (∫ y, pairedTest P.u P.f R.weights H y) - productTestMean (graphMarginal P.u P.f P.p) H

/-- The signed directional integral in (3.10), without either padding error. -/
noncomputable def Route.energy (S : Finset (Y → ℝ)) :=
  ∫ y, P.f y * (pairValue P.D (P.p y) (directionKernel P.u) (R.weights y) +
    2 * sliceEnvelope P.D P.u S (P.p y))

/-- Outer probability of missing a prescribed joint weak neighborhood. -/
noncomputable def Route.exception (U : Set (ProbabilityMeasure Z × FiniteMeasure (Z × Z))) :=
  (volume.withDensity (fun y => ENNReal.ofReal (P.f y))).real
    {y | (R.valid y).posterior (P.nonneg y) (P.prob y) ∉ U}


variable {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}

/-- For a route fixed in advance, every sufficiently late list has the
finite entropy estimate. The integrated three-term budget has *no*
calibration error. The error is only needed for pointwise positivity. -/
theorem route_budget (hw : SliceLists W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {P : BlockLaw K ι} (R : P.Route),
      let L := directionLoss P.D ε P.u P.f (fun y => sliceEnvelope P.D P.u (W j) (P.p y))
        P.p R.weights
      Integrable L ∧ (∀ y, 0 ≤ L y) ∧
      (∫ y, L y) = R.energy (W j) + (3 * exp (-2*P.D) + ε) ∧ 0 ≤ R.missing ∧
      ∀ H : ι → ι → Y → ℝ, (∀ i k, Measurable (H i k)) → (∀ i k z, |H i k z| ≤ 1) →
        R.energy (W j) + 3 * exp (-2*P.D) + R.missing + R.discrepancy H ^ 2 / 2 ≤
          P.slack (W j) := by
  obtain ⟨n,hn,ht⟩ := (calibrated_cutGram K hε).exists
  filter_upwards [hw.base n] with j hj
  intro ι _ _ P R L
  obtain ⟨hi,hA⟩ := sliceEnvelope_spec P.cap P.ref.unit (hw.nonempty j)
    (fun w h => (hw.valid j w h).toIsSliceTest) P.int P.nonneg P.prob P.meas
  obtain ⟨hl,hg,_,hd,hb⟩ := single_block_entropy_of_route (ε := ε)
    (A := fun y => sliceEnvelope P.D P.u (W j) (P.p y))
    P.ref P.int P.pos P.mass P.nonneg P.prob P.meas P.jointLog P.graphLog P.pointLog P.endpointLog
    P.cap hn.cont hn.compact (fun v hv => (ht v hv).1)
    (fun v hv => by linarith only [(abs_lt.mp (ht v hv).2).1]) hi (hA _ hj) R.mx R.mγ R.valid
  change Integrable L at hl
  let e := 3 * exp (-2*P.D) + ε
  have he : R.energy (W j) = (∫ y, L y) - e := by
    have h : (fun y => P.f y * (pairValue P.D (P.p y) (directionKernel P.u) (R.weights y) +
        2 * sliceEnvelope P.D P.u (W j) (P.p y))) = fun y => L y - e * P.f y := by
      funext y
      unfold L directionLoss e
      ring
    unfold Route.energy
    rw [h,integral_sub hl (P.int.const_mul e),integral_const_mul,P.mass,mul_one]
  refine ⟨hl,fun y => (hg y).1,by rw [he,sub_add_cancel],integral_nonneg hd,?_⟩
  intro H hm hh
  have h := hb H hm hh
  rw [he]
  unfold L e Route.weights Route.missing Route.discrepancy slack deficit
  unfold Route.weights
  linarith only [h]

end BlockLaw
end PriceEntropy

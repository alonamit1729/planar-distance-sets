module

public import Application.BlockArray
public import Application.ColumnDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Simultaneous affine normalization of near extremizers

Before taking any subsequence, give one change of variables per block.
The shift and right factor concern the point law. The left factor is
chosen from the original marginal directions and is common to all points.
-/

@[expose] public section

open MeasureTheory Real Filter Topology Metric InformationTheory

open EuclideanGeometry Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
local notation "EndPt" => (V × V) →ₗ[ℝ] V
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

namespace BlockLaw

variable {ι : Type*} [Fintype ι] (P : BlockLaw K ι)

/-- Original point probability. -/
noncomputable def pointLaw : ProbabilityMeasure Y :=
  ⟨volume.withDensity (fun y => ENNReal.ofReal (P.f y)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal P.int (ae_of_all _ (fun y => (P.pos y).le)),
      P.mass, ENNReal.ofReal_one]⟩

/-- The normalizations needed before the two tightness arguments.
The last two estimates are for the same probability measure on the
transformed matrix space. -/
structure Normalization where
  A : Mat
  R : Mat
  T : Y
  det : A.det = 1
  hermitian : A.IsHermitian
  unit : ∀ i, ‖directionImage A (P.u i)‖ = 1
  centered : (∑ i, (∫ y, P.f y * P.p y i) • hopfCoords (directionImage A (P.u i))) = 0
  projector : let v := directionImage A ∘ P.u
              (∑ i, (∫ y, P.f y * P.p y i) • vecMulVec (v i).ofLp (star (v i).ofLp)) =
                (1 / 2 : ℝ) • (1 : Mat)
  invertible : R.det ≠ 0
  bounded : 1 / 2 ≤ (P.pointLaw.map (affineColumns A R T) : Measure Y).real {y | ‖y‖ ≤ 1}
  spread : ∀ v : V, ‖v‖ = 1 → ∀ z : V,
    (P.pointLaw.map (affineColumns A R T) : Measure Y).real
      {y | ‖columnOperator y v - z‖ ≤ 1 / 2} < 3 / 4

/-- A sufficiently small *upper* bound on the corrected deficit supplies
both normalizations without any hypothesis on concentration radii. -/
theorem eventually_normalization {W : ℕ → Finset (Y → ℝ)} (hw : SliceLists W) :
    ∀ᶠ j in atTop, ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (Q : BlockLaw K κ),
      Q.slack (W j) ≤ 1 / 128 → Nonempty Q.Normalization := by
  filter_upwards [single_block_balance (fun j w h => (hw.valid j w h).toIsSliceTest)
    hw.base (show (0 : ℝ) < 1 / 128 by norm_num)] with j hj
  intro κ _ _ Q hs
  have hs' : listBlockSlack Q.M Q.D (1/128) (W j) Q.u Q.X Q.C Q.b Q.c Q.f Q.p < 1/32 := by
    unfold slack deficit at hs
    unfold listBlockSlack
    linarith only [hs]
  obtain ⟨A,hd,hh,hu,hc,hp⟩ := hj Q.ref Q.int Q.pos Q.mass Q.nonneg Q.prob Q.meas
    Q.jointLog Q.graphLog Q.pointLog Q.endpointLog Q.cap hs'
  have hA : A.det ≠ 0 := hd.trans_ne one_ne_zero
  have hac : (Q.pointLaw : Measure Y) ≪ volume := withDensity_absolutelyContinuous _ _
  obtain ⟨R,T,hR,hb,hv⟩ := exists_affineColumns_normalization hac hA
  have hm : Measurable (affineColumns A R T) := (affineColumnsHomeomorph hA hR T).measurable
  refine ⟨⟨A,R,T,hd,hh,hu,hc,hp,hR,?_,?_⟩⟩
  · rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hm
      (measurableSet_le measurable_norm measurable_const)]
    exact hb
  · intro v h z
    have hm' : Measurable (fun y : Y => ‖columnOperator y v - z‖) := by
      simp_rw [columnOperator_apply]
      fun_prop
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hm
      (measurableSet_le hm' measurable_const)]
    exact hv v h z

/-- Existence of the common normalizations along the whole tail of a
varying array satisfying the reverse inequality up to vanishing error. -/
theorem NearEquality.normalizations {J : Type*} {l : Filter J} {j : J → ℕ}
    {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {W : ℕ → Finset (Y → ℝ)} {Q : ∀ n, BlockLaw K (κ n)} (h : NearEquality Q W j l) :
    ∀ᶠ n in l, Nonempty (Q n).Normalization := by
  filter_upwards [h.late.eventually (eventually_normalization h.lists),
    h.errors (show (0 : ℝ) < 1/128 by norm_num)] with n hn he
  exact hn (Q n) he.1

end BlockLaw
end PriceEntropy

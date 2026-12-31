module

public import Application.PlaneOverlap
public import Reusable.MeasureTheory.ColumnTranspose
public import Reusable.MeasureTheory.SquaredSlice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The squared normal marginal for two columns

Use the unitary frame with columns u and the conjugate perpendicular
to u. The autocorrelation formula now gives the precise Jacobian in (3.2).
-/

@[expose] public section

open MeasureTheory Matrix Real Finset
open scoped ComplexConjugate

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Matrix with the given first column and the conjugate perpendicular. -/
noncomputable def directionFrame (u : V) : Mat :=
  !![u 0, -conj (u 1); u 1, conj (u 0)]

private theorem det_frame {u : V} (hu : ‖u‖ = 1) : (directionFrame u).det = 1 := by
  rw [directionFrame,det_fin_two_of,neg_mul,sub_neg_eq_add,RCLike.mul_conj,RCLike.conj_mul,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow,← RCLike.ofReal_add]
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu,one_pow,Fin.sum_univ_two] at h
  rw [← h,RCLike.ofReal_one]

private theorem left_homeo {B : Mat} (hB : B.det = 1) :
    ∃ e : (V × V) ≃ₜ (V × V), ⇑e = leftColumns B := by
  have h : IsUnit (LinearMap.det (B.toEuclideanLin.restrictScalars ℝ)) :=
    (det_restrictScalars_toEuclideanLin_one B hB).symm ▸ isUnit_one
  let e := (LinearMap.equivOfIsUnitDet h).toContinuousLinearEquiv.toHomeomorph
  have he : (e : V → V) = B.toEuclideanLin := funext (LinearMap.equivOfIsUnitDet_apply h)
  refine ⟨e.prodCongr e, ?_⟩
  funext y
  change (e y.1,e y.2) = _
  rw [he]
  rfl

private theorem transpose_homeo :
    ∃ e : (V × V) ≃ₜ (V × V), ⇑e = transposeColumns := by
  let L : (V × V) →ₗ[K] (V × V) := {
    toFun := transposeColumns
    map_add' := by intros; ext i <;> fin_cases i <;> rfl
    map_smul' := by intros; ext i <;> fin_cases i <;> rfl
  }
  have hi : Function.Involutive L := by intro x; ext i <;> fin_cases i <;> rfl
  exact ⟨(LinearEquiv.ofBijective L hi.bijective).toContinuousLinearEquiv.toHomeomorph, rfl⟩

/-- Squared integral of the normal marginal, with each fibre
parametrized by the two tangent coefficients. -/
noncomputable def sliceC (u : V) (w : V × V → ℝ) : ℝ :=
  ∫ s : V, (∫ t : V, w (leftColumns (directionFrame u) (transposeColumns (t,s)))) ^ 2

private theorem shift_chart (u t s z : V) :
    leftColumns (directionFrame u) (transposeColumns (t,s)) + alongDirection u z =
      leftColumns (directionFrame u) (transposeColumns (t+z,s)) := by
  ext i <;> fin_cases i <;>
    simp [alongDirection,leftColumns,directionFrame,transposeColumns] <;> ring

/-- The fibre expression for the normalizer agrees with its autocorrelation. -/
theorem planeOverlap_eq_sliceC {u : V} (hu : ‖u‖ = 1) {w : V × V → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    planeOverlap u w = sliceC u w := by
  let e := leftColumns (directionFrame u) ∘ transposeColumns
  have he : MeasurePreserving e (volume.prod volume) volume := by
    let : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    exact (volume_preserving_columns _ (det_frame hu)).comp volume_preserving_transposeColumns
  obtain ⟨f,hf⟩ := left_homeo (det_frame hu)
  obtain ⟨g,hg⟩ := transpose_homeo (K := K)
  have hfg : ⇑(g.trans f) = e := by
    change (⇑f ∘ ⇑g) = e
    rw [hf,hg]
  have hm : MeasurableEmbedding e := hfg ▸ (g.trans f).measurableEmbedding
  have h₁ : Continuous (w ∘ e) := by rw [← hfg]; exact hw.comp (g.trans f).continuous
  have h₂ : HasCompactSupport (w ∘ e) := by rw [← hfg]; exact hc.comp_homeomorph _
  have ht : ∀ t s z, e (t,s) + alongDirection u z = e (t+z,s) := shift_chart u
  exact he.integral_mul_integral_add_eq_integral_sq hm ht
    (he.integrable_mul_integral_add hm ht h₁ h₂)

/-- Price (3.2) for a continuous compactly supported test and a special
linear matrix acting by left multiplication, over either field. -/
theorem sliceC_map {u : V} (hu : ‖u‖ = 1) {B : Mat} (hB : B.det = 1)
    (hn : 0 < ‖B.toEuclideanLin u‖) {w : V × V → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) :
    sliceC u (w ∘ leftColumns B) =
      (‖B.toEuclideanLin u‖ ^ (2 * Module.finrank ℝ K))⁻¹ * sliceC (directionImage B u) w := by
  obtain ⟨e,he⟩ := left_homeo hB
  have hwm : Continuous (w ∘ leftColumns B) := by rw [← he]; exact hw.comp e.continuous
  have hcm : HasCompactSupport (w ∘ leftColumns B) := by rw [← he]; exact hc.comp_homeomorph e
  rw [← planeOverlap_eq_sliceC hu hwm hcm,← planeOverlap_eq_sliceC (directionImage_unit hn) hw hc,
    planeOverlap_map hB w hn]

end PriceEntropy

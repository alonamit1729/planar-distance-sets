module

public import Application.LabelInverse
import Reusable.MeasureTheory.RecoverWeight
import Mathlib.Tactic.Ring

/-!
# Removing the chord factor from the conditional side of (3.12)

We retain both directions and the point, integrating out only the form.
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 530000
open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "U" => (Z × Z) × (Y)
local notation "σ" => (uniformDirections K : Measure Z)
local notation "β" => Module.finrank ℝ K

/-- The common chord factor of the graph and conditional sides. -/
noncomputable def chordFactor (p : U) : ENNReal :=
  ENNReal.ofReal (chordKernel β Subtype.val p.1.1 p.1.2)

variable (K) in
theorem measurable_chordFactor : Measurable (chordFactor (K := K)) := by
  have hc : Continuous (fun p : U => chordKernel β Subtype.val p.1.1 p.1.2) := by
    unfold chordKernel
    fun_prop
  exact hc.measurable.ennreal_ofReal

theorem chordFactor_ne (p : U) (hp : p.1.1 ≠ p.1.2) :
    chordFactor p ≠ 0 ∧ chordFactor p ≠ ⊤ := by
  have hk := pos_of_mul_pos_right (directionPairDensity_pos (p := p.1) hp)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  exact ⟨(ENNReal.ofReal_pos.mpr hk).ne', ENNReal.ofReal_ne_top⟩

/-- The weight inside the integral over the random form in (3.12),
including the dimension constant. -/
noncomputable def formMoment (p : (T) × Z × Z) : ENNReal :=
  ENNReal.ofReal (((β : ℝ) + 1) * gramJacSq (Matrix.of p.1.2.val) p.2.1 *
    gramJacSq (Matrix.of p.1.2.val) p.2.2)

variable (K) in
theorem measurable_formMoment : Measurable (formMoment (K := K)) := by
  have hm : Measurable (fun p : (T) × Z × Z => Matrix.of.symm (Matrix.of p.1.2.val)) := by
    simp only [Equiv.symm_apply_apply]
    exact measurable_fst.snd.subtype_val
  exact ((measurable_const.mul
    (measurable_gramJacSq (G := fun p : (T) × Z × Z => Matrix.of p.1.2.val)
      hm measurable_snd.fst)).mul
    (measurable_gramJacSq (G := fun p : (T) × Z × Z => Matrix.of p.1.2.val)
      hm measurable_snd.snd)).ennreal_ofReal

/-- Discard the form while retaining the order of the directions. -/
def forgetForm (p : (T) × Z × Z) : U := (p.2,p.1.1)

theorem measurable_forgetForm (K : Type*) [RCLike K] :
    Measurable (forgetForm (K := K)) := measurable_snd.prodMk measurable_fst.fst

/-- The recovered conditional law after cancelling the common chord
factor, with the point-form distribution entirely arbitrary. -/
theorem recover_planeDraw (P : Measure T) :
    (((planeDraw P).map planeLabels).map undoLabels).withDensity chordFactor⁻¹ =
      ((P.prod ((σ).prod σ)).withDensity formMoment).map forgetForm := by
  have he : planeDraw P =
      ((P.prod ((σ).prod σ)).withDensity formMoment).withDensity (chordFactor ∘ forgetForm) := by
    rw [← withDensity_mul _ (measurable_formMoment K)
      ((measurable_chordFactor K).comp (measurable_forgetForm K))]
    unfold planeDraw
    congr 1
    funext p
    have hk := (chordKernel_bounds β (fun z : Z => mem_sphere_zero_iff_norm.mp z.prop)
      p.2.1 p.2.2).1
    simp only [Pi.mul_apply, Function.comp_apply, chordFactor, forgetForm,
      formMoment, formDensity, directionPairDensity]
    rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal (chordKernel _ _ _ _)),
      ← ENNReal.ofReal_mul hk]
    congr 1
    ring
  rw [he]
  have hne : ∀ᵐ p ∂(P.prod ((σ).prod σ)).withDensity formMoment, p.2.1 ≠ p.2.2 :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (Measure.quasiMeasurePreserving_snd.ae (ae_distinct_pair K))
  exact Measure.map_recover_withDensity_inv (measurable_planeLabels K)
    (measurable_undoLabels K) (measurable_forgetForm K) (measurable_chordFactor K)
    (hne.mono fun p hp => undoLabels_uniformLabels (forgetForm p) hp)
    (hne.mono fun p hp => chordFactor_ne (forgetForm p) hp)

end PriceEntropy

module

public import Application.PlaneEquivalence
import Application.OffsetPair
import Reusable.MeasureTheory.FiberJacobian
import Reusable.MeasureTheory.TaggedPair

/-!
# The full reference measure on pairs of direction and offset labels

Weighting point volume by the chord kernel exactly cancels the Jacobian
of the map to the two offsets. The exceptional diagonal is null before
introducing point volume, hence also for the product reference.
-/

public section

open MeasureTheory Metric EuclideanGeometry

namespace PriceEntropy

variable (K : Type*) [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => (V × V)
local notation "S" => hopfSection K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "β" => Module.finrank ℝ K

/-- The exact two-label reference formula. The weight here is the
unnormalized chord kernel, without the pair-law factor `β + 1`. -/
theorem uniformLabels_reference :
    ((((σ).prod σ).prod (volume : Measure Y)).withDensity
      (fun p => ENNReal.ofReal (chordKernel β Subtype.val p.1.1 p.1.2))).map uniformLabels =
    ((σ).prod (volume : Measure V)).prod ((σ).prod (volume : Measure V)) := by
  let f : (Z × Z) × Y → Y := fun p => (planeRow (p.1.1, p.2), planeRow (p.1.2, p.2))
  let j : Z × Z → ℝ := fun p => chordKernel β Subtype.val p.1 p.2
  have hf : Measurable f :=
    ((measurable_planeRow K).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      ((measurable_planeRow K).comp (measurable_fst.snd.prodMk measurable_snd))
  have hj : Continuous j := by
    unfold j chordKernel
    fun_prop
  have h : ∀ᵐ t ∂((σ).prod σ), 0 < j t ∧
      (volume : Measure Y).map (fun x => f (t, x)) = ENNReal.ofReal (j t)⁻¹ • volume := by
    let w : Z → V := fun z => (S z).val
    have hw (z : Z) : ‖w z‖ = 1 := mem_sphere_zero_iff_norm.mp (S z).prop
    have heq : hopfCoords ∘ w = Subtype.val :=
      funext fun z => congrArg Subtype.val (hopfProjection_section K z)
    have hk : directionKernel w = chordKernel β Subtype.val := by
      rw [directionKernel_eq hw, heq]
    filter_upwards [ae_distinct_pair K] with p hp
    have hp' : 0 < j p := pos_of_mul_pos_right (directionPairDensity_pos hp)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    refine ⟨hp', ?_⟩
    have hh : 0 < directionKernel w p.1 p.2 := by rw [hk]; exact hp'
    have hm := map_volume_offset_pair hh
    rw [hk] at hm
    exact hm
  have hs := Measure.measurePreserving_swap_middle σ σ (volume : Measure V) (volume : Measure V)
  have he := Measure.map_fiber_jacobian hf hj.measurable h
  conv_rhs =>
    rw [← hs.map_eq, ← Measure.volume_eq_prod V V, ← he,
      Measure.map_map hs.measurable (measurable_fst.prodMk hf)]
  rfl

end PriceEntropy

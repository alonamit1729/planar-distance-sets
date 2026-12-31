module

public import Application.ArrayNormalization
public import Reusable.MeasureTheory.ObservationProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive interior mass of the point projection

The right normalization from §3.4 bounds the point norm by one with
probability at least one half. For any weak limit of the single sampled
observations, this puts mass at least one half into the closed ball of
radius one half under the radial rescaling. The same estimate holds in
any other joint limit with this base marginal.
-/

public section

open MeasureTheory Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

variable {J X T Ω : Type*} {l : Filter J} [l.NeBot]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace Ω] {κ : J → Type*} [∀ n, Fintype (κ n)]
    {Q : ∀ n, BlockLaw K (κ n)} (N : ∀ n, (Q n).Normalization)
    {D : T → EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)}
    {u : X → T} {P : Measure Ω} {t : Ω → T}
    {x : ∀ n, EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → κ n → X}
    {ξ : J → FiniteMeasure X} {ρ : FiniteMeasure X}

omit [MeasurableSpace T] [BorelSpace T] in
/-- The precise mass bound for the compactified points remains valid
in a joint limit, without a tightness assumption on the original laws. -/
theorem Normalization.limit_half_mass
    (hD : Continuous D) (hu : Continuous u)
    (hs : ∀ n, (ξ n).Observes (Q n).pointLaw (Q n).p (x n))
    (hx : ∀ n y i, D (u (x n y i)) =
      (1 + ‖affineColumns (N n).A (N n).R (N n).T y‖)⁻¹ •
        affineColumns (N n).A (N n).R (N n).T y)
    (ht : Tendsto ξ l (𝓝 ρ)) :
    ENNReal.ofReal (1 / 2) ≤
      (ρ : Measure X).map (D ∘ u) {y | ‖y‖ ≤ 1 / 2} := by
  let A (n : J) := affineColumns (N n).A (N n).R (N n).T
  have hA (n : J) : Measurable (A n) :=
    (affineColumnsHomeomorph ((N n).det.trans_ne one_ne_zero)
      (N n).invertible (N n).T).measurable
  let g := fun n y => (1 + ‖A n y‖)⁻¹ • A n y
  have hg (n : J) : Measurable (g n) :=
    (measurable_const.add (hA n).norm).inv.smul (hA n)
  refine FiniteMeasure.Observes.le_map_of_tendsto hs (fun n => (Q n).prob) (hD.comp hu)
    hg hx ht (isClosed_le continuous_norm continuous_const) (Eventually.of_forall fun n => ?_)
  have hb := (N n).bounded
  change 1 / 2 ≤ ((Q n).pointLaw.map (A n) : Measure Y).real {y | ‖y‖ ≤ 1} at hb
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (hA n)
    (measurableSet_le measurable_norm measurable_const)] at hb
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hb)
    (measure_mono ?_)
  intro y hy
  change ‖A n y‖ ≤ 1 at hy
  change ‖(1 + ‖A n y‖)⁻¹ • A n y‖ ≤ 1 / 2
  have hp : 0 < 1 + ‖A n y‖ := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul,
    div_le_iff₀ hp]
  linarith only [hy]

/-- Positive mass off the boundary transfers to every law with the
same point-measurable base, in particular the limiting paired record. -/
theorem Normalization.limit_interior_mass
    (hD : Continuous D) (hu : Continuous u)
    (hs : ∀ n, (ξ n).Observes (Q n).pointLaw (Q n).p (x n))
    (hx : ∀ n y i, D (u (x n y i)) =
      (1 + ‖affineColumns (N n).A (N n).R (N n).T y‖)⁻¹ •
        affineColumns (N n).A (N n).R (N n).T y)
    (ht : Tendsto ξ l (𝓝 ρ))
    (hm : Measurable t) (hpush : P.map t = (ρ : Measure X).map u) :
    P {a | ‖D (t a)‖ ≠ 1} ≠ 0 := by
  have hb := Normalization.limit_half_mass N hD hu hs hx ht
  rw [← Measure.map_map hD.measurable hu.measurable, ← hpush,
    Measure.map_map hD.measurable hm,
    Measure.map_apply (hD.measurable.comp hm)
      (measurableSet_le measurable_norm measurable_const)] at hb
  refine ne_of_gt ((lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hb).trans_le
    (measure_mono ?_))
  intro a ha
  change ‖D (t a)‖ ≤ 1 / 2 at ha
  exact (ha.trans_lt (by norm_num : (1:ℝ) / 2 < 1)).ne

end PriceEntropy.BlockLaw

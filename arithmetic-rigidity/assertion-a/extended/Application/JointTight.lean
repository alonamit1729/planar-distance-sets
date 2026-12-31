module

public import Application.BaseInterior
public import Reusable.MeasureTheory.TightAtBoundary
public import Application.RadialBase

/-!
# Joint tightness of the inverse direction matrix and the point

The inverse is for the representative without a polar factor. Recover
the determinant-one representative and the unbounded point from a single
compact law, outside a closed set null in all subsequential limits.
-/

public section
set_option synthInstance.maxSize 512

open MeasureTheory EuclideanGeometry Metric Set Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "Y" => V × V
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι}

local notation "Entries" => (Fin 2 → Fin 2 → K)

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {j : ℕ → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- Joint law before compactification, with neither variable truncated. -/
@[expose] noncomputable def Route.jointLaw (r : P.Route) (N : P.Normalization) :
    Measure (Entries × Y) :=
  (P.pointLaw : Measure Y).map (fun y =>
    (Matrix.of.symm (N.A * (r.B y)⁻¹),affineColumns N.A N.R N.T y))

/-- Recovery is exact on every row, including points with zero offset. -/
theorem Route.jointLaw_eq (r : P.Route) (N : P.Normalization) :
    r.jointLaw N = ((P.pointLaw.toFiniteMeasure.map (r.radial N) :
        FiniteMeasure (RadialBase K)) : Measure (RadialBase K)).map RadialBase.recover := by
  rw [FiniteMeasure.toMeasure_map, Measure.map_map (RadialBase.measurable_recover K)
    (r.measurable_radial N)]
  simp only [Function.comp_def,r.recover_radial]
  rfl

/-- The two tightness steps for the actual array. No compactness or
convergence of the sequence of rows is an input. -/
theorem NearEquality.joint_tight (h : NearEquality Q W j atTop)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization) :
    IsTightMeasureSet (range fun n => (r n).jointLaw (N n)) := by
  let m := fun n => (Q n).pointLaw.toFiniteMeasure.map ((r n).radial (N n))
  let f : RadialBase K → ℝ := fun x => ‖x.L.det‖ * (1 - ‖x.D‖)
  have hf : Continuous f := (RadialBase.continuous_L K).matrix_det.norm.mul
    (continuous_const.sub (RadialBase.continuous_D K).norm)
  have he (x : RadialBase K) : f x ≠ 0 ↔ x.L.det ≠ 0 ∧ ‖x.D‖ ≠ 1 := by
    simp [f, sub_eq_zero, ne_comm (a := (1:ℝ))]
  have hb (ν : FiniteMeasure (RadialBase K)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (ht : Tendsto (m ∘ φ) atTop (𝓝 ν)) :
      (ν : Measure (RadialBase K)) {x | f x = 0} = 0 := by
    have hlim := (h.reindex hφ.tendsto_atTop).base_interior
      (fun n => r (φ n)) (fun n => N (φ n)) (μ := ν) ht
    exact measure_eq_zero_iff_ae_notMem.mpr (hlim.2.mono fun x hx => (he x).mpr hx)
  simp_rw [Route.jointLaw_eq]
  exact FiniteMeasure.isTightMeasureSet_range_map_of_continuousOn
    (μ := m) (fun n => (r n).radial_mass_le (N n)) hf hb
    (fun x hx => (RadialBase.continuousAt_recover ((he x).mp hx)).continuousWithinAt)
    (fun _ => (RadialBase.measurable_recover K).aemeasurable)

end PriceEntropy.BlockLaw

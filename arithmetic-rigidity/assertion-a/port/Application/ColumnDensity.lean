module

public import Application.AffineOffsets
public import Application.DirectionIdentification
public import Reusable.MeasureTheory.HaarIndependentPair
public import Reusable.MeasureTheory.RightNormalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Right normalization for full-dimensional point laws in Price §3.4

Take any absolutely continuous law on two real or complex columns. Almost
every difference of two independent draws has linearly independent columns.
Thus, after any invertible common left change, one can choose a common right
factor and translation giving a fixed positive mass in a bounded set and
excluding concentration in every unit direction.
-/

@[expose] public section

open MeasureTheory Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => (V × V)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- A pair of columns acting as a continuous linear operator. -/
noncomputable def columnOperator (y : Y) : V →L[K] V :=
  (columnMatrix y).toEuclideanLin.toContinuousLinearMap

/-- Evaluation is the linear combination of the two columns. -/
theorem columnOperator_apply (y : Y) (v : V) :
    columnOperator y v = v 0 • y.1 + v 1 • y.2 := by
  change (columnMatrix y).toEuclideanLin v = _
  ext i
  fin_cases i <;> simp [columnMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Evaluation after the common left change. -/
theorem columnOperator_leftColumns (A : Mat) (y : Y) (v : V) :
    columnOperator (leftColumns A y) v = A.toEuclideanLin (columnOperator y v) := by
  simp only [columnOperator_apply, leftColumns, map_add, map_smul]

private theorem columnOperator_rightColumns (R : Mat) (y : Y) (v : V) :
    columnOperator (rightColumns R y) v = columnOperator y (R.toEuclideanLin v) := by
  ext i
  fin_cases i <;>
    simp [columnOperator_apply, rightColumns, leftColumns, transposeColumns, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;> ring

/-- Evaluation after the common affine change `Z = A Y R + T`. -/
theorem columnOperator_affineColumns (A R : Mat) (T y : Y) (v : V) :
    columnOperator (affineColumns A R T y) v =
      columnOperator (leftColumns A y) (R.toEuclideanLin v) + columnOperator T v := by
  rw [affineColumns, ← columnOperator_rightColumns]
  simp only [columnOperator_apply, Prod.fst_add, Prod.snd_add, smul_add, add_add_add_comm]

variable [MeasurableSpace K] [BorelSpace K]
  {μ : Measure (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2))}

/-- The evaluation of a transformed point on any fixed input is measurable. -/
theorem measurable_columnOperator_leftColumns (A : Mat) (v : V) :
    Measurable fun y => columnOperator (leftColumns A y) v := by
  simp_rw [columnOperator_leftColumns, columnOperator_apply]
  exact A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    (show Measurable (fun y : Y => v 0 • y.1 + v 1 • y.2) by fun_prop)

/-- Under any density on the full matrix space the difference of two
independent transformed point operators is almost surely injective. -/
theorem ae_injective_columnOperator_sub (hμ : μ ≪ volume) {A : Mat} (hA : A.det ≠ 0) :
    ∀ᵐ p : Y × Y ∂μ.prod μ, Function.Injective
      (columnOperator (leftColumns A p.1) - columnOperator (leftColumns A p.2)) := by
  have hd : 1 < Module.finrank K V := by rw [finrank_euclideanSpace_fin]; decide
  filter_upwards [Measure.AbsolutelyContinuous.ae_linearIndependent_pair_sub
    (volume : Measure V) hμ hd] with p hp
  intro v w h
  simp only [sub_apply, columnOperator_leftColumns, ← map_sub] at h
  have he := (columnEquiv hA).injective h
  apply PiLp.ext
  suffices v.ofLp = w.ofLp from fun i => congrFun this i
  apply hp.fintypeLinearCombination_injective
  simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_sub]
  rw [columnOperator_apply, columnOperator_apply, columnOperator_apply, columnOperator_apply,
    add_sub_add_comm, add_sub_add_comm (w 0 • _)] at he
  exact he

omit [MeasurableSpace K] [BorelSpace K] in
private theorem columnOperator_translate (L : V →L[K] V) (v : V) :
    columnOperator (-L (EuclideanSpace.single 0 1), -L (EuclideanSpace.single 1 1)) v = -L v := by
  have hv : v 0 • EuclideanSpace.single 0 (1 : K) + v 1 • EuclideanSpace.single 1 (1 : K) = v := by
    ext i
    fin_cases i <;> simp
  rw [columnOperator_apply]
  simp only [smul_neg, ← neg_add, ← map_smul, ← map_add, hv]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem norm_le_one_of_columns (y : Y)
    (hy : ∀ i, ‖columnOperator y (EuclideanSpace.single i 1)‖ ≤ 1) : ‖y‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · simpa [columnOperator_apply] using hy 0
  · simpa [columnOperator_apply] using hy 1

/-- Right normalization in §3.4 for any full-dimensional point density and any
invertible left change. The product norm bounds both columns simultaneously.
Every closed ball of radius one half captures less than three quarters of the
mass of the evaluation on each unit vector. -/
theorem exists_affineColumns_normalization [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {A : Mat} (hA : A.det ≠ 0) :
    ∃ (R : Mat) (T : Y), R.det ≠ 0 ∧
      1 / 2 ≤ μ.real {y | ‖affineColumns A R T y‖ ≤ 1} ∧
      ∀ v : V, ‖v‖ = 1 → ∀ z : V,
        μ.real {y | ‖columnOperator (affineColumns A R T y) v - z‖ ≤ 1 / 2} < 3 / 4 := by
  obtain ⟨R, L, hd, hb, hu⟩ := exists_right_normalization μ
    (measurable_columnOperator_leftColumns A) (ae_injective_columnOperator_sub hμ hA)
  let T : Y := (-L (EuclideanSpace.single 0 1), -L (EuclideanSpace.single 1 1))
  have he (y : Y) (v : V) : columnOperator (affineColumns A R T y) v =
      columnOperator (leftColumns A y) (R.toEuclideanLin v) - L v := by
    rw [columnOperator_affineColumns, columnOperator_translate, sub_eq_add_neg]
  refine ⟨R, T, hd, hb.trans (measureReal_mono ?_), ?_⟩
  · intro y hy
    apply norm_le_one_of_columns
    intro i
    rw [he]
    exact hy i
  · intro v hv z
    simp_rw [he]
    exact hu v hv z

end PriceEntropy

module

public import Application.ColumnDensity
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

/-!
# Nonconstant evaluations of a weak limit in Price §3.4

A uniform upper bound on closed-ball probabilities for unit inputs passes
to open-ball probabilities in the weak limit. Scaling the input gives a
quantitative exclusion of constant evaluations on all nonzero vectors.
-/

public section

open MeasureTheory Filter Topology

namespace PriceEntropy

variable {K J : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K] {l : Filter J} [l.NeBot]
  {μ : J → ProbabilityMeasure (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2))}
  {ν : ProbabilityMeasure (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2))}
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => (V × V)

/-- Under weak convergence of the normalized point laws, an open ball of
radius half the input norm has limiting evaluation mass at most three quarters. -/
theorem columnOperator_openBall_le_of_tendsto (ht : Tendsto μ l (𝓝 ν))
    (hb : ∀ᶠ j in l, ∀ v : V, ‖v‖ = 1 → ∀ z : V,
      (μ j : Measure Y).real {y | ‖columnOperator y v - z‖ ≤ 1 / 2} < 3 / 4)
    {v : V} (hv : v ≠ 0) (z : V) :
    (ν : Measure Y).real {y | ‖columnOperator y v - z‖ < ‖v‖ / 2} ≤ 3 / 4 := by
  let G := {y : Y | ‖columnOperator y v - z‖ < ‖v‖ / 2}
  have ho : IsOpen G := by
    unfold G
    apply isOpen_lt _ continuous_const
    simp_rw [columnOperator_apply]
    fun_prop
  let a := (↑‖v‖ : K)⁻¹
  have hpos := norm_pos_iff.mpr hv
  have ha : ‖a‖ = ‖v‖⁻¹ := by
    unfold a
    rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
  have hu : ‖a • v‖ = 1 := by rw [norm_smul, ha, inv_mul_cancel₀ hpos.ne']
  have hs : G ⊆ {y : Y | ‖columnOperator y (a • v) - a • z‖ ≤ 1 / 2} := by
    intro y hy
    change ‖columnOperator y (a • v) - a • z‖ ≤ 1 / 2
    rw [map_smul, ← smul_sub, norm_smul, ha, inv_mul_le_iff₀ hpos, ← mul_div_assoc, mul_one]
    exact le_of_lt hy
  have hupp : ∀ᶠ j in l, (μ j : Measure Y) G ≤ ENNReal.ofReal (3 / 4) := by
    filter_upwards [hb] with j hj
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mpr
    exact (measureReal_mono hs).trans (hj (a • v) hu (a • z)).le
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho).trans
    ((liminf_le_liminf hupp).trans_eq (liminf_const _))

/-- No nonzero input has an almost surely constant image under a weak limit
of the normalized point laws. -/
theorem columnOperator_not_ae_const_of_tendsto (ht : Tendsto μ l (𝓝 ν))
    (hb : ∀ᶠ j in l, ∀ v : V, ‖v‖ = 1 → ∀ z : V,
      (μ j : Measure Y).real {y | ‖columnOperator y v - z‖ ≤ 1 / 2} < 3 / 4)
    {v : V} (hv : v ≠ 0) (z : V) :
    ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z := by
  intro he
  have hG : {y : Y | ‖columnOperator y v - z‖ < ‖v‖ / 2} =ᵐ[(ν : Measure Y)] Set.univ := by
    filter_upwards [he] with y hy
    simp [hy, half_pos (norm_pos_iff.mpr hv)]
  have h := columnOperator_openBall_le_of_tendsto ht hb hv z
  rw [measureReal_congr hG, probReal_univ] at h
  norm_num at h

local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Given full-dimensional point laws and the common left changes, one choice
of right changes and translations retains mass at least one half in the unit
ball at every index. Every weak limit of these same transformed laws has
nonconstant evaluations on all nonzero inputs. -/
theorem exists_affineColumns_nonconstant_limits (hμ : ∀ j, (μ j : Measure Y) ≪ volume)
    {A : J → Mat} (hA : ∀ j, (A j).det ≠ 0) :
    ∃ (R : J → Mat) (T : J → Y), (∀ j, (R j).det ≠ 0) ∧
      (∀ j, 1 / 2 ≤ (μ j : Measure Y).real {y | ‖affineColumns (A j) (R j) (T j) y‖ ≤ 1}) ∧
      ∀ (L : Filter J), L.NeBot → ∀ ρ : ProbabilityMeasure Y,
        Tendsto (fun j => (μ j).map (affineColumns (A j) (R j) (T j))) L (𝓝 ρ) →
        ∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ρ : Measure Y), columnOperator y v = z := by
  choose R T hd hb hu using fun j => exists_affineColumns_normalization (hμ j) (hA j)
  refine ⟨R, T, hd, hb, ?_⟩
  intro L hL ρ ht v hv z
  apply columnOperator_not_ae_const_of_tendsto ht _ hv z
  refine Eventually.of_forall fun j w hw c => ?_
  have hm : Measurable (affineColumns (A j) (R j) (T j)) :=
    (affineColumnsHomeomorph (hA j) (hd j) (T j)).measurable
  have hs : MeasurableSet {y : Y | ‖columnOperator y w - c‖ ≤ 1 / 2} := by
    simp_rw [columnOperator_apply]
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hs]
  exact hu j w hw c

end PriceEntropy

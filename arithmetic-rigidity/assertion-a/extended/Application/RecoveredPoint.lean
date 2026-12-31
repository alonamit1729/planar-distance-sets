module

public import Application.InteriorMass
public import Application.ColumnLimit
import Reusable.MeasureTheory.RadialLimit

/-!
# Recovering the ordinary limiting point law in §3.4

The same weak limit of the single observations controls the ordinary
normalized point laws, once point escape has been excluded under any
other law with the same base coordinates. In particular all nonzero
column evaluations are nonconstant in this limit.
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
    {u : X → T} {P : Measure Ω} [hP : IsProbabilityMeasure P] {t : Ω → T}
    {x : ∀ n, EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → κ n → X}
    {ξ : J → FiniteMeasure X} {ρ : FiniteMeasure X}

/-- Recover the point law, with its nonconstant evaluations, by
inverting the radial scaling on the common base. This applies to an
arbitrary nontrivial convergence filter, including a free ultrafilter. -/
theorem Normalization.point_limit
    (hD : Continuous D) (hu : Continuous u)
    (hs : ∀ n, (ξ n).Observes (Q n).pointLaw (Q n).p (x n))
    (hx : ∀ n y i, D (u (x n y i)) =
      (1 + ‖affineColumns (N n).A (N n).R (N n).T y‖)⁻¹ •
        affineColumns (N n).A (N n).R (N n).T y)
    (ht : Tendsto ξ l (𝓝 ρ))
    (hm : Measurable t) (hpush : P.map t = (ρ : Measure X).map u)
    (hb : ∀ᵐ a ∂P, ‖D (t a)‖ ≠ 1) :
    ∃ ν : ProbabilityMeasure Y,
      (ν : Measure Y) = P.map (fun a => (1 - ‖D (t a)‖)⁻¹ • D (t a)) ∧
      Tendsto (fun n => (Q n).pointLaw.map (affineColumns (N n).A (N n).R (N n).T))
        l (𝓝 ν) ∧
      ∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z := by
  let A (n : J) := affineColumns (N n).A (N n).R (N n).T
  have hA (n : J) : Measurable (A n) :=
    (affineColumnsHomeomorph ((N n).det.trans_ne one_ne_zero)
      (N n).invertible (N n).T).measurable
  let g := fun y : Y => (1 + ‖y‖)⁻¹ • y
  have hg : Measurable g := (measurable_const.add measurable_norm).inv.smul measurable_id
  let U := ProbabilityMeasure.map (⟨P,hP⟩ : ProbabilityMeasure Ω) (D ∘ t)
  have he : ρ.map (D ∘ u) = U.toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    change (ρ : Measure X).map (D ∘ u) = P.map (D ∘ t)
    rw [← Measure.map_map hD.measurable hu.measurable, ← hpush,
      Measure.map_map hD.measurable hm]
  have ht' : Tendsto (fun n => ((Q n).pointLaw.map (A n)).map g) l (𝓝 U) := by
    rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds, ← he]
    refine (FiniteMeasure.tendsto_map_of_tendsto_of_continuous ξ ρ ht
      (hD.comp hu)).congr' (Eventually.of_forall fun n => ?_)
    apply FiniteMeasure.toMeasure_injective
    change (ξ n : Measure X).map (D ∘ u) =
      (((Q n).pointLaw : Measure Y).map (A n)).map g
    rw [Measure.map_map hg (hA n)]
    exact (hs n).map_eq_of_forall_eq (Q n).prob (hD.comp hu) (hg.comp (hA n)) (hx n)
  have hu' : ∀ᵐ y ∂(U : Measure Y), ‖y‖ ≠ 1 := by
    change ∀ᵐ y ∂P.map (D ∘ t), ‖y‖ ≠ 1
    rw [ae_map_iff (hD.measurable.comp hm).aemeasurable
      (isOpen_ne_fun continuous_norm continuous_const).measurableSet]
    exact hb
  have hr := ProbabilityMeasure.tendsto_of_tendsto_map_radial ht' hu'
  refine ⟨_,?_,hr,fun v hv z => ?_⟩
  · have hi : Measurable (fun y : Y => (1 - ‖y‖)⁻¹ • y) :=
      (measurable_const.sub measurable_norm).inv.smul measurable_id
    exact Measure.map_map hi (hD.measurable.comp hm)
  · exact columnOperator_not_ae_const_of_tendsto hr
      (Eventually.of_forall fun n => (N n).spread) hv z

end PriceEntropy.BlockLaw

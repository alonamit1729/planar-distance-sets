module

public import Application.RecordedMarginal
public import Application.AffineOffsets
public import Reusable.MeasureTheory.AtomicObservations
import Mathlib.Tactic.Positivity

/-!
# Lifted single and paired observations for §3.4

Keep both unit lifts, the compactified norm of the normalized offset,
and an arbitrary auxiliary variable of the point. The weights in the
two laws are respectively the original posterior and the actual
subprobability returned by the common route.
-/

@[expose] public section

open Finset MeasureTheory Real Filter Topology Metric EuclideanGeometry BoundedContinuousFunction

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "X" => (sphere (0 : V) 1)
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "I" => Set.Icc (0:ℝ) 1
local notation "H" => hopfProjection K
local notation "D" => X × X × I

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι} (R : P.Route) (N : P.Normalization)

/-- Compactification of an offset's norm in the closed unit interval. -/
noncomputable def offsetRadius (s : V) : I :=
  ⟨‖s‖ / (1 + ‖s‖), by positivity, by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left zero_le_one⟩

/-- Label and original offset determine the output lift and radius. -/
noncomputable def Normalization.graphData (i : ι) (s : V) : X × I :=
  (⟨directionImage N.A (P.u i), mem_sphere_zero_iff_norm.mpr (N.unit i)⟩,
    offsetRadius (offsetHomeomorph (N.det.trans_ne one_ne_zero) N.invertible N.T
    (P.ref.unit i) s))

theorem Normalization.continuous_graphData (i : ι) : Continuous (N.graphData i) := by
  let e := offsetHomeomorph (N.det.trans_ne one_ne_zero) N.invertible N.T (P.ref.unit i)
  have he : Continuous (fun s => ‖e s‖ / (1 + ‖e s‖)) :=
    e.continuous.norm.div₀ (continuous_const.add e.continuous.norm) (fun _ => by positivity)
  exact continuous_const.prodMk (he.subtype_mk _) 

/-- Data of one sampled label including the input lift from the route. -/
noncomputable def Route.datum (y : Y) (i : ι) : D :=
  (R.rep y i, N.graphData i (offset (P.u i) y))

/-- The stored radius is the radius of the actual transformed observation. -/
theorem Route.datum_radius (y : Y) (i : ι) :
    (R.datum N y i).2.2 =
      offsetRadius (offset (directionImage N.A (P.u i)) (affineColumns N.A N.R N.T y)) := by
  simp only [datum, Normalization.graphData, offsetHomeomorph_offset]

variable {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  (t : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → T)

/-- The complete single observation, including a point-measurable base. -/
noncomputable def Route.singleData (y : Y) (i : ι) : T × D := (t y, R.datum N y i)

/-- The complete paired observation on the common base. -/
noncomputable def Route.pairData (y : Y) (i : ι × ι) : T × D × D :=
  (t y, R.datum N y i.1, R.datum N y i.2)

/-- Both recorded laws on the enlarged spaces exist, with the support
property applying to every measurable condition holding on all observations. -/
theorem Route.exists_lifted (ht : Measurable t) :
    (∃ ξ : FiniteMeasure (T × D), ξ.Observes P.pointLaw P.p (R.singleData N t)) ∧
    (∃ η : FiniteMeasure (T × D × D),
      η.Observes P.pointLaw (fun y i => R.weights y i.1 i.2) (R.pairData N t)) := by
  have hm (i : ι) : Measurable (fun y => R.datum N y i) :=
    (R.measurable_rep i).prodMk ((N.continuous_graphData i).measurable.comp
      (continuous_offset (P.u i)).measurable)
  constructor
  · exact FiniteMeasure.exists_observes _ (fun i => ht.prodMk (hm i))
      (fun i => P.meas.eval (a := i)) P.nonneg (fun y => (P.prob y).le)
  · have : BorelSpace (D × D) := by infer_instance
    refine FiniteMeasure.exists_observes _ (fun i => ht.prodMk ((hm i.1).prodMk (hm i.2)))
      (fun i => (R.mγ.eval (a := i.1)).eval (a := i.2))
      (fun y _ => (R.valid y).feasible.nonneg _ _) ?_
    intro y
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum (fun i _ => (R.valid y).feasible.row i)).trans_eq (P.prob y)

/-- Forget the lifts and offset, retaining just the base and single
Hopf transform. This is the record used in the single posterior theorem. -/
theorem Route.singleData_record {ξ : FiniteMeasure (T × D)}
    (h : ξ.Observes P.pointLaw P.p (R.singleData N t)) :
    (ξ.map (fun x => (x.1, H x.2.1))).Records P.pointLaw t R.single := by
  intro f g
  have hm : Measurable (fun x : T × D => (x.1, H x.2.1)) := measurable_fst.prodMk
    ((H).continuous.measurable.comp measurable_snd.fst)
  erw [FiniteMeasure.toMeasure_map, integral_map hm.aemeasurable
    ((f.continuous.measurable.comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)).aestronglyMeasurable]
  let F : (T × D) →ᵇ ℝ := f.compContinuous ⟨Prod.fst,continuous_fst⟩ *
    g.compContinuous ⟨fun x : T × D => H x.2.1, by fun_prop⟩
  refine (h.integral F).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  change _ = f (t y) * ∫ v, g v ∂((directionLaw (R.rep y) (P.nonneg y) (P.prob y)).map
      (H) : Measure Z)
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (H).continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_directionLaw, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The corresponding projection of the coupled observations gives the
full conditional pair record, preserving the missing mass. -/
theorem Route.pairData_record {η : FiniteMeasure (T × D × D)}
    (h : η.Observes P.pointLaw (fun y i => R.weights y i.1 i.2) (R.pairData N t)) :
    (η.map (fun x => (x.1, H x.2.1.1, H x.2.2.1))).Records P.pointLaw t R.pair := by
  intro f g
  have hm : Measurable (fun x : T × D × D => (x.1, H x.2.1.1, H x.2.2.1)) :=
    measurable_fst.prodMk (((H).continuous.measurable.comp measurable_snd.fst.fst).prodMk
      ((H).continuous.measurable.comp measurable_snd.snd.fst))
  erw [FiniteMeasure.toMeasure_map, integral_map hm.aemeasurable
    ((f.continuous.measurable.comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)).aestronglyMeasurable]
  let F : (T × D × D) →ᵇ ℝ := f.compContinuous ⟨Prod.fst,continuous_fst⟩ *
    g.compContinuous ⟨fun x => (H x.2.1.1, H x.2.2.1),
      ((H).continuous.comp continuous_snd.fst.fst).prodMk
        ((H).continuous.comp continuous_snd.snd.fst)⟩
  refine (h.integral F).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  erw [Fintype.sum_prod_type, integral_directionPairLaw (R.rep y)
    (R.valid y).feasible.nonneg g, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm _ _ _

end PriceEntropy.BlockLaw

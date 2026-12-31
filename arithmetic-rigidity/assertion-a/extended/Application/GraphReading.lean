module

public import Application.RadialLimit
import Mathlib.Tactic.FinCases

/-!
# Full graph observations on the compact space
The vector offset is recovered from the base and the unit lift.
Only its norm needed to be carried through the boundary argument.
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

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

local notation "Obs" => X × X × Set.Icc (0:ℝ) 1
local notation "Base" => RadialBase K
local notation "Sing" => Base × Obs
local notation "Pair" => Base × Obs × Obs
local notation "Graph" => X × V

private theorem cont_graph :
    Continuous (fun x : X × Y => (x.1,offset x.1.val x.2)) := by
  refine continuous_fst.prodMk ?_
  unfold offset
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => K)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The full graph coordinate of a lifted record, defined arbitrarily at infinity. -/
noncomputable def readGraph (x : Sing) : Graph :=
  (x.2.2.1,offset x.2.2.1.val x.1.recover.2)

/-- Both graph coordinates are read using the very same point. -/
noncomputable def readGraphs (x : Pair) : Graph × Graph :=
  (readGraph (x.1,x.2.1),readGraph (x.1,x.2.2))

theorem measurable_readGraph (K : Type*) [RCLike K] :
    Measurable (readGraph (K := K)) :=
  (cont_graph (K := K)).measurable.comp
    (measurable_snd.snd.fst.prodMk (((RadialBase.measurable_recover K).comp measurable_fst).snd))

theorem measurable_readGraphs (K : Type*) [RCLike K] :
    Measurable (readGraphs (K := K)) :=
  ((measurable_readGraph K).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_readGraph K).comp (measurable_fst.prodMk measurable_snd.snd))

theorem continuousAt_readGraph {x : Sing} (hx : x.1.L.det ≠ 0 ∧ ‖x.1.D‖ ≠ 1) :
    ContinuousAt readGraph x :=
  (cont_graph (K := K)).continuousAt.comp
    (continuous_snd.snd.fst.continuousAt.prodMk
      ((RadialBase.continuousAt_recover hx).comp continuous_fst.continuousAt).snd)

theorem continuousAt_readGraphs {x : Pair} (hx : x.1.L.det ≠ 0 ∧ ‖x.1.D‖ ≠ 1) :
    ContinuousAt readGraphs x :=
  ((continuousAt_readGraph (x := (x.1,x.2.1)) hx).comp (f := fun a : Pair => (a.1, a.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousAt).prodMk
    ((continuousAt_readGraph (x := (x.1,x.2.2)) hx).comp (f := fun a : Pair => (a.1, a.2.2))
      (continuous_fst.prodMk continuous_snd.snd).continuousAt)

/-- Label-dependent encoding of the original graph. -/
noncomputable def Normalization.fullGraph (N : P.Normalization) (i : ι) (s : V) : Graph :=
  (N.rep i,offsetHomeomorph (N.det.trans_ne one_ne_zero) N.invertible N.T (P.ref.unit i) s)

theorem Route.read_single (r : P.Route) (N : P.Normalization) (y : Y) (i : ι) :
    readGraph (r.singleData N (r.radial N) y i) =
      N.fullGraph i (offset (P.u i) y) := by
  unfold readGraph Route.singleData Normalization.fullGraph
  simp only [r.recover_radial,offsetHomeomorph_offset]
  rfl

end PriceEntropy.BlockLaw

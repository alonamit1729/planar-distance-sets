module

public import Application.ProjectiveLists
public import Reusable.Analysis.HopfPhase
import Reusable.MeasureTheory.CompactSelection

/-!
# Choosing unit representatives for projective graph labels
A Borel section suffices for recoding a pair after taking the weak limit.
We use compact selection on the closed graph of the Hopf projection.
-/

public section

open Metric EuclideanGeometry MeasureTheory

namespace PriceEntropy

variable (K : Type*) [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)

private theorem has_hopfSection :
    ∃ s : Z → X, Measurable s ∧ ∀ z, hopfProjection K (s z) = z := by
  let S : Set (Z × X) := {p | hopfProjection K p.2 = p.1}
  have hc : IsClosed S :=
    isClosed_eq ((hopfProjection K).continuous.comp continuous_snd) continuous_fst
  have he (z : Z) : ∃ w : X, (id z,w) ∈ S := by
    obtain ⟨u, hu, hu'⟩ := exists_hopfCoords z.val (mem_sphere_zero_iff_norm.mp z.prop)
    exact ⟨⟨u,mem_sphere_zero_iff_norm.mpr hu⟩, Subtype.ext hu'⟩
  let b := (stdOrthonormalBasis ℝ V).repr
  exact exists_measurable_selection_of_isClosed hc measurable_id he
    (fun i (x : X) => b x.val i)
    (fun i => (PiLp.continuous_apply 2 _ i).comp (b.continuous.comp continuous_subtype_val))
    (fun _ _ hh => Subtype.ext (b.injective (PiLp.ext fun i => congrFun hh i)))

/-- A Borel choice of unit lift, fixed independently of all laws. -/
noncomputable def hopfSection : Z → X := (has_hopfSection K).choose

theorem measurable_hopfSection : Measurable (hopfSection K) :=
  (has_hopfSection K).choose_spec.1

theorem hopfProjection_section (z : Z) : hopfProjection K (hopfSection K z) = z :=
  (has_hopfSection K).choose_spec.2 z

end PriceEntropy

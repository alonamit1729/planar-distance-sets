module

public import Application.HopfSection
public import Application.Offset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Measurable recoding of lifted graph labels
For a fixed projective direction, a change of unit lift multiplies
both components of its offset by precisely the phase of that change.
This makes the graph in the chosen section a function of a single
lifted graph, independent of the point used to form it.
-/

@[expose] public section

open Metric EuclideanGeometry MeasureTheory

namespace PriceEntropy

variable (K : Type*) [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)

/-- Given the lift and vector offset, replace the lift by the Hopf
direction and express the offset with respect to the fixed section. -/
noncomputable def canonGraph (p : X × V) : Z × V :=
  let z := hopfProjection K p.1
  (z, inner K p.1.val (hopfSection K z).val • p.2)

theorem measurable_canonGraph : Measurable (canonGraph K) := by
  have hm : Measurable (fun p : X × V => hopfProjection K p.1) :=
    (hopfProjection K).continuous.measurable.comp measurable_fst
  have hc : Continuous (fun p : V × V => inner K p.1 p.2) :=
    continuous_fst.inner continuous_snd
  have hi : Measurable (fun p : X × V => inner K p.1.val
      (hopfSection K (hopfProjection K p.1)).val) :=
    hc.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      (((measurable_hopfSection K).comp hm).subtype_val))
  exact hm.prodMk (hi.smul measurable_snd)

private theorem offset_phase (a : K) (w : V) (y : V × V) :
    offset (a • w) y = a • offset w y := by
  ext i
  fin_cases i <;> simp [offset] <;> ring

/-- On every graph observation the recoded vector is the exact offset of
the canonical unit representative. This includes zero offsets. -/
theorem canonGraph_offset (w : X) (y : V × V) :
    canonGraph K (w,offset w.val y) =
      (hopfProjection K w, offset (hopfSection K (hopfProjection K w)).val y) := by
  let v := hopfSection K (hopfProjection K w)
  have he : hopfCoords w.val = hopfCoords v.val :=
    congrArg Subtype.val (hopfProjection_section K (hopfProjection K w)).symm
  have hs := inner_smul_of_hopfCoords_eq (mem_sphere_zero_iff_norm.mp w.prop)
    (mem_sphere_zero_iff_norm.mp v.prop) he
  refine Prod.ext rfl ?_
  change inner K w.val v.val • offset w.val y = offset v.val y
  rw [← offset_phase, hs]

variable {K}
local notation "S" => hopfSection K
local notation "Y" => V × V

/-- A projective graph label, without retaining a matrix or a phase. -/
noncomputable def planeLabel (p : (Y) × Z) : Z × V :=
  (p.2, offset (S p.2).val p.1)

variable (K) in
theorem measurable_planeLabel :
    Measurable (planeLabel (K := K)) := by
  have ho : Continuous (fun x : V × V × V => offset x.1 x.2) := by
    unfold offset
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => K)).comp ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact measurable_snd.prodMk (ho.measurable.comp
    (((measurable_hopfSection K).comp measurable_snd).subtype_val.prodMk measurable_fst))

end PriceEntropy

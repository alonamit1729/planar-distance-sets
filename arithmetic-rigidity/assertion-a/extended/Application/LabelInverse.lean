module

public import Application.PlaneEquivalence
public import Application.RowShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Recovering a common point from two labels

Two distinct projective directions are a basis for the column space.
Use Cramer's rule in each column with the same denominator. The formula
extends measurably by zero on the exceptional diagonal.
-/

@[expose] public section

open MeasureTheory Metric

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => (V × V)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "S" => hopfSection K
local notation "P" => ((Z × V) × (Z × V))

/-- The common point recovered from two offset rows, with both directions
retained. On the diagonal the recovered point is zero. -/
noncomputable def undoLabels (p : P) : (Z × Z) × Y :=
  let u := p.1.1
  let v := p.2.1
  let col := fun i : Fin 2 =>
    (sectionDet u v)⁻¹ • (p.1.2 i • (S v).val - p.2.2 i • (S u).val)
  ((u, v), col 0, col 1)

variable (K)

/-- Joint measurability includes coincident directions. -/
theorem measurable_undoLabels : Measurable (undoLabels (K := K)) := by
  have hs : Measurable (fun u : Z => (S u).val) :=
    measurable_subtype_coe.comp (measurable_hopfSection K)
  have he (i : Fin 2) : Measurable (fun x : V => x i) := (PiLp.continuous_apply 2 _ i).measurable
  have hu : Measurable (fun p : P => (S p.1.1).val) := hs.comp measurable_fst.fst
  have hv : Measurable (fun p : P => (S p.2.1).val) := hs.comp measurable_snd.fst
  have hd : Measurable (fun p : P => sectionDet p.1.1 p.2.1) :=
    (((he 0).comp hu).mul ((he 1).comp hv)).sub (((he 1).comp hu).mul ((he 0).comp hv))
  have hc (i : Fin 2) : Measurable (fun p : P => (sectionDet p.1.1 p.2.1)⁻¹ •
      (p.1.2 i • (S p.2.1).val - p.2.2 i • (S p.1.1).val)) :=
    hd.inv.smul ((((he i).comp measurable_fst.snd).smul hv).sub
      (((he i).comp measurable_snd.snd).smul hu))
  exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk ((hc 0).prodMk (hc 1))

variable {K}

private theorem recover_column {u v : Z} (huv : u ≠ v) (x : V) :
    (sectionDet u v)⁻¹ • ((-(S u).val 1 * x 0 + (S u).val 0 * x 1) • (S v).val -
      (-(S v).val 1 * x 0 + (S v).val 0 * x 1) • (S u).val) = x := by
  rw [inv_smul_eq_iff₀ (sectionDet_ne huv)]
  ext i
  fin_cases i <;> simp [sectionDet] <;> ring

/-- The reconstruction is exact for any common point off the direction diagonal. -/
theorem undoLabels_uniformLabels (p : (Z × Z) × Y) (hp : p.1.1 ≠ p.1.2) :
    undoLabels (uniformLabels p) = p :=
  Prod.ext rfl (Prod.ext (recover_column hp p.2.1) (recover_column hp p.2.2))

/-- Every pair of labels with distinct directions arises from a common point. -/
theorem uniformLabels_undoLabels (p : P) (hp : p.1.1 ≠ p.2.1) :
    uniformLabels (undoLabels p) = p := by
  have hd := sectionDet_ne hp
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;>
    ext i <;> fin_cases i <;>
    simp [uniformLabels, undoLabels, planeRow, offset] <;>
    field_simp [hd] <;> unfold sectionDet <;> ring

end PriceEntropy

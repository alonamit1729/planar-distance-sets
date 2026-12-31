module

public import Application.RowShear
public import Application.ColumnDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recovering columns and spanning rows from distinct directions

The determinant of two unit representatives vanishes exactly on the
projective diagonal. Off that diagonal a third distinct row combines the
first two with both coefficients nonzero. Testing two such rows on the
same vector recovers the value of the column operator on that vector.
-/

public section

open Metric EuclideanGeometry

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => (V × V)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "S" => hopfSection K

/-- Every third direction gives a fixed linear combination of the two
offset rows. Both coefficients are nonzero, independently of the point. -/
theorem row_combination {u v w : Z} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧ ∀ y : Y,
      planeRow (w,y) = s • planeRow (u,y) + t • planeRow (v,y) :=
  ⟨_,_,rowS_ne huv hwv,rowT_ne huv hwu,planeRow_eq huv w⟩

private theorem row_eval (u : Z) (y : Y) (a : V) :
    planeRow (u,y) 0 * a 0 + planeRow (u,y) 1 * a 1 =
      -(S u).val 1 * columnOperator y a 0 + (S u).val 0 * columnOperator y a 1 := by
  simp [planeRow, offset, columnOperator_apply]
  ring

/-- Agreement of two distinct offset rows on a vector gives agreement of
the original two column operators on that vector. -/
theorem column_eq_of_rows {u v : Z} (huv : u ≠ v) {y y' : Y} {a : V}
    (h₁ : planeRow (u,y) 0 * a 0 + planeRow (u,y) 1 * a 1 =
      planeRow (u,y') 0 * a 0 + planeRow (u,y') 1 * a 1)
    (h₂ : planeRow (v,y) 0 * a 0 + planeRow (v,y) 1 * a 1 =
      planeRow (v,y') 0 * a 0 + planeRow (v,y') 1 * a 1) :
    columnOperator y a = columnOperator y' a := by
  simp only [row_eval] at h₁ h₂
  ext i
  apply mul_left_cancel₀ (sectionDet_ne huv)
  unfold sectionDet
  fin_cases i
  · linear_combination (norm := ring!) (S v).val 0 * h₁ - (S u).val 0 * h₂
  · linear_combination (norm := ring!) (S v).val 1 * h₁ - (S u).val 1 * h₂

end PriceEntropy

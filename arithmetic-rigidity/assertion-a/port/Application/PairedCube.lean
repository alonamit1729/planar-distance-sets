module

public import Application.TangentFrame
public import Reusable.Order.GridRefinement

/-!
# Using the same translated grid on both point coordinates
-/

@[expose] public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ} {Y γ : Type}
    {L : ℕ} (p : ∀ n, PointBlock (K n) Y γ Q)

local notation "D" => Module.finrank ℝ (Past K L)
local notation "d" => Module.finrank ℝ (TangentSum K L)

/-- Magnify just the point coordinates, preserving the orthogonal chart
and the comparison directions for every motion. -/
noncomputable def PointBlock.rescale {k : Type} [RCLike k] (p : PointBlock k Y γ Q)
    (s : ℝ) : PointBlock k Y γ Q :=
  {p with point := fun x => s • p.point x}

theorem pointPrefix_rescale (s : ℝ) (x : Y) :
    pointPrefix (fun n => (p n).rescale s) L x = s • pointPrefix p L x := rfl

/-- Choose axes on the paired space. Their grid indices determine exactly
the ordered pair of point indices, at every spacing simultaneously.
The paired axes of rescaled observations are multiplied by the same factor. -/
theorem exists_paired_cube (e : TangentSum K L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (o : Fin d → ℝ) :
    ∃ (cube : Past K L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
      (v : Y × Y → Fin D → ℝ) (u : Fin D → ℝ),
      (∀ (s : ℝ) a i, cube (pairPrefix (fun n => (p n).rescale s) L a) i = s * v a i) ∧
      ∀ δ a b, gridIndex u δ (v a) = gridIndex u δ (v b) ↔
        let g x := gridIndex o δ (e (pointPrefix p L x))
        (g a.1,g a.2) = (g b.1,g b.2) := by
  let f : (Fin d ⊕ Fin d) ≃ Fin D := Fintype.equivOfCardEq (by simp [paired_dimension,two_mul])
  let c := (LinearIsometryEquiv.withLpProdCongr 2 e e).trans
    ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ℝ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f))
  let w (x : Y) := e (pointPrefix p L x)
  let v (a : Y × Y) (i : Fin D) := Sum.elim (w a.1) (w a.2) (f.symm i)
  let u (i : Fin D) := Sum.elim o o (f.symm i)
  refine ⟨(pairedEndpoints p L).trans c,v,u,?_,?_⟩
  · intro s a i
    change c (pairedEndpoints (fun n => (p n).rescale s) L
      (pairPrefix (fun n => (p n).rescale s) L a)) i = _
    rw [pairedEndpoints_pairPrefix,pointPrefix_rescale,pointPrefix_rescale]
    change c (s • toLp 2 (pointPrefix p L a.1,pointPrefix p L a.2)) i = _
    rw [map_smul]
    change s * Sum.rec (motive := fun _ => ℝ) (w a.1) (w a.2) (f.symm i) = _
    simp only [v]
    cases f.symm i <;> rfl
  · intro δ a b
    simp only [Prod.mk.injEq,funext_iff,gridIndex,v,u,w]
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (f (.inl i)),fun i => by simpa using h (f (.inr i))⟩
    · rintro ⟨h,k⟩ i
      cases f.symm i with
      | inl j => exact h j
      | inr j => exact k j
end PriceEntropy

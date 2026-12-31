module

public import Reusable.MeasureTheory.OrthogonalFibers
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Orthogonal frames adapted to a prescribed subspace

Choose coordinates on a subspace and its orthogonal complement with
prescribed target spaces. The second coordinate labels the affine translates
of the prescribed subspace.
-/

public section

open Module

namespace LinearIsometryEquiv

variable {X T N : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ T] [FiniteDimensional ℝ N]

/-- Adapt an orthogonal splitting into prescribed coordinate spaces to a
given subspace of matching dimension. Its translates are exactly the fibres
of the second coordinate. -/
theorem exists_firstSubspace_eq (P : Submodule ℝ X)
    (hX : finrank ℝ X = finrank ℝ T + finrank ℝ N) (hP : finrank ℝ P = finrank ℝ T) :
    ∃ e : X ≃ₗᵢ[ℝ] WithLp 2 (T × N), e.firstSubspace = P ∧
      ∀ x z, (e x).snd = (e z).snd ↔ x - z ∈ P := by
  have hN : finrank ℝ Pᗮ = finrank ℝ N := by
    have h := P.finrank_add_finrank_orthogonal
    omega
  let F : P ≃ₗᵢ[ℝ] T := ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)).repr.trans
    (stdOrthonormalBasis ℝ T).repr.symm
  let G : Pᗮ ≃ₗᵢ[ℝ] N := ((stdOrthonormalBasis ℝ Pᗮ).reindex (finCongr hN)).repr.trans
    (stdOrthonormalBasis ℝ N).repr.symm
  let e := P.orthogonalDecomposition.trans (withLpProdCongr 2 F G)
  have he : e.firstSubspace = P := by
    ext x
    change G (P.orthogonalDecomposition x).snd = 0 ↔ x ∈ P
    rw [G.map_eq_zero_iff, P.snd_orthogonalDecomposition_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, P.orthogonal_orthogonal]
  refine ⟨e, he, fun x z => ?_⟩
  rw [← he, mem_firstSubspace, map_sub]
  exact sub_eq_zero.symm

/-- A half-dimensional plane admits a frame with both coordinates in
the same real inner product space of the prescribed dimension. -/
theorem exists_plane_frame (P : Submodule ℝ X)
    (hX : finrank ℝ X = 2 * finrank ℝ T) (hP : finrank ℝ P = finrank ℝ T) :
    ∃ e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T), e.firstSubspace = P ∧
      ∀ x z, (e x).snd = (e z).snd ↔ x - z ∈ P :=
  exists_firstSubspace_eq P (hX.trans (two_mul _)) hP

end LinearIsometryEquiv

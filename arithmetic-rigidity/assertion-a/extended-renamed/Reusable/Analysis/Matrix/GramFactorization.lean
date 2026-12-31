module

public import Reusable.LinearAlgebra.Matrix.SingularDichotomy
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indecomposability of the determinant of a shifted Gram matrix

For a two-by-two real or complex matrix, the determinant of the identity plus its
Gram matrix cannot factor across a nontrivial additive splitting. Doubling a singular
input gives the obstruction, without classifying complementary subspaces.
-/

public section

namespace Matrix

variable {K : Type*} [RCLike K]
local notation "M" => Matrix (Fin 2) (Fin 2) K

/-- Expansion of the determinant of a shifted Gram matrix in dimension two. -/
theorem det_one_add_mul_conjTranspose_fin_two (Z : M) :
    (1 + Z * Zᴴ).det = ((1 + ((∑ i, ∑ j, ‖Z i j‖ ^ 2) + ‖Z.det‖ ^ 2) : ℝ) : K) := by
  have aux (A : M) : (1 + A).det = 1 + (A 0 0 + A 1 1 + A.det) := by
    simp [det_fin_two, Matrix.add_apply]
    ring
  rw [aux, det_mul, det_conjTranspose]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def,
    RCLike.mul_conj, RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_pow]

private noncomputable def gramExcess (Z : M) : ℝ :=
  (∑ i, ∑ j, ‖Z i j‖ ^ 2) + ‖Z.det‖ ^ 2

private theorem gramExcess_nonneg (Z : M) : 0 ≤ gramExcess Z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)

private theorem zero_of_gramExcess_eq_zero {Z : M} (h : gramExcess Z = 0) : Z = 0 := by
  have hs : (∑ i, ∑ j, ‖Z i j‖ ^ 2) = 0 := by
    apply le_antisymm
    · exact (le_add_of_nonneg_right (sq_nonneg ‖Z.det‖)).trans h.le
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  ext i j
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hs i (Finset.mem_univ _)
  have entry := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp row j (Finset.mem_univ _)
  simpa using entry

private theorem gramExcess_double (Z : M) :
    gramExcess (Z + Z) = 4 * gramExcess Z + 12 * ‖Z.det‖ ^ 2 := by
  have hadd (z : K) : ‖z + z‖ = 2 * ‖z‖ := by rw [← two_mul, norm_mul, RCLike.norm_two]
  have hd : (Z + Z).det = (2 : K) ^ 2 * Z.det := by
    rw [← two_smul K Z, det_smul, Fintype.card_fin]
  simp only [gramExcess, hd, norm_mul, norm_pow, RCLike.norm_two, Fin.sum_univ_two,
    Matrix.add_apply, hadd]
  ring

/-- If the determinant of the shifted Gram matrix factors along an additive map and
its complement, that map is zero or the identity. The map need not be a projection. -/
theorem eq_zero_or_eq_id_of_det_one_add_mul_conjTranspose (T : M →+ M)
    (h : ∀ Z : M, (1 + Z * Zᴴ).det =
      (1 + T Z * (T Z)ᴴ).det * (1 + (Z - T Z) * (Z - T Z)ᴴ).det) :
    T = 0 ∨ T = AddMonoidHom.id _ := by
  have hf (Z : M) :
      1 + gramExcess Z = (1 + gramExcess (T Z)) * (1 + gramExcess (Z - T Z)) := by
    apply RCLike.ofReal_injective (K := K)
    rw [RCLike.ofReal_mul]
    simpa only [det_one_add_mul_conjTranspose_fin_two, gramExcess] using h Z
  apply eq_zero_or_eq_id_of_det_eq_zero
  intro Z hZ
  have bound (A : M) : 1 + 4 * gramExcess A ≤ 1 + gramExcess (A + A) := by
    rw [gramExcess_double]
    linarith [sq_nonneg ‖A.det‖]
  have lower := mul_le_mul (bound (T Z)) (bound (Z - T Z))
    (by linarith [gramExcess_nonneg (Z - T Z)])
    (by linarith [gramExcess_nonneg (T Z + T Z)])
  have h2 := hf (Z + Z)
  rw [map_add, add_sub_add_comm, gramExcess_double, hZ, norm_zero] at h2
  have hp : gramExcess (T Z) * gramExcess (Z - T Z) ≤ 0 := by
    linarith only [lower, h2, hf Z]
  rcases mul_eq_zero.mp (le_antisymm hp
    (mul_nonneg (gramExcess_nonneg _) (gramExcess_nonneg _))) with h0 | h1
  · exact Or.inl (zero_of_gramExcess_eq_zero h0)
  · exact Or.inr (sub_eq_zero.mp (zero_of_gramExcess_eq_zero h1)).symm

end Matrix

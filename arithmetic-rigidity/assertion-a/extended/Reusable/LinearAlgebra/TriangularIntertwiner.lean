module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.Card

/-!
# Transporting a diagonal action through a lower triangular change of basis

Forward substitution applied to the columns of the inverse identifies the
action on each successive quotient of the coordinate flag. The diagonal
entries of the change of basis are automatically nonzero.
-/

public section

namespace ContinuousLinearEquiv

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Conjugating coordinatewise multiplication by a lower triangular
equivalence preserves lower triangularity and the ordered diagonal. -/
theorem lowerTriangular_intertwine
    (T : (ι → 𝕜) ≃L[𝕜] (ι → 𝕜)) (M : (ι → 𝕜) →L[𝕜] (ι → 𝕜)) (u : ι → 𝕜)
    (hT : ∀ i j, i < j → T (Pi.single j 1) i = 0)
    (hact : ∀ x, M (T x) = T (u * x)) :
    (∀ i j, i < j → M (Pi.single j 1) i = 0) ∧ (∀ i, M (Pi.single i 1) i = u i) := by
  have hrow (i : ι) (x : ι → 𝕜) (hx : ∀ k, k < i → x k = 0) :
      T x i = x i * T (Pi.single i 1) i := by
    have he : x = ∑ j, x j • (Pi.single j 1 : ι → 𝕜) := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    conv_lhs => rw [he]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul]
    · intro j _ hji
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hx j h, zero_mul]
      · rw [hT i j h, mul_zero]
  have hsymm : ∀ i j, i < j → T.symm (Pi.single j 1) i = 0 := by
    intro i
    induction i using (wellFounded_lt (α := ι)).induction with
    | h i ih =>
      have hcol (j : ι) (hij : i ≤ j) :
          T.symm (Pi.single j 1) i * T (Pi.single i 1) i = (Pi.single j 1 : ι → 𝕜) i := by
        rw [← hrow i (T.symm (Pi.single j 1)) (fun k hk => ih k hk j (hk.trans_le hij)),
          T.apply_symm_apply]
      have hne : T (Pi.single i 1) i ≠ 0 :=
        right_ne_zero_of_mul (by rw [hcol i le_rfl, Pi.single_eq_same]; exact one_ne_zero)
      intro j hij
      have he := hcol j hij.le
      rw [Pi.single_eq_of_ne hij.ne] at he
      exact (mul_eq_zero.mp he).resolve_right hne
  have hentry (i j : ι) (hij : i ≤ j) :
      M (Pi.single j 1) i = u i * (Pi.single j 1 : ι → 𝕜) i := by
    have h := hact (T.symm (Pi.single j 1))
    rw [T.apply_symm_apply] at h
    have hz (k) (hk : k < i) := hsymm k j (hk.trans_le hij)
    have hmul (k) (hk : k < i) : (u * T.symm (Pi.single j 1)) k = 0 := by
      rw [Pi.mul_apply, hz k hk, mul_zero]
    rw [h, hrow i _ hmul,
      Pi.mul_apply, mul_assoc, ← hrow i _ hz, T.apply_symm_apply]
  constructor
  · intro i j hij
    rw [hentry i j hij.le, Pi.single_eq_of_ne hij.ne, mul_zero]
  · intro i
    rw [hentry i i le_rfl, Pi.single_eq_same, mul_one]

end ContinuousLinearEquiv

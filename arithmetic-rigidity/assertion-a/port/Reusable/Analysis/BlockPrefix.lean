module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Factoring a row of a strictly lower triangular block operator

The summands need not be identical, or finite dimensional. A row of the
operator factors through the preceding summands with no increase in norm.
-/

@[expose] public section

open WithLp Finset

namespace PiLp

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : ℕ → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {m n : ℕ}

/-- Extend a finite initial segment of a dependent Hilbert sum by zero. -/
noncomputable def extendPrefix (h : m ≤ n) :
    (PiLp 2 fun j : Fin m => E j.val) →ₗᵢ[𝕜] (PiLp 2 fun j : Fin n => E j.val) where
  toFun x := toLp 2 fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else 0
  map_add' x y := PiLp.ext fun i => by
    simp only [PiLp.add_apply]
    split <;> simp
  map_smul' r x := PiLp.ext fun i => by
    simp only [RingHom.id_apply,PiLp.smul_apply]
    split <;> simp
  norm_map' x := by
    symm
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Fintype.sum_of_injective (Fin.castLE h) (fun _ _ he => Fin.ext (congrArg (@Fin.val n) he))
    · intro i hi
      have hn : ¬ i.val < m := fun h' => hi ⟨⟨i.val,h'⟩, rfl⟩
      simp [hn]
    · intro i
      simp [i.isLt]

variable {𝕜 E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An operator annihilating the summands from index m onwards is
determined by the first m components. The induced operator can be
chosen with norm no larger than that of the original map. -/
theorem exists_factor_prefix (h : m ≤ n)
    (T : (PiLp 2 fun j : Fin n => E j.val) →L[𝕜] F)
    (ht : ∀ j : Fin n, m ≤ j.val → ∀ v, T (PiLp.single 2 j v) = 0) :
    ∃ S : (PiLp 2 fun j : Fin m => E j.val) →L[𝕜] F, ‖S‖ ≤ ‖T‖ ∧
      ∀ x : PiLp 2 (fun j : Fin n => E j.val), S (toLp 2 fun j => x (Fin.castLE h j)) = T x := by
  let U := extendPrefix 𝕜 E h
  refine ⟨T.comp U.toContinuousLinearMap, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
      fun x => (T.le_opNorm (U x)).trans_eq (by rw [U.norm_map])
  intro x
  let y := U (toLp 2 fun j => x (Fin.castLE h j))
  change T y = T x
  rw [← sub_eq_zero, ← map_sub]
  have hs : y - x = ∑ i, PiLp.single 2 i ((y-x) i) := by
    apply PiLp.ext
    intro j
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hi
      exact PiLp.single_eq_of_ne 2 (Ne.symm hi) _
    · simp
  rw [hs, map_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < m
  · have hz : (y-x) j = 0 := by
      simp only [PiLp.sub_apply, y, U, extendPrefix, LinearIsometry.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk,dite_eq_left hj]
      exact sub_self _
    rw [hz, (PiLp.single_eq_zero_iff _ _).mpr rfl, map_zero]
  · exact ht j (le_of_not_gt hj) _

end PiLp


module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Absorbing diagonal changes in a triangular chart
-/

public section

namespace ContinuousLinearEquiv

variable {ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜]

local notation "V" => (ι → 𝕜)

/-- Undo an independent translation and nonzero scaling of each input
coordinate. Lower triangularity and the intertwining of diagonal actions
are preserved, without a bound on the coordinate changes. -/
theorem exists_triangular_affine_div (T : V ≃L[𝕜] V) (c b d : V)
    (hd : ∀ i, d i ≠ 0) (ht : ∀ i j, i < j → T (Pi.single j 1) i = 0) :
    ∃ (A : V ≃L[𝕜] V) (a : V),
      (∀ i j, i < j → A (Pi.single j 1) i = 0) ∧
      (∀ x : V, A x + a = T (fun i => (x i-b i)/d i) + c) ∧
      ∀ (M : V →L[𝕜] V) (u : V), (∀ x, M (T x) = T (u*x)) →
        ∀ x, M (A x) = A (u*x) := by
  let D : V ≃L[𝕜] V :=
    (LinearEquiv.piCongrRight
      (φ := fun _ : ι => 𝕜) (ψ := fun _ : ι => 𝕜)
      (fun i => LinearEquiv.smulOfNeZero 𝕜 𝕜 (d i)⁻¹ (inv_ne_zero (hd i)))).toContinuousLinearEquiv
  have hD (x : V) (i : ι) : D x i = (d i)⁻¹ * x i := rfl
  refine ⟨D.trans T, c - T (D b), ?_, ?_, ?_⟩
  · intro i j hij
    have hcol : D (Pi.single j 1) = (d j)⁻¹ • (Pi.single j 1 : V) := by
      funext k
      rw [hD, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · rw [hk]
      · rw [Pi.single_eq_of_ne hk, mul_zero, mul_zero]
    change T (D (Pi.single j 1)) i = 0
    rw [hcol, _root_.map_smul, Pi.smul_apply, ht i j hij, smul_zero]
  · intro x
    have he : (fun i => (x i-b i)/d i) = D x - D b := by
      funext i
      rw [Pi.sub_apply, hD, hD, div_eq_inv_mul, mul_sub]
    change T (D x) + (c - T (D b)) = _
    rw [he, _root_.map_sub, ← add_sub_assoc, add_comm (T (D x)) c, add_sub_assoc, add_comm]
  · intro M u hM x
    have he : u * D x = D (u*x) := by
      funext i
      rw [Pi.mul_apply, hD, hD, Pi.mul_apply, mul_left_comm]
    exact (hM (D x)).trans (congrArg T he)

end ContinuousLinearEquiv

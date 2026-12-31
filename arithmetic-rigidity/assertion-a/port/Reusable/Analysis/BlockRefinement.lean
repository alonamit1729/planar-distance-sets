module

public import Reusable.Analysis.BlockTransport
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Refining triangular blocks in a finite Euclidean sum

A quotient is decomposed into several consecutive summands. Only the
transformed diagonal and upper entries within the quotient require
approximation estimates. All entries strictly below the new diagonal
are bounded through the norm of the conjugated operator.
-/

public section

open PiLp

namespace LinearIsometryEquiv

variable {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m q : ℕ}
local notation "H" => PiLp 2 (fun _ : Fin q => X)
local notation "K" => PiLp 2 (fun _ : Fin (m*q) => X)
local notation "J" => PiLp 2 (fun _ : Fin m => H)
local notation "e" => (finProdFinEquiv (m := m) (n := q))

private noncomputable def flattenBlocks (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (m q : ℕ) :
    (PiLp 2 fun _ : Fin m => PiLp 2 fun _ : Fin q => X) ≃ₗᵢ[𝕜]
      PiLp 2 fun _ : Fin (m*q) => X :=
  (piLpCurry 𝕜 2 (fun (_ : Fin m) (_ : Fin q) => X)).symm.trans
    (piLpCongrLeft 2 𝕜 X ((Equiv.sigmaEquivProd (Fin m) (Fin q)).trans finProdFinEquiv))

private theorem flatten_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    (x : J) (i : Fin m) (l : Fin q) :
    flattenBlocks 𝕜 X m q x (e (i,l)) = x i l := by
  change x ((e).symm (e (i,l))).1 ((e).symm (e (i,l))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem pack_single (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    (i : Fin m) (l : Fin q) (t : X) :
    (flattenBlocks 𝕜 X m q).symm (single 2 (e (i,l)) t) = single 2 i (single 2 l t) := by
  apply (flattenBlocks 𝕜 X m q).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro b
  obtain ⟨⟨k,j⟩,rfl⟩ := (e).surjective b
  rw [flatten_apply]
  by_cases hk : k = i
  · subst k
    rw [single_eq_same]
    by_cases hj : j = l
    · subst j
      rw [single_eq_same, single_eq_same]
    · have h : e (i,j) ≠ e (i,l) := fun hx => hj (congrArg Prod.snd ((e).injective hx))
      rw [single_eq_of_ne _ h, single_eq_of_ne _ hj]
  · have h : e (k,j) ≠ e (i,l) := fun hx => hk (congrArg Prod.fst ((e).injective hx))
    rw [single_eq_of_ne _ h, single_eq_of_ne _ hk]
    rfl

private theorem block_le {i k : Fin m} {l j : Fin q} (h : e (i,l) ≤ e (k,j)) :
    i < k ∨ (i = k ∧ l ≤ j) := by
  change l.val + q*i.val ≤ j.val + q*k.val at h
  rcases lt_trichotomy i k with hi|hi|hi
  · exact .inl hi
  · subst k
    exact .inr ⟨rfl, Nat.add_le_add_iff_right.mp h⟩
  · have hj : j.val + q*k.val < l.val + q*i.val := by
      apply (Nat.add_lt_add_right j.isLt _).trans_le
      rw [Nat.add_comm, ← Nat.mul_succ]
      exact (Nat.mul_le_mul_left q hi).trans (Nat.le_add_left _ _)
    exact (hj.not_ge h).elim


variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : Fin m → Type*} [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]

set_option maxHeartbeats 1200000 in
/-- Refine each of the `m` blocks to `q` subblocks in lexicographic order.
A single expanding identification works for every lower triangular operator.
The local error estimate only concerns columns on and above the diagonal
inside a block. These estimates survive refinement without a dimensional
loss or a factor from the condition number. The reference action `D i` is
repeated on the `q` subblocks. Both index sets may be empty. -/
theorem exists_refined_block_transport (U : E ≃ₗᵢ[𝕜] PiLp 2 A)
    (S : ∀ i, A i ≃ₗ[𝕜] H) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i x, ‖x‖ ≤ ‖S i x‖ ∧ ‖S i x‖ ≤ C * ‖x‖) :
    ∃ R : E ≃L[𝕜] K,
      (∀ x i l, R x (e (i,l)) = S i (U x i) l) ∧
      (∀ x, ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ C * ‖x‖) ∧
      ∀ (N : E →L[𝕜] E) (B : ∀ i j, A j →L[𝕜] A i)
        (D : Fin m → X →L[𝕜] X) {δ : ℝ},
        0 ≤ δ → (∀ i j, i < j → B i j = 0) →
        (∀ x i, U (N x) i = ∑ j, B i j (U x j)) →
        (∀ (i : Fin m) (l j : Fin q), l ≤ j → ∀ t : X,
          let x : H := single 2 j t
          ‖S i (B i i ((S i).symm x)) l - D i (x l)‖ ≤ δ * ‖t‖) →
        ∃ M P : K →L[𝕜] K,
          (∀ x, M (R x) = R (N x)) ∧
          (∀ x i, P x i = D ((e).symm i).1 (x i)) ∧
          ‖M‖ ≤ C * ‖N‖ ∧
          (∀ i k l j t, M (single 2 (e (k,j)) t) (e (i,l)) =
            S i (B i k ((S k).symm (single 2 j t))) l) ∧
          (∀ i j, j < i → ∀ t, ‖(M-P) (single 2 j t) i‖ ≤ C * ‖N‖ * ‖t‖) ∧
          (∀ i j, i ≤ j → ∀ t, ‖(M-P) (single 2 j t) i‖ ≤ δ * ‖t‖) := by
  obtain ⟨R₀,hco,hb,hM₀⟩ := U.exists_block_transport (X := fun _ => H) S hC hs
  let F := flattenBlocks 𝕜 X m q
  let R := R₀.trans F.toContinuousLinearEquiv
  have hc (x : E) (i : Fin m) (l : Fin q) :
      R x (e (i,l)) = S i (U x i) l := by
    change flattenBlocks 𝕜 X m q (R₀ x) (e (i,l)) = _
    rw [flatten_apply, hco]
  have hr (x : E) : ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ C * ‖x‖ := by
    change ‖x‖ ≤ ‖F (R₀ x)‖ ∧ ‖F (R₀ x)‖ ≤ C * ‖x‖
    rw [F.norm_map]
    exact hb x
  refine ⟨R,hc,hr,?_⟩
  intro N B D δ hδ htri hact herr
  -- Apply the coarse transport to the exact diagonal on each large block.
  -- No smallness of its full deviation from the final reference is assumed.
  let V (i) := (S i).toContinuousLinearEquivOfBounds C 1
    (fun x => (hs i x).2) (fun y => by
      rw [one_mul]
      exact (hs i ((S i).symm y)).1.trans_eq (by rw [LinearEquiv.apply_symm_apply]))
  let D₀ (i) := (V i).toContinuousLinearMap.comp
    ((B i i).comp (V i).symm.toContinuousLinearMap)
  have hD₀ (i) (x : A i) : ‖S i (B i i x) - D₀ i (S i x)‖ ≤ 0 * ‖S i x‖ := by
    change ‖S i (B i i x) - S i (B i i ((S i).symm (S i x)))‖ ≤ _
    rw [LinearEquiv.symm_apply_apply, sub_self, norm_zero, zero_mul]
  obtain ⟨M₀,_,hcomm,_,hnorm,hcol,_,_⟩ := hM₀ N B D₀ le_rfl htri hact hD₀
  let f := F.toContinuousLinearEquiv
  let M : K →L[𝕜] K := f.toContinuousLinearMap.comp (M₀.comp f.symm.toContinuousLinearMap)
  let P : K →L[𝕜] K := (continuousLinearEquiv 2 𝕜 (fun _ : Fin (m*q) => X)).symm.toContinuousLinearMap.comp
    (.pi fun i => (D ((e).symm i).1).comp (proj 2 _ i))
  have hP (x : K) (i) : P x i = D ((e).symm i).1 (x i) := rfl
  have hM (x : E) : M (R x) = R (N x) := by
    change f (M₀ (f.symm (f (R₀ x)))) = f (R₀ (N x))
    rw [f.symm_apply_apply, hcomm]
  have hbM : ‖M‖ ≤ C * ‖N‖ := by
    refine M.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun x => ?_
    change ‖F (M₀ (F.symm x))‖ ≤ _
    rw [F.norm_map]
    refine (M₀.le_opNorm _).trans ?_
    rw [F.symm.norm_map]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  have hsingle (i k : Fin m) (l j : Fin q) (t : X) :
      M (single 2 (e (k,j)) t) (e (i,l)) = S i (B i k ((S k).symm (single 2 j t))) l := by
    change flattenBlocks 𝕜 X m q (M₀ ((flattenBlocks 𝕜 X m q).symm
      (single 2 (e (k,j)) t))) (e (i,l)) = _
    rw [pack_single, flatten_apply, hcol]
  refine ⟨M,P,hM,hP,hbM,hsingle,?_,?_⟩
  · intro i j hij t
    rw [_root_.sub_apply, PiLp.sub_apply, hP, single_eq_of_ne _ hij.ne', _root_.map_zero, sub_zero]
    refine (norm_apply_le _ _).trans ((M.le_opNorm _).trans ?_)
    rw [norm_single]
    exact mul_le_mul_of_nonneg_right hbM (norm_nonneg _)
  · intro a b hab t
    obtain ⟨⟨i,l⟩,rfl⟩ := (e).surjective a
    obtain ⟨⟨k,j⟩,rfl⟩ := (e).surjective b
    rw [_root_.sub_apply, PiLp.sub_apply, hP, hsingle, Equiv.symm_apply_apply]
    rcases block_le hab with hik | ⟨rfl,hlj⟩
    · have hne : e (i,l) ≠ e (k,j) := fun h => hik.ne (congrArg Prod.fst ((e).injective h))
      rw [single_eq_of_ne _ hne, _root_.map_zero, htri i k hik, _root_.zero_apply,
        _root_.map_zero, PiLp.zero_apply, sub_zero, norm_zero]
      exact mul_nonneg hδ (norm_nonneg _)
    · have hx : (single 2 (β := fun _ : Fin (m*q) => X) (e (i,j)) t) (e (i,l)) =
          (single 2 (β := fun _ : Fin q => X) j t) l := by
        by_cases h : l = j
        · subst l
          rw [single_eq_same, single_eq_same]
        · have hn : e (i,l) ≠ e (i,j) := fun h' => h (congrArg Prod.snd ((e).injective h'))
          rw [single_eq_of_ne _ hn, single_eq_of_ne _ h]
      rw [hx]
      exact herr i l j hlj t

end LinearIsometryEquiv

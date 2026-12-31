module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal blocks of a finite flag

A vector space is expressed as an ordered product of arbitrary modules. In a given inner
product on this space one can choose orthogonal blocks for the same descending flag.
Every operator preserving the flag is lower triangular in both descriptions. The diagonal
compressions have the same induced actions up to fixed similarities, without any assumption
on the condition number of the original change of coordinates.
-/

public section

open Submodule
open scoped InnerProductSpace

namespace LinearEquiv

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [LinearOrder ι] [Fintype ι]
  {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]

set_option maxHeartbeats 800000 in
/-- Orthogonalize the descending flag of a product, preserving all its quotient actions.

The isometry `U` depends only on the original linear coordinates `e`. The equivalence `f i`
identifies the orthogonal block with the original quotient at `i`. For every operator `T`
with induced actions `D i` on these quotients, `B i j` are the orthogonal blocks of `T`.
All blocks have operator norm at most `‖T‖`, and the blocks above the diagonal vanish. -/
theorem exists_orthogonal_blocks (e : E ≃ₗ[𝕜] (∀ i, X i)) :
    ∃ (A : ι → Submodule 𝕜 E) (U : E ≃ₗᵢ[𝕜] PiLp 2 fun i => A i)
      (f : ∀ i, A i ≃ₗ[𝕜] X i),
      (∀ x i, U x i = (A i).orthogonalProjectionOnto x) ∧
      (∀ y, U.symm y = ∑ i, (y i : E)) ∧
      (∀ i (x : A i), f i x = e x i) ∧
      (∀ i (x : A i), ∀ j < i, e x j = 0) ∧
      ∀ (T : E →L[𝕜] E) (D : ∀ i, X i →ₗ[𝕜] X i),
        (∀ i x, (∀ j < i, e x j = 0) → e (T x) i = D i (e x i)) →
        ∃ B : ∀ i j, A j →L[𝕜] A i,
          (∀ i j, ‖B i j‖ ≤ ‖T‖) ∧
          (∀ i j, i < j → B i j = 0) ∧
          (∀ i x, f i (B i i x) = D i (f i x)) ∧
          (∀ x i, U (T x) i = ∑ j, B i j (U x j)) := by
  let V (p : ι → Prop) : Submodule 𝕜 E :=
    { carrier := {x | ∀ j, p j → e x j = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy j hj
        rw [map_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
      smul_mem' := by
        intro c x hx j hj
        rw [map_smul, Pi.smul_apply, hx j hj, smul_zero] }
  let W (i : ι) := V (· ≤ i)
  let A (i : ι) := V (· < i) ⊓ (W i)ᗮ
  have hW (i : ι) : W i ≤ (A i)ᗮ :=
    (W i).le_orthogonal_orthogonal.trans (orthogonal_le inf_le_right)
  have hs (i : ι) (x : E) (hx : ∀ j < i, e x j = 0) :
      e ((A i).orthogonalProjectionOnto x) i = e x i := by
    have hw : W i ≤ V (· < i) := fun _ hy j hj => hy j hj.le
    have hp := (W i).starProjection_apply_mem x
    have hm : x - (W i).starProjection x ∈ A i :=
      ⟨(V (· < i)).sub_mem hx (hw hp), (W i).sub_starProjection_mem_orthogonal x⟩
    rw [coe_orthogonalProjectionOnto_apply,
      eq_starProjection_of_mem_orthogonal hm (by rw [sub_sub_cancel]; exact hW i hp),
      map_sub, Pi.sub_apply, hp i le_rfl, sub_zero]
  let g (i : ι) : A i →ₗ[𝕜] X i :=
    (LinearMap.proj i).comp (e.toLinearMap.comp (A i).subtype)
  have hg (i : ι) : Function.Bijective (g i) := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      have hw : (x : E) ∈ W i := by
        intro j hj
        rcases hj.eq_or_lt with rfl | h
        · exact hx
        · exact x.property.1 j h
      exact Subtype.ext (inner_self_eq_zero.mp (((W i).mem_orthogonal _).mp
        x.property.2 _ hw))
    · intro y
      let z := e.symm (Pi.single i y)
      refine ⟨(A i).orthogonalProjectionOnto z, ?_⟩
      change e ((A i).orthogonalProjectionOnto z) i = y
      rw [hs]
      · simp [z]
      · intro j hj
        simp [z, Pi.single_eq_of_ne hj.ne]
  let f (i : ι) := LinearEquiv.ofBijective (g i) (hg i)
  have ho : OrthogonalFamily 𝕜 (fun i => A i) fun i => (A i).subtypeₗᵢ := by
    intro i j hij x y
    rcases hij.lt_or_gt with h | h
    · exact ((W i).mem_orthogonal' _).mp x.property.2 y
        (fun k hk => y.property.1 k (hk.trans_lt h))
    · exact ((W j).mem_orthogonal _).mp y.property.2 x
        (fun k hk => x.property.1 k (hk.trans_lt h))
  have hint : DirectSum.IsInternal A := by
    rw [ho.isInternal_iff, Submodule.eq_bot_iff]
    intro x hx
    apply e.injective
    rw [map_zero]
    funext i
    change e x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hz := orthogonalProjectionOnto_eq_zero_iff.mpr (orthogonal_le (le_iSup A i) hx)
      rw [← hs i x ih, hz, Submodule.coe_zero, map_zero, Pi.zero_apply]
  let U := hint.isometryL2OfOrthogonalFamily ho
  have hu (y : PiLp 2 fun i => A i) : U.symm y = ∑ i, (y i : E) :=
    hint.isometryL2OfOrthogonalFamily_symm_apply ho y
  have hcoord (x : E) (i : ι) : U x i = (A i).orthogonalProjectionOnto x := by
    have hsum : ∑ j, (U x j : E) = x := (hu (U x)).symm.trans (U.symm_apply_apply x)
    conv_rhs => rw [← hsum, map_sum]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (orthogonalProjectionOnto_mem_subspace_eq_self _).symm
    · intro j _ hji
      apply orthogonalProjectionOnto_eq_zero_iff.mpr
      apply ((A i).mem_orthogonal _).mpr
      exact fun v hv => ho hji.symm ⟨v,hv⟩ (U x j)
  refine ⟨A, U, f, hcoord, hu, fun _ _ => rfl, fun _ x => x.property.1, ?_⟩
  intro T D ht
  let B (i j : ι) := (A i).orthogonalProjectionOnto.comp (T.comp (A j).subtypeL)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    exact ((A i).norm_orthogonalProjectionOnto_apply_le (T x)).trans (T.le_opNorm x)
  · intro i j hij
    apply ContinuousLinearMap.ext
    intro x
    change (A i).orthogonalProjectionOnto (T x) = 0
    apply orthogonalProjectionOnto_eq_zero_iff.mpr
    apply hW i
    intro k hk
    rw [ht k x (fun l hl => x.property.1 l (hl.trans (hk.trans_lt hij))),
      x.property.1 k (hk.trans_lt hij), map_zero]
  · intro i x
    change e ((A i).orthogonalProjectionOnto (T x)) i = D i (e x i)
    rw [hs, ht i x x.property.1]
    intro j hj
    rw [ht j x (fun k hk => x.property.1 k (hk.trans hj)), x.property.1 j hj, map_zero]
  · intro x i
    have hsum : ∑ j, (U x j : E) = x := (hu (U x)).symm.trans (U.symm_apply_apply x)
    rw [hcoord]
    conv_lhs => rw [← hsum, map_sum, map_sum]
    rfl

end LinearEquiv


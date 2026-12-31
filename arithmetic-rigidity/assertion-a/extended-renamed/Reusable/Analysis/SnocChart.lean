module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Ring

/-!
# Extending a triangular change of coordinates by one residual

The ordinary product norm and the norm on a finite function space
are both sup norms. Separating the last coordinate therefore incurs
no factor depending on the dimension, including in the dual bound.
-/

public section

namespace LinearIsometryEquiv

/-- Separate the last coordinate of a vector with the sup norm. -/
def finInitLast (𝕜 V : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (m : ℕ) :
    (Fin (m+1) → V) ≃ₗᵢ[𝕜] ((Fin m → V) × V) where
  toEquiv := (Fin.snocEquiv (n := m) (fun _ => V)).symm.trans (Equiv.prodComm _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖(Fin.init x, x (Fin.last m))‖ = ‖x‖
    rw [Prod.norm_def]
    apply le_antisymm
    · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        fun i => norm_le_pi_norm x i.castSucc) (norm_le_pi_norm x (Fin.last m))
    · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
      intro i
      cases i using Fin.lastCases with
      | last => exact le_max_right _ _
      | cast i => exact le_max_of_le_left (norm_le_pi_norm (Fin.init x) i)

@[simp] theorem finInitLast_snoc (𝕜 : Type*) {V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {m : ℕ} (x : Fin m → V) (z : V) :
    finInitLast 𝕜 V m (Fin.snoc (α := fun _ => V) x z) = (x,z) := by
  change (Fin.init (Fin.snoc (α := fun _ => V) x z),
    Fin.snoc (α := fun _ => V) x z (Fin.last m)) = (x,z)
  rw [Fin.init_snoc, Fin.snoc_last]

end LinearIsometryEquiv

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {m : ℕ}
local notation "E" => (Fin m → 𝕜)
local notation "F" => (Fin (m+1) → 𝕜)

private theorem exists_block_extension
    (T : E ≃L[𝕜] E) (f : E →L[𝕜] 𝕜) (d s : 𝕜) (hd : d ≠ 0) (hs : s ≠ 0) :
    ∃ A : (E × 𝕜) ≃L[𝕜] (E × 𝕜), ∀ p, A p = (T p.1, (d * p.2 - f (T p.1))/s) := by
  let L : (E × 𝕜) →ₗ[𝕜] (E × 𝕜) :=
    { toFun := fun p => (T p.1, (d * p.2 - f (T p.1))/s)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, _root_.map_add]
        exact Prod.ext rfl (by dsimp; ring)
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, _root_.map_smul]
        exact Prod.ext rfl (by dsimp; ring) }
  have hinj : Function.Injective L := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    change (T x, (d*y-f (T x))/s) = (T z, (d*w-f (T z))/s) at h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    have h' := T.injective hx
    subst z
    exact Prod.ext rfl (mul_left_cancel₀ hd (sub_left_inj.mp ((div_left_inj₀ hs).mp hy)))
  exact ⟨(LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv, fun _ => rfl⟩

/-- Extend a triangular affine map by a normalized residual. The resulting
sup norm, all dual functionals and the conjugate of any diagonal action can
be tested in product coordinates. No lower bound on the singular values
of the original coordinate change is required. -/
theorem exists_snoc_chart
    (T : E ≃L[𝕜] E) (c : E) (f : E →L[𝕜] 𝕜) (d b a s : 𝕜)
    (hd : d ≠ 0) (hs : s ≠ 0) (hT : ∀ i k, i < k → T (Pi.single k 1) i = 0) :
    ∃ (T' : F ≃L[𝕜] F) (c' : F),
      (∀ i k, i < k → T' (Pi.single k 1) i = 0) ∧
      (∀ (x : E) (z : 𝕜), ‖T' (Fin.snoc (α := fun _ => 𝕜) x z) + c'‖ =
        ‖(T x + c, (d * z + b - (f (T x + c) + a)) / s)‖) ∧
      (∀ g : F →L[𝕜] 𝕜, ∃ h : (E × 𝕜) →L[𝕜] 𝕜, ‖h‖ = ‖g‖ ∧
        ∀ (x : E) (z : 𝕜), g (T' (Fin.snoc (α := fun _ => 𝕜) x z) + c') =
          h (T x + c, (d * z + b - (f (T x + c) + a)) / s)) ∧
      ∀ (M : E →L[𝕜] E) (u : E) (t : 𝕜) (K : ℝ),
        (∀ x, M (T x) = T (u*x)) → 0 ≤ K →
        (∀ x : E, ∀ z : 𝕜, ‖(M x, t*z + (t*f x - f (M x))/s)‖ ≤ K * ‖(x,z)‖) →
        ∃ M' : F →L[𝕜] F, ‖M'‖ ≤ K ∧ ∀ x, M' (T' x) =
          T' ((Fin.snoc (α := fun _ => 𝕜) u t) * x) := by
  obtain ⟨A, hA⟩ := exists_block_extension T f d s hd hs
  let e := LinearIsometryEquiv.finInitLast 𝕜 𝕜 m
  let T' := (e.toContinuousLinearEquiv.trans A).trans e.symm.toContinuousLinearEquiv
  let c' := e.symm (c, (b-(f c+a))/s)
  have hsplit (y : F) : e (T' y) = (T (Fin.init y), (d * y (Fin.last m) - f (T (Fin.init y)))/s) := by
    change e (e.symm (A (e y))) = _
    rw [e.apply_symm_apply, hA]
    rfl
  have hsnoc (x : E) (z : 𝕜) :
      e (T' (Fin.snoc (α := fun _ => 𝕜) x z) + c') =
      (T x + c, (d*z + b - (f (T x + c) + a))/s) := by
    rw [_root_.map_add, hsplit, Fin.init_snoc, Fin.snoc_last, show e c' = _ from e.apply_symm_apply _]
    refine Prod.ext rfl ?_
    dsimp
    rw [_root_.map_add f]
    ring
  refine ⟨T', c', ?_, ?_, ?_, ?_⟩
  · intro i k
    cases i using Fin.lastCases with
    | last => exact fun h => False.elim ((Fin.le_last k).not_gt h)
    | cast i =>
      intro hi
      change (e (T' (Pi.single k 1))).1 i = 0
      rw [hsplit]
      change T (Fin.init (Pi.single k 1 : F)) i = 0
      cases k using Fin.lastCases with
      | last =>
        have h0 : Fin.init (Pi.single (Fin.last m) 1 : F) = 0 := by
          funext j
          exact Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne _
        rw [h0, map_zero, Pi.zero_apply]
      | cast j =>
        have he : Fin.init (Pi.single j.castSucc 1 : F) = (Pi.single j 1 : E) := by
          funext k
          simp [Fin.init, Pi.single_apply]
        rw [he]
        exact hT i j (Fin.castSucc_lt_castSucc_iff.mp hi)
  · intro x z
    rw [← e.norm_map, hsnoc]
  · intro g
    refine ⟨g.comp (e.symm : (E × 𝕜) →L[𝕜] F), ?_, ?_⟩
    · exact g.opNorm_comp_linearIsometryEquiv e.symm
    · intro x z
      rw [← hsnoc]
      exact (congrArg g (e.symm_apply_apply _)).symm
  · intro M u t K hM hK hb
    let D : F →ₗ[𝕜] F :=
      { toFun := fun x => (Fin.snoc (α := fun _ => 𝕜) u t) * x
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := fun _ _ => mul_smul_comm _ _ _ }
    let M' := (T' : F →L[𝕜] F).comp
      (D.toContinuousLinearMap.comp (T'.symm : F →L[𝕜] F))
    have hm' (x : F) : M' (T' x) = T' ((Fin.snoc (α := fun _ => 𝕜) u t) * x) := by
      change T' (D (T'.symm (T' x))) = _
      rw [T'.symm_apply_apply]
      rfl
    refine ⟨M', M'.opNorm_le_bound hK ?_, hm'⟩
    intro x
    obtain ⟨y,rfl⟩ := T'.surjective x
    have hinit : Fin.init ((Fin.snoc (α := fun _ => 𝕜) u t)*y) = u * Fin.init y := by
      funext i
      simp [Fin.init]
    rw [hm', ← e.norm_map, hsplit, hinit, Pi.mul_apply, Fin.snoc_last, ← hM,
      ← e.norm_map (T' y), hsplit]
    let q := T (Fin.init y)
    have hid : (d * (t * y (Fin.last m)) - f (M q))/s =
        t*((d*y (Fin.last m)-f q)/s) + (t * f q - f (M q))/s := by ring
    rw [hid]
    exact hb q ((d*y (Fin.last m)-f q)/s)

end ContinuousLinearEquiv

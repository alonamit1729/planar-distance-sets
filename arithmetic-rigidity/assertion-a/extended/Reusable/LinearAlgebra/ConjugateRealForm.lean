module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# Real forms specified by conjugate coordinate pairs

The fixed subspace defined by a coordinate involution and complex
conjugation is a real form, also when the involution has fixed points.
-/

public section

open Complex Module
open scoped ComplexConjugate

variable {E V : Type*}

/-- Conjugate pairs of separating coordinates certify that the image of
`u` is totally real. The embedding can be expressed in any coordinates and
no condition number estimate is required. -/
theorem LinearMap.eq_zero_of_conjugate_coordinates
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    {ι : Type*} (u : E →ₗ[ℝ] V) (hu : Function.Injective u)
    (T : V →ₗ[ℂ] (ι → ℂ)) (hT : Function.Injective T)
    (hc : ∀ i, ∃ j, ∀ x, T (u x) j = conj (T (u x) i))
    (x y : E) (h : u x + I • u y = 0) : x = 0 ∧ y = 0 := by
  have hxy (i : ι) : T (u x) i + I * T (u y) i = 0 := by
    have he := congrArg T h
    rw [map_add, map_smul, map_zero] at he
    exact congrFun he i
  have hx : x = 0 := by
    apply hu
    apply hT
    rw [map_zero, map_zero]
    funext i
    obtain ⟨j,hj⟩ := hc i
    have he := congrArg conj (hxy j)
    simp only [map_add, map_mul, map_zero, hj, starRingEnd_self_apply] at he
    rw [conj_I, neg_mul, ← sub_eq_add_neg] at he
    have h₂ := congrArg₂ (· + ·) (hxy i) he
    rw [add_add_sub_cancel, zero_add, ← two_mul] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left two_ne_zero
  rw [hx, map_zero, zero_add] at h
  refine ⟨hx, hu ?_⟩
  rw [map_zero]
  exact (smul_eq_zero.mp h).resolve_left I_ne_zero

/-- In complex coordinates indexed by a finite involution, the tuples
whose paired entries are conjugates form a real subspace of dimension
the cardinality of the index type. Every ambient vector has a unique
decomposition into elements of this subspace and its imaginary rotation. -/
theorem LinearEquiv.exists_conjugate_real_form [AddCommGroup V]
    [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {ι : Type*} [Fintype ι] (T : V ≃ₗ[ℂ] (ι → ℂ))
    (σ : ι → ι) (hs : Function.Involutive σ) :
    ∃ E : Submodule ℝ V, (∀ x, x ∈ E ↔ ∀ i, T x (σ i) = conj (T x i)) ∧
      finrank ℝ E = Fintype.card ι ∧
      Function.Bijective (fun p : E × E => (p.1:V) + I • (p.2:V)) := by
  let E : Submodule ℝ V :=
    { carrier := {x | ∀ i, T x (σ i) = conj (T x i)}
      zero_mem' := by intro i; simp
      add_mem' := by
        intro x y hx hy i
        rw [map_add, Pi.add_apply, Pi.add_apply, map_add, hx i, hy i]
      smul_mem' := by
        intro a x hx i
        change T.restrictScalars ℝ (a • x) (σ i) = conj (T.restrictScalars ℝ (a • x) i)
        rw [map_smul, Pi.smul_apply, Pi.smul_apply, real_smul, real_smul, map_mul, conj_ofReal]
        exact congrArg ((a:ℂ) * ·) (hx i) }
  let A := E.subtype.coprod (I • E.subtype)
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ h
    have hz := LinearMap.eq_zero_of_conjugate_coordinates E.subtype E.subtype_injective
      T.toLinearMap T.injective (fun i => ⟨σ i,fun a => a.property i⟩) x y h
    exact Prod.ext hz.1 hz.2
  have ho : Function.Surjective A := by
    intro z
    let x := T.symm (fun i => (T z i + conj (T z (σ i))) / 2)
    let y := T.symm (fun i => I * (conj (T z (σ i)) - T z i) / 2)
    have hx : x ∈ E := by
      intro i
      dsimp only [x]
      rw [T.apply_symm_apply, hs, map_div₀, map_ofNat, map_add, starRingEnd_self_apply, add_comm]
    have hy : y ∈ E := by
      intro i
      dsimp only [y]
      rw [T.apply_symm_apply, hs, map_div₀, map_ofNat, map_mul, conj_I, map_sub,
        starRingEnd_self_apply, neg_mul, ← mul_neg, neg_sub]
    refine ⟨(⟨x,hx⟩,⟨y,hy⟩), ?_⟩
    change x + I • y = z
    apply T.injective
    dsimp only [x,y]
    rw [map_add, map_smul, T.apply_symm_apply, T.apply_symm_apply]
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, ← mul_assoc, I_mul_I]
    ring
  refine ⟨E, fun _ => Iff.rfl, ?_, hi,ho⟩
  have : FiniteDimensional ℝ ℂ :=
    Module.Finite.of_injective equivRealProdLm.toLinearMap equivRealProdLm.injective
  have : FiniteDimensional ℝ V :=
    Module.Finite.of_injective (T.restrictScalars ℝ).toLinearMap T.injective
  have hd := (LinearEquiv.ofBijective A ⟨hi,ho⟩).finrank_eq
  rw [finrank_prod, ← finrank_mul_finrank ℝ ℂ V, T.finrank_eq, finrank_pi,
    equivRealProdLm.finrank_eq, finrank_prod, finrank_self, ← two_mul] at hd
  omega

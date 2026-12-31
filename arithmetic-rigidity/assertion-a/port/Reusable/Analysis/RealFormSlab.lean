module

public import Reusable.Analysis.TotallyReal
public import Reusable.LinearAlgebra.ConjugateRealForm

/-!
# Real coordinates for samples with conjugate coordinate pairs

The subspace uses the induced norm. The change of coordinates witnessing
the pairing may be arbitrarily ill-conditioned. It incurs no loss in the
slab estimate or in the bounds on the operator norms.
-/

public section

open Complex Module
open scoped ComplexConjugate

namespace Finset

variable {ι Y V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V]
local notation "C" => (ι → ℂ)

private theorem restrict_real_action {E : Submodule ℝ V}
    (u : E →ₗ[ℝ] V) (hu : Function.Injective u) (hu₁ : ∀ x, ‖u x‖ ≤ ‖x‖)
    (hu₂ : ∀ x, ‖x‖ ≤ ‖u x‖)
    (T : V ≃ₗ[ℂ] C) (σ : ι → ι)
    (hE : ∀ x, (∃ p, u p = x) ↔ ∀ i, T x (σ i) = conj (T x i))
    (w : Y → E) (v : Y → V) (c : V) (hv : ∀ y, v y = u (w y) + c)
    (M : V →L[ℂ] V) (a : C) (ha : ∀ i, a (σ i) = conj (a i))
    (hm : ∀ x, T (M x) = a * T x) :
    ∃ N : E →L[ℝ] E, ‖N‖ ≤ ‖M‖ ∧
      (∀ x, u (N x) = M (u x)) ∧
      ∀ D : Finset (Y × Y), (∃ b, ∀ p ∈ D, v p.2 = M (v p.1) + b) →
        ∃ b, ∀ p ∈ D, w p.2 = N (w p.1) + b := by
  have ht (x : E) : ∃ p, u p = M (u x) := by
    apply (hE _).mpr
    intro i
    rw [hm, Pi.mul_apply, Pi.mul_apply, map_mul, ha, (hE _).mp ⟨x,rfl⟩ i]
  let N : E →ₗ[ℝ] E :=
    { toFun := fun x => (ht x).choose
      map_add' := by
        intro x y
        apply hu
        rw [(ht (x+y)).choose_spec, map_add, map_add, map_add, (ht x).choose_spec,
          (ht y).choose_spec]
      map_smul' := by
        intro r x
        apply hu
        rw [(ht (r • x)).choose_spec, map_smul u, map_smul u, (ht x).choose_spec]
        exact M.map_smul_of_tower _ _ }
  have hc : ∀ x, u (N x) = M (u x) := fun x => (ht x).choose_spec
  have : FiniteDimensional ℝ ℂ :=
    Module.Finite.of_injective equivRealProdLm.toLinearMap equivRealProdLm.injective
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  refine ⟨N.toContinuousLinearMap, ?_, hc, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound
    · exact norm_nonneg _
    intro x
    apply (hu₂ (N x)).trans
    rw [hc]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu₁ x) (norm_nonneg _))
  · rintro D ⟨b,hb⟩
    by_cases hd : D.Nonempty
    · obtain ⟨q,hq⟩ := hd
      refine ⟨w q.2 - N (w q.1), ?_⟩
      intro p hp
      change w p.2 = N (w p.1) + _
      rw [← sub_eq_iff_eq_add']
      apply hu
      rw [map_sub, map_sub, hc, hc]
      have hb' (s) (hs : s ∈ D) : u (w s.2) - M (u (w s.1)) = M c + b - c := by
        have h := hb s hs
        rw [hv, hv, map_add] at h
        rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
        rw [h, add_assoc, add_comm (M (u (w s.1)))]
      rw [hb' p hp, hb' q hq]
    · exact ⟨0,fun p hp => (hd ⟨p,hp⟩).elim⟩

/-- Suppose differences from a base point are in conjugate pairs after an
invertible complex-linear change of coordinates. Then there are
real coordinates for the sample preserving the slab count at the disk
radius. Every diagonal action in the paired coordinates with conjugate
multipliers descends to a real operator in the same coordinates without increasing
its operator norm. Its affine identities on an arbitrary set of matches
descend as well. -/
theorem exists_real_form_of_disk_bound [Fintype ι] (S : Finset Y) (v : Y → V)
    (y₀ : Y) (h₀ : y₀ ∈ S) (T : V ≃ₗ[ℂ] C) (σ : ι → ι)
    (hs : Function.Involutive σ)
    (hc : ∀ y i, T (v y - v y₀) (σ i) = conj (T (v y - v y₀) i))
    {r b B : ℝ} (hb : ∀ y ∈ S, ‖v y‖ ≤ B)
    (hd : ∀ f : V →L[ℂ] ℂ, ‖f‖ = 1 → ∀ a : ℂ,
      ((S.filter fun x => ‖f (v x)-a‖ ≤ r).card:ℝ) ≤ b) :
    ∃ (E : Submodule ℝ V) (w : Y → E),
      let u := E.subtype
      finrank ℝ E = Fintype.card ι ∧
      Function.Bijective (fun p : E × E => u p.1 + I • u p.2) ∧
      (∀ x, x ∈ E ↔ ∀ i, T x (σ i) = conj (T x i)) ∧
      (∀ y, v y = u (w y) + v y₀) ∧
      (∀ y ∈ S, ‖w y‖ ≤ (B+B)) ∧
      (∀ g : E →L[ℝ] ℝ, ‖g‖ = 1 → ∀ t : ℝ,
        ((S.filter fun x => |g (w x)-t| ≤ r).card:ℝ) ≤ b) ∧
      ∀ (M : V →L[ℂ] V) (a : C), (∀ i, a (σ i) = conj (a i)) →
        (∀ x, T (M x) = a * T x) →
        ∃ N : E →L[ℝ] E, ‖N‖ ≤ ‖M‖ ∧
          (∀ x, u (N x) = M (u x)) ∧
          ∀ D : Finset (Y × Y), (∃ b, ∀ p ∈ D, v p.2 = M (v p.1) + b) →
            ∃ b, ∀ p ∈ D, w p.2 = N (w p.1) + b := by
  obtain ⟨E,hE,hcard,hbij⟩ := T.exists_conjugate_real_form σ hs
  let u := E.subtype
  have hrange (x : V) : (∃ p, u p = x) ↔ ∀ i, T x (σ i) = conj (T x i) := by
    constructor
    · rintro ⟨p,rfl⟩
      exact (hE p).mp p.property
    · intro h
      exact ⟨⟨x,(hE x).mpr h⟩,rfl⟩
  have hw (y : Y) : ∃ p, u p = v y - v y₀ := (hrange _).mpr (hc y)
  let w (y : Y) := (hw y).choose
  have hv (y : Y) : v y = u (w y) + v y₀ := by rw [show u (w y) = _ from (hw y).choose_spec,
    sub_add_cancel]
  have hi (x y : E) (h : u x + I • u y = 0) : x = 0 ∧ y = 0 := by
    have e : (x,y) = ((0:E),(0:E)) := hbij.1 (by
      change u x + I • u y = u 0 + I • u 0
      rw [map_zero, smul_zero, add_zero, h])
    exact Prod.mk.inj e
  have hu (x : E) : ‖u x‖ = ‖x‖ := rfl
  refine ⟨E,w,hcard,hbij,hE,hv,?_,
    S.card_slab_le_of_card_disk w v (v y₀) u (fun x => (hu x).le) hi (fun y _ => hv y) hd,
    restrict_real_action u E.subtype_injective (fun x => (hu x).le) (fun x => (hu x).ge)
      T σ hrange w v _ hv⟩
  intro y hy
  rw [← hu, show u (w y) = _ from (hw y).choose_spec]
  exact norm_sub_le_of_le (hb y hy) (hb y₀ h₀)

end Finset

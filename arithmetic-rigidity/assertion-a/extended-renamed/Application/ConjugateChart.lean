module

public import Application.EuclideanChart
public import Reusable.Analysis.RealFormSlab

/-!
# The real form and slab estimate in §8.2

An involution of the selected list pairs each embedding with its
ordinary conjugate. Start at any point of the retained sample.
The real form is given in the original Euclidean metric. The linear
actions on it obey the same operator bound as in §7.
-/

public section

open Finset Module Real
open scoped ComplexConjugate

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
local notation "H" => EuclideanSpace ℂ (Fin m)
local notation "C" => (Fin m → ℂ)

set_option maxHeartbeats 1000000 in
/-- A chart on a conjugation-closed list admits a common real form
of dimension the length of the list. Translation costs a factor of two
in the point norm bound. The slab count and the linear operator norms
have no loss, even when the real form nearly meets its imaginary rotation.
The same lower triangular change identifies all real operators with
their complex diagonal actions. -/
theorem EuclideanChart.exists_real_form
    {z : Y → ℂ} {L : ℝ} {J : Finset (ℂ × ℂ)} {Z : Fin m → Y → ℂ}
    {r : Fin m → ↥J → ℂ} {S : Finset Y} {G : Finset ↥J}
    (h : EuclideanChart z L J Z r S G id)
    (τ : Fin m → Fin m) (ht : Function.Involutive τ)
    (hZ : ∀ i y, Z (τ i) y = conj (Z i y))
    (hr : ∀ j ∈ G, ∀ i, r (τ i) j = conj (r i j))
    (y₀ : Y) (h₀ : y₀ ∈ S) :
    let n := (Fintype.card Y:ℝ)
    let W := log L
    let R := W^400
    ∃ (T : H ≃L[ℂ] H) (E : Submodule ℝ H) (w : Y → E),
      (∀ i j, i < j → T (WithLp.toLp 2 (Pi.single j 1 : C)) i = 0) ∧
      finrank ℝ E = m ∧
      Function.Bijective (fun p : E × E => (p.1:H) + Complex.I • (p.2:H)) ∧
      (∀ x, x ∈ E ↔ ∀ i, T.symm x (τ i) = conj (T.symm x i)) ∧
      (∀ y, (w y:H) = T (WithLp.toLp 2 (fun i => Z i y - Z i y₀))) ∧
      (∀ y ∈ S, ‖w y‖ ≤ 2*√m) ∧
      (∀ g : E →L[ℝ] ℝ, ‖g‖ = 1 → ∀ t : ℝ,
        ((S.filter fun x => |g (w x)-t| ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200))) ∧
      ∀ j ∈ G, ∃ (N : E →L[ℝ] E) (b : E),
        ‖N‖ ≤ exp (2*R) ∧
        (∀ x : E, ∀ i, T.symm (N x) i = r i j * T.symm x i) ∧
        ∀ p ∈ directMatches z j.val.1 j.val.2, w p.2 = N (w p.1) + b := by
  intro n W R
  obtain ⟨T,c,M,htri,hb,hd,hM,hdiag,hact⟩ := h
  let A : H ≃ₗ[ℂ] C := T.symm.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ C)
  let v := fun y => T (WithLp.toLp 2 (fun i => Z i y)) + c
  have he (y : Y) : v y - v y₀ = T (WithLp.toLp 2 (fun i => Z i y - Z i y₀)) := by
    unfold v
    rw [add_sub_add_right_eq_sub, ← map_sub]
    rfl
  have ha (y : Y) (i : Fin m) : A (v y - v y₀) (τ i) = conj (A (v y - v y₀) i) := by
    rw [he]
    change T.symm (T _) (τ i) = conj (T.symm (T _) i)
    rw [T.symm_apply_apply]
    change Z (τ i) y - Z (τ i) y₀ = conj (Z i y - Z i y₀)
    rw [hZ, hZ, map_sub]
  obtain ⟨E,w,hcard,hbij,hE,hw,hbound,hslab,hrest⟩ :=
    S.exists_real_form_of_disk_bound v y₀ h₀ A τ ht ha hb hd
  rw [Fintype.card_fin] at hcard
  refine ⟨T,E,w,htri,hcard,hbij,hE,?_,?_,hslab,?_⟩
  · intro y
    rw [← he, hw y, add_sub_cancel_right]
    rfl
  · intro y hy
    rw [two_mul]
    exact hbound y hy
  intro j hj
  let d : C := fun i => r i j
  have hconj (x : H) : A (M j x) = d * A x := by
    have hx : M j x = T (WithLp.toLp 2 (d * A x)) := by
      have h' := hdiag j hj (A x)
      change M j (T (T.symm x)) = T (WithLp.toLp 2 (d * A x)) at h'
      rwa [T.apply_symm_apply] at h'
    rw [hx]
    change (T.symm (T _)).ofLp = _
    rw [T.symm_apply_apply]
  obtain ⟨N,hn,heq,haff⟩ := hrest (M j) d (hr j hj) hconj
  obtain ⟨b,hb'⟩ := haff _ (hact j hj)
  refine ⟨N,b,hn.trans (hM j hj),?_,hb'⟩
  intro x i
  have he' : A (N x) = d * A x := by
    change A (E.subtype (N x)) = _
    rw [heq,hconj]
    rfl
  exact congrFun he' i

end PriceEntropy

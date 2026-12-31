module

public import Reusable.Analysis.SubfieldCircles
import Reusable.LinearAlgebra.SubfieldDirections
import Mathlib.Tactic.Ring

/-! # Embedding agreement as parallel secants of a bounded-collinearity graph -/

public section
open Finset
namespace Complex

/-- Realize directions over a conjugation-stable subfield as equality
of secant slopes on a single complex graph. If the normalized sample
escapes the subfield, every affine line has at most twice as many graph
points as there are positive distances. -/
theorem exists_secant_lift_of_subfield {Y : Type*} [Finite Y]
    (E : Subfield ℂ) (hc : ∀ t ∈ E, starRingEnd ℂ t ∈ E)
    (z : Y → ℂ) (D : Finset ℝ) (hout : ∃ y, z y ∉ E)
    (hz : Function.Injective z) (h₀ : 0 ∈ Set.range z) (h₁ : 1 ∈ Set.range z)
    (hd : ∀ i j, i ≠ j → ‖z i-z j‖ ∈ D) :
    ∃ w : Y → ℂ, Function.Injective w ∧
      (∀ i j k l, i ≠ j → k ≠ l →
        ((w i-w j)/(z i-z j) = (w k-w l)/(z k-z l) ↔ (z i-z j)/(z k-z l) ∈ E)) ∧
      ∀ (S : Finset Y) (m b : ℂ), (∀ i ∈ S, w i = m*z i+b) → S.card ≤ 2*D.card := by
  let _ : Infinite E := Infinite.of_injective (fun n : ℕ => (n:E)) Nat.cast_injective
  obtain ⟨f,hf,he⟩ := Module.exists_dual_secant_slopes E z
  let w (i) := algebraMap E ℂ (f (z i))
  have hsec (i j k l) (hij : i ≠ j) (hkl : k ≠ l) :
      (w i-w j)/(z i-z j) = (w k-w l)/(z k-z l) ↔ (z i-z j)/(z k-z l) ∈ E := by
    refine (he i j k l (hz.ne hij) (hz.ne hkl)).trans ?_
    constructor
    · rintro ⟨a,ha⟩
      rw [ha,Algebra.smul_def,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hz.ne hkl))]
      exact a.property
    · intro ha
      exact ⟨⟨_,ha⟩, (div_mul_cancel₀ _ (sub_ne_zero.mpr (hz.ne hkl))).symm⟩
  refine ⟨w,?_,hsec,?_⟩
  · intro i j heq
    by_contra hij
    exact hf i j (hz.ne hij) ((algebraMap E ℂ).injective heq)
  intro S m b hS
  by_cases hs : 1 < S.card
  · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
    have hm (k) (hk : k ∈ S) (hki : k ≠ i) : (w k-w i)/(z k-z i) = m := by
      rw [div_eq_iff (sub_ne_zero.mpr (hz.ne hki)), hS _ hk,hS _ hi]
      ring
    have hall (k) (hk : k ∈ S) : (z k-z i)/(z j-z i) ∈ E := by
      by_cases hki : k = i
      · rw [hki,sub_self,zero_div]; exact E.zero_mem
      exact (hsec k i j i hki hij.symm).mp ((hm k hk hki).trans (hm j hj hij.symm).symm)
    have hb := sub_ne_zero.mpr (hz.ne hij.symm)
    obtain ⟨x,hx⟩ := exists_div_notMem_of_normalized E z h₀ h₁ hout (z i) (z j-z i) hb
    refine (card_le_twice_image_norm_of_div_notMem E hc z hz S _ _ _ hb hall hx).trans ?_
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro d h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact hd x k (fun e => hx (e.symm ▸ hall k hk))
  have hD : D.Nonempty := by
    obtain ⟨x,hx⟩ := h₀
    obtain ⟨y,hy⟩ := h₁
    exact ⟨_,hd x y (fun he => zero_ne_one (hx.symm.trans ((congrArg z he).trans hy)))⟩
  have := card_pos.mpr hD
  omega

/-- Let `z = e ∘ p` be injective, normalized to contain zero and one,
and let the samples of `p` generate the field. There is a single second
coordinate such that equal-length secants are parallel precisely for
unit multipliers on which the two given embeddings agree. Every affine
line in the graph has at most twice the number of distances in the
original sample. Vertical lines have at most one point by injectivity. -/
theorem exists_secant_lift_of_distinct_embeddings {Y F : Type*} [Finite Y] [Field F]
    (e σ τ : F →+* ℂ) (p : Y → F) (D : Finset ℝ)
    (hgen : Subfield.closure (Set.range p) = ⊤) (hne : σ ≠ τ)
    (hz : Function.Injective (e ∘ p)) (h₀ : 0 ∈ Set.range (e ∘ p))
    (h₁ : 1 ∈ Set.range (e ∘ p))
    (hd : ∀ i j, i ≠ j → ‖e (p i) - e (p j)‖ ∈ D) :
    let z := e ∘ p
    ∃ w : Y → ℂ, Function.Injective w ∧
      (∀ i j k l, i ≠ j → k ≠ l → ‖z i-z j‖ = ‖z k-z l‖ →
        ((w i-w j)/(z i-z j) = (w k-w l)/(z k-z l) ↔
          σ ((p i-p j)/(p k-p l)) = τ ((p i-p j)/(p k-p l)))) ∧
      ∀ (S : Finset Y) (m b : ℂ), (∀ i ∈ S, w i = m*z i+b) → S.card ≤ 2*D.card := by
  intro z
  obtain ⟨E,hc,hout,hu⟩ := exists_subfield_of_unit_agreement e σ τ p hgen hne
  obtain ⟨w,hw,hsec,hcap⟩ := exists_secant_lift_of_subfield E hc z D hout hz h₀ h₁ hd
  refine ⟨w,hw,?_,hcap⟩
  intro i j k l hij hkl heq
  rw [hsec i j k l hij hkl]
  have ha : e ((p i-p j)/(p k-p l)) = (z i-z j)/(z k-z l) := by
    rw [map_div₀,map_sub,map_sub]; rfl
  rw [← ha]
  exact hu _ (by rw [ha, norm_div, heq, div_self (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hz.ne hkl)))])

end Complex

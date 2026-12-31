module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Distances to a complex subfield and its affine copies -/
public section

open Finset
open scoped ComplexConjugate
namespace Complex

/-- In coordinates sending two points of a circle to zero and one, the
center belongs to any subfield containing a third point and its conjugate.
Noncollinearity follows from the equal radii. -/
theorem center_mem_of_norm_eq (E : Subfield ℂ) {q h : ℂ}
    (hh : h ∈ E) (hc : conj h ∈ E) (h₀ : h ≠ 0) (h₁ : h ≠ 1)
    (hA : ‖q-1‖ = ‖q‖) (hB : ‖q-h‖ = ‖q‖) : q ∈ E := by
  have aux (t : ℂ) (ht : ‖q-t‖ = ‖q‖) :
      q*conj t + conj q*t = t*conj t := by
    have he : (q-t)*conj (q-t) = q*conj q := by
      rw [mul_conj,mul_conj,normSq_eq_norm_sq,normSq_eq_norm_sq,ht]
    rw [map_sub] at he
    linear_combination -he
  have ha := aux 1 hA
  rw [map_one,mul_one,mul_one,one_mul] at ha
  have he : q*(conj h-h) = h*conj h-h := by
    linear_combination aux h hB - h*ha
  have hd : conj h-h ≠ 0 := by
    intro e
    rw [e,mul_zero,sub_eq_zero.mp e,← mul_sub_one] at he
    exact mul_ne_zero h₀ (sub_ne_zero.mpr h₁) he.symm
  rw [show q = (h*conj h-h)/(conj h-h) from (eq_div_iff hd).mpr he]
  exact E.div_mem (E.sub_mem (E.mul_mem hh hc) hh) (E.sub_mem hc hh)

/-- If the affine coordinate of a center lies outside a conjugation-stable
subfield, every distance occurs at most twice on any finite injective
sample in that affine copy. Hence the sample has at most twice as many
points as there are distances from the center to the sample. -/
theorem card_le_twice_image_norm_of_div_notMem {Y : Type*}
    (E : Subfield ℂ) (hc : ∀ t ∈ E, conj t ∈ E) (z : Y → ℂ) (hz : Function.Injective z)
    (S : Finset Y) (a b x : ℂ) (hb : b ≠ 0)
    (hS : ∀ y ∈ S, (z y-a)/b ∈ E) (hx : (x-a)/b ∉ E) :
    S.card ≤ 2 * (S.image fun y => ‖x-z y‖).card := by
  refine card_le_mul_card_image S 2 (fun r _ => ?_)
  by_contra! hn
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hn
  obtain ⟨hi,ei⟩ := mem_filter.mp hi
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  have hd := sub_ne_zero.mpr (hz.ne hij.symm)
  let h := (z k-z i)/(z j-z i)
  let q := (x-z i)/(z j-z i)
  have hj' : (z j-z i)/b ∈ E := by
    simpa only [div_sub_div_same,sub_sub_sub_cancel_right] using E.sub_mem (hS j hj) (hS i hi)
  have hh : h ∈ E := by
    have hk' := E.sub_mem (hS k hk) (hS i hi)
    rw [div_sub_div_same,sub_sub_sub_cancel_right] at hk'
    simpa only [div_div_div_cancel_right₀ hb] using E.div_mem hk' hj'
  have hq : q ∈ E := by
    apply center_mem_of_norm_eq E hh (hc _ hh)
    · exact div_ne_zero (sub_ne_zero.mpr (hz.ne hik.symm)) hd
    · exact fun e => hjk.symm (hz (sub_left_inj.mp ((div_eq_one_iff_eq hd).mp e)))
    · unfold q
      rw [div_sub_one hd, sub_sub_sub_cancel_right,norm_div,norm_div,ej,ei]
    · unfold q h
      rw [div_sub_div_same,sub_sub_sub_cancel_right,norm_div,norm_div,ek,ei]
  apply hx
  have he := E.add_mem (E.mul_mem hq hj') (hS i hi)
  unfold q at he
  rw [← mul_div_assoc,div_mul_cancel₀ _ hd,← add_div,sub_add_sub_cancel] at he
  exact he

/-- The image of the equalizer intersected with its conjugate suffices
for every unit multiplier of agreement. The ambient sample field need
not itself have any conjugation operation. -/
theorem exists_subfield_of_unit_agreement {F Y : Type*} [Field F]
    (e σ τ : F →+* ℂ) (z : Y → F)
    (hz : Subfield.closure (Set.range z) = ⊤) (hne : σ ≠ τ) :
    ∃ E : Subfield ℂ, (∀ t ∈ E, conj t ∈ E) ∧ (∃ y, e (z y) ∉ E) ∧
      ∀ t : F, ‖e t‖ = 1 → (e t ∈ E ↔ σ t = τ t) := by
  let D := (σ.eqLocusField τ).map e
  let E := D ⊓ D.comap (starRingEnd ℂ)
  have hD (x : F) : e x ∈ D ↔ σ x = τ x := by
    constructor
    · intro hx
      obtain ⟨s,hs,he⟩ := Subfield.mem_map.mp hx
      rw [← e.injective he]
      exact RingHom.mem_eqLocusField.mp hs
    · exact fun h => Subfield.mem_map.mpr ⟨x,RingHom.mem_eqLocusField.mpr h,rfl⟩
  refine ⟨E,?_,?_,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := Subfield.mem_inf.mp ht
    exact Subfield.mem_inf.mpr ⟨h₂,Subfield.mem_comap.mpr (by rw [starRingEnd_self_apply]; exact h₁)⟩
  · by_contra! hall
    apply hne
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top hz
    rintro _ ⟨y,rfl⟩
    exact (hD _).mp (Subfield.mem_inf.mp (hall y)).1
  · intro t ht
    refine ⟨fun h => (hD t).mp (Subfield.mem_inf.mp h).1, fun h => ?_⟩
    have hm := (hD t).mpr h
    exact Subfield.mem_inf.mpr ⟨hm,Subfield.mem_comap.mpr (by
      rw [← inv_eq_conj ht]
      exact D.inv_mem hm)⟩

/-- An affine copy of a subfield containing a normalized sample must
contain the entire sample in the subfield itself. -/
theorem exists_div_notMem_of_normalized {Y : Type*}
    (E : Subfield ℂ) (z : Y → ℂ) (h₀ : 0 ∈ Set.range z) (h₁ : 1 ∈ Set.range z)
    (hout : ∃ y, z y ∉ E) (a b : ℂ) (hb : b ≠ 0) :
    ∃ x, (z x-a)/b ∉ E := by
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨j,hj⟩ := h₁
  obtain ⟨k,hk⟩ := hout
  by_contra! h
  have ht := E.div_mem (E.sub_mem (h k) (h i)) (E.sub_mem (h j) (h i))
  rw [hi,hj,div_sub_div_same,div_sub_div_same,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right,div_div_div_cancel_right₀ hb,sub_zero,sub_zero,div_one] at ht
  exact hk ht

end Complex

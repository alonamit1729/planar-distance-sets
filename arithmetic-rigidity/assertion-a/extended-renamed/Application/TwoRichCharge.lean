module

public import Application.WallData
import Reusable.Combinatorics.PairCharge
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Two-rich points from exceptional heights and common labels -/

public section

namespace PriceEntropy.Wall
open Finset

private theorem common_point_unique {l k : ℂ × ℂ} {p q : ℂ × ℝ} (hne : l ≠ k)
    (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (hl' : pt l q.2 = q) (hk' : pt k q.2 = q) : p = q := by
  have eq {t : ℝ} (h : pt l t = pt k t) :
      l.1 + (t : ℂ) * l.2 = k.1 + (t : ℂ) * k.2 := congrArg Prod.fst h
  have hs : l.2 ≠ k.2 := by
    intro he
    have hp := eq (hl.trans hk.symm)
    rw [he] at hp
    exact hne (Prod.ext (add_right_cancel hp) he)
  have height {t : ℝ} (h : pt l t = pt k t) :
      (t : ℂ) * (l.2 - k.2) = k.1 - l.1 := by
    rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (_ * _)]
    exact eq h
  have ht : p.2 = q.2 := Complex.ofReal_injective
    (mul_right_cancel₀ (sub_ne_zero.mpr hs)
      ((height (hl.trans hk.symm)).trans (height (hl'.trans hk'.symm)).symm))
  exact hl.symm.trans ((congrArg (pt l) ht).trans hl')

/-- Bound distinct two-rich points by charging exceptional heights to
their lines and the remaining points to pairs in valid label classes.
A point with any exceptional incidence can be charged in full. -/
theorem two_rich_charge {ι : Type} {h D : ℕ} (L : Finset (ℂ × ℂ)) (B : Finset (ℂ × ℝ))
    (hr : ∀ p ∈ B, 2 ≤ through L p) (T : ℂ × ℂ → Finset ℝ)
    (ht : ∀ l ∈ L, (T l).card ≤ D) (label : ℂ × ℂ → ι) (valid : ℂ × ℂ → Prop)
    (cap : ∀ J ⊆ L, (∀ l ∈ J, valid l) →
      (∀ l ∈ J, ∀ k ∈ J, label l = label k) → J.card ≤ h)
    (hc : ∀ p ∈ B, ∀ l ∈ L, ∀ k ∈ L, l ≠ k →
      pt l p.2 = p → pt k p.2 = p → p.2 ∉ T l → p.2 ∉ T k →
      valid l ∧ valid k ∧ label l = label k) :
    B.card ≤ (D+h)*L.card := by
  classical
  let E := L.biUnion fun l => (T l).image (pt l)
  have he : E.card ≤ D * L.card := by
    calc
      _ ≤ ∑ l ∈ L, ((T l).image (pt l)).card := card_biUnion_le
      _ ≤ ∑ _l ∈ L, D := sum_le_sum fun l hl => card_image_le.trans (ht l hl)
      _ = _ := by simp [Nat.mul_comm]
  let V := L.filter valid
  have hpair (p) (hp : p ∈ B \ E) :
      ∃ l ∈ V, ∃ k ∈ V, l ≠ k ∧ label l = label k ∧ pt l p.2 = p ∧ pt k p.2 = p := by
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hp
    have good (l) (hl : l ∈ L) (heq : pt l p.2 = p) : p.2 ∉ T l :=
      fun ha => hn (mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨_,ha,heq⟩⟩)
    obtain ⟨l,hl,k,hk,hne⟩ := one_lt_card.mp (hr p hb)
    obtain ⟨hl,ha⟩ := mem_filter.mp hl
    obtain ⟨hk,ha'⟩ := mem_filter.mp hk
    have hpl : pt l p.2 = p := Prod.ext ha.symm rfl
    have hpk : pt k p.2 = p := Prod.ext ha'.symm rfl
    obtain ⟨hvl,hvk,heq⟩ := hc p hb l hl k hk hne hpl hpk (good l hl hpl) (good k hk hpk)
    exact ⟨l,mem_filter.mpr ⟨hl,hvl⟩,k,mem_filter.mpr ⟨hk,hvk⟩,hne,heq,hpl,hpk⟩
  have hv : V ⊆ L := filter_subset _ _
  have hs := card_mul_two_le_of_incident_pair_class (B \ E) V (fun p l => pt l p.2 = p)
    label hpair (h := h)
    (fun J hj => cap J (hj.trans hv) fun l hl => (mem_filter.mp (hj hl)).2)
    (fun _ _ _ _ hne _ _ _ _ _ => common_point_unique hne)
  have hb : (B \ E).card ≤ h * L.card := calc
    _ ≤ (B \ E).card * 2 := Nat.le_mul_of_pos_right _ (by decide)
    _ ≤ V.card * (h - 1) := hs
    _ ≤ L.card * h := Nat.mul_le_mul (card_le_card hv) (Nat.sub_le _ _)
    _ = _ := Nat.mul_comm _ _
  rw [Nat.add_mul, Nat.add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hb he)

end PriceEntropy.Wall

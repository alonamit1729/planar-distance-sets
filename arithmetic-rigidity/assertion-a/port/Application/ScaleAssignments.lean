module

public import Application.UniformSegments
public import Reusable.Analysis.AnchorScale

/-!
# Common scale assignments for the two target orders in §6.1

For a comparison, reversing the target segment preserves the length ratio
in the second coordinate. A scale chosen as a function of this ratio gives
a single system label to both motions, even at a dyadic boundary.
-/

public section

open Finset AnchorScale

namespace PriceEntropy

private theorem reverse_norm_eq {x y X Y r r' w w' : ℂ} (hne : x ≠ y)
    (hx : X = r * x + w) (hy : Y = r * y + w)
    (hx' : Y = r' * x + w') (hy' : X = r' * y + w') :
    ‖r'‖ = ‖r‖ := by
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  calc
    ‖r'‖ * ‖x - y‖ = ‖Y - X‖ := by
      rw [hx', hy', add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
    _ = ‖X - Y‖ := norm_sub_rev _ _
    _ = ‖r‖ * ‖x - y‖ := by
      rw [hx, hy, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]

/-- Use the full family of motions admitting a listed scale. Every covered
comparison and its target reversal are assigned motions in this family with
a common scale. A member of the nonempty comparison set supplies default
values for the two assignments outside the set. -/
theorem exists_scale_assignments {Y : Type*} [Fintype Y] [DecidableEq Y]
    (S : Finset (ℂ × ℂ)) (Q : Finset ((Y × Y) × (Y × Y))) (z Z : Y → ℂ)
    (r w : ↥S → ℂ) (H : Finset ℤ) (hQ : Q.Nonempty)
    (hz : Function.Injective z) (hZ : Function.Injective Z) (hc : Q ⊆ allComparisons z)
    (ha : ∀ j : ↥S, ∀ p ∈ directMatches z j.val.1 j.val.2, Z p.2 = r j * Z p.1 + w j)
    (hm : ∀ q ∈ Q, directMotion z q ∈ S ∧
      directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∈ S)
    (hseg : ∀ q ∈ Q, InLevels Z H q.1.1 q.2.1 ∧ InLevels Z H q.1.2 q.2.2) :
    ∃ G : Finset ↥S, ∃ (sys : ↥G → ↥(scales H)) (a a' : ((Y × Y) × (Y × Y)) → ↥G),
      (∀ j, 1 ≤ ‖r j.val / ((sys j).val : ℂ)‖ ∧ ‖r j.val / ((sys j).val : ℂ)‖ ≤ 2) ∧
      (∀ q ∈ Q, sys (a' q) = sys (a q)) ∧
      (∀ q ∈ Q, let j := (a q).val.val
                q.1 ∈ directMatches z j.1 j.2 ∧ q.2 ∈ directMatches z j.1 j.2) ∧
      (∀ q ∈ Q, let j := (a' q).val.val
                (q.1.1,q.2.2) ∈ directMatches z j.1 j.2 ∧
                (q.2.1,q.1.2) ∈ directMatches z j.1 j.2) := by
  classical
  let P (x : ℝ) := ∃ s : ↥(scales H), s.val ≤ x ∧ x < 2 * s.val
  let G := univ.filter fun j : ↥S => P ‖r j‖
  let modulus (j : ↥G) : {x // P x} := ⟨‖r j.val‖, (mem_filter.mp j.property).2⟩
  let pick (x : {x // P x}) : ↥(scales H) := Classical.choose x.property
  let sys (j : ↥G) := pick (modulus j)
  have hnorm (j : ↥G) :
      1 ≤ ‖r j.val / ((sys j).val : ℂ)‖ ∧ ‖r j.val / ((sys j).val : ℂ)‖ ≤ 2 := by
    have hp := scale_pos (sys j).property
    have hs : (sys j).val ≤ ‖r j.val‖ ∧ ‖r j.val‖ < 2 * (sys j).val :=
      Classical.choose_spec (modulus j).property
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      le_div_iff₀ hp, one_mul, div_le_iff₀ hp]
    exact ⟨hs.1, hs.2.le⟩
  let M (j : ↥G) := directMatches z j.val.val.1 j.val.val.2
  have hass (q) (hq : q ∈ Q) : ∃ t : ↥G × ↥G, sys t.2 = sys t.1 ∧
      (q.1 ∈ M t.1 ∧ q.2 ∈ M t.1) ∧
      ((q.1.1,q.2.2) ∈ M t.2 ∧ (q.2.1,q.1.2) ∈ M t.2) := by
    let q' := ((q.1.1,q.2.2),(q.2.1,q.1.2))
    have h := (mem_allComparisons hz).mp (hc hq)
    have h' : IsComparison z q' := ⟨h.1, h.2.trans (norm_sub_rev _ _)⟩
    let j : ↥S := ⟨directMotion z q, (hm q hq).1⟩
    let j' : ↥S := ⟨directMotion z q', (hm q hq).2⟩
    have hd := (directMotion_spec hz h).2
    have hd' := (directMotion_spec hz h').2
    have hx := ha j q.1 hd.1
    have hy := ha j q.2 hd.2
    have he : ‖r j'‖ = ‖r j‖ := reverse_norm_eq (hZ.ne h.1) hx hy
      (ha j' q'.1 hd'.1) (ha j' q'.2 hd'.2)
    obtain ⟨s, hs, hr⟩ := exists_scale hZ hx hy (hseg q hq).1 (hseg q hq).2
    have hp : P ‖r j‖ := ⟨⟨s, hs⟩, hr⟩
    let i : ↥G := ⟨j, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    let i' : ↥G := ⟨j', mem_filter.mpr ⟨mem_univ _, he.symm ▸ hp⟩⟩
    exact ⟨(i,i'), congrArg pick (show modulus i' = modulus i from Subtype.ext he), hd, hd'⟩
  obtain ⟨q₀, h₀⟩ := hQ
  let f (q) := if h : q ∈ Q then (hass q h).choose else (hass q₀ h₀).choose
  refine ⟨G, sys, fun q => (f q).1, fun q => (f q).2, hnorm, ?_, ?_, ?_⟩
  all_goals
    intro q hq
    simp only [f, dite_eq_left hq]
  · exact (hass q hq).choose_spec.1
  · exact (hass q hq).choose_spec.2.1
  · exact (hass q hq).choose_spec.2.2

end PriceEntropy

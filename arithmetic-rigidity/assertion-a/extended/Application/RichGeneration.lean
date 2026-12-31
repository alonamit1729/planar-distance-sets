module

public import Application.EmbeddingAgreement
public import Application.ComparisonEnds
public import Reusable.Analysis.UnitGenerated
import Application.RegularComparisonMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generation by a band of rich multipliers

This proof of (2.10) only uses a central band. If its generated field
misses a point then on avoiding the rich lines, every remaining comparison
must belong to one of two small exceptional sets. The original uniform
segment law still assigns positive mass to the complement.
-/

public section
open Finset Real Filter
open scoped ComplexConjugate
namespace PriceEntropy
universe u

private theorem direction_cost {C B n H L d p q : ℝ} (hc : 0 ≤ C)
    (hn : 0 < n) (hH : 2 ≤ H) (hcap : H^2 ≤ (L^(9/20:ℝ)))
    (h₁ : 112*C ≤ H) (h₂ : 64*(1+12*B) ≤ H)
    (hd : d ≤ n/(L^(9/20:ℝ))) (hp : p ≤ 3*C*n^2/H + 4*C*n*d)
    (hq : q ≤ n^3*H + 12*B*H*n^3) :
    4*p/n^2 + 2*√(q/(n^3*(L^(9/20:ℝ)))) ≤ 1/2 := by
  have hH' := zero_lt_two.trans_le hH
  have hH₁ := one_le_two.trans hH
  have hHL := (le_self_pow₀ hH₁ (by decide : 2 ≠ 0)).trans hcap
  have hp' : p ≤ 7*C*n^2/H := by
    refine hp.trans ?_
    have hd' := hd.trans (div_le_div_of_nonneg_left hn.le hH' hHL)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 4*C*n))).trans_eq ?_
    ring
  have hp₁ : 4*p/n^2 ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < n^2)).mpr
    have h' := (le_div_iff₀ hH').mp hp'
    apply le_of_mul_le_mul_right _ hH'
    linarith only [h',mul_le_mul_of_nonneg_right h₁ (sq_nonneg n)]
  have hq₁ : √(q/(n^3*(L^(9/20:ℝ)))) ≤ 1/8 := by
    have hL := hH'.trans_le hHL
    refine sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr ?_⟩
    have h := mul_le_mul_of_nonneg_right h₂ hH'.le
    have h' : 64*(1+12*B)*H ≤ (L^(9/20:ℝ)) := (h.trans_eq (sq H).symm).trans hcap
    linarith only [hq,mul_le_mul_of_nonneg_left h' (pow_nonneg hn.le 3)]
  linarith only [hp₁,hq₁]

/-- A central band already generates the normalized point field.
Here `H` is the logarithm of the match cutoff. -/
theorem closure_middle_multipliers {Y : Type u} [Fintype Y] [DecidableEq Y]
    {C B : ℝ} (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) (hb : 0 ≤ B)
    (z : Y → ℂ) (hz : Function.Injective z) (hg : RichMotionBound z B)
    (h₀ : 0 ∈ Set.range z) (h₁ : 1 ∈ Set.range z)
    {H : ℝ} (hH : 2 ≤ H) (hsep : 112*C ≤ H) (hrich : 64*(1+12*B) ≤ H)
    (hn : 2 ≤ (Fintype.card Y:ℝ)) :
    let n := (Fintype.card Y:ℝ)
    let L := log (2*n)
    let J := middleMotions z (exp H)
    H^2 ≤ (L^(9/20:ℝ)) → ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
    Subfield.closure (Set.range fun j : ↥J => j.val.1) = Subfield.closure (Set.range z) := by
  classical
  intro n L J hcap hd
  let E := Subfield.closure (Set.range fun j : ↥J => j.val.1)
  refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
  · rintro _ ⟨j,rfl⟩
    obtain ⟨q,_,he⟩ := mem_image.mp (mem_filter.mp j.property).1
    change j.val.1 ∈ Subfield.closure (Set.range z)
    rw [← he]
    let F := Subfield.closure (Set.range z)
    have hf (x) : z x ∈ F := Subfield.subset_closure (Set.mem_range_self _)
    exact F.div_mem (F.sub_mem (hf q.2.2) (hf q.1.2)) (F.sub_mem (hf q.2.1) (hf q.1.1))
  rintro _ ⟨x,rfl⟩
  by_contra h
  have he : ∀ t ∈ E, conj t ∈ E := by
    refine Complex.conj_mem_closure_of_norm_eq_one ?_
    rintro _ ⟨j,rfl⟩
    exact (middleMotions_spec hz j).1
  obtain ⟨D,U,hD,hU,hdir⟩ := subfield_direction_exceptions hc hst E he z (segmentLengths z)
    ⟨x,h⟩ hz h₀ h₁ (fun i j hij => (mem_segmentLengths (z:=z)).mpr ⟨j,i,hij.symm,rfl⟩) hH
  obtain ⟨U',hU',hm⟩ := comparison_ends hb (one_le_two.trans hH) hn hz hg
  have hq : ((U ∪ U').card:ℝ) ≤ n^3*H + 12*B*H*n^3 := by
    refine (Nat.cast_le.mpr (card_union_le U U')).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hU hU'
  have hcost := direction_cost hc (zero_lt_two.trans_le hn) hH hcap hsep hrich hd hD hq
  have hmass := regular_comparison_mass hz hn hd univ D (U ∪ U')
  simp only [card_univ,sub_self,mul_zero,zero_div,zero_add] at hmass
  have hzero := hmass.trans hcost
  rw [sum_eq_zero] at hzero
  · linarith only [hzero]
  intro q hq'
  obtain ⟨hall,_,htar,hu⟩ := mem_filter.mp hq'
  obtain ⟨hne,heq⟩ := (mem_allComparisons hz).mp hall
  have hne' : q.1.2 ≠ q.2.2 := by
    intro hh
    rw [hh,sub_self,norm_zero] at heq
    exact hne (hz (sub_eq_zero.mp (norm_eq_zero.mp heq)).symm)
  have hj : directMotion z q ∈ J := (hm q hall (fun hh => hu (mem_union_right _ hh))).1
  have hmem : (directMotion z q).1 ∈ E :=
    Subfield.subset_closure (Set.mem_range_self (⟨_,hj⟩ : ↥J))
  exact (hu (mem_union_left _ (hdir _ _ _ _ hne hne' hmem (mem_sdiff.mp htar).2))).elim

end PriceEntropy

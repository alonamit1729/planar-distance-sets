module

public import Application.RichGeneration
public import Application.TwoRichQuadricBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The point field and its involution before the degree argument -/

public section
open Finset Real Filter
open scoped ComplexConjugate
namespace PriceEntropy
universe u

private theorem exists_nonreal_sample {Y : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y → ℂ) (hz : Function.Injective z) (h₀ : 0 ∈ Set.range z)
    (hn : 5 ≤ (Fintype.card Y:ℝ))
    (hd : ((segmentLengths z).card:ℝ) ≤ (Fintype.card Y:ℝ)/4) :
    ∃ y, conj (z y) ≠ z y := by
  classical
  by_contra! hfix
  obtain ⟨i,hi⟩ := h₀
  let D := insert 0 (segmentLengths z)
  have hsub : univ.image z ⊆ D.image (fun d : ℝ => (d:ℂ)) ∪ D.image (fun d : ℝ => -(d:ℂ)) := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    have hx : ‖z x‖ ∈ D := by
      by_cases h : i = x
      · rw [← h,hi,norm_zero]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_segmentLengths.mpr ⟨i,x,h,by simp [hi]⟩)
    have he := Complex.mul_conj (z x)
    rw [hfix,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,← sq] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨_,hx,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hx,e.symm⟩)
  have hh : (univ.image z).card ≤ D.card + D.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_of_injective _ hz,card_univ] at hh
  have he := card_insert_le (0:ℝ) (segmentLengths z)
  have hr : (Fintype.card Y:ℝ) ≤ (D.card:ℝ)+D.card := by exact_mod_cast hh
  have hr' : (D.card:ℝ) ≤ (segmentLengths z).card+(1:ℝ) := by unfold D; exact_mod_cast he
  linarith only [hr,hr',hn,hd]

set_option maxHeartbeats 1200000 in
/-- Price (2.10) in a form uniform over families of occurring motions.
It suffices to include the whole central band at match cutoff
`exp (L^(1/5))`. Taking all labels, or just labels over this cutoff,
gives the two generation statements. The involution is nonidentity. -/
theorem eventually_point_involution {B D₀ C : ℝ}
    (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ n : ℝ in atTop, ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      let L := log (2*n)
      let J := middleMotions z (exp (L^(1/5:ℝ)))
      let F := Subfield.closure (Set.range z)
      n = Fintype.card Y → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      (∀ T : Finset (ℂ × ℂ), J ⊆ T → T ⊆ motionLabels z (allComparisons z) →
        Subfield.closure (Set.range fun j : ↥T => j.val.1) = F) ∧
      (∀ z ∈ F, conj z ∈ F) ∧
      ∃ τ : F ≃+* F, Function.Involutive τ ∧ (∃ x, τ x ≠ x) ∧
        (∀ x : F, (τ x:ℂ) = conj (x:ℂ)) ∧ ∀ x : F, ‖(x:ℂ)‖ = 1 → τ x = x⁻¹ := by
  let K := max (D₀+1) 1 * (8*B)^2
  have hk : 0 ≤ K := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  have ht : Tendsto (fun n : ℝ => log (2*n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp ht
  filter_upwards [eventually_ge_atTop (5:ℝ), ht.eventually (eventually_ge_atTop 16),
    hpow.eventually (eventually_ge_atTop 2), hpow.eventually (eventually_ge_atTop (112*C)),
    hpow.eventually (eventually_ge_atTop (64*(1+12*K)))] with n hn hl hh hsep hr
  intro Y _ _ z L J F hn' hz h0 h1 hd
  subst n
  have h₂ : 2 ≤ (Fintype.card Y:ℝ) := by linarith only [hn]
  have hl' : 1 ≤ L := by change 16 ≤ L at hl; linarith only [hl]
  have hcap : (L^(1/5:ℝ))^2 ≤ (L^(9/20:ℝ)) := by
    rw [sq,← rpow_add (zero_lt_one.trans_le hl')]
    exact rpow_le_rpow_of_exponent_le hl' (by norm_num)
  have hJ : Subfield.closure (Set.range fun j : ↥J => j.val.1) = F :=
    closure_middle_multipliers hc hst hk z hz (htwo.richMotionBound hz hb hss) h0 h1
      hh hsep hr h₂ hcap hd
  have hconj : ∀ z ∈ F, conj z ∈ F := by
    rw [← hJ]
    apply Complex.conj_mem_closure_of_norm_eq_one
    rintro _ ⟨j,rfl⟩
    exact (middleMotions_spec hz j).1
  obtain ⟨τ,hi,hτ,hu⟩ := Complex.exists_conj_equiv_of_stable F hconj
  have hs : (4:ℝ) ≤ (L^(9/20:ℝ)) := by
    have ht2 : 2 ≤ L^(1/5:ℝ) := hh
    nlinarith only [hcap, ht2]
  obtain ⟨i,hi'⟩ := exists_nonreal_sample z hz h0 hn
    (hd.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hs))
  let x : F := ⟨z i,Subfield.subset_closure (Set.mem_range_self i)⟩
  refine ⟨?_,hconj,τ,hi,⟨x,fun he => hi' ((hτ x).symm.trans (congrArg Subtype.val he))⟩,hτ,hu⟩
  intro T hsub hT
  apply le_antisymm
  · refine Subfield.closure_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨q,_,he⟩ := mem_image.mp (hT j.property)
    change j.val.1 ∈ F
    rw [← he]
    have hf (i) : z i ∈ F := Subfield.subset_closure (Set.mem_range_self _)
    exact F.div_mem (F.sub_mem (hf q.2.2) (hf q.1.2)) (F.sub_mem (hf q.2.1) (hf q.1.1))
  · rw [← hJ]
    apply Subfield.closure_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val,hsub j.property⟩,rfl⟩

end PriceEntropy

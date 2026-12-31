module

public import Application.ComparisonEnds
import Application.CellRemoval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging losses for matched source cells, §7.1

The reference grid lives on `E`. A later test can ask for source
labels on any subset `S` and is charged only on comparisons whose
first match is in that subset. This avoids transferring the original
population estimate to an arbitrary subset.
-/

public section
open Finset Real Filter
namespace PriceEntropy

private theorem eventually_refinement_cost {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, L = log (2*n) → 2 ≤ n →
      let K := C*(1+2*log (n/2))
      let h := (log L)^100
      1 ≤ h ∧ 0 ≤ K ∧ 4*K*exp (-h) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (12*C), eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with L hl hl' hw
  intro n hL hn K h
  change 2 ≤ log L at hw
  have hp := zero_lt_one.trans_le hl'
  have hn' := zero_lt_two.trans_le hn
  have hlog := log_nonneg ((one_le_div (by norm_num : (0:ℝ)<2)).mpr hn)
  have hlog' : log (n/2) ≤ L := by
    rw [hL]
    exact log_le_log (by positivity) (by linarith only [hn])
  have hh : 2*log L ≤ h := by
    refine (mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ log L)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ log L) (by decide)
  refine ⟨by linarith only [hw,hh],by unfold K; positivity,?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  calc
    _ ≤ 4*(C*(3*L)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [hlog',hl']) hc) (by norm_num)
    _ = 12*C*L := by ring
    _ ≤ L*L := mul_le_mul_of_nonneg_right hl hp.le
    _ = exp (2*log L) := by rw [two_mul,exp_add,exp_log hp]
    _ ≤ exp h := exp_le_exp.mpr hh

set_option maxHeartbeats 600000 in
/-- Retain motions with enough distinct matched source cells, at a loss
of at most `n³` in-order comparisons. An arbitrary subset of the middle
family may be tested. The energy bounds are deduced on the original
sample and every individual cell from the same incidence hypothesis. -/
theorem eventually_matched_source_refinement {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y Λ : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Λ]
      (z : Y → ℂ) (E S : Finset Y) (l : Y → Λ),
      let n := (Fintype.card Y:ℝ)
      let h := (log L)^100
      let k := exp (L^(3/20:ℝ))
      let J := middleMotions z k
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      let X := E.image l
      ∀ G : Finset ↥J,
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C → S ⊆ E →
      (X.card:ℝ) ≤ k →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((M j ∩ (E ×ˢ E)).image fun p => (l p.1,l p.2)).filter
          fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      ∃ G' ⊆ G, ∃ B : Finset ((Y × Y) × (Y × Y)), (B.card:ℝ) ≤ n^3 ∧
        (∀ j ∈ G', (X.card:ℝ) ≤ exp (5*h)*(((M j ∩ (S ×ˢ S)).image fun p => l p.1).card:ℝ)) ∧
        ∀ q ∈ allComparisons z, q.1 ∈ S ×ˢ S → q ∉ B →
          ∀ j ∈ G, j.val = directMotion z q → j ∈ G' := by
  filter_upwards [eventually_refinement_cost hc] with L hb
  intro Y Λ _ _ _ z E S l n h k J M X G hL hn hz hGK hS hX hpop hdeg
  let K := C*(1+2*log (n/2))
  obtain ⟨hh,hK,hcost⟩ := hb hL hn
  have hn' : 0 < n := zero_lt_two.trans_le hn
  let s := (allComparisons z).filter fun q => directMotion z q ∈ G.image Subtype.val
  have hs : ∀ q ∈ s, IsComparison z q :=
    fun q hq => (mem_allComparisons hz).mp (mem_filter.mp hq).1
  have hm (j : ↥(motionLabels z s)) : ∃ g ∈ G, g.val = j.val := by
    obtain ⟨q,hq,he⟩ := mem_image.mp j.property
    rw [← he]
    exact mem_image.mp (mem_filter.mp hq).2
  have he := hGK.segment_energy hz hn hc
  have hfull := he univ
  rw [card_univ] at hfull
  let F := univ.filter fun q : ↥s => let j := labelOf z q
    q.val.1 ∈ S ×ˢ S ∧ (X.card:ℝ) ≤ ((allMatches z j).card:ℝ) ∧
      exp (5*h)*(((allMatches z j ∩ (S ×ˢ S)).image fun p => l p.1).card:ℝ) < X.card
  let B := F.image Subtype.val
  have hF : (F.card:ℝ) ≤ 4*K*n^3*exp (-h) := by
    refine card_few_source_cells_le E S l h hn' (Nat.cast_le.mpr (card_le_univ E)) hS
      hh hK hz hs hfull (fun i _ => he _) ?_ ?_
    · intro i hi
      rw [div_mul_eq_mul_div,div_le_iff₀ hn',mul_comm (exp _)]
      exact hpop i hi
    · intro j _ i hi
      obtain ⟨g,hg,eg⟩ := hm j
      have hj : allMatches z j = M g := by unfold allMatches M; rw [eg]
      dsimp only
      rw [hj]
      exact hdeg g hg i hi
  let G' := G.filter fun j =>
    (X.card:ℝ) ≤ exp (5*h)*(((M j ∩ (S ×ˢ S)).image fun p => l p.1).card:ℝ)
  refine ⟨G',filter_subset _ _,B,?_,fun _ hj => (mem_filter.mp hj).2,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (hF.trans ?_)
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hcost
  intro q hq hs' hq' j hj ej
  have hqs : q ∈ s := mem_filter.mpr ⟨hq,mem_image.mpr ⟨j,hj,ej⟩⟩
  refine mem_filter.mpr ⟨hj,le_of_not_gt fun hbad => hq' ?_⟩
  have heq : labelOf z (s := s) ⟨q,hqs⟩ = ⟨j.val,by rw [ej]; exact mem_image_of_mem _ hqs⟩ :=
    Subtype.ext ej.symm
  have hw : allMatches z (labelOf z (s := s) ⟨q,hqs⟩) = M j := by rw [heq]; rfl
  refine mem_image.mpr ⟨⟨q,hqs⟩,mem_filter.mpr ⟨mem_univ _,hs',?_⟩,rfl⟩
  rw [hw]
  exact ⟨hX.trans (middleMotions_spec hz j).2.1,hbad⟩

end PriceEntropy

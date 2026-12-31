module

public import Application.MatchedRefinement
public import Reusable.Analysis.CellTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Detection of small affine values on a restricted set of matches -/
public section
open Finset Real Filter
namespace PriceEntropy

set_option maxHeartbeats 650000 in
/-- The matched-point test of §7.4. Restrict matches to any fixed subset
`S` of the chart domain `P`, keeping the original grid on `E`. Removing
at most `n³` comparisons with first match in the test set makes the
conclusion simultaneous in all rows, even for zero error. -/
theorem eventually_affine_detection {C : ℝ} (hc : 0 ≤ C) :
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
      ∀ P ⊆ E, S ⊆ P → X.Nonempty →
      (∀ i ∈ P.image l, n*exp (-10*h) ≤ ((P.filter fun y => l y = i).card:ℝ)*X.card) →
      ∃ G' ⊆ G, ∃ B : Finset ((Y × Y) × (Y × Y)), (B.card:ℝ) ≤ n^3 ∧
        (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : Y → V) (R : ℝ),
          (∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
            ((P.filter fun x => ‖g (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(log L)^200)) →
          (∀ x ∈ P, ∀ y ∈ P, l x = l y → ‖v x-v y‖ ≤ exp (-R)/2) →
          ∀ j ∈ G', ∀ (f : V →L[ℂ] ℂ) (c : ℂ) (b : ℝ), 0 ≤ b →
            (∀ p ∈ M j ∩ (S ×ˢ S), ‖f (v p.1)+c‖ ≤ b) →
            ‖f‖ ≤ 2*b*exp R) ∧
        ∀ q ∈ allComparisons z, q.1 ∈ S ×ˢ S → q ∉ B →
          ∀ j ∈ G, j.val = directMotion z q → j ∈ G' := by
  filter_upwards [eventually_matched_source_refinement hc,
    tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with L href hw
  intro Y Λ _ _ _ z E S l n h k J M X G hL hn hz hg hS hx he hd P _hp hs hX hpop
  obtain ⟨G',gsub,B,hB,hm,hret⟩ := href z E S l G hL hn hz hg hS hx he hd
  refine ⟨G',gsub,B,hB,?_,hret⟩
  intro V _ _ v R hsmall hdiam j hj f c b hb htest
  let T := (M j ∩ (S ×ˢ S)).image fun p => l p.1
  have hp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hX)
  have hn' : 0 < n := zero_lt_two.trans_le hn
  change 2 ≤ log L at hw
  have hh : 15*h < (log L)^200 := by
    have ht : 15 < h := lt_of_lt_of_le (by norm_num : (15:ℝ) < 2^100)
      (pow_le_pow_left₀ (by norm_num) hw 100)
    rw [show 200 = 100+100 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right ht (by linarith)
  have hmass : n*exp (-(log L)^200) < T.card * (n*exp (-10*h)/X.card) := by
    calc
      _ < n*exp (-15*h) :=
        mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith only [hh])) hn'
      _ ≤ _ := by
        rw [← mul_div_assoc,le_div_iff₀ hp]
        refine (mul_le_mul_of_nonneg_left (hm j hj) (by positivity : 0 ≤ n*exp (-15*h))).trans_eq ?_
        change n*exp (-15*h)*(exp (5*h)*T.card) = _
        rw [← mul_assoc, mul_assoc n, ← exp_add, show -15*h+5*h = -10*h by ring, mul_comm]
  have hrow : ‖f‖ * (exp (-R)-exp (-R)/2) ≤ b := by
    apply norm_mul_sub_le_of_cell_tests P v l T f (-c) hb hsmall hdiam hmass
    · intro i hi
      obtain ⟨p,hp',heq⟩ := mem_image.mp hi
      exact (div_le_iff₀ hp).mpr
        (hpop i (mem_image.mpr ⟨p.1,hs (mem_product.mp (mem_inter.mp hp').2).1,heq⟩))
    · intro i hi
      obtain ⟨p,hp',heq⟩ := mem_image.mp hi
      exact ⟨p.1,hs (mem_product.mp (mem_inter.mp hp').2).1,heq,
        by rw [sub_neg_eq_add]; exact htest p hp'⟩
  rw [exp_neg] at hrow
  field_simp at hrow
  linarith only [hrow]

end PriceEntropy

module

public import Reusable.LinearAlgebra.DiagonalWords
public import Application.ProjectionPairs
import Reusable.Analysis.SampledDiameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter induction for a finite family of simultaneous diagonal rows

Eliminate one column on the entire family. On returning from the
recursion, test a small set of rows to bound the diameter on one
common subset. All scales are finite and all losses are explicit.
-/

public section
open Finset
namespace PriceEntropy

set_option maxHeartbeats 800000 in
/-- A common net for a family and its words suffices. Write `d` for the
ambient number of coordinates, `b` for a point loss per tested row.
At most `d` rows are tested at each of the `I.card` stages.
The input matches may have arbitrary translations. -/
theorem diameter_of_diagonal_net {Y γ ι : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ] [Fintype ι]
    (E W : Finset Y) (z : Y → ι → ℂ) (M : γ → Finset (Y × Y)) (u : γ → ι → ℂ)
    {b U ε D : ℝ} (hb : 0 ≤ b) (hU : 0 ≤ U) (he : 0 < ε) (he' : ε ≤ 1) (hD : 0 ≤ D)
    (hu : ∀ j i, ‖u j i‖ ≤ U)
    (hg : (W.card:ℝ)^4*D ≤ (Fintype.card Y:ℝ)^3)
    (ha : ∀ j, ∀ p ∈ M j, ∀ q ∈ M j, z p.2-z q.2 = u j * (z p.1-z q.1))
    (hslope : ∀ i, ∀ c : ℂ, c ≠ 0 →
      (∑ j with ‖u j i/c-1‖ ≤ ε, ((M j ∩ (E ×ˢ E)).card:ℝ)^2) ≤ D)
    (hm : ∀ T ⊆ E ×ˢ E, b*Fintype.card Y/2 ≤ (T.card:ℝ) → (Fintype.card Y:ℝ)^3 <
      (((univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
        (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T).card:ℝ))
    (I : Finset ι) (F : Finset (ι → ℂ)) (r : ℝ) (hr : 0 < r)
    (hsize : (Fintype.card Y:ℝ)/2 + I.card * (Fintype.card ι:ℝ) * b ≤ E.card)
    (hsupp : ∀ a ∈ F, ∀ i ∉ I, a i = 0)
    (hnet : ∀ x ∈ E, ∃ y ∈ W, ∀ a ∈ F, ∀ w ∈ diagonalWords u I.card,
      ‖(a*w) ⬝ᵥ (z x-z y)‖ ≤ 2*r) :
    ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ I.card * (Fintype.card ι:ℝ) * b ∧
      ∀ a ∈ F, ∀ x ∈ P, ∀ y ∈ P, ‖a ⬝ᵥ z x - a ⬝ᵥ z y‖ ≤
        r * (4000 * (2:ℝ)^(Fintype.card ι) * (1+U) / ε)^I.card := by
  classical
  induction I using Finset.induction_on generalizing F r with
  | empty =>
    refine ⟨E,Subset.refl _,by simp,?_⟩
    intro a ha' x _ y _
    have hz : a = 0 := funext fun i => hsupp a ha' i (by simp)
    simpa [hz] using hr.le
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hsize hnet ⊢
    let K := 4000 * (2:ℝ)^(Fintype.card ι) * (1+U) / ε
    let F' := (F ×ˢ univ).image (fun t => t.1*u t.2 - u t.2 i • t.1)
    have hsupp' : ∀ a ∈ F', ∀ k ∉ I, a k = 0 := by
      intro a h k hk
      obtain ⟨⟨f,j⟩,hf,rfl⟩ := mem_image.mp h
      by_cases e : k = i
      · simp [e,mul_comm]
      have h0 := hsupp f (mem_product.mp hf).1 k (by simp [hk,e])
      simp [h0]
    have hnet' : ∀ x ∈ E, ∃ y ∈ W, ∀ a ∈ F', ∀ w ∈ diagonalWords u I.card,
        ‖(a*w) ⬝ᵥ (z x-z y)‖ ≤ 2*(r*(1+U)) := by
      intro x hx
      obtain ⟨y,hy,h⟩ := hnet _ hx
      refine ⟨y,hy,?_⟩
      intro a h' w hw
      obtain ⟨⟨f,j⟩,hf,rfl⟩ := mem_image.mp h'
      rw [← mul_assoc 2]
      exact norm_diagonalWords_residual_le (h f (mem_product.mp hf).1) i j (hu j i) w hw
    rw [Nat.cast_add,Nat.cast_one] at hsize ⊢
    have hsize' : (Fintype.card Y:ℝ)/2 + I.card * (Fintype.card ι:ℝ) * b ≤ E.card := by
      linarith only [hsize,mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hb]
    obtain ⟨S,hS,hloss,hdiam⟩ := ih F' (r*(1+U)) (by positivity) hsize' hsupp' hnet'
    have hlarge : (Fintype.card Y:ℝ)/2 ≤ S.card := by linarith only [hsize',hloss]
    let R := r*(1+U)*K^I.card
    let s := 2000*R/ε
    have hk : 1 ≤ K := by
      unfold K
      rw [le_div_iff₀ he,one_mul]
      exact he'.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
        (le_add_of_nonneg_right hU))
    have hR : r ≤ R := le_trans (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right hU))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))
    have hs : 0 < s := div_pos (mul_pos (by norm_num) (hr.trans_le hR)) he
    have hfar : ∀ a ∈ F,
        (((S ×ˢ S).filter fun p => s ≤ ‖a ⬝ᵥ z p.1 - a ⬝ᵥ z p.2‖).card:ℝ) < b*S.card := by
      intro a ha'
      refine few_far_pairs S (W.image fun y => a ⬝ᵥ z y) (fun x => a ⬝ᵥ z x)
        M (fun j => u j i) (r := R) hs he he' (by unfold s; rw [mul_div_cancel₀ _ he.ne'])
        hD ((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr card_image_le) 4)
          hD).trans hg) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨y,hy,h⟩ := hnet x (hS hx)
        have h' := h _ ha' 1 (one_mem_diagonalWords _ _)
        rw [mul_one,dotProduct_sub] at h'
        exact ⟨_,mem_image_of_mem _ hy,h'.trans (mul_le_mul_of_nonneg_left hR zero_le_two)⟩
      · intro j p hp q hq hp' hq'
        have hres := hdiam (a*u j - u j i • a)
          (mem_image.mpr ⟨(a,j),mem_product.mpr ⟨ha',mem_univ _⟩,rfl⟩)
          p.1 (mem_product.mp hp').1 q.1 (mem_product.mp hq').1
        have hid : a ⬝ᵥ (u j * (z p.1-z q.1)) = (a*u j) ⬝ᵥ (z p.1-z q.1) := by
          simp only [dotProduct,Pi.mul_apply,mul_assoc]
        rw [← dotProduct_sub,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hres
        rw [← dotProduct_sub,ha j p hp q hq,hid,← dotProduct_sub]
        exact hres
      · intro c hc
        refine le_trans ?_ (hslope i c hc)
        exact sum_le_sum fun j _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
          (card_le_card (inter_subset_inter (Subset.refl _) (product_subset_product hS hS)))) 2
      · intro T hT ht
        apply hm T (hT.trans (product_subset_product hS hS))
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hlarge hb).trans ht
    obtain ⟨P,hP,hcut,hd⟩ := exists_subset_diameter_of_few_far_pairs S z F hs hb hfar
    refine ⟨P,hP.trans hS,?_,?_⟩
    · linarith only [hloss,hcut]
    intro a ha' x hx y hy
    refine (hd _ ha' x hx y hy).trans_eq ?_
    change 2*(2:ℝ)^(Fintype.card ι)*s = r*K^(I.card+1)
    rw [pow_succ]
    unfold s R
    conv_rhs => rhs; rhs; unfold K
    ring

end PriceEntropy

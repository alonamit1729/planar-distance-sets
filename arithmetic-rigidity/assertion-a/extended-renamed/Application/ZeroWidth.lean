module

public import Application.AffineDetection
public import Application.InternalComparisons
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.LinearCombination

/-! # Ruling out zero width in the next coordinate of §7.4 -/

public section
open Finset Real Filter
namespace PriceEntropy

set_option maxHeartbeats 850000 in
/-- The new coordinate has no exact affine interpolant on the specified
sample. The old chart has a simultaneous eigenbasis. A hypothetical
interpolant selects a *single* eigenline before choosing the comparison.
Thus the indicated subfield comparison budgets are only needed one
index at a time. They remain explicit hypotheses. -/
theorem eventually_no_zero_width {C A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) :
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
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n/L^(3/100:ℝ) ≤ S.card → 1 < S.card →
      ∀ {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : Y → V) (R : ℝ),
      (∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
        ((P.filter fun x => ‖g (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(log L)^200)) →
      (∀ x ∈ P, ∀ y ∈ P, l x = l y → ‖v x-v y‖ ≤ exp (-R)/2) →
      ∀ (e : Module.Basis ι ℂ V) (T : ↥J → V →L[ℂ] V) (Z : Y → ℂ)
        (r : ι → ↥J → ℂ) (u : ↥J → ℂ)
        (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      Function.Injective Z →
      (∀ j ∈ G, ∀ i, T j (e i) = r i j • e i) →
      (∀ j ∈ G, ∃ b : V, ∃ t : ℂ, ∀ p ∈ M j,
        v p.2 = T j (v p.1)+b ∧ Z p.2 = u j*Z p.1+t) →
      (∀ q ∈ regularComparisons z S D U, ∃ j ∈ G, j.val = directMotion z q) →
      (∀ i, ∃ D' U', ((D ∪ D').card : ℝ) ≤ n^2/L^(2/25:ℝ) ∧
        ((U ∪ U').card : ℝ) ≤ A*L^(4/25:ℝ)*n^3 ∧
        ∀ q ∈ regularComparisons z S D' ∅, ∀ j ∈ G,
          j.val = directMotion z q → r i j = u j → q ∈ U') →
      ∀ (f : V →L[ℂ] ℂ) (c : ℂ), ¬ ∀ x ∈ S, Z x = f (v x)+c := by
  filter_upwards [eventually_affine_detection hc, eventually_width_witness ha]
    with L hdet hw
  intro Y Λ _ _ _ z E S l n h k J M X G hL hn hz hg hS hx he hd P hp hs hX hpop
    hlen hsize hcard V ι _ _ v R hsmall hdiam e T Z r u D U hZ heig hact hcov hexc f c hfit
  have hi : ∃ i, f (e i) ≠ 0 := by
    by_contra! hh
    have hf : f.toLinearMap = 0 := e.ext (fun i => hh i)
    have h0 (w : V) : f w = 0 := DFunLike.congr_fun hf w
    obtain ⟨x,hx',y,hy',hne⟩ := one_lt_card.mp hcard
    exact hne (hZ (by rw [hfit x hx',hfit y hy',h0,h0]))
  obtain ⟨i,hi⟩ := hi
  obtain ⟨D',U',hD,hU,heq⟩ := hexc i
  obtain ⟨G',gsub,B,hB,ht,hret⟩ := hdet z E S l G hL hn hz hg hS hx he hd P hp hs hX hpop
  obtain ⟨q,hq,hqb⟩ := hw z S (D ∪ D') (U ∪ U') B hL hn hz hlen hsize hD hU hB
  obtain ⟨hq₀,h₁,h₂,h₃⟩ := mem_filter.mp hq
  obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp h₁
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp h₂
  obtain ⟨j,hj,hqj⟩ := hcov q (mem_filter.mpr ⟨hq₀,
    mem_sdiff.mpr ⟨hx₁,fun a => hx₂ (mem_union_left _ a)⟩,
    mem_sdiff.mpr ⟨hy₁,fun a => hy₂ (mem_union_left _ a)⟩,fun a => h₃ (mem_union_left _ a)⟩)
  have hj' := hret q hq₀ (mem_product.mpr
    ⟨(mem_product.mp hx₁).1,(mem_product.mp hy₁).1⟩) hqb j hj hqj
  apply h₃
  refine mem_union_right _ (heq q (mem_filter.mpr ⟨hq₀,
    mem_sdiff.mpr ⟨hx₁,fun a => hx₂ (mem_union_right _ a)⟩,
    mem_sdiff.mpr ⟨hy₁,fun a => hy₂ (mem_union_right _ a)⟩,notMem_empty _⟩) j hj hqj ?_)
  obtain ⟨b,t,hm⟩ := hact j hj
  let F := f.comp (T j) - u j • f
  have htest (p) (hpm : p ∈ M j ∩ (S ×ˢ S)) :
      ‖F (v p.1) + (f b+c-(u j*c+t))‖ ≤ 0 := by
    obtain ⟨hv,hz'⟩ := hm p (mem_inter.mp hpm).1
    obtain ⟨hs₁,hs₂⟩ := mem_product.mp (mem_inter.mp hpm).2
    rw [hfit _ hs₂, hfit _ hs₁, hv, map_add] at hz'
    apply le_of_eq
    rw [norm_eq_zero]
    unfold F
    rw [sub_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
    linear_combination hz'
  have hzero := ht v R hsmall hdiam j hj' F (f b+c-(u j*c+t)) 0 le_rfl htest
  rw [mul_zero,zero_mul] at hzero
  have hh : F (e i) = 0 := norm_le_zero_iff.mp ((F.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hzero (norm_nonneg _)).trans_eq (zero_mul _)))
  unfold F at hh
  rw [sub_apply,ContinuousLinearMap.comp_apply,heig j hj i,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,sub_eq_zero] at hh
  exact mul_right_cancel₀ hi hh

end PriceEntropy

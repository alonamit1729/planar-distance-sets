module

public import Application.AffineDetection
public import Application.TwoRichQuadricBound
public import Application.RegularFamily
public import Application.RatioException
public import Application.RectangleWitness
public import Application.ResidualRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Large residuals in the new coordinate, §7.4

Use an interior match as the first match and an exterior match as
the second. Affine detection charges exceptions on the interior set,
while the ratio test is applied to the reversed pair of matches. Its
incidence and energy bounds use the full working set.
-/
public section
open Finset Real Filter
namespace PriceEntropy

set_option maxHeartbeats 1500000 in
/-- The set on which a normalized residual exceeds the outer cutoff
is too small to give an admissible width sample. -/
theorem eventually_residual_tail {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y Λ : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Λ]
      (z : Y → ℂ) (E S : Finset Y) (l : Y → Λ),
      let n := (Fintype.card Y:ℝ)
      let h := (log L)^100
      let k := exp (L^(3/20:ℝ))
      let J := middleMotions z k
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      let X := E.image l
      ∀ G : Finset ↥J,
      L = log (2*n) → 2 ≤ n → Function.Injective z → S ⊆ E →
      (X.card:ℝ) ≤ k →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((M j ∩ (E ×ˢ E)).image fun p => (l p.1,l p.2)).filter
          fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      ∀ P ⊆ E, S ⊆ P → X.Nonempty →
      (∀ i ∈ P.image l, n*exp (-10*h) ≤ ((P.filter fun y => l y = i).card:ℝ)*X.card) →
      let W := log L
      let R := W^400
      let ε := exp (-1035*W^3)
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
        (v : Y → V) (w : Y → ℂ) (u : ↥J → ℂ) (D : Finset (Y × Y))
        (U : Finset ((Y × Y) × (Y × Y))),
        ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n/L^(3/100:ℝ) ≤ S.card →
        (D.card:ℝ) ≤ n^2/L^(2/25:ℝ) → (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
        (∀ q ∈ regularComparisons z P D U, ∃ j ∈ G, j.val = directMotion z q) →
        (∀ j ∈ G, u j ≠ 0 ∧ |log ‖u j‖| ≤ 2071*W^3) →
        (∀ c : ℂ, c ≠ 0 → (∑ j with ‖u j/c-1‖ ≤ ε,
          ((M j ∩ (P ×ˢ P)).card:ℝ)^2) ≤ n^3 * exp (-100*W^3)) →
        (∀ x ∈ S, ‖w x‖ ≤ 1) → (∀ x ∈ P, ‖v x‖ ≤ 1) →
        (∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
          ((P.filter fun x => ‖g (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200))) →
        (∀ x ∈ P, ∀ y ∈ P, l x = l y → ‖v x-v y‖ ≤ exp (-R)/2) →
        (∀ j ∈ G, ∃ (f : V →L[ℂ] ℂ) (c : ℂ), ∀ p ∈ M j,
          w p.2 = u j * w p.1 + (f (v p.1)+c)) →
        ((P.filter fun x => exp (5*R) < ‖w x‖).card:ℝ) < n/L^(3/100:ℝ) := by
  classical
  let C := max (D₀+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_affine_detection hC, eventually_ratio_exception hB hSS,
      eventually_rectangle_witness (show 0 ≤ A+2 by positivity), eventually_ge_atTop (1:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (10:ℝ))] with L hdet hrat hrect hl hw
  intro Y Λ _ _ _ z E S l n h k J M X G hL hn hz hS hx he hd P hp hs hX hpop W R ε
    V _ _ v w u D U hlen hsize hD hU hcov hlog hslope hwS hv hsmall hdiam hact
  let O := P.filter fun x => exp (5*R) < ‖w x‖
  let r := fun p : Y × Y => w p.2 / w p.1
  obtain ⟨G',_,Q,hQ,hlin,hret⟩ := hdet z E S l G hL hn hz
    (hTwo.richMotionBound hz hB hSS) hS hx he hd P hp hs hX hpop
  obtain ⟨B',hB',hbad⟩ := hrat z P u r hL hn hz hslope
  let U' := U ∪ Q ∪ B'.image Prod.swap
  have hu' : (U'.card:ℝ) ≤ (A+2)*L^(4/25:ℝ)*n^3 := by
    have hq : (Q.card:ℝ) ≤ L^(4/25:ℝ)*n^3 :=
      hQ.trans (le_mul_of_one_le_left (by positivity) (one_le_rpow hl (by norm_num)))
    have hh : U'.card ≤ U.card + Q.card + B'.card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [Nat.cast_add,Nat.cast_add]
    linarith only [hU,hq,hB']
  by_contra! ho
  obtain ⟨q,hq,hi,ho'⟩ := hrect z P S O D U' hL hn hz hlen hs
    (filter_subset _ _) hsize ho hD hu'
  obtain ⟨hc,h₁,h₂,h₃⟩ := mem_filter.mp hq
  have hnot := not_or.mp (mt mem_union.mpr h₃)
  have hnot' := not_or.mp (mt mem_union.mpr hnot.1)
  obtain ⟨j,hj,ej⟩ := hcov q (mem_filter.mpr ⟨hc,h₁,h₂,hnot'.1⟩)
  have hj' : j ∈ G' := hret q hc hi hnot'.2 j hj ej
  obtain ⟨f,c,hm⟩ := hact j hj
  have htest (p) (hpm : p ∈ M j ∩ (S ×ˢ S)) : ‖f (v p.1)+c‖ ≤ 1+‖u j‖ := by
    obtain ⟨hpm,hp'⟩ := mem_inter.mp hpm
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hp'
    rw [show f (v p.1)+c = w p.2 - u j * w p.1 by rw [hm p hpm,add_sub_cancel_left]]
    refine (norm_sub_le _ _).trans (add_le_add (hwS _ hi₂) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hwS _ hi₁)
  have hf := hlin v R hsmall hdiam j hj' f c _ (by positivity : 0 ≤ 1+‖u j‖) htest
  have hmatch := (directMotion_spec hz ((mem_allComparisons hz).mp hc)).2
  rw [← ej] at hmatch
  obtain ⟨hx,hx'⟩ := mem_filter.mp (mem_product.mp ho').1
  obtain ⟨hy,hy'⟩ := mem_filter.mp (mem_product.mp ho').2
  obtain ⟨hu,hlog'⟩ := hlog j hj
  obtain ⟨hr₀,hr₁⟩ := residual_ratio hw f c (u j) (v q.2.1) (v q.1.1)
    (w q.2.1) (w q.2.2) hu hlog' (hv _ hx) (hv _ (hs (mem_product.mp hi).1)) hf
    (htest q.1 (mem_inter.mpr ⟨hmatch.1,hi⟩)) (hm _ hmatch.2) hx' hy'
  have hmem := hbad j q.2 (mem_inter.mpr ⟨hmatch.2,mem_product.mpr ⟨hx,hy⟩⟩)
    q.1 (mem_inter.mpr ⟨hmatch.1, product_subset_product hs hs hi⟩) hu hr₀ hr₁
  exact hnot.2 (mem_image.mpr ⟨(q.2,q.1),hmem,rfl⟩)

end PriceEntropy

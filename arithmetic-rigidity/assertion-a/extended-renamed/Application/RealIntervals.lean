module

public import Application.ManyIntervals
public import Reusable.Analysis.GridWordRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The projection test on an actual real grid

After changing coordinates, the embedding values and the operators
are related by a single real injection. Arbitrary ill-conditioning is
allowed. The mesh need only be at most exp (−W^5100).
-/

public section
open Finset Filter Real
open scoped Pointwise ComplexConjugate
namespace PriceEntropy

private theorem word_error {W δ : ℝ} {m : ℕ} (hw : 3 ≤ W)
    (hm : (m:ℝ) ≤ W^10) (hd : 0 < δ) (hδ : δ ≤ exp (-(W^5100))) :
    exp (W^5000) * (exp (W^100)^m * (√(m:ℝ) * (2*δ))) ≤ 4 := by
  have h1 : 1 ≤ W := by linarith only [hw]
  have h0 : 0 ≤ W := zero_le_one.trans h1
  have hs : √(m:ℝ) ≤ exp (W^10) := by
    refine le_trans (sqrt_le_iff.mpr ⟨by positivity, hm.trans ?_⟩)
      ((show W^10 ≤ W^10+1 by linarith).trans (add_one_le_exp _))
    exact le_self_pow₀ (one_le_pow₀ h1) (by decide : 2 ≠ 0)
  have ht : (m:ℝ)*W^100 ≤ W^5000 := by
    refine (mul_le_mul_of_nonneg_right hm (pow_nonneg h0 _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  have he : W^5000 + (m:ℝ)*W^100 + W^10 + -(W^5100) ≤ 0 := by
    have hr : 3*W^5000 ≤ W^5100 := by
      refine (mul_le_mul_of_nonneg_right hw (pow_nonneg h0 _)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ h1 (by decide)
    linarith only [hr,ht,pow_le_pow_right₀ h1 (by decide : 10 ≤ 5000)]
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ exp (W^5000) * (exp (m*W^100) * (exp (W^10) * (2*exp (-(W^5100))))) := by
      gcongr
    _ = 2*exp (W^5000 + (m:ℝ)*W^100 + W^10 + -(W^5100)) := by
      simp only [Real.exp_add]
      ring
    _ ≤ 4 := by linarith only [Real.exp_le_one_iff.mpr he]

set_option maxHeartbeats 1600000 in
/-- In the real coordinates of §8.3, the grid counts in §8.4 and
the single slab estimate imply (8.4) for every unit real row.
In particular, there are no row extension or word bounds to supply. -/
theorem eventually_real_grid_intervals {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype ι] [DecidableEq ι]
      (z : Y → ℂ) (V : ι → Y → ℂ) (P E : Finset Y) (v : Y → EuclideanSpace ℝ ι)
      (o : ι → ℝ) (δ : ℝ)
      (Q : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let h := W^100
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J),
      let u := fun j : ↥G => fun i => r i j.val
      let Z := fun x i => V i x
      let l := fun x => gridIndex o δ (v x)
      let X := E.image l
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → E ⊆ P → 3*n ≤ 4*(E.card:ℝ) →
      Q ⊆ allComparisons z → 1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) →
      (∀ q ∈ Q, ∃ j ∈ G, j.val = directMotion z q) →
      (∀ j ∈ G, ∀ i, |log ‖r i j‖| ≤ 2071*W^3) →
      ((X-X).card:ℝ) ≤ exp h*X.card →
      (X.card:ℝ) ≤ exp (L^(3/20:ℝ)) →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((directMatches z j.val.1 j.val.2 ∩ (E ×ˢ E)).image fun p =>
          (l p.1,l p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      0 < δ → δ ≤ exp (-(W^5100)) →
      ∀ (A : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℂ)) (d b : ι → ℂ)
        (M : ↥G → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      Function.Injective A → (∀ i, ∃ j, ∀ x, A x j = conj (A x i)) →
      (∀ x, A (v x) = d * Z x + b) →
      (∀ j x, A (M j x) = u j * A x) → (∀ j, ‖M j‖ ≤ exp (W^100)) →
      ∀ f : EuclideanSpace ℝ ι →L[ℝ] ℝ, ‖f‖ = 1 →
      (∀ c : ℝ, ((E.filter fun x => |f (v x)-c| ≤ exp (-(W^400))).card:ℝ)
        ≤ n*exp (-(W^200))) →
      ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (W^4000) →
        ∃ x ∈ E, ∀ t ∈ U, exp (-(W^5000))/2 < |f (v x)-t| := by
  filter_upwards [eventually_many_intervals hc,
    tendsto_log_atTop.eventually (eventually_ge_atTop (3:ℝ))] with L hmain hw
  intro Y ι _ _ _ _ z V P E v o δ Q n W h J r G u Z l X hL hn hz hg hd hm hcount
    hco he hsize hQ hprob hcov hlog hdiff hX hpop hdeg hδ hmesh A d b M hi hconj hv ha hM
    f hf hslab
  change 3 ≤ W at hw
  have hw₀ : 0 ≤ W := by linarith only [hw]
  obtain ⟨a,c,heq,herr⟩ := EuclideanSpace.exists_grid_word_row v Z A hi hconj d b hv
    M u ha hM (one_le_exp_iff.mpr (pow_nonneg hw₀ 100)) o hδ f hf (exp_pos (W^5000)).le
  apply hmain z V P E l Q r G hL hn hz hg hd hm hcount hco he hsize hQ hprob hcov hlog
    hdiff hX hpop hdeg (fun x => f (v x)) a c hslab (fun x _ => heq x)
  intro w hw' g x _ y _ s _ t _ he'
  exact (herr _ w hw' x y s t he').trans (word_error hw hcount hδ hmesh)

end PriceEntropy

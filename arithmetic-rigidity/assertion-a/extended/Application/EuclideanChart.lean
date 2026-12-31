module

public import Application.ChartStage
public import Reusable.Analysis.EuclideanRechart
import Reusable.Analysis.TriangularAffine
import Application.AffineDetection
import Application.TwoOrderRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Terminal Euclidean coordinates for §7

Apply the matched-source test once more on the final sample. This recovers
the individual row estimate before conversion to Euclidean norm. Both
target orders are retained by charging the exceptional comparisons and
their target reversals. No conditioning bound on the affine change or its
inverse is required.
-/

public section

open Finset Real Filter

namespace PriceEntropy

/-- The geometric output of simultaneous normalization on the original
coordinates. All three norms (points, projections, actions) are Euclidean. -/
@[expose] def EuclideanChart {Y ι : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (z : Y → ℂ) (L : ℝ) (J : Finset (ℂ × ℂ)) (Z : ι → Y → ℂ) (r : ι → ↥J → ℂ)
    (S : Finset Y) (G : Finset ↥J) (idx : Fin m → ι) : Prop :=
  let n := (Fintype.card Y:ℝ)
  let W := log L
  let R := W^400
  ∃ (T : EuclideanSpace ℂ (Fin m) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    (c : EuclideanSpace ℂ (Fin m))
    (M : ↥J → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)),
    let w := fun x => T (WithLp.toLp 2 (fun i => Z (idx i) x)) + c
    (∀ i j, i < j → T (WithLp.toLp 2 (Pi.single j 1 : Fin m → ℂ)) i = 0) ∧
    (∀ x ∈ S, ‖w x‖ ≤ √m) ∧
    (∀ g : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ, ‖g‖ = 1 → ∀ d : ℂ,
      ((S.filter fun x => ‖g (w x)-d‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200))) ∧
    (∀ j ∈ G, ‖M j‖ ≤ exp (2*R)) ∧
    (∀ j ∈ G, ∀ x : Fin m → ℂ, M j (T (WithLp.toLp 2 x)) =
      T (WithLp.toLp 2 ((fun i => r (idx i) j)*x))) ∧
    (∀ j ∈ G, ∃ b, ∀ p ∈ directMatches z j.val.1 j.val.2, w p.2 = M j (w p.1) + b)

private theorem euclidean_row_budget {W : ℝ} {m : ℕ}
    (hw : 2 ≤ W) (hm : (m:ℝ) ≤ W^10) :
    √m * (2*1*exp (W^400)) ≤ exp (2*W^400) := by
  have hw' := one_le_two.trans hw
  have hq : √m ≤ W^10 := sqrt_le_iff.mpr ⟨by positivity,
    hm.trans (le_self_pow₀ (one_le_pow₀ hw') (by decide : 2 ≠ 0))⟩
  have h1 : √m * 2 ≤ exp (W^400) := by
    refine (mul_le_mul hq hw zero_le_two (by positivity)).trans ?_
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hw' (by decide : 11 ≤ 400)).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [mul_one, ← mul_assoc, two_mul, exp_add]
  exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le

set_option maxHeartbeats 1100000 in
/-- Convert a terminal sup chart with shifted, scaled inputs to the
Euclidean statement on the raw input list. The last refinement costs at
most two cubic terms and keeps the point set fixed. -/
theorem eventually_euclidean_chart {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
      (z : Y → ℂ) (Z : ι → Y → ℂ) (b : ι → ℂ) (d : ι → ℝ)
      (S : Finset Y) (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J) (idx : Fin m → ι),
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C →
      (m:ℝ) ≤ (log L)^10 → (∀ i, 0 < d i) →
      ChartCoverage z J r D S U G →
      ChartStage z L J (fun i x => (Z i x - b i)/(d i:ℂ)) r S G idx →
      ∃ G' ⊆ G, ∃ U' : Finset ((Y × Y) × (Y × Y)), (U'.card:ℝ) ≤ U.card + 2*n^3 ∧
        ChartCoverage z J r D S U' G' ∧ EuclideanChart z L J Z r S G' idx := by
  filter_upwards [eventually_affine_detection hc,
    tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with L hdet hw
  intro Y ι _ _ m z Z b d S D U n J r G idx hL hn hz hr hm hd hcov hstage
  obtain ⟨E,l,hSE,hX,hk,hup,hlo,hdeg,T,c,M,htri,hv,hclose,hsmall,_,hdiag,hact⟩ := hstage
  obtain ⟨G',hG',B,hB,hrow,hret⟩ :=
    hdet z E S l G hL hn hz hr hSE hk hup hdeg S hSE (Subset.refl _) hX hlo
  obtain ⟨U',hu,hcov'⟩ := regular_two_order_refinement hz (Subset.refl S) hcov hret
  have hu' : (U'.card:ℝ) ≤ U.card + 2*n^3 := hu.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hB zero_le_two) _)
  let R := (log L)^400
  let v := fun x => T (fun i => (Z (idx i) x - b (idx i))/(d (idx i):ℂ)) + c
  obtain ⟨A,a,hAt,hAa,hAd⟩ := T.exists_triangular_affine_div c (fun i => b (idx i))
    (fun i => (d (idx i):ℂ)) (by intro i; exact_mod_cast (hd (idx i)).ne') htri
  let e := EuclideanSpace.equiv (Fin m) ℂ
  let T' := (e.trans A).trans e.symm
  let N := fun j => e.symm.toContinuousLinearMap.comp ((M j).comp e.toContinuousLinearMap)
  let w := fun x => T' (WithLp.toLp 2 (fun i => Z (idx i) x)) + e.symm a
  have hwv (x) : w x = e.symm (v x) := by
    change e.symm (A (fun i => Z (idx i) x)) + e.symm a = _
    rw [← map_add, hAa]
  refine ⟨G',hG',U',hu',hcov',T',e.symm a,N,?_,?_,?_,?_,?_,?_⟩
  · exact hAt
  · intro x hx
    change ‖w x‖ ≤ _
    rw [hwv]
    have hbound := EuclideanSpace.norm_le_sqrt_card_mul_of_coord_le (e.symm (v x))
      zero_le_one (fun i => (norm_le_pi_norm (v x) i).trans (hv x hx))
    rwa [Fintype.card_fin, mul_one] at hbound
  · intro g hg d'
    change ((S.filter fun x => ‖g (w x)-d'‖ ≤ exp (-R)).card:ℝ) ≤ _
    simp only [hwv]
    exact card_scalar_ball_le_of_expanding_equiv S v e.symm
      EuclideanSpace.norm_equiv_le_sup_bound (exp_pos _).le hsmall g hg d'
  · intro j hj
    obtain ⟨b',ha⟩ := hact j (hG' hj)
    have hrows (i : Fin m) :
        ‖(ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).comp (M j)‖ ≤ 2*1*exp R := by
      refine hrow v R hsmall (fun x _ y _ => hclose x y) j hj _ (b' i) 1 zero_le_one ?_
      intro p hp
      obtain ⟨hp',hxy⟩ := mem_inter.mp hp
      change ‖(M j (v p.1) + b') i‖ ≤ 1
      have hxy' : v p.2 = M j (v p.1) + b' := ha p hp'
      rw [← hxy']
      exact (norm_le_pi_norm (v p.2) i).trans (hv p.2 (mem_product.mp hxy).2)
    have hc' := EuclideanSpace.opNorm_le_sqrt_card_mul_of_rows (M j) (by positivity :
      0 ≤ 2*1*exp R) hrows
    rw [Fintype.card_fin] at hc'
    exact hc'.trans (euclidean_row_budget hw hm)
  · intro j hj x
    exact congrArg e.symm (hAd (M j) _ (hdiag j (hG' hj)) x)
  · intro j hj
    obtain ⟨b',ha⟩ := hact j (hG' hj)
    refine ⟨e.symm b', ?_⟩
    intro p hp
    change w p.2 = N j (w p.1) + e.symm b'
    rw [hwv, hwv]
    have hp' : v p.2 = M j (v p.1) + b' := ha p hp
    rw [hp',map_add]
    rfl

end PriceEntropy

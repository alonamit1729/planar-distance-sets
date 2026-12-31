module

public import Application.AnisotropicRates
public import Application.RegularGridExtraction
public import Reusable.Analysis.RealifiedAction
public import Reusable.Analysis.ExpGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single grid for lower triangular motions in §7.1

Use the sup norm in the original product of complex lines. The exponent
650 gives a simpler spacing than the fractional power in the manuscript.
It leaves room above both the row scale and the full cost of a word.
-/

public section
open Filter Real Finset ContinuousLinearMap
open scoped Pointwise
namespace PriceEntropy

/-- Coordinate `i` in zero-based indexing gets side length
`exp (-(m-i) W^650)`. -/
@[expose] noncomputable def gridWeights (W : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  ((m - i.val : ℕ) : ℝ) * W^650

theorem gridWeights_lower {W : ℝ} {m : ℕ} (i : Fin m) :
    W^650 ≤ gridWeights W m i :=
  le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (by omega))

private theorem gridWeights_upper {W : ℝ} {m : ℕ} (i : Fin m) :
    gridWeights W m i ≤ m * W^650 :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

private theorem gridWeights_gap {W : ℝ} {m : ℕ} {i j : Fin m} (h : j < i) :
    gridWeights W m i + W^650 ≤ gridWeights W m j := by
  unfold gridWeights
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show m - i.val + 1 ≤ m - j.val by omega)

private theorem diag_log_bounds {z : ℂ} {a : ℝ} (hz : z ≠ 0) (ha : |log ‖z‖| ≤ a) :
    ‖z‖ ≤ exp a ∧ 1 ≤ exp a * ‖z‖ := by
  have h := norm_pos_iff.mpr hz
  refine ⟨(log_le_iff_le_exp h).mp (abs_le.mp ha).2,?_⟩
  rw [← exp_log h,← exp_add]
  exact one_le_exp (by linarith only [(abs_le.mp ha).1])

private theorem reweight_neg' {m : ℕ} (a : Fin m → ℝ)
    (M : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) : reweight a (-M) = -reweight a M := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [reweight,comp_apply,neg_apply,map_neg]

set_option maxHeartbeats 1200000 in
/-- Whole-cell extraction (7.3) with forward degrees and label count.
Only the original, unscaled operator bounds and the triangular data are
required. Both orders of the comparison are used on the same set. -/
theorem eventually_anisotropic_grid {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
      (z : Y → ℂ) (v : Y → Fin m → ℂ) (S : Finset Y)
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let R := W^400
      let K₀ := exp (L^(3/20:ℝ))
      let J := middleMotions z K₀
      let f := fun y => Complex.expGrid (gridWeights W m) (v y)
      ∀ (G : Finset ↥J) (M : ↥G → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)),
      1 ≤ m → (m:ℝ) ≤ W^10 →
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n ≤ 2*S.card →
      (D.card:ℝ) ≤ W^10*n^2*exp (-W^3) →
      (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ q ∈ regularComparisons z S D U, ∃ j j' : ↥G,
        j.val.val = directMotion z q ∧
        j'.val.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ M j' = -M j) →
      (∀ j, ∃ w, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2 ∩ (S ×ˢ S),
        v p.2 = M j (v p.1) + w) →
      (∀ x ∈ S, ‖v x‖ ≤ exp (10*R)) →
      (∀ j, ‖M j‖ ≤ exp (20*R)) →
      (∀ j i k, i < k → M j (Pi.single k 1) i = 0) →
      (∀ j i, M j (Pi.single i 1) i ≠ 0 ∧ |log ‖M j (Pi.single i 1) i‖| ≤ 2071*W^3) →
      ∃ E ⊆ S, (S.card:ℝ)-E.card ≤ n/L^(7/50:ℝ) ∧
        (∀ y ∈ S, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        ((X-X).card:ℝ) ≤ exp (W^100/100)*X.card ∧
        (X.card:ℝ) ≤ K₀ ∧
        (∀ i ∈ X, n ≤ exp (W^100/100)*((E.filter fun y => f y = i).card:ℝ)*X.card) ∧
        (∀ i ∈ X, ((E.filter fun y => f y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
        (∀ j : ↥G, ∀ i ∈ X,
          ((((directMatches z j.val.val.1 j.val.val.2 ∩ (E ×ˢ E)).image
            fun p => (f p.1,f p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (W^100/100)) := by
  filter_upwards [eventually_anisotropic_rates,
    eventually_regular_grid_extraction hA hB hSS hTwo] with L rates extract
  intro Y _ _ m z v S D U n W R K₀ J f G M hm hm' hL hn hz hd hS hD hU hcov hact hv hM ht hdiag
  obtain ⟨_hw₀,hu,hsmall,hdegree,hgrid,hheavy,_hb,_hs,_hw⟩ := rates m hm hm'
  let a := gridWeights W m
  let Z := fun x => Complex.piRealify (expWeight a (v x))
  let N := fun j => Complex.piRealAction (reweight a (M j))
  let u := exp (2071 * W^3)
  let V := 8 * (m:ℝ) * u
  have hreal (j) : ‖N j‖ ≤ V ∧ ∀ x, ‖x‖ ≤ V * ‖N j x‖ := by
    have hh := Complex.piRealAction_bounds (reweight a (M j)) (zero_le_one.trans hu)
      (reweight_bounds (F := W^650) (B := 20*R) a (M j) hu (by rw [Fintype.card_fin]; exact hsmall) (hM j)
        (fun i k hne he => gridWeights_gap (W := W)
          (lt_of_le_of_ne (le_of_not_gt (fun h => he (ht j i k h))) hne))
        (fun i => diag_log_bounds (hdiag j i).1 (hdiag j i).2))
    rw [Fintype.card_fin] at hh
    exact hh
  have hdim : Fintype.card (Fin m × Bool) = 2*m := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  refine extract z Z S D U G N V hL hn hz hd hS hD hU ?_ ?_
    (by unfold V u; positivity) (fun j => (hreal j).1) (fun j => (hreal j).2) ?_ ?_ hheavy
  · intro q hq
    obtain ⟨j,k,hj,hk,he⟩ := hcov q hq
    refine ⟨j,k,hj,hk,?_⟩
    unfold N
    rw [he,reweight_neg',Complex.piRealAction_neg]
  · intro j
    obtain ⟨w,hw'⟩ := hact j
    refine ⟨Complex.piRealify (expWeight a w), fun p hp => ?_⟩
    unfold Z N
    rw [hw' p hp,map_add,map_add,Complex.piRealAction_apply,reweight_expWeight]
  · rw [hdim,Nat.cast_mul,Nat.cast_ofNat]
    exact hdegree
  · have hc := Complex.card_image_expGrid_le S a v
      (B := 10*R) (A := m*W^650) (by unfold R W; positivity)
      (gridWeights_upper (W := W)) hv
    rw [Fintype.card_fin] at hc
    exact (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans hgrid

end PriceEntropy

module

public import Application.ChartGrid
public import Application.Recondition
public import Application.DetectedOperator
public import Application.TwoOrderRefinement
public import Reusable.Combinatorics.TrimCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Normalizing a working chart in §§7.1–7.3

The comparison budget is charged in both orders. The old labels, set
and full-grid upper population bounds remain available for subsequent
applications. Only the lower population bound is imposed on the trimmed
set, and only for cells still occupied there.
-/

public section
open Filter Real Finset
namespace PriceEntropy

set_option maxHeartbeats 2400000 in
/-- Starting from the diameter hypothesis on half-size subsets, obtain
a lower triangular affine normalization, disk bounds in every direction,
bounded motion operators, and a smaller family covering both orders.
The sup norm is used both on the complex product and in defining the dual
norm. The lower diameter bound is an input, not a conclusion of this step. -/
theorem eventually_normalize_chart {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
      {m : ℕ} (z : Y → ℂ) (V : ι → Y → ℂ) (P S : Finset Y)
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let R := W^400
      let K₀ := exp (L^(3/20:ℝ))
      let J := middleMotions z K₀
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J) (idx : Fin m → ι)
        (T : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ)) (c : Fin m → ℂ)
        (M : ↥G → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)),
      let Z := fun x i => V (idx i) x
      let v := fun x => T (Z x) + c
      let f := fun y => Complex.expGrid (gridWeights W m) (v y)
      let u := fun j : ↥G => fun i => r (idx i) j.val
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ m → m ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → S ⊆ P → 7*n ≤ 8*S.card →
      (D.card:ℝ) ≤ Fintype.card ι*n^2*exp (-W^3) →
      (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ j ∈ G, ∀ i, r i j ≠ 0 ∧ |log ‖r i j‖| ≤ 2071*W^3) →
      (∀ q ∈ regularComparisons z S D U, ∃ j ∈ G, ∃ j' ∈ G,
        j.val = directMotion z q ∧
        j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j) →
      (∀ i k, i < k → T (Pi.single k 1) i = 0) →
      (∀ x ∈ S, ‖v x‖ ≤ exp (10*R)) →
      (∀ j, ‖M j‖ ≤ exp (20*R)) →
      (∀ j x, M j (T x) = T (u j * x)) →
      (∀ S' ⊆ S, n ≤ 2*S'.card → ∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ = 1 →
        ∃ x ∈ S', ∃ y ∈ S', exp (-20*R) ≤ ‖g (v x)-g (v y)‖) →
      ∃ E ⊆ S, ∃ P' ⊆ E, ∃ G' ⊆ G, ∃ U' : Finset ((Y × Y) × (Y × Y)),
        let X := E.image f
        (S.card:ℝ)-P'.card ≤ n/L^(7/50:ℝ) + n/L^(3/200:ℝ) + n*exp (-10*W^100) ∧
        (U'.card:ℝ) ≤ U.card + 2*n^3 ∧
        (∀ q ∈ regularComparisons z P' D U', ∃ j ∈ G', ∃ j' ∈ G',
          j.val = directMotion z q ∧
          j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j) ∧
        X.Nonempty ∧ (X.card:ℝ) ≤ K₀ ∧
        (∀ i ∈ X, ((E.filter fun y => f y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
        (∀ i ∈ P'.image f, n*exp (-10*W^100) ≤ ((P'.filter fun y => f y = i).card:ℝ)*X.card) ∧
        (∀ j ∈ G', ∀ i ∈ X,
          ((((directMatches z j.val.1 j.val.2 ∩ (E ×ˢ E)).image
            fun p => (f p.1,f p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (W^100/100)) ∧
        ∃ (T' : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ)) (c' : Fin m → ℂ)
          (M' : ↥G' → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)),
          let w := fun x => T' (Z x) + c'
          (∀ i j, i < j → T' (Pi.single j 1) i = 0) ∧
          (∀ x ∈ P', ‖w x‖ ≤ 1) ∧
          (∀ x y, f x = f y → ‖w x-w y‖ ≤ exp (-R)/2) ∧
          (∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ = 1 → ∀ d : ℂ,
            ((P'.filter fun x => ‖g (w x)-d‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200))) ∧
          (∀ j, ‖M' j‖ ≤ exp (2*R)) ∧
          (∀ j x, M' j (T' x) = T' ((fun i => r (idx i) j.val)*x)) ∧
          (∀ j, ∃ b, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2,
            w p.2 = M' j (w p.1) + b) := by
  classical
  let C := max (D₀+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_chart_grid hA hB hSS hTwo, eventually_recondition,
    eventually_detected_operator hC,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/50)).eventually
      (eventually_ge_atTop 8)] with L hg hrec hdet h8
  intro Y ι _ _ _ m z V P S D U n W R K₀ J r G idx T c M Z v f u
    hL hn hz hd hm hmd hcount hco hs hs' hD hU hlog hcov hT hv hM hact hwidth
  have hm' := (Nat.cast_le (α := ℝ)).mpr hmd |>.trans hcount
  obtain ⟨E,hE,h₁,_,_,hX,_,hpop,hdeg,hproj⟩ :=
    hg z V P S D U r G idx T c M hL hn hz hd hm hmd hcount hco hs hs' hD hU hlog hcov hT hv hM hact
  have hn' : 0 < n := zero_lt_two.trans_le hn
  have hsize : 3*n ≤ 4*(E.card:ℝ) := by
    have h : n/L^(7/50:ℝ) ≤ n/8 := div_le_div_of_nonneg_left hn'.le (by norm_num) h8
    linarith only [hs',h₁,h]
  obtain ⟨F,hF,h₂,A₀,c₀,ht,_,hpoint,hdiam,hdisks⟩ :=
    hrec n E v hn' hsize hm hm' (fun x hx => hv x (hE hx))
      (fun S' hS' => hwidth S' (hS'.trans hE)) hproj
  let X := E.image f
  have hne : X.Nonempty := Finset.Nonempty.image
    (card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (by linarith only [hn',hsize] : 0 < (E.card:ℝ)))) f
  obtain ⟨P',hP',h₃,hlow⟩ := exists_subset_fiber_lower_bound F f X
    (image_mono f hF) (show 0 ≤ n*exp (-10*W^100) by positivity)
  have hpe := hP'.trans hF
  let T' := T.trans A₀
  let c' := A₀ c + c₀
  let w x := T' (Z x) + c'
  have hw (x) : w x = A₀ (v x) + c₀ := by
    unfold w v T' c'
    rw [map_add,ContinuousLinearEquiv.trans_apply,add_assoc]
  have hw' (x) (hx : x ∈ P') : ‖w x‖ ≤ 1 := by rw [hw]; exact hpoint x (hP' hx)
  have hd' (x y) (he : f x = f y) : ‖w x - w y‖ ≤ exp (-R)/2 := by
    rw [hw,hw]; exact hdiam x y he
  have hdisks' (g : (Fin m → ℂ) →L[ℂ] ℂ) (hg : ‖g‖ = 1) (d : ℂ) :
      ((P'.filter fun x => ‖g (w x)-d‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200)) := by
    simp only [hw]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hP'))).trans (hdisks g hg d)
  obtain ⟨G',hG,B',hB',hnorm,hret⟩ :=
    hdet z E P' f G hL hn hz (hTwo.richMotionBound hz hB hSS) hpe hX hpop
      (fun j hj => hdeg ⟨j,hj⟩) hne hlow w hw' hdisks' (fun x _ y _ => hd' x y)
  obtain ⟨U',hu,hcov'⟩ := regular_two_order_refinement hz (hpe.trans hE) hcov hret
  let M' := fun j : ↥G' => A₀.toContinuousLinearMap.comp
    ((M ⟨j.val,hG j.property⟩).comp A₀.symm.toContinuousLinearMap)
  have hi (j : ↥G') (x) :
      M' j (T' x) = T' ((fun i => r (idx i) j.val)*x) := by
    change A₀ (M ⟨j.val,hG j.property⟩ (A₀.symm (A₀ (T x)))) = _
    rw [A₀.symm_apply_apply,hact]
    rfl
  have happ (j : ↥G') : ∃ b, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2,
      w p.2 = M' j (w p.1) + b := by
    choose t ht' using fun i => hco.action (idx i) j.val
    refine ⟨T' t + c' - M' j c',fun p hp => ?_⟩
    have he : Z p.2 = (fun i => r (idx i) j.val) * Z p.1 + t :=
      funext fun i => ht' i p hp
    unfold w
    rw [he,map_add,map_add,hi]
    abel
  refine ⟨E,hE,P',hpe,G',hG,U',by linarith only [h₁,h₂,h₃],
    by linarith only [hu,hB'],hcov',hne,hX,hpop,hlow,fun j hj => hdeg ⟨j,hG hj⟩,
    T',c',M',T.lowerTriangular_trans A₀ hT ht,hw',hd',hdisks',?_,hi,happ⟩
  intro j
  obtain ⟨b,hb⟩ := happ j
  exact hnorm j.val j.property (M' j) b (fun p hp => hb p (mem_inter.mp hp).1)

end PriceEntropy

module

public import Application.RegularFamily
public import Application.PopularGrid
import Application.PopularRemoval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regular comparison extraction on a single chart

Apply the two-order popular comparison bound before deleting any cells.
The segment and comparison exceptions can be arbitrary sets of the
specified sizes. In particular their complements need not be invariant
under reversal of the target segment.
-/

public section
open Finset Filter Real
open scoped Pointwise
namespace PriceEntropy

private theorem eventually_regular_grid_loss {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, 2 ≤ n → L = log (2*n) →
      let ε := (2 + √(A + (8*C+1))) / L^(29/200:ℝ)
      (log L)^10 * exp (-(log L)^3) + 1/n + √((A*L^(4/25:ℝ) + (8*C+1))/(L^(9/20:ℝ))) ≤ ε ∧
        ε ≤ 1/32 ∧ 8*ε*n ≤ n/L^(7/50:ℝ) := by
  let F := 2 + √(A + (8*C+1))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (11:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).eventually
      (eventually_ge_atTop (32*F))] with L hl hw ht
  intro n hn hL ε
  have hn' := zero_lt_two.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  have hw' : 1 ≤ log L := by linarith only [hw]
  have hpow : L^(29/200:ℝ) ≤ L := rpow_le_self_of_one_le hl (by norm_num)
  have hseg : (log L)^10 * exp (-(log L)^3) ≤ 1/L^(29/200:ℝ) := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
    have h := log_nonneg hl
    calc
      _ ≤ (exp (log L))^10 * exp (log L) := by
        exact mul_le_mul (pow_le_pow_left₀ h (by linarith only [add_one_le_exp (log L)]) _)
          (hpow.trans_eq (exp_log hl').symm) (by positivity) (by positivity)
      _ = exp (↑(11:ℕ) * log L) := by rw [exp_nat_mul, ← pow_succ]
      _ ≤ exp ((log L)^3) := by
        rw [exp_le_exp]
        norm_num
        exact (mul_le_mul_of_nonneg_right hw h).trans
          ((sq (log L)).symm.trans_le (pow_le_pow_right₀ hw' (by decide : 2 ≤ 3)))
  have hdiag : 1/n ≤ 1/L^(29/200:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity) (hpow.trans _)
    rw [hL,log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ (n/2+1)^2 := by linarith only [sq_nonneg (n/2-1)]
      _ ≤ (exp (n/2))^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) 2
      _ = exp n := by rw [sq, ← exp_add, add_halves]
  have hcomp : √((A*L^(4/25:ℝ) + (8*C+1))/(L^(9/20:ℝ))) ≤ √(A + (8*C+1))/L^(29/200:ℝ) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((A + (8*C+1)) * L^(4/25:ℝ)) * (L^(29/200:ℝ))^2 := by
        rw [add_mul A]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_right
          (by positivity) (one_le_rpow hl (by norm_num)))) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc,← rpow_mul_natCast hl'.le,← rpow_add hl']
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hl (by norm_num))
          (by positivity)
  change 32*F ≤ L^(1/200:ℝ) at ht
  refine ⟨?_,?_,?_⟩
  · refine (add_le_add (add_le_add hseg hdiag) hcomp).trans_eq ?_
    rw [← add_div,← add_div,one_add_one_eq_two]
  · apply (div_le_iff₀ (by positivity : 0 < L^(29/200:ℝ))).mpr
    have hF := ht.trans (rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ)/200 ≤ 29/200))
    linarith only [hF]
  · have he : 8*ε ≤ 1/L^(7/50:ℝ) := by
      change 8*(F/L^(29/200:ℝ)) ≤ _
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have hF : 0 ≤ F := by unfold F; positivity
      refine (mul_le_mul_of_nonneg_right (show 8*F ≤ L^(1/200:ℝ) by linarith only [ht,hF])
        (by positivity : 0 ≤ L^(7/50:ℝ))).trans ?_
      rw [← rpow_add hl']
      exact rpow_le_rpow_of_exponent_le hl (by norm_num)
    refine (mul_le_mul_of_nonneg_right he hn'.le).trans_eq ?_
    rw [div_mul_eq_mul_div, one_mul]

private theorem regular_grid_cost {W : ℝ} (hw : 3000 ≤ W) :
    4 * exp (W^40)^22 ≤ exp (W^100/100) ∧ exp (W^20) ≤ exp (W^100/100) := by
  have h : 1 ≤ W := by linarith only [hw]
  have h₁ : 1 ≤ W^40 := one_le_pow₀ h
  have h₂ : 3000 * W^40 ≤ W^100 := by
    refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ W^40)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h (by decide)
  constructor
  · refine (mul_le_mul_of_nonneg_right (show 4 ≤ exp 3 by
      linarith only [add_one_le_exp 3]) (by positivity : 0 ≤ exp (W^40)^22)).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₁,h₂]
  · rw [exp_le_exp]
    exact (pow_le_pow_right₀ h (by decide : 20 ≤ 40)).trans (by linarith only [h₁,h₂])

set_option maxHeartbeats 800000 in
/-- The §7.1 whole-cell extraction on a single normalized grid. Both
target orders of every regular comparison must be covered with opposite
linear parts. The same retained set has controlled doubling, populations
and forward degrees for the full given family of motions. -/
theorem eventually_regular_grid_extraction {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*}
      [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
      (z : Y → ℂ) (Z : Y → EuclideanSpace ℝ ι) (S : Finset Y)
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let d := (Fintype.card ι:ℝ)
      let b := exp (W^20)
      let K₀ := exp (L^(3/20:ℝ))
      let J := middleMotions z K₀
      let f := fun y => gridIndex 0 1 (Z y)
      ∀ (G : Finset ↥J) (M : ↥G → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (V : ℝ),
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n ≤ 2*S.card →
      (D.card:ℝ) ≤ W^10*n^2*exp (-W^3) →
      (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ q ∈ regularComparisons z S D U, ∃ j j' : ↥G,
        j.val.val = directMotion z q ∧
        j'.val.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ M j' = -M j) →
      (∀ j, ∃ w, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2 ∩ (S ×ˢ S),
        Z p.2 = M j (Z p.1) + w) →
      0 ≤ V → (∀ j, ‖M j‖ ≤ V) → (∀ j x, ‖x‖ ≤ V*‖M j x‖) →
      (2*((V+1)*d+2)+2)^Fintype.card ι ≤ b →
      b*(S.image f).card ≤ K₀ → (10*L*1*b)^100 ≤ exp (W^40) →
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
  classical
  let C := max (D₀+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_regular_grid_loss hA hC, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (3*C), tendsto_log_atTop.eventually (eventually_ge_atTop (3000:ℝ))]
    with L hloss hl hc hw
  intro Y ι _ _ _ _ z Z S D U n W d b K₀ J f G M V hL hn hz hd hhalf hD hU hcov
    hact hV hM hi hb hsize hcost
  have hGK : RichMotionBound z C := hTwo.richMotionBound hz hB hSS
  have hK : 2 ≤ K₀ := by
    have h : 1 ≤ L^(3/20:ℝ) := one_le_rpow hl (by norm_num)
    exact le_trans (by linarith only [h] : 2 ≤ L^(3/20:ℝ) + 1) (add_one_le_exp _)
  let Q := regularComparisons z S D U
  let T := exp (W^40)
  let μ (i : ι → ℤ) := ((S.filter fun y => f y = i).card:ℝ) / n
  choose w ha using hact
  have hQ : Q ⊆ allComparisons z := filter_subset _ _
  have hbad :
      ((Q.filter fun q => ¬ MatchMass.Popular (S.image f) μ T (f q.1.1) (f q.2.1)).card:ℝ)
        ≤ (8*C+1)*n^3 := by
    by_cases hne : Q.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne,filter_empty,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨q₀,hq₀⟩ := hne
    have : Nonempty ↥G := ⟨(hcov q₀ hq₀).choose⟩
    choose! a a' he he' hneg using hcov
    let u (j : ↥G) := j.val.val.1
    let v (j : ↥G) := j.val.val.2
    have hinj : Function.Injective (fun j => (u j,v j)) :=
      fun _ _ e => Subtype.ext (Subtype.ext e)
    have hp (q) (hq : q ∈ Q) := (mem_allComparisons hz).mp (hQ hq)
    have hpts (q) (hq : q ∈ Q) :=
      And.intro (mem_product.mp (mem_sdiff.mp (mem_filter.mp hq).2.1).1)
        (mem_product.mp (mem_sdiff.mp (mem_filter.mp hq).2.2.1).1)
    have hT : (10*log (2*n)*1*b)^100 ≤ T := by rw [← hL]; exact hcost
    refine popular_grid_comparisons (u := u) (v := v) S Q a a' (fun _ => ()) Z
      (fun _ => Z) 0 (fun _ => 0) M w zero_lt_one hV hM hi hneg hz hn
      (hl.trans_eq hL) (hc.trans_eq hL) hC hGK hK (fun j => (middleMotions_spec hz j.val).1)
      hinj (fun j => (middleMotions_spec hz j.val).2.1) (le_refl 1) (by simp)
      hb hT (fun _ _ => rfl) hsize ha ?_ ?_
    · intro q hq
      obtain ⟨⟨hx,hy⟩,hx',hy'⟩ := hpts q hq
      have hm := (directMotion_spec hz (hp q hq)).2
      rw [← he q hq] at hm
      exact ⟨mem_inter.mpr ⟨hm.1,mem_product.mpr ⟨hx,hx'⟩⟩,
        mem_inter.mpr ⟨hm.2,mem_product.mpr ⟨hy,hy'⟩⟩⟩
    · intro q hq
      obtain ⟨⟨hx,hy⟩,hx',hy'⟩ := hpts q hq
      have hm := (directMotion_spec hz (uniformSegmentWeight_symmetries hz (hp q hq)).2.2.1).2
      rw [← he' q hq] at hm
      exact ⟨mem_inter.mpr ⟨hm.1,mem_product.mpr ⟨hx,hy'⟩⟩,
        mem_inter.mpr ⟨hm.2,mem_product.mpr ⟨hy,hx'⟩⟩⟩
  obtain ⟨hrate,hε,hloss'⟩ := hloss hn hL
  have hD' : (D.card:ℝ) ≤ W^10*exp (-W^3)*n^2 := hD.trans_eq (mul_right_comm _ _ _)
  have hcover (q) (hq : q ∈ allComparisons z) (h₁ : (q.1.1,q.2.1) ∈ (S ×ˢ S) \ D)
      (h₂ : (q.1.2,q.2.2) ∈ (S ×ˢ S) \ D) : q ∈ Q ∪ U := by
    by_cases h : q ∈ U
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨hq,h₁,h₂,h⟩)
  obtain ⟨E,hE,hlost,_,hfull,hdiff,hpop⟩ := popular_removal S f Q hz hn
    (by rw [← hL]; exact hd) hhalf (exp_pos _) hε hQ hbad
    (.inl ⟨D,U,_,_,hD',hU,by rw [← hL]; exact hrate,hcover⟩)
  obtain ⟨hT,hb'⟩ := regular_grid_cost hw
  have ht : 1 ≤ T := one_le_exp (by positivity)
  have h₄ : 4*T^4 ≤ exp (W^100/100) := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (by decide : 4 ≤ 22)) (by norm_num : (0:ℝ) ≤ 4)).trans hT
  refine ⟨E,hE,hlost.trans hloss',hfull,hdiff.trans
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)),?_,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_le_card (image_subset_image hE))).trans ?_
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans hsize
  · intro i hi'
    rw [mul_right_comm]
    exact (hpop i hi').1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro i hi'
    rw [mul_comm,mul_comm n]
    exact (hpop i hi').2.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans h₄)
      (Nat.cast_nonneg _))
  · intro j i _
    have hdeg := gridIndex_degrees_of_affine
      (directMatches z j.val.val.1 j.val.val.2 ∩ (E ×ˢ E)) Z Z 0 0 (M j) (w j)
      zero_lt_one (hM j) (hi j) (fun p hp => ha j p (mem_inter.mpr
        ⟨(mem_inter.mp hp).1,product_subset_product hE hE (mem_inter.mp hp).2⟩))
    refine (hdeg.1 i).trans (le_trans ?_ (hb.trans hb'))
    refine pow_le_pow_left₀ (by positivity) ?_ _
    unfold d
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end PriceEntropy

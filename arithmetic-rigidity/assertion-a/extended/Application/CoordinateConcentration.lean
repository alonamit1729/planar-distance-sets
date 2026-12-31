module

public import Application.CoordinateGrid
public import Application.PrescribedSlopePlanar
import Application.CoordinateBudget
import Application.CenterRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint slope and small-ball estimates

The slope proof is applied on the same terminal set as the cover
argument. Its subset need not inherit small doubling. All comparisons
have their original full match sets until the stated restrictions.
-/
public section
open Finset Real Filter
open scoped Pointwise
namespace PriceEntropy

set_option maxHeartbeats 800000 in
/-- From two-order coverage to a common center, scale and retained set.
Only the slope on the input list is tested, including its motions
that do not occur in the reduced grid construction. -/
theorem eventually_coordinate_concentration {C B A : ℝ}
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hSS : SpatialBound B) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y]
      (J : Finset (ℂ × ℂ)) (z Z : Y → ℂ) (r w : ↥J → ℂ)
      (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y : ℝ)
      let K := exp (L^(3/20:ℝ))
      let h := (log L)^3
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      L = log (2*n) → 2 ≤ n → Function.Injective z → Function.Injective Z →
      RichMotionBound z C → ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      (∀ j : ↥J, ‖j.val.1‖ = 1 ∧ K ≤ ((M j).card:ℝ) ∧ ((M j).card:ℝ) ≤ n/K) →
      (∀ j, ∀ p ∈ M j, Z p.2 = r j * Z p.1 + w j) →
      (U.card : ℝ) ≤ A * L^(3/20:ℝ) * n^3 →
      (∀ q ∈ allComparisons z, q ∉ U → directMotion z q ∈ J ∧
        directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∈ J) →
      ∃ (b : ℂ) (R : ℝ) (P : Finset Y), 0 < R ∧ n - P.card ≤ n/L^(3/50:ℝ) ∧
        (∀ x ∈ P, ‖(Z x-b)/(R:ℂ)‖ ≤ exp (1035*h)) ∧
        ∀ H : ℝ, h ≤ H → H ≤ L^(1/100:ℝ) →
          (∀ d : ℂ, ((P.filter fun x => ‖(Z x-b)/(R:ℂ)-d‖ ≤ exp (-1035*H)).card:ℝ)
            < n*exp (-H)) ∧
          ∀ P' ⊆ P, ∀ d : ℂ, d ≠ 0 →
            (∑ j with ‖r j/d-1‖ ≤ exp (-1035*H), ((M j ∩ (P' ×ˢ P')).card:ℝ)^2) ≤
              n^3*exp (-100*H) := by
  let G := (8*B)^2
  let c : ℝ := 1 + 22 * (100*(25*(83+2)*8+2))
  let F := anchorCost G A
  let P₁ := 12*(F+1+√(F+(8*C+1)))+1
  let P₂ := A+1+√(A+(8*(10^6*G^3)+1))
  have hG : 1 ≤ G := one_le_pow₀ (by linarith only [hB])
  have hf : 0 ≤ F := hA.trans (le_max_left _ _)
  have hP : 0 ≤ max P₁ P₂ := le_trans (by unfold P₁; positivity) (le_max_left _ _)
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [eventually_coordinate_grid hC hG hA,
    eventually_prescribed_slope_planar c B hB hSS,
    eventually_center_radius hG hA, eventually_coordinate_budget hP hc,
    eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop (3/20:ℝ)),
    ((tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/20))).eventually
      (eventually_ge_atTop (8*B)))] with L hgrid hslope hcenter hbud hl hh hK
  intro Y _ _ J z Z r w U n K h M hL hn hz hZ hGK hd hj ha hU hm
  let u := fun j : ↥J => j.val.1
  let v := fun j : ↥J => j.val.2
  let T := univ.filter fun j => u j = 1
  have hu : ∀ j, ‖u j‖ = 1 := fun j => (hj j).1
  have hi : Function.Injective (fun j => (u j,v j)) := fun _ _ e => Subtype.ext e
  have h₁ : ∀ j, K ≤ ((M j).card:ℝ) := fun j => (hj j).2.1
  have h₂ : ∀ j, ((M j).card:ℝ) ≤ n/K := fun j => (hj j).2.2
  have hg : MiddleGeometry M T n K G :=
    middleGeometry_of_planar hz hn hu hi hK hB h₁ h₂ hSS
  obtain ⟨o,δ,hδ,E,hloss,hne,_,hx,hsub,hupper⟩ :=
    hgrid J z Z r w U hL hn hz hZ hGK hd hu h₁ hg ha hU hm
  obtain ⟨S,hS,hcut,hdisk⟩ := hslope E z Z o δ u v r w hL hz hu hi h₁ h₂ hne hδ
    hx hsub hupper (fun j p e => ha j p (mem_inter.mp e).1)
  let m := n / L^(7/100:ℝ)
  obtain ⟨hh₁,hh₂,hm₁,hm₂,hsmall,hprod,hout,hfinal,htest⟩ := hbud hn hL
  have hp := zero_lt_two.trans_le hl
  have hn' := zero_lt_two.trans_le hn
  have hcost : n - S.card ≤ m := by
    have he : exp (-(log L)^2) ≤ 1 / L^(3/20:ℝ) := by
      rw [one_div,rpow_def_of_pos hp,← exp_neg,exp_le_exp]
      change 3/20 ≤ log L at hh
      nlinarith only [hh]
    have he' := hcut.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    have hs : (E.card : ℝ) - S.card = (E \ S).card := by
      rw [card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS)]
    rw [← hs] at he'
    refine le_trans (b := P₁ / L^(3/20:ℝ) * n) ?_ ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) hn'.le).trans hsmall)
    unfold P₁
    rw [add_div,mul_div_assoc]
    linarith only [hloss,he']
  have hsize : 3*n ≤ 4*(S.card:ℝ) := by linarith only [hm₂,hcost,hn']
  have hcost₂ : P₂/L^(3/20:ℝ)*n^2 ≤ m^2 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_right _ _) (by positivity)) (sq_nonneg _)).trans hprod
  have homit : ∀ q ∈ allComparisons z, q ∈ U ∨ ∃ g, q.1 ∈ M g ∧ q.2 ∈ M g := by
    intro q hq
    refine or_iff_not_imp_left.mpr fun e => ?_
    exact ⟨⟨directMotion z q,(hm q hq e).1⟩,
      (directMotion_spec hz ((mem_allComparisons hz).mp hq)).2⟩
  obtain ⟨b,R,P,hR,hP',hloss',hdiam,hballs⟩ := hcenter z Z M T r w U S E o δ (L^c) m
    (exp (-1025*h)) hL hz hZ (exp_pos _) (exp_le_one_iff.mpr (by linarith only [hh₁]))
    hd hg ha homit hU (hdisk h le_rfl hh₂) hm₁ hm₂ hsize hcost₂ hS hδ (by positivity)
    hsub hupper
  have hnr : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  refine ⟨b,R,P,hR,?_,?_,?_⟩
  · linarith only [hcost,hloss',hfinal]
  · intro x hx'
    have hv := hdiam x hx'
    rw [neg_mul,exp_neg,inv_mul_lt_iff₀ (exp_pos _)] at hv
    rw [norm_div,hnr,div_le_iff₀ hR]
    exact hv.le.trans ((show exp (1025*h)*(512*R) = 512*exp (1025*h)*R by ring).trans_le
      (mul_le_mul_of_nonneg_right hout hR.le))
  intro H hH hH'
  have hH₀ : 0 ≤ H := zero_le_one.trans (hh₁.trans hH)
  obtain ⟨hK',he',hsz⟩ := htest H hH hH'
  constructor
  · let X := E.image (fun y => gridIndex o δ (Complex.planeCoords (Z y)))
    have hx' : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hne.image _))
    have hlarge : 36*L^c*exp H < (X.card:ℝ) := by
      rw [← log_lt_log_iff (by positivity) hx',log_mul (by positivity) (exp_pos _).ne',
        log_mul (by norm_num) (by positivity),log_rpow hp,log_exp]
      linarith only [hsz,(abs_le.mp hx).1]
    have hsmallball := hballs H (exp (-1025*H)) hH₀ (exp_pos _)
      (exp_le_one_iff.mpr (by linarith only [hH₀])) hK' hlarge (hdisk H hH hH')
    intro d
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (hsmallball (b+d*(R:ℂ)))
    intro x hx'
    obtain ⟨hp',hd'⟩ := mem_filter.mp hx'
    refine mem_filter.mpr ⟨hp',?_⟩
    have he : Z x-(b+d*(R:ℂ)) = ((Z x-b)/(R:ℂ)-d)*(R:ℂ) := by
      rw [sub_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hnr]; exact hR.ne'))]
      ring
    rw [he,norm_mul,hnr]
    apply (mul_le_mul_of_nonneg_right hd' hR.le).trans
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right he' hR.le]
  · intro P' hP'' d hne'
    have hs := hP''.trans hP'
    refine le_trans ?_ (hdisk H hH hH' d hne')
    have hsub' : (univ.filter fun j => ‖r j/d-1‖ ≤ exp (-1035*H)) ⊆
        (univ.filter fun j => ‖r j/d-1‖ ≤ exp (-1025*H)) := by
      intro j hj'
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj').2.trans
        (exp_le_exp.mpr (by linarith only [hH₀]))⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => sq_nonneg _)) ?_
    exact sum_le_sum fun j _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (card_le_card (inter_subset_inter (Subset.refl _) (product_subset_product hs hs)))) 2

end PriceEntropy

module

public import Application.MassNormalization
public import Application.RoundedComparison
public import Application.SeparatedComparison
public import Reusable.Analysis.SmallDoublingCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common center and radius for all subsequent tests in §6.4 -/
public section
open scoped Pointwise
open Filter Real Finset
namespace PriceEntropy

/-- A terminal grid on E and the slope estimate on a possibly smaller
set S give a single change of coordinates. At every fine test scale we
only need the stated numerical inequalities on the grid parameters.
The radius and retained set are chosen before the fine tests. -/
theorem eventually_center_radius {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype γ] [DecidableEq γ] (z Z : Y → ℂ) (M : γ → Finset (Y × Y))
      (T : Finset γ) (u w : γ → ℂ) (U : Finset ((Y × Y) × (Y × Y)))
      (S E : Finset Y) (o : Fin 2 → ℝ) (δ K m η : ℝ),
      let n := (Fintype.card Y : ℝ)
      let F := fun g => M g ∩ (S ×ˢ S)
      let f := fun y => Real.gridIndex o δ (Complex.planeCoords (Z y))
      let X := E.image f
      L = log (2*n) → Function.Injective z → Function.Injective Z → 0 < η → η ≤ 1 →
      ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      MiddleGeometry M T n (exp (L^(3/20:ℝ))) C →
      (∀ g, ∀ p ∈ M g, Z p.2 = u g * Z p.1 + w g) →
      (∀ q ∈ allComparisons z, q ∈ U ∨ ∃ g, q.1 ∈ M g ∧ q.2 ∈ M g) →
      (U.card : ℝ) ≤ A * L^(3/20:ℝ) * n^3 →
      (∀ c : ℂ, c ≠ 0 →
        (∑ g with ‖u g/c-1‖ ≤ η, ((F g).card:ℝ)^2) ≤ n^3 * exp (-100*(log L)^3)) →
      1 < m → 8*m ≤ n → 3*n ≤ 4*(S.card:ℝ) →
      (A+1+√(A+(8*(10^6*C^3)+1))) / L^(3/20:ℝ)*n^2 ≤ m^2 →
      S ⊆ E → 0 < δ → 0 < K → ((X-X).card:ℝ) ≤ K*X.card →
      (∀ i∈X, ((E.filter fun y => f y = i).card:ℝ) * X.card ≤ n*K) →
      ∃ (b : ℂ) (R : ℝ) (P : Finset Y), 0 < R ∧ P ⊆ S ∧ (S.card:ℝ) - P.card ≤ m ∧
        (∀ x∈P, η * ‖Z x-b‖ < 512*R) ∧
        ∀ (H ε : ℝ), 0 ≤ H → 0 < ε → ε ≤ 1 → K ≤ exp H →
          36*K*exp H < (X.card:ℝ) →
          (∀ c : ℂ, c ≠ 0 →
            (∑ g with ‖u g/c-1‖ ≤ ε, ((F g).card:ℝ)^2) ≤ n^3 * exp (-100*H)) →
          ∀ c : ℂ, ((P.filter fun x => ‖Z x-c‖ ≤ ε*R/4000).card:ℝ) < n * exp (-H) := by
  filter_upwards [eventually_separated_disk hC hA, eventually_no_short_cover hA]
    with L hsep hround
  intro Y γ _ _ _ _ z Z M T u w U S E o δ K m η n F f X hL hz hZ hη hη' hd h ha
    homit hU hbase hm hm' hS hcost hSE hδ hK hg hcell
  have hn : 2 ≤ n := h.size
  have hn' := zero_lt_two.trans_le hn
  obtain ⟨b,R,P,hR,hP,hloss,hout,_,hfar⟩ := exists_mass_normalization S Z hZ hm hm' hS
    (fun c r hr => (hsep z Z M T u w U S η hL hz hη hη' hd h ha homit hU hbase c r hr).trans hcost)
  refine ⟨b,R,P,hR,hP,hloss,hout,?_⟩
  intro H ε hH he he' hKH hsize hslope c
  let r := ε*R/4000
  let D := P.filter fun x => ‖Z x-c‖ ≤ r
  by_contra! hlarge
  have hpop : n ≤ exp H * D.card := by
    rw [mul_comm, ← div_le_iff₀ (exp_pos _),div_eq_mul_inv,←exp_neg]
    exact hlarge
  obtain ⟨W,_,hW,hcover⟩ := exists_cover_of_grid_cluster E D Z o hδ hn' hK (exp_pos H)
    ((filter_subset _ _).trans (hP.trans hSE)) hpop
    (fun _ hx => (mem_filter.mp hx).2) hsize hg hcell
  have hε : 1000*r ≤ ε*(R/4) := le_of_eq (by unfold r; ring)
  have hu := hround z Z M u w U P W (R/4) r ε (n^3*exp (-100*H)) hL hn hz hd ha homit hU
    (by positivity) he he' hε hfar (fun x hx => hcover x (hSE (hP hx))) (by positivity)
    (fun a ha' => by
      refine le_trans (sum_le_sum fun g _ => ?_) (hslope a ha')
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card
        (inter_subset_inter (Subset.refl _) (product_subset_product hP hP)))) 2)
  have hw' : (W.card:ℝ) ≤ exp H ^ 3 := hW.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hKH 2) (exp_pos H).le).trans_eq
      (by ring))
  apply (not_le_of_gt hu)
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hw' 4)
    (exp_pos _).le).trans ?_
  rw [←pow_mul,←exp_nat_mul,←exp_add,exp_le_one_iff]
  norm_num
  linarith only [hH]

end PriceEntropy

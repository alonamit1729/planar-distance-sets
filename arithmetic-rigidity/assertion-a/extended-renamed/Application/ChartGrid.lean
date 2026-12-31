module

public import Application.GridProjection
public import Application.AnisotropicGrid
public import Reusable.LinearAlgebra.DiagonalWordAction
public import Reusable.LinearAlgebra.TriangularIntertwiner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel

/-!
# A common set for tests on a lower triangular chart

The grid is constructed on the original chart. Its full family of
projection conclusions is available before choosing the next change
of basis. The small set deleted to bound a diameter can depend on
the functional being tested.
-/
public section
open Finset Filter Real
open scoped Pointwise
namespace PriceEntropy

private theorem regular_subset {Y : Type*} [Fintype Y] [DecidableEq Y]
    {z : Y → ℂ} {S E : Finset Y} {D : Finset (Y × Y)}
    {U : Finset ((Y × Y) × (Y × Y))} (he : E ⊆ S) :
    regularComparisons z E D U ⊆ regularComparisons z S D U := by
  intro q h
  obtain ⟨hc,h₁,h₂,hu⟩ := mem_filter.mp h
  have hs : (E ×ˢ E) \ D ⊆ (S ×ˢ S) \ D :=
    sdiff_subset_sdiff (product_subset_product he he) (Subset.refl _)
  exact mem_filter.mpr ⟨hc,hs h₁,hs h₂,hu⟩

variable {m : ℕ}
local notation "Vₘ" => (Fin m → ℂ)

/-- The four-point error in (7.4)–(7.6) follows from the bound on the
physical chart operators. There is no condition number in this estimate. -/
theorem chart_word_error {Y γ : Type*} [Fintype γ] {W : ℝ}
    (T : Vₘ →L[ℂ] Vₘ) (c : Vₘ) (Z : Y → Vₘ) (M : γ → Vₘ →L[ℂ] Vₘ) (u : γ → Vₘ)
    (hact : ∀ j x, M j (T x) = T (u j * x)) (hM : ∀ j, ‖M j‖ ≤ exp (20*W^400))
    (hbudget : exp (20*W^400)^m * exp (W^600) ≤ exp (W^650))
    (f : Vₘ →L[ℂ] ℂ) (hf : ‖f‖ ≤ exp (W^600)) (a : Vₘ) (ha : ∀ z, f (T z) = a ⬝ᵥ z)
    (w : Vₘ) (hw : w ∈ diagonalWords u m) (x s y t : Y) :
    let l := fun p => Complex.expGrid (gridWeights W m) (T (Z p)+c)
    let g := fun p => (a*w) ⬝ᵥ Z p
    l x-l s = l y-l t → ‖(g x-g s)-(g y-g t)‖ ≤ 4 := by
  intro l g he
  let v p := T (Z p)+c
  have h := norm_diagonalWords_sub_sub_le T M u hact hM (one_le_exp (by positivity))
    f a ha hw Z v c (fun _ => rfl) x s y t
  have h₁ := Complex.norm_sub_sub_le_of_expGrid_sub_eq (gridWeights W m)
    gridWeights_lower (v x) (v s) (v y) (v t) he
  refine h.trans ((mul_le_mul ((mul_le_mul_of_nonneg_left hf (by positivity)).trans hbudget)
    h₁ (norm_nonneg _) (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

set_option maxHeartbeats 1800000 in
/-- One set of whole cells satisfies (7.3) and works for every
crowded-disk test in §7.2. This version takes an arbitrary working subset
of the normalized sample. The chart can have very large condition number.
The two spatial incidence estimates are external. -/
theorem eventually_chart_grid {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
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
      ∃ E ⊆ S, (S.card:ℝ)-E.card ≤ n/L^(7/50:ℝ) ∧
        (∀ y ∈ S, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        ((X-X).card:ℝ) ≤ exp (W^100/100)*X.card ∧
        (X.card:ℝ) ≤ K₀ ∧
        (∀ i ∈ X, n ≤ exp (W^100/100)*((E.filter fun y => f y = i).card:ℝ)*X.card) ∧
        (∀ i ∈ X, ((E.filter fun y => f y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
        (∀ j : ↥G, ∀ i ∈ X,
          ((((directMatches z j.val.val.1 j.val.val.2 ∩ (E ×ˢ E)).image
            fun p => (f p.1,f p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (W^100/100)) ∧
        ∀ (g : (Fin m → ℂ) →L[ℂ] ℂ), ‖g‖ ≤ exp (W^600) → ∀ d : ℂ,
        n*exp (-(W^200)) ≤ ((E.filter fun x => ‖g (v x)-d‖ ≤ 1).card:ℝ) →
        ∃ E' ⊆ E, (E.card:ℝ)-E'.card ≤ n/L^(1/50:ℝ) ∧
          ∀ x ∈ E', ∀ y ∈ E', ‖g (v x) - g (v y)‖ ≤ exp (W^300) := by
  classical
  filter_upwards [eventually_anisotropic_grid hA hB hSS hTwo,
    eventually_grid_projection hA hB hSS hTwo, eventually_anisotropic_rates,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/50)).eventually
      (eventually_ge_atTop 8)] with L hgrid hproj hrates h8
  intro Y ι _ _ _ m z V P S D U n W R K₀ J r G idx T c M Z v f u
    hL hn hz hd hm hmd hcount hco hs hs' hD hU hlog hcov hT hv hM hact
  have hm' := (Nat.cast_le (α := ℝ)).mpr hmd |>.trans hcount
  obtain ⟨_,_,_,_,_,_,_,_,hword⟩ := hrates m hm hm'
  have htri (j) := T.lowerTriangular_intertwine (M j) (u j) hT (hact j)
  have hc : ∀ q ∈ regularComparisons z S D U, ∃ j k : ↥G,
      j.val.val = directMotion z q ∧
      k.val.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ M k = -M j := by
    intro q hq
    obtain ⟨j,hj,k,hk,h₁,h₂,h₃⟩ := hcov q hq
    refine ⟨⟨j,hj⟩,⟨k,hk⟩,h₁,h₂,?_⟩
    have he : u ⟨k,hk⟩ = -u ⟨j,hj⟩ := funext fun i => h₃ (idx i)
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := T.surjective y
    rw [neg_apply,hact,hact,he,neg_mul,map_neg]
  have ha : ∀ j : ↥G, ∃ w, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2 ∩ (S ×ˢ S),
        v p.2 = M j (v p.1) + w := by
    intro j
    choose b hb using fun i => hco.action (idx i) j.val
    refine ⟨T b + c - M j c,fun p hp => ?_⟩
    have he : Z p.2 = u j * Z p.1 + b := funext fun i => hb i p (mem_inter.mp hp).1
    unfold v
    rw [he,map_add,map_add,hact]
    abel
  have hd' := hD.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount (sq_nonneg n)) (exp_pos _).le)
  obtain ⟨E,hE,hloss,hwhole,hdiff,hX,hlow,hpop,hdeg⟩ :=
    hgrid z v S D U G M hm hm' hL hn hz hd (by linarith only [hs',hn]) hd' hU hc ha hv hM
      (fun j => (htri j).1) (by
        intro j i
        rw [(htri j).2 i]
        exact hlog _ j.property (idx i))
  refine ⟨E,hE,hloss,hwhole,hdiff,hX,hlow,hpop,hdeg,?_⟩
  intro g hg d hmass
  have hsize : 3*n ≤ 4*(E.card:ℝ) := by
    have h₁ : n/L^(7/50:ℝ) ≤ n/8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h8
    linarith only [hs',hloss,h₁]
  obtain ⟨a,ha'⟩ := T.toContinuousLinearMap.exists_comp_eq_dotProduct g
  have he (x) : g (v x) = a ⬝ᵥ Z x + g c :=
    (map_add g _ _).trans (congrArg (· + g c) (ha' (Z x)))
  have hmass' : n*exp (-(W^200)) ≤ ((E.filter fun x => ‖a ⬝ᵥ Z x - (d - g c)‖ ≤ 1).card:ℝ) := by
    refine hmass.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rw [he] at hx'
    exact mem_filter.mpr ⟨hx, by rw [show a ⬝ᵥ Z x - (d - g c) = a ⬝ᵥ Z x + g c - d by abel]; exact hx'⟩
  have hc' : ∀ q ∈ regularComparisons z E D U, ∃ j ∈ G, j.val = directMotion z q := by
    intro q hq
    obtain ⟨j,hj,_,_,hj',_⟩ := hcov q (regular_subset hE hq)
    exact ⟨j,hj,hj'⟩
  have he' := chart_word_error (W := W) T.toContinuousLinearMap c Z M u hact hM hword g hg a ha'
  have hh : 0 ≤ W^100 := by positivity
  obtain ⟨E',hs₁,hs₂,hs₃⟩ := hproj z V P E f idx a (d - g c) D U r G hL hn hz hd
    (by rw [Fintype.card_fin]; exact hm) (by rw [Fintype.card_fin]; exact hmd)
    hcount hco (hE.trans hs) hsize hD hU hc' (fun j hj i => (hlog j hj i).2)
    (hdiff.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith only [hh] : W^100/100 ≤ W^100)) (by positivity)))
    hX hpop hdeg (by
      intro w hw _ x _ y _ s _ t _ h
      rw [Fintype.card_fin] at hw
      exact he' w hw x s y t h) hmass'
  refine ⟨E',hs₁,hs₂,fun x hx y hy => ?_⟩
  rw [he,he,add_sub_add_right_eq_sub]
  exact hs₃ x hx y hy

end PriceEntropy

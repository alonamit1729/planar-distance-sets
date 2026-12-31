module

public import Application.RestoreStage
public import Application.BoundedIncrement
public import Application.ExtendedOperator
import Application.EmbeddingAction
import Reusable.Analysis.SnocChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Adding the last row to a retained chart

A motion on a finite set need not determine a unique linear part.
The row tested below is the actual row of the conjugate. We verify
its law before applying the detection estimate.
-/

public section
open Finset Real Filter
namespace PriceEntropy
universe u

private theorem chart_eigenvectors {m : ℕ}
    (T : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ))
    (M : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) (r : Fin m → ℂ)
    (hi : ∀ x, M (T x) = T (r*x)) (i : Fin m) :
    let e := (Pi.basisFun ℂ (Fin m)).map T.toLinearEquiv
    M (e i) = r i • e i := by
  intro e
  unfold e
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  change M (T (Pi.single i 1)) = r i • T (Pi.single i 1)
  rw [hi, ← map_smul]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

private theorem snoc_values {m : ℕ} (v : Fin (m+1) → ℂ) :
    Fin.snoc (α := fun _ => ℂ) (fun i => v i.castSucc) (v (Fin.last m)) = v := by
  funext i
  cases i using Fin.lastCases
  · exact Fin.snoc_last _ _
  · exact Fin.snoc_castSucc _ _ _

private theorem corrected_row_bound {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : Y → V) (z : Y → ℂ) (f : V →L[ℂ] ℂ) (c s : ℂ) (H : Finset (Y × Y))
    (M : V →L[ℂ] V) (t b : ℂ) (d : V) (K : ℝ)
    (hv : ∀ p ∈ H, v p.2 = M (v p.1)+d) (hz : ∀ p ∈ H, z p.2 = t*z p.1+b) :
    let w := fun x => (z x - (f (v x)+c))/s
    (∀ (g : V →L[ℂ] ℂ) (a : ℂ),
      (∀ p ∈ H, w p.2 = t*w p.1+(g (v p.1)+a)) →
      ∀ x : V, ∀ y : ℂ, ‖(M x,t*y+g x)‖ ≤ K*‖(x,y)‖) →
    ∀ x : V, ∀ y : ℂ, ‖(M x,t*y+(t*f x-f (M x))/s)‖ ≤ K*‖(x,y)‖ := by
  intro w test
  let g : V →L[ℂ] ℂ := s⁻¹ • (t • f - f.comp M)
  have hg (x) : g x = (t*f x-f (M x))/s := by
    simp only [g, smul_apply, sub_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    rw [div_eq_mul_inv,mul_comm]
  have he (p) (hp : p ∈ H) :
      w p.2 = t*w p.1 + (g (v p.1)+(b+t*c-(f d+c))/s) := by
    unfold w
    rw [hg, hv p hp, hz p hp, map_add]
    ring
  intro x y
  rw [← hg]
  exact test g _ he x y

set_option maxHeartbeats 3200000 in
/-- Extend an initialized chart by one embedding and transport the
width estimate and action back from product space. The row test costs
at most twice the single comparison charge for the two orders. -/
theorem eventually_wide_increment {A B D₀ C : ℝ}
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {Y : Type u} {ι F : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [Field F]
        (φ : F →+* ℂ) (y : Y → F) (σ : ι → F →+* ℂ),
      let z := φ ∘ y
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (a t : ↥J → F) (b : ι → ℂ) (d : ι → ℝ) (P : Finset Y)
        (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))) (G : Finset ↥J),
      let V := fun i x => (σ i (y x)-b i)/(d i:ℂ)
      let r := fun i j => σ i (a j)
      L = log (2*n) → 2 ≤ n → Function.Injective y → Function.Injective σ →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      Subfield.closure (Set.range y) = ⊤ → 0 ∈ Set.range z → 1 ∈ Set.range z →
      (∀ j, φ (a j) = j.val.1 ∧ φ (t j) = j.val.2) →
      (∀ i, 0 < d i) → CommonCoordinates z L J V r P →
      (∀ j ∈ G, ∀ i, r i j ≠ 0 ∧ |log ‖r i j‖| ≤ 2071*W^3) →
      W^3 ≤ L^(1/100:ℝ) →
      (D.card:ℝ) ≤ n^2/L^(1/10:ℝ) → (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      ∀ {m : ℕ} (idx : Fin (m+1) → ι), Function.Injective idx →
      ∀ S ⊆ P, n ≤ 2*S.card → ChartCoverage z J r D S U G →
      ChartStage z L J V r S G (fun i : Fin m => idx i.castSucc) →
      ∃ S' ⊆ S, ∃ G' ⊆ G, ∃ U' : Finset ((Y × Y) × (Y × Y)),
        (S.card:ℝ)-S'.card ≤ n/L^(3/100:ℝ) ∧
        (U'.card:ℝ) ≤ U.card + 2*n^3 ∧ ChartCoverage z J r D S' U' G' ∧
        WideChart L J V r S' G' idx := by
  classical
  let C₀ := max (D₀+1) 1 * (8*B)^2
  have hc₀ : 0 ≤ C₀ := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_bounded_increment ha hb hss htwo hc hst,
    eventually_extended_operator hc₀] with L hinc hop
  intro Y ι F _ _ _ _ φ y σ z n W J a t b d P D U G V r hL hn hy hσ hd hgen h0 h1
    hat hpos hco hlog hW hD hU m idx hidx S hs hsize hcov stage
  obtain ⟨E,l,hse,hx,hk,hpop,hlow,hdeg,T,c,M,ht,hv,hclose,hdisk,hM,hi,hact⟩ := stage
  let last := idx (Fin.last m)
  let τ := σ last
  let old := fun i : Fin m => idx i.castSucc
  let Z := fun x i => V (old i) x
  let v := fun x => T (Z x) + c
  let R := W^400
  let e := (Pi.basisFun ℂ (Fin m)).map T.toLinearEquiv
  have hz : Function.Injective z := φ.injective.comp hy
  have hfresh (i : Fin m) : σ (old i) ≠ τ :=
    fun he => (Fin.castSucc_lt_last i).ne (hidx (hσ he))
  have hfirst (q) (hq : q ∈ regularComparisons z S D U) :
      ∃ j ∈ G, j.val = directMotion z q := by
    obtain ⟨j,hj,_,_,hm,_⟩ := hcov q hq
    exact ⟨j,hj,hm⟩
  obtain ⟨s,f,c₀,_,hspos,_,_,_,hloss,_,hwidth⟩ :=
    hinc φ τ y E l G a hgen h0 h1 (fun j => (hat j).1) hL hn hy hk hpop hdeg
      S hse hx hlow hd hsize v hdisk (fun x _ y _ => hclose x y)
      e M (fun i => σ (old i)) D U hfresh hD hU
      (fun j hj => chart_eigenvectors T (M j) (fun i => r (old i) j) (hi j hj))
      hact hfirst hv (fun j hj => hlog j hj last)
      (hco.slopes last S hs _ le_rfl hW)
  let w := fun x => (τ (y x) - (f (v x)+c₀))/(s:ℂ)
  let S' := S.filter fun x => ‖w x‖ ≤ exp (5*R)
  have hsub : S' ⊆ S := filter_subset _ _
  have hw (x) (hx' : x ∈ S') : ‖w x‖ ≤ exp (5*R) := (mem_filter.mp hx').2
  obtain ⟨G',hg,B',hB',hrow,hret⟩ :=
    hop z E S' l G hL hn hz (htwo.richMotionBound hz hb hss) (hsub.trans hse) hk hpop
      hdeg S hse hsub hx hlow v hdisk (fun x _ y _ => hclose x y) w hw
  obtain ⟨U',hu,hcov'⟩ := regular_two_order_refinement hz hsub hcov hret
  refine ⟨S',hsub,G',hg,U',hloss.le,by linarith only [hu,hB'],hcov',?_⟩
  have hd' : (d last:ℂ) ≠ 0 := by exact_mod_cast (hpos last).ne'
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  obtain ⟨T',c',ht',hnorm,hdual,hmap⟩ :=
    T.exists_snoc_chart c f (d last:ℂ) (b last) c₀ (s:ℂ) hd' hs' ht
  have hex (j : ↥G') :
      ∃ M' : (Fin (m+1) → ℂ) →L[ℂ] (Fin (m+1) → ℂ),
        ‖M'‖ ≤ exp (20*R) ∧
        ∀ x, M' (T' x) = T' ((fun i => r (idx i) j.val)*x) := by
    have hj := hg j.property
    obtain ⟨p₀,hp₀⟩ := hact j.val hj
    have hz' (p) (hp : p ∈ directMatches z j.val.val.1 j.val.val.2) :
        τ (y p.2) = τ (a j.val)*τ (y p.1)+τ (t j.val) := by
      rw [← (hat j.val).1, ← (hat j.val).2,
        ← directMatches_map_eq φ τ y (a j.val) (t j.val)] at hp
      exact (mem_directMatches.mp hp).symm
    have htest := corrected_row_bound v (τ ∘ y) f c₀ (s:ℂ) _ (M j.val)
      (τ (a j.val)) (τ (t j.val)) p₀ (exp (20*R)) hp₀ hz'
      (fun g a' he => (hrow j.val j.property (M j.val) (τ (a j.val)) g a'
        (hM j.val hj) (hlog j.val hj last).2 he).2)
    obtain ⟨M',hn',he'⟩ := hmap (M j.val) (fun i => r (old i) j.val)
      (r last j.val) (exp (20*R)) (hi j.val hj) (exp_pos _).le htest
    refine ⟨M',hn',fun x => ?_⟩
    rw [he']
    exact congrArg (fun u => T' (u*x)) (snoc_values (fun i => r (idx i) j.val))
  choose M' hM' hi' using hex
  let Z' := fun x i => V (idx i) x
  have hnew (x) : (d last:ℂ) * V last x + b last = τ (y x) := by
    unfold V
    rw [mul_div_cancel₀ _ hd', sub_add_cancel]
  have he (x) : Fin.snoc (α := fun _ => ℂ) (Z x) (V last x) = Z' x :=
    snoc_values (Z' x)
  refine ⟨T',c',M',ht',?_,hM',hi',?_⟩
  · intro x hx'
    change ‖T' (Z' x)+c'‖ ≤ exp (10*R)
    rw [← he,hnorm,hnew,Prod.norm_def]
    have hR : 0 ≤ R := by unfold R; positivity
    exact max_le ((hv x (hsub hx')).trans (one_le_exp_iff.mpr (by positivity)))
      ((hw x hx').trans (exp_le_exp.mpr (by linarith only [hR])))
  · intro S₀ hs₀ hsize₀ g hgn
    obtain ⟨g',hg',hh⟩ := hdual g
    obtain ⟨x,hx',y',hy',hxy⟩ := hwidth S₀ hs₀ hsize₀ g' (hg'.trans hgn)
    refine ⟨x,hx',y',hy',?_⟩
    change exp (-20*R) ≤ ‖g (T' (Z' x)+c') - g (T' (Z' y')+c')‖
    rw [← he,← he y',hh,hh,hnew,hnew]
    exact hxy

end PriceEntropy

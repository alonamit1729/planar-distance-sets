module

public import Application.SelectedChart
public import Application.ConjugateChart
import Application.ReciprocalWitness
import Application.ReciprocalReal
import Application.ReciprocalScales
import Reusable.FieldTheory.DegreeByEmbeddings
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The simultaneous real chart and scalar witnesses of §8.2

The separating motions lie in the larger chart family. The near-real
and nearly compact bounds use the retained subfamily. No spectral
projection estimate is assumed or concluded.
-/

public section
open Finset Real Filter Module
open scoped ComplexConjugate
namespace PriceEntropy
universe u

private theorem fixed_of_real {α : Type*} {c p : α → α} {C R : α → Prop}
    {x : α} {k : OrbitClass} (h : OrbitClass.Valid c p C R x k) (hk : k = .real) :
    c x = x := by
  subst k
  exact h

set_option maxHeartbeats 5200000 in
/-- From a normalized counterexample to Assertion A, derive
the real form, all retained affine actions, witness gaps and the reciprocal
estimate in the almost real case on the same chart. The operators are
controlled before the change of basis on the successive quotients. -/
theorem eventually_selected_real_chart {B D₀ C : ℝ}
    (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ n : ℝ in atTop, ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      let L := log (2*n)
      let W := log L
      let m := ⌈W^2⌉₊
      let F := Subfield.closure (Set.range z)
      let y : Y → F := fun i => ⟨z i,Subfield.subset_closure (Set.mem_range_self i)⟩
      let δ := exp (-(L^(1/10000:ℝ)))
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      n = Fintype.card Y → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      ¬ ((∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*W^2) →
      ∃ (τ : F ≃+* F) (k : OrbitClass) (f : Fin m → F →+* ℂ)
        (σ : Fin (m*k.width) ↪ (F →+* ℂ)) (ω : Fin (m*k.width) → Fin (m*k.width))
        (a : ↥J → F) (b : Fin (m*k.width) → ℂ) (d : Fin (m*k.width) → ℝ) (P S : Finset Y)
        (D : Finset (Y × Y)) (U s : Finset ((Y × Y) × (Y × Y)))
        (G G' : Finset ↥J),
        let H := EuclideanSpace ℂ (Fin (m*k.width))
        let p := fun e : F →+* ℂ => e.comp τ.toRingHom
        let u := fun i j => f i (a j)
        let r := fun i j => σ i (a j)
        let Q := regularComparisons z S D U
        let H₀ := L^(1/10000:ℝ)
        let R := W^400
        let V := fun i x => (σ i (y x) - b i)/(d i:ℂ)
        let bad := fun i => (allComparisons z).filter fun q =>
          δ < k.test i (embeddedRatio (σ i) y q)
        (∀ i, ∃ t, σ t = f i) ∧
        (Fintype.card (Fin (m*k.width)):ℝ) ≤ 40*W^2 ∧
        (∀ i, 0 < d i) ∧ CommonCoordinates z L J V r P ∧ S ⊆ P ∧
        (D.card:ℝ) ≤ n^2/L^(1/100:ℝ) ∧
        (U.card:ℝ) ≤ (12*(max (D₀+1) 1 * (8*B)^2)+3)*L^(4/25:ℝ)*n^3 ∧
        (∀ i, ∑ q ∈ bad i, uniformSegmentWeight z q ≤ 1/L^(3/500:ℝ)) ∧
        (∀ q ∈ Q, q ∉ s → ∃ i, q ∈ bad i) ∧
        (∃ j ∈ G', ∀ i, exp (-W^500) ≤ ‖(r i j)^2 - 1‖) ∧
        (∀ i j, σ (finProdFinEquiv (i,j)) = OrbitClass.entry star p (f i) k j) ∧
        Function.Involutive ω ∧ (∀ i x, σ (ω i) x = conj (σ i x)) ∧
        (∀ j, (a j:ℂ) = j.val.1 ∧ τ (a j) = (a j)⁻¹) ∧
        n-S.card ≤ n/L^(1/100:ℝ) ∧ s ⊆ Q ∧ G' ⊆ G ∧
        1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) ∧
        (∀ q ∈ s, ∃ j ∈ G', ∃ j' ∈ G', j.val = directMotion z q ∧
          j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
          ∀ i, r i j' = -r i j) ∧
        (∀ j ∈ G, ∀ i, r i j ≠ 0 ∧ |log ‖r i j‖| ≤ 2071*W^3) ∧
        (k = .real → ∀ j i, (u i j).im = 0) ∧
        (k = .compact → ∀ j ∈ G', ∀ i, |‖u i j‖-1| ≤ δ) ∧
        (k = .nearReal → ∀ j ∈ G', ∀ i, |(u i j).im| ≤ δ ∧
          (u i j).re ≠ 0 ∧ |log ‖(u i j).re‖| ≤ 2071*W^3 + 1 ∧
          ‖(u i j)⁻¹ - (((u i j).re)⁻¹ : ℝ)‖ ≤ exp (-H₀/2)) ∧
        (∃ j ∈ G', ∀ i,
          (k = .compact → exp (-(2*W^500)) < |(u i j).im|) ∧
          (k = .nearReal → exp (-(2*W^500)) < |‖u i j‖-1|)) ∧
        (k = .separated → ∀ i,
          (∃ j ∈ G, δ < |‖u i j‖-1|) ∧
          (∃ j ∈ G, δ < |(u i j).im| ∧ exp (-(2*H₀)) ≤ |((u i j)⁻¹).im|)) ∧
        ∃ (y₀ : Y) (_ : y₀ ∈ S) (T : H ≃L[ℂ] H) (E : Submodule ℝ H) (w : Y → E),
          (∀ i j, i < j → T (WithLp.toLp 2
            (Pi.single j 1 : Fin (m*k.width) → ℂ)) i = 0) ∧
          finrank ℝ E = m*k.width ∧
          Function.Bijective (fun a : E × E => (a.1:H) + Complex.I • (a.2:H)) ∧
          (∀ x, x ∈ E ↔ ∀ i, T.symm x (ω i) = conj (T.symm x i)) ∧
          (∀ x, (w x:H) = T (WithLp.toLp 2 (fun i => σ i (y x) - σ i (y y₀)))) ∧
          (∀ x ∈ S, ‖w x‖ ≤ 2*√(m*k.width:ℕ)) ∧
          (∀ g : E →L[ℝ] ℝ, ‖g‖ = 1 → ∀ t : ℝ,
            ((S.filter fun x => |g (w x)-t| ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200))) ∧
          ∀ j ∈ G, ∃ (N : E →L[ℝ] E) (b : E),
            ‖N‖ ≤ exp (2*R) ∧
            (∀ x : E, ∀ i, T.symm (N x) i = r i j * T.symm x i) ∧
            ∀ p ∈ directMatches z j.val.1 j.val.2, w p.2 = N (w p.1) + b := by
  have ht : Tendsto (fun n : ℝ => log (2*n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_selected_chart hb hss htwo hc hst,
    eventually_point_involution hb hss htwo hc hst,
    ht.eventually (eventually_contraction_size (by norm_num : (0:ℝ) ≤ 2071)
      (le_refl (2:ℝ)))]
    with n hsel hfield hscale
  intro Y _ _ z L W m F y δ J hcard hz h0 h1 hd hfail
  have hmany : ∀ t : Fintype (F →+* ℂ), 100*W^2 < (@Fintype.card _ t : ℝ) := by
    intro t
    let := t
    have hgen := Subfield.closure_range_in_generated_field z
    change Subfield.closure (Set.range y) = ⊤ at hgen
    obtain ⟨hfd,hdegree⟩ := F.subtype.degree_le_card_embeddings hgen
    rw [Nat.card_eq_fintype_card] at hdegree
    apply lt_of_not_ge
    intro hle
    exact hfail ⟨(hfield z hcard hz h0 h1 hd).2.1,hfd,(Nat.cast_le.mpr hdegree).trans hle⟩
  subst n
  obtain ⟨τ,k,f,σ,ω,a,b,d,P,S,D,U,s,G,G',_,hv,hord,hfirst,hω,hconj,hcount,ha,hpos,hco,hsub,
    hloss,hD,hU,hlog,_,hchart,_,hsep,hs,hg,hbad,hmiss,hmass,hpass,hcov,q,hq,j,hj,_,hw⟩ :=
    hsel z rfl hz h0 h1 hd hmany
  let H₀ := L^(1/10000:ℝ)
  let B₀ := 2071*W^3
  obtain ⟨hw₀,hB,hG,_,hH,_⟩ := hscale (W^3000) (L^(1/20000:ℝ)) (Or.inr ⟨rfl,rfl⟩)
  change 4*(2071+1:ℝ) ≤ W at hw₀
  change 4*B₀+2 ≤ H₀ at hB
  have hw₁ : 7 ≤ W := by linarith only [hw₀]
  have hw₂ : 1 ≤ W := by linarith only [hw₀]
  have h₀ : 0 ≤ B₀ := by unfold B₀; have := zero_le_one.trans hw₂; positivity
  have hw₃ : 7 ≤ W^500 := hw₁.trans (le_self_pow₀ hw₂ (by decide))
  have hpow : W^500 ≤ W^2000 := pow_le_pow_right₀ hw₂ (by decide)
  have hδ : δ ≤ exp (-(2*W^500)) := by
    apply exp_le_exp.mpr
    change -H₀ ≤ _
    apply neg_le_neg
    refine le_trans ?_ hG
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_add_of_le_of_nonneg _ (by norm_num)
    refine hpow.trans (le_trans ?_ hH)
    exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hw₂) _) (by norm_num)
  have hup (j) (hj : j ∈ G) (i) :
      f i (a j) ≠ 0 ∧ exp (-B₀) ≤ ‖f i (a j)‖ ∧ ‖f i (a j)‖ ≤ exp B₀ := by
    obtain ⟨t,ht⟩ := hfirst i
    rw [← ht]
    obtain ⟨hn,hl⟩ := hlog j hj t
    have hp := norm_pos_iff.mpr hn
    exact ⟨hn,(le_log_iff_exp_le hp).mp (abs_le.mp hl).1,(log_le_iff_le_exp hp).mp
      (abs_le.mp hl).2⟩
  have hnear (hk : k = .nearReal) (j) (hj : j ∈ G') (i) : |(f i (a j)).im| ≤ δ := by
    have ht' := hpass j hj i
    rw [hk] at ht'
    exact ht'
  have hcp (hk : k = .compact) (j) (hj : j ∈ G') (i) : |‖f i (a j)‖-1| ≤ δ := by
    have ht' := hpass j hj i
    rw [hk] at ht'
    exact ht'
  refine ⟨τ,k,f,σ,ω,a,b,d,P,S,D,U,s,G,G',hfirst,hcount,hpos,hco,hsub,hD,hU,hbad,hmiss,
    ⟨j,hj,hw⟩,hord,hω,hconj,ha,hloss,hs,hg,hmass,hcov,hlog,?_,
    hcp,?_,?_,?_,?_⟩
  · intro hk j i
    have hfix : star (f i) = f i := fixed_of_real (hv i) hk
    exact Complex.conj_eq_iff_im.mp (RingHom.congr_fun hfix _)
  · intro hk j hj i
    obtain ⟨_,h₁,h₂⟩ := hup j (hg hj) i
    have hi := hnear hk j hj i
    obtain ⟨hn,hb,_,he⟩ := Reciprocal.near_real h₀ hB h₁ h₂ hi
    exact ⟨hi,hn,hb,he⟩
  · refine ⟨j,hj,?_⟩
    intro i
    obtain ⟨t,ht⟩ := hfirst i
    have he : exp (-W^500) ≤ ‖(f i (a j))^2-1‖ := by rw [← ht]; exact hw t
    have hor := Reciprocal.witness_gap hw₃ he
    exact ⟨fun hk => hor.resolve_left (not_lt_of_ge ((hcp hk j hj i).trans hδ)),
      fun hk => hor.resolve_right (not_lt_of_ge ((hnear hk j hj i).trans hδ))⟩
  · intro hk i
    obtain ⟨⟨_,_,l,hl,_,he⟩,_,_,t,ht,_,hi⟩ := hsep hk i
    obtain ⟨hn,_,hu⟩ := hup t ht i
    refine ⟨⟨l,hl,he⟩,t,ht,hi,Reciprocal.inverse_im_gap hn hi.le ?_⟩
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
    rw [sq,← exp_add,exp_le_exp]
    change B₀+B₀ ≤ H₀
    linarith only [h₀,hB]
  · have hQ := (mem_filter.mp (hs hq)).2
    obtain ⟨y₀,hy₀⟩ : S.Nonempty := by
      exact ⟨q.1.1,(mem_product.mp (mem_sdiff.mp hQ.1).1).1⟩
    refine ⟨y₀,hy₀,?_⟩
    exact hchart.exists_real_form ω hω (fun i x => hconj i (y x))
      (fun j _ i => hconj i (a j)) y₀ hy₀

end PriceEntropy


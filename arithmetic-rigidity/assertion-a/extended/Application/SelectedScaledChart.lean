module

public import Application.SelectedOrbitBlocks
public import Application.ScaledOrbitAction

/-!
# From the normalized counterexample to the scaled coordinates

The four cases share the original list of ordered embeddings, early
real chart and comparison event. The scaled operator is expressed
on the corresponding sum of real or complex point blocks.
-/

public section
open Finset Real Filter Module
open scoped ComplexConjugate
namespace PriceEntropy
universe u

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 6000 in
/-- The point-field and incidence hypotheses yield the full linear
decomposition in (8.2) for every retained motion. The unscaled real
form, action translations, slab bound and exceptional sets are retained
for transport to the final grid. -/
theorem eventually_selected_scaled_chart {B D₀ C : ℝ}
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
          (∃ t : E →ₗ[ℝ] (Fin (m*k.width) → ℂ),
            Function.Injective t ∧ (∀ x i, t x i = T.symm x i) ∧
            ScaledOrbits (E := ↥E) t σ a G' L f k) ∧
          ∀ j ∈ G, ∃ (N : E →L[ℝ] E) (b : E),
            ‖N‖ ≤ exp (2*R) ∧
            (∀ x : E, ∀ i, T.symm (N x) i = r i j * T.symm x i) ∧
            ∀ p ∈ directMatches z j.val.1 j.val.2, w p.2 = N (w p.1) + b := by
  have hl : Tendsto (fun n : ℝ => log (2*n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_selected_orbit_blocks hb hss htwo hc hst,
    hl.eventually eventually_scaled_orbits] with n hsel hscale
  intro Y _ _ z L W m F y δ J hcard hz h0 h1 hd hfail
  obtain ⟨τ,k,f,σ,ω,a,b,d,P,S,D,U,s,G,G',hfirst,hsize,hpos,hco,hsub,hD,hU,hbad,hmiss,
    hwit,hord,hω,hconj,ha,hloss,hs,hg,hmass,hcov,hlog,hreal,hcp,hnear,hgap,hsep,
    y₀,hy₀,T,E,w,htri,hdim,hbij,hE,hw,hbnd,hslab,⟨t,ht,hte,hblock⟩,hact⟩ :=
    hsel z hcard hz h0 h1 hd hfail
  refine ⟨τ,k,f,σ,ω,a,b,d,P,S,D,U,s,G,G',hfirst,hsize,hpos,hco,hsub,hD,hU,hbad,hmiss,
    hwit,hord,hω,hconj,ha,hloss,hs,hg,hmass,hcov,hlog,hreal,hcp,hnear,hgap,hsep,
    y₀,hy₀,T,E,w,htri,hdim,hbij,hE,hw,hbnd,hslab,?_,hact⟩
  refine ⟨t,ht,hte,?_⟩
  refine hscale (E := ↥E) (m := m) k t τ f σ a G G' rfl hg hblock (fun j => (ha j).2) ?_ ?_ ?_
    hreal hcp hnear hgap hsep
  · intro j hj
    obtain ⟨N,_,hN,hn,_⟩ := hact j hj
    refine ⟨N,hN,fun x i => ?_⟩
    rw [hte,hte]
    exact hn x i
  · intro j hj i
    obtain ⟨l,he⟩ := hfirst i
    change f i (a j) ≠ 0 ∧ |log ‖f i (a j)‖| ≤ 2071*W^3
    rw [← he]
    exact hlog j hj l
  · obtain ⟨j,hj,hsq⟩ := hwit
    refine ⟨j,hj,fun i => ?_⟩
    obtain ⟨l,he⟩ := hfirst i
    change exp (-W^500) ≤ ‖(f i (a j))^2-1‖
    rw [← he]
    exact hsq l

end PriceEntropy

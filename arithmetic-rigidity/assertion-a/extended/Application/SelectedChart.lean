module

public import Application.EmbeddingOrbits
public import Application.PointInvolution
public import Application.SimultaneousNormalization
import Application.ChartBudget
import Reusable.FieldTheory.DegreeByEmbeddings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From a sample with many embeddings to the simultaneous chart of §8.1

The field and its conjugation are recovered from the original points.
All strict tests use the same chart before pruning. All complementary
tests hold on the pruned family together with a single joint witness.
-/

public section
open Finset Real Filter
open scoped ComplexConjugate
namespace PriceEntropy
universe u

set_option maxHeartbeats 4200000 in
/-- Joint §8.1 conclusion for the actual generated field. The only
geometric estimates assumed are the three incidence bounds. No
algebraicity is presumed. The output supplies the involution on indices
required for the real form in §8.2 and the two distinct stages of
comparison-law exclusions. -/
theorem eventually_selected_chart {B D₀ C : ℝ}
    (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ n : ℝ in atTop, ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      let L := log (2*n)
      let W := log L
      let m := ⌈W^2⌉₊
      let F := Subfield.closure (Set.range z)
      let y : Y → F := fun i => ⟨z i,Subfield.subset_closure (Set.mem_range_self i)⟩
      let δ := exp (-(L^(1/10000:ℝ)))
      let η := 1/L^(3/500:ℝ)
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      let C₀ := max (D₀+1) 1 * (8*B)^2
      n = Fintype.card Y → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      (∀ t : Fintype (F →+* ℂ), 100*W^2 < (@Fintype.card _ t : ℝ)) →
      ∃ (τ : F ≃+* F) (k : OrbitClass) (f : Fin m → F →+* ℂ)
        (σ : Fin (m*k.width) ↪ (F →+* ℂ)) (ω : Fin (m*k.width) → Fin (m*k.width))
        (a : ↥J → F) (b : Fin (m*k.width) → ℂ) (d : Fin (m*k.width) → ℝ)
        (P S : Finset Y) (D : Finset (Y × Y)) (U s : Finset ((Y × Y) × (Y × Y)))
        (G G' : Finset ↥J),
        let p := fun e : F →+* ℂ => e.comp τ.toRingHom
        let Z := fun i x => σ i (y x)
        let V := fun i x => (Z i x-b i)/(d i:ℂ)
        let r := fun i j => σ i (a j)
        let Q := regularComparisons z S D U
        let bad := fun i => (allComparisons z).filter fun q =>
          δ < k.test i (embeddedRatio (σ i) y q)
        (∀ x, (τ x:ℂ) = conj (x:ℂ)) ∧
        (∀ i, OrbitClass.Valid star p
          (fun g => orbitTail F.subtype y δ g (fun w => |‖w‖-1|) ≤ η)
          (fun g => orbitTail F.subtype y δ g (fun w => |w.im|) ≤ η) (f i) k) ∧
        (∀ i j, σ (finProdFinEquiv (i,j)) = OrbitClass.entry star p (f i) k j) ∧
        (∀ i, ∃ t, σ t = f i) ∧
        Function.Involutive ω ∧ (∀ i x, σ (ω i) x = conj (σ i x)) ∧
        (Fintype.card (Fin (m*k.width)):ℝ) ≤ 40*W^2 ∧
        (∀ j, (a j:ℂ) = j.val.1 ∧ τ (a j) = (a j)⁻¹) ∧ (∀ i, 0 < d i) ∧
        CommonCoordinates z L J V r P ∧ S ⊆ P ∧ n-S.card ≤ n/L^(1/100:ℝ) ∧
        (D.card:ℝ) ≤ n^2/L^(1/100:ℝ) ∧ (U.card:ℝ) ≤ (12*C₀+3)*L^(4/25:ℝ)*n^3 ∧
        (∀ j ∈ G, ∀ i, r i j ≠ 0 ∧ |log ‖r i j‖| ≤ 2071*W^3) ∧
        ChartCoverage z J r D S U G ∧ EuclideanChart z L J Z r S G id ∧
        1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 13/L^(1/100:ℝ) ∧
        (k = .separated → ∀ i,
          (∃ q ∈ Q, ∃ j ∈ G, j.val = directMotion z q ∧ δ < |‖f i (a j)‖-1|) ∧
          (∃ q ∈ Q, ∃ j ∈ G, j.val = directMotion z q ∧ δ < |(f i (a j)).im|)) ∧
        s ⊆ Q ∧ G' ⊆ G ∧
        (∀ i, ∑ q ∈ bad i, uniformSegmentWeight z q ≤ η) ∧
        (∀ q ∈ Q, q ∉ s → ∃ i, q ∈ bad i) ∧
        1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) ∧
        (∀ j ∈ G', ∀ i, k.score (f i (a j)) ≤ δ) ∧
        (∀ q ∈ s, ∃ j ∈ G', ∃ j' ∈ G', j.val = directMotion z q ∧
          j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
          ∀ i, r i j' = -r i j) ∧
        ∃ q ∈ s, ∃ j ∈ G', j.val = directMotion z q ∧
          ∀ i, exp (-W^500) ≤ ‖(r i j)^2 - 1‖ := by
  let C₀ := max (D₀+1) 1 * (8*B)^2
  have hc₀ : 0 ≤ C₀ := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  have hA : 0 ≤ 12*C₀+3 := by positivity
  have ht : Tendsto (fun n : ℝ => log (2*n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_point_involution hb hss htwo hc hst,
    eventually_simultaneous_normalization hb hss htwo hc hst,
    ht.eventually (eventually_orbit_tests hA),ht.eventually eventually_chart_budget,
    eventually_ge_atTop (2:ℝ),ht.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (40:ℝ))]
      with n hi hnorm htests hbud hn hl hw
  intro Y _ _ z L W m F y δ η J _ hcard hz h0 h1 hd hmany
  subst n
  let n := (Fintype.card Y:ℝ)
  obtain ⟨_,_,τ,hτ,hne,hτc,hu⟩ := hi z rfl hz h0 h1 hd
  have hw₀ : 1 ≤ W := (by norm_num : (1:ℝ) ≤ 40).trans hw
  obtain ⟨k,f,σ,hvalid,hord,_,⟨ω,hω,hconj⟩,hfirst,hsize,hneg,htail,hsep⟩ :=
    OrbitClass.exists_selected_embeddings F.subtype y τ hz hτ hne hu L hl
      (one_le_pow₀ hw₀) hmany
  have hr : (Fintype.card (Fin (m*k.width)):ℝ) ≤ W^10 := by
    refine hsize.trans ((mul_le_mul_of_nonneg_right (show 40 ≤ W from hw) (sq_nonneg _)).trans ?_)
    rw [← pow_succ']
    exact pow_le_pow_right₀ hw₀ (by decide)
  have hr' := hr
  rw [Fintype.card_fin] at hr'
  have hy : Function.Injective y := fun _ _ h => hz (congrArg Subtype.val h)
  obtain ⟨a,_,b,d,P,S,D,U,G,hat,hpos,hco,hsub,hloss,hD,hU,hlog,hcov,hchart,_,hmass,_⟩ :=
    hnorm F.subtype y σ rfl hy σ.injective hd hr' (Subfield.closure_range_in_generated_field z) h0 h1
  have hD' : (D.card:ℝ) ≤ n^2/L^(1/100:ℝ) := by
    obtain ⟨_,_,hd',_⟩ := hbud n _ (zero_le_two.trans hn) (Nat.cast_nonneg _) hr'
    have hl₀ : 0 < L := zero_lt_one.trans_le hl
    exact (hD.trans hd').trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (rpow_le_rpow_of_exponent_le hl (by norm_num)))
  have ha (j) : (a j:ℂ) = j.val.1 := (hat j).1
  have hau (j) : (a j:ℂ) = j.val.1 ∧ τ (a j) = (a j)⁻¹ :=
    ⟨ha j,hu _ (by rw [ha]; exact (middleMotions_spec hz j).1)⟩
  have hL : L = log (2*(Fintype.card Y:ℝ)) := rfl
  obtain ⟨hstrict,s,hs,G',hg,hmiss,hsmall,hpass,hcov',hwit⟩ :=
    htests F.subtype σ y (fun i x => (σ i (y x)-b i)/(d i:ℂ)) P S D U a G k.test
      hL hn hz hd hsize hloss hD' hU ha hco hsub hcov hneg htail
  refine ⟨τ,k,f,σ,ω,a,b,d,P,S,D,U,s,G,G',hτc,hvalid,hord,?_,hω,hconj,hsize,hau,hpos,
    hco,hsub,hloss,hD',hU,hlog,hcov,hchart,hmass,?_,hs,hg,htail,hmiss,hsmall,?_,hcov',hwit⟩
  · intro i
    obtain ⟨t,hf,_⟩ := hfirst i
    exact ⟨t,hf⟩
  · intro hk i
    obtain ⟨t,hf,_⟩ := hfirst i
    rw [← hf]
    obtain ⟨h₁,h₂⟩ := hsep hk i
    rw [← hf] at h₁ h₂
    exact ⟨hstrict t (fun w => |‖w‖-1|) h₁,hstrict t (fun w => |w.im|) h₂⟩
  · intro j hj i
    obtain ⟨t,hf,he⟩ := hfirst i
    rw [← hf,← he]
    exact hpass j hj t

end PriceEntropy


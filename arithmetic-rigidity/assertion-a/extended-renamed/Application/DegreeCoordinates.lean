module

public import Application.DegreeDisks
public import Application.ReferenceLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Terminal obstruction from the common data of §7

The comparison event may be pruned further for the nearly real or
nearly compact tests. The final grid and projection hypotheses concern
one and the same set of points. Those hypotheses and the block
realization are still needed.
-/

public section
open InformationTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open scoped Pointwise RealInnerProductSpace

/-- Derive the terminal contradiction from common coordinates with
regular coverage and the §8 block, cell and projection data. The
probability loss, collision and endpoint conditions, length energy
on every subset and the full prescribed-slope bounds on the occurring
motion labels are consequences. The exceptional family `bad` has one
test per original coordinate, with empty tests allowed. -/
theorem no_degree_of_common_coordinates {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C)
    {C₂ B M : ℝ} (hTwo : SpatialTwoRichBound C₂)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ}
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hr₀ : ∀ᶠ i in l, log (log (2 * (n i : ℝ))) ^ 2 ≤ r i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * log (log (2 * (n i : ℝ))) ^ 2) :
    ∀ᶠ i in l, ∀ (L W : ℝ), L = log (2*(n i:ℝ)) → W = log L →
      ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y : Type} [Fintype Y] [DecidableEq Y]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (T A : ℝ)
      (blocks : ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (W)),
      let k := fun n => K (f (blockIndex (r i) n))
      let p := fun n => blocks (blockIndex (r i) n)
      let dim := Module.finrank ℝ (TangentSum k (r i))
      ∀ (e : TangentSum k (r i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) (a : Fin dim → ℝ)
        (N E : ↥(motionLabels x s) → TangentSum k (r i) →L[ℝ] TangentSum k (r i))
        (b : ↥(motionLabels x s) → TangentSum k (r i)),
      let cell y := gridIndex a (exp (-T)) (e (pointPrefix p (r i) y))
      let J := middleMotions x (exp (L ^ (3/20:ℝ)))
      ∀ {I : Type} [Fintype I] [Nonempty I] (u : I → ↥J → ℂ) (G : Finset ↥J)
        (V : I → Y → ℂ) (P : Finset Y) (D : Finset (Y × Y))
        (U : Finset ((Y × Y) × (Y × Y))) (bad : I → Finset ((Y × Y) × (Y × Y))),
      Fintype.card Y = n i → Function.Injective x →
      ((segmentLengths x).card : ℝ) ≤ (n i : ℝ) / ((L)^(9/20:ℝ)) →
      (Fintype.card I:ℝ) ≤ 40 * W ^ 2 →
      CommonCoordinates x (L) J V u P → S ⊆ P →
      (n i:ℝ) - S.card ≤ M * ((n i:ℝ) / L ^ (1/400:ℝ)) →
      (D.card:ℝ) ≤ (n i:ℝ)^2 / L ^ (1/100:ℝ) →
      (U.card:ℝ) ≤ B * L ^ (4/25:ℝ) * (n i:ℝ)^3 →
      s ⊆ regularComparisons x S D U →
      (∀ t, bad t ⊆ allComparisons x ∧ ∑ q ∈ bad t, uniformSegmentWeight x q
        ≤ 1/L^(3/500:ℝ)) →
      (∀ q ∈ regularComparisons x S D U, q ∉ s → ∃ t, q ∈ bad t) →
      (∀ j ∈ G, ∀ t, u t j ≠ 0 ∧ |log ‖u t j‖| ≤ 2071*W^3) →
      (∀ q ∈ s, ∃ j ∈ G, j.val = directMotion x q) →
      (∀ y ∈ S, ‖pointPrefix p (r i) y‖ ≤ exp (10 * r i * A)) →
      (∀ j, ∀ v ∈ allMatches x j ∩ (S ×ˢ S), pointPrefix p (r i) v.2 =
        (comparisonSlope p (r i) j + N j + E j) (pointPrefix p (r i) v.1) + b j) →
      (∀ j (u h : Fin (r i)), u ≤ h → ∀ v, N j (PiLp.single 2 h v) u = 0) →
      (∀ j, ‖N j‖ ≤ exp (-A / 2)) → (∀ j, ‖E j‖ ≤ exp (-10 * T)) →
      ((A = L ^ (3/10000 : ℝ) ∧ T = L ^ (1/1000 : ℝ)) ∨
        (A = W ^ 3000 ∧ T = L ^ (1/20000 : ℝ))) →
      (∀ a ∈ S.image cell, ((S.filter fun y => cell y = a).card : ℝ) ≤
        n i * exp (W ^ 100 / 100) / (S.image cell).card) →
      ((S.image cell - S.image cell).card : ℝ) ≤ exp (W ^ 100 / 100) * (S.image cell).card →
      (∀ v : EuclideanSpace ℝ (Fin dim), ‖v‖ = 1 → ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (W ^ 4000) →
        ∃ y ∈ S, ∀ t ∈ U, exp (-(W ^ 5000))/2 < |⟪v, e (pointPrefix p (r i) y)⟫ - t|) →
      (∀ ψ : ↥(motionLabels x s) → ↥J, (∀ j, ψ j ∈ G ∧ (ψ j).val = j.val) →
        ∀ j : Fin (r i), MultiplierChart (fun t j => u t (ψ j)) (W)
          (L ^ (1/10000 : ℝ)) (p j)) → False := by
  classical
  let L₀ i := log (2*(n i:ℝ))
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  let M' := 8*M+6400
  have hM' : 6400 ≤ M' := by unfold M'; linarith only [hM]
  filter_upwards [no_degree_of_slope_bound K hC spatial 1035 M' hM' hn hr₀ hr,
    hl.eventually (eventually_reference_mass (p := 1/400) hB hM (by norm_num) (by norm_num)),
    hl.eventually (eventually_terminal_segment_energy hC spatial hTwo),
    hn.eventually (eventually_ge_atTop (2:ℝ)), hl.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop (2071:ℝ))]
    with i hi hm he hni hli hwi
  intro L W hLL hWW
  subst W L
  intro _ f Y _ _ x s S T A blocks k p dim e a N E b cell J I _ _ u G V P D U bad
    hcard hx hd hj hcoord hS hsize hD hU hsub hbad hmiss hlog hcov
    hz hact hN hn' he' hchoice hf hX hproj hp
  have hL : L₀ i = log (2*(Fintype.card Y:ℝ)) := by rw [hcard]
  have hny : (Fintype.card Y:ℝ) = n i := by rw [hcard]
  change 2 ≤ (n i:ℝ) at hni
  have hny' := hni.trans_eq hny.symm
  have hmass := hm x S D U s bad hL hny'
  rw [hny] at hmass
  obtain ⟨hs',_,hw⟩ := hmass hx hd hj hsize hD hU hsub hbad hmiss
  have henergy := he x hL hny' hx
  obtain ⟨ψ,hψ⟩ := exists_realized_labels hcov
  obtain ⟨hmod,hslopes⟩ := hcoord.realized_slopes hS hwi hlog ψ hψ
  rw [hny] at hslopes
  have hc (q) (hq : q ∈ s) := (mem_allComparisons hx).mp (mem_filter.mp (hsub hq)).1
  refine hi f x s S T A blocks e a N E b (fun t j => u t (ψ j)) hcard hx hc ?_
    ?_ hd hz hact hN hn' he' hchoice hs' hf hX hproj henergy hj hmod hslopes (hp ψ hψ) ?_
  · intro q hq
    obtain ⟨j,_,hj'⟩ := hcov q hq
    have h := (middleMotions_spec hx j).2
    rw [hj',hny] at h
    exact h
  · intro q
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp (hsub q.property)
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sdiff.mp h₁).1
    obtain ⟨hx',hy'⟩ := mem_product.mp (mem_sdiff.mp h₂).1
    exact ⟨mem_product.mpr ⟨hx,hx'⟩,mem_product.mpr ⟨hy,hy'⟩⟩
  · change 1 ≤ L₀ i at hli
    exact hw.trans (div_le_div_of_nonneg_right (show 8*M+6 ≤ M' by unfold M'; linarith)
      (Real.rpow_nonneg (zero_le_one.trans hli) _))

end PriceEntropy

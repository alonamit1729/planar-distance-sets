module

public import Application.FiniteAffine
public import Application.PlanarComparison
import Mathlib.Tactic.Linarith

/-!
# Affine graph obstruction for ordered planar comparisons

A uniform lower bound for the conditional fine-grid deficit per block.
The theorem takes the spatial incidence estimate as a hypothesis.
No entropy inequality or choice of auxiliary tests is assumed.
-/

public section

open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 7000000

private theorem grid_gap {r δ A P V Δ e c : ℝ}
    (hl : r * δ ≤ 2 * A + 5 * log P + 3 * log V + 35 + Δ / 2 + c * A + e)
    (hu : (2 + c) * A + 5 * log P + 3 * log V + 35 + (0 : ℝ) / 2 + e < r * (δ / 2)) :
    r * δ < Δ := by linarith

/-- Fixed lists cover every ordering of the fields. Eventually every
admissible planar comparison law and auxiliary coordinate family has a
conditional entropy deficit greater than a fixed positive constant per
block. The points and all finite label spaces may change at every index.
The law is presented on its positive support. -/
theorem planar_affine_gap {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C C₀ : ℝ}
    (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (spatial : SpatialBound C)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ} {Q V J A : ι → ℝ}
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hVL : ∀ᶠ i in l, V i ≤ log (2 * (n i : ℝ)) ^ (2 / 25 : ℝ))
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hJ : ∀ᶠ i in l, Q i ^ 12 ≤ J i)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ (f : ℕ → F)
      {Y κ Λ : Type} [Fintype Y] [DecidableEq Y] [DecidableEq κ]
      [Fintype Λ] [DecidableEq Λ]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y)))
      (d : ↥s → ℝ) (S : Finset Y) (cells : Finset κ) (group : κ → Λ) (fine : ↥s → κ),
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      (∀ a, 0 < d a) → ∑ a, d a = 1 →
      (∑ a, d a ^ 2 ≤ exp (A i) / ((n i : ℝ) ^ 3 * log (2 * (n i : ℝ)))) →
      AffineCoordinates (fun m => K (f m)) (r i) (Q i) (J i) (V i) C₀ d
        (labelOf x) (fun a => a.val) (allMatches x) (S ×ˢ S) cells group fine →
      (r i : ℝ) * δ < NestedGrid.deficit (Module.finrank ℝ (Past (fun m => K (f m)) (r i)))
        (J i) cells group univ d fine := by
  classical
  obtain ⟨δ,hδ,H⟩ := finite_affine_obstruction K
  let D := (8 * C) ^ 2
  let c := 4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)
  have hzero : (fun _ : ι => (0 : ℝ)) =o[l] fun i => (r i : ℝ) := isLittleO_zero _ _
  have he := eventually_obstruction_rate_lt D c C₀ (half_pos hδ) hQ ha hV hr hJ hA hzero
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hQ.eventually H, he, eventually_obstruction_scale C hQ ha hV hVL hr hA,
    hV,hVL,hJ,hr] with i hq hi hscale hv hvl hj hri
  intro f Y κ Λ _ _ _ _ _ x s d S cells group fine hcard hx hc hk hs hd hd₁ hsq P
  obtain ⟨hn,hk₁,hk₂,ha₁,ha₂,hl⟩ := hscale
  let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
  have hgeo : MiddleGeometry (allMatches x (s := s))
      (univ.filter fun g : ↥(motionLabels x s) => g.val.1 = 1) (n i) k₀ D := by
    have hh := comparison_geometry (K := k₀) hx (hcard ▸ hn) hc hk₁ hC
      (fun q h => by rw [hcard]; exact hk q h) spatial
    rw [hcard] at hh
    exact hh
  have ht : Function.Surjective (labelOf x (s := s)) := by
    intro g
    obtain ⟨q,hq,heq⟩ := mem_image.mp g.property
    exact ⟨⟨q,hq⟩,Subtype.ext heq⟩
  have : Nonempty ↥s := by
    by_contra! h
    simp at hd₁
  let : Nonempty ↥(motionLabels x s) := this.map (labelOf x)
  have hz (a : ↥s) : a.val ∈ (allMatches x (labelOf x a) ∩ S ×ˢ S) ×ˢ
      (allMatches x (labelOf x a) ∩ S ×ˢ S) := by
    have hm := (directMotion_spec hx (hc _ a.property)).2
    exact mem_product.mpr ⟨mem_inter.mpr ⟨hm.1,(hs a).1⟩,mem_inter.mpr ⟨hm.2,(hs a).2⟩⟩
  have hlow := hq f P hgeo hk₂ hv hvl hj hri ht hd hd₁ hsq hz
    (fun _ _ _ h => Subtype.ext h) h₀ ha₁ ha₂ hl
  exact grid_gap hlow hi

end PriceEntropy

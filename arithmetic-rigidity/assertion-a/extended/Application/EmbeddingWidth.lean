module

public import Application.AgreementCuts
public import Application.ZeroWidth
public import Application.TwoRichQuadricBound
import Application.EmbeddingAction
import Mathlib.Tactic.Positivity

/-! # A new embedding cannot agree affinely on the width sample -/
public section
open Finset Real Filter
namespace PriceEntropy
universe u

set_option maxHeartbeats 850000 in
/-- Exclusion of zero width in §7.4 with the embedding collision estimates
discharged. The grid and reconditioned chart are input. There are two
external spatial estimates and the complex rich-line estimate. -/
theorem eventually_embedding_no_zero_width {A B D₀ C : ℝ}
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type u} {Λ F : Type*} [Field F] [Fintype Y] [DecidableEq Y] [DecidableEq Λ]
      (φ τ : F →+* ℂ) (y : Y → F) (E S : Finset Y) (l : Y → Λ),
      let z := φ ∘ y
      let n := (Fintype.card Y:ℝ)
      let h := (log L)^100
      let k := exp (L^(3/20:ℝ))
      let J := middleMotions z k
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      let X := E.image l
      ∀ (G : Finset ↥J) (a : ↥J → F),
      Subfield.closure (Set.range y) = ⊤ → 0 ∈ Set.range z → 1 ∈ Set.range z →
      (∀ j, φ (a j) = j.val.1) →
      L = log (2*n) → 2 ≤ n → Function.Injective y → S ⊆ E →
      (X.card:ℝ) ≤ k →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((M j ∩ (E ×ˢ E)).image fun p => (l p.1,l p.2)).filter
          fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      ∀ P ⊆ E, S ⊆ P → X.Nonempty →
      (∀ i ∈ P.image l, n*exp (-10*h) ≤ ((P.filter fun y => l y = i).card:ℝ)*X.card) →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n/L^(3/100:ℝ) ≤ S.card → 1 < S.card →
      ∀ {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : Y → V) (R : ℝ),
      (∀ g : V →L[ℂ] ℂ, ‖g‖ = 1 → ∀ c : ℂ,
        ((P.filter fun x => ‖g (v x)-c‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(log L)^200)) →
      (∀ x ∈ P, ∀ y ∈ P, l x = l y → ‖v x-v y‖ ≤ exp (-R)/2) →
      ∀ (e : Module.Basis ι ℂ V) (T : ↥J → V →L[ℂ] V) (σ : ι → F →+* ℂ)
        (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      (∀ i, σ i ≠ τ) →
      (D.card:ℝ) ≤ n^2/L^(1/10:ℝ) → (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ j ∈ G, ∀ i, T j (e i) = σ i (a j) • e i) →
      (∀ j ∈ G, ∃ b : V, ∀ p ∈ M j,
        v p.2 = T j (v p.1)+b) →
      (∀ q ∈ regularComparisons z S D U, ∃ j ∈ G, j.val = directMotion z q) →
      ∀ (f : V →L[ℂ] ℂ) (c : ℂ), ¬ ∀ x ∈ S, τ (y x) = f (v x)+c := by
  let K := max (D₀+1) 1 * (8*B)^2
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_agreement_cuts hc hst,
    eventually_no_zero_width hK (show 0 ≤ A+1 by positivity)] with L hcuts hnz
  intro Y Λ F _ _ _ _ φ τ y E S l z n h k J M X G a hgen h₀ h₁ ha' hL hn hy hs hx
    he hd P hp hsp hX hpop hlen hsize hcard V ι _ _ v R hsmall hdiam e T σ D U
    hne hD hU heig hact hcov
  have hz : Function.Injective z := φ.injective.comp hy
  obtain ⟨a',t,hcoeff,hmatch⟩ := exists_embedding_action φ y hy k
  refine hnz z E S l G hL hn hz (htwo.richMotionBound hz hb hss) hs hx he hd P hp
    hsp hX hpop hlen hsize hcard v R hsmall hdiam e T (τ ∘ y)
    (fun i j => σ i (a j)) (fun j => τ (a j)) D U (τ.injective.comp hy) heig ?_ hcov ?_
  · intro j hj
    obtain ⟨b,hb'⟩ := hact j hj
    have eq : a j = a' j := φ.injective ((ha' j).trans (hcoeff j).1.symm)
    refine ⟨b, τ (t j),fun p hpm => ⟨hb' p hpm,?_⟩⟩
    rw [eq]
    exact hmatch τ j p hpm
  · intro i
    obtain ⟨D',U',hd',hu',hn'⟩ := hcuts φ (σ i) τ y a (fun j => j.val) S D U A
      hgen (hne i) hz h₀ h₁ ha' hlen hD hU
    exact ⟨D',U',hd',hu',fun q hq j _ => hn' q hq j⟩

end PriceEntropy

module

public import Application.PlanarIncidence
public import Application.ComparisonEntropy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Endpoint and conditional entropy of planar equal-length comparisons

The sample space is a finite set of ordered pairs of matches. Its motion labels
are constructed as the image of the unique-motion formula. The only external
geometric inequality concerns incidences of spatial points and lines.
-/

@[expose] public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {X : Type*} [Fintype X] [DecidableEq X] {z : X → ℂ}

local notation "Pairs" => ((X × X) × (X × X))

/-- For matches (x,x') and (y,y'), require distinct sources and equal segment lengths. -/
def IsComparison (z : X → ℂ) (q : Pairs) : Prop :=
  q.1.1 ≠ q.2.1 ∧ ‖z q.2.1 - z q.1.1‖ = ‖z q.2.2 - z q.1.2‖

/-- Motion parameters recovered from the two matches. -/
noncomputable def directMotion (z : X → ℂ) (q : Pairs) : ℂ × ℂ :=
  let u := (z q.2.2 - z q.1.2) / (z q.2.1 - z q.1.1)
  (u, z q.1.2 - u * z q.1.1)

omit [DecidableEq X] in
/-- An equal-length comparison gives a unit multiplier and two matches.
No restriction on shared endpoints or fixed points is necessary. -/
theorem directMotion_spec (hz : Function.Injective z) {q : Pairs} (hq : IsComparison z q) :
    let g := directMotion z q
    ‖g.1‖ = 1 ∧ q.1 ∈ directMatches z g.1 g.2 ∧ q.2 ∈ directMatches z g.1 g.2 := by
  have hn := sub_ne_zero.mpr (hz.ne hq.1.symm)
  simp only [directMotion, mem_directMatches]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, ← hq.2, div_self (norm_ne_zero_iff.mpr hn)]
  · ring
  · have h := div_mul_cancel₀ (z q.2.2 - z q.1.2) hn
    linear_combination h

/-- The occurring motion labels of a set of ordered comparisons. -/
noncomputable def motionLabels (z : X → ℂ) (s : Finset Pairs) :=
  s.image (directMotion z)

/-- Label of an observation in the finite type of occurring motions. -/
noncomputable def labelOf (z : X → ℂ) {s : Finset Pairs} (i : s) : ↥(motionLabels z s) :=
  ⟨directMotion z i, mem_image_of_mem _ i.property⟩

/-- The concrete matches of each motion, prior to any restriction to an endpoint set. -/
noncomputable def allMatches (z : X → ℂ) {s : Finset Pairs} (g : ↥(motionLabels z s)) :=
  directMatches z g.val.1 g.val.2

/-- Construct the middle-range incidence structure from the actual comparison set. -/
theorem comparison_geometry {s : Finset Pairs} {K C : ℝ}
    (hz : Function.Injective z) (hn : (2 : ℝ) ≤ Fintype.card X)
    (hc : ∀ q ∈ s, IsComparison z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ Fintype.card X / K)
    (hSS : SpatialBound C) :
    MiddleGeometry (allMatches z (s := s))
      (univ.filter fun g : ↥(motionLabels z s) => g.val.1 = 1) (Fintype.card X) K ((8 * C) ^ 2) := by
  have h (g : ↥(motionLabels z s)) :
      ‖g.val.1‖ = 1 ∧ K ≤ ((allMatches z g).card : ℝ) ∧
        ((allMatches z g).card : ℝ) ≤ Fintype.card X / K := by
    obtain ⟨q, hq, he⟩ := mem_image.mp g.property
    unfold allMatches
    rw [← he]
    exact ⟨(directMotion_spec hz (hc q hq)).1, hr q hq⟩
  apply middleGeometry_of_planar (u := fun g : ↥(motionLabels z s) => g.val.1)
    (t := fun g => g.val.2) hz hn (fun g => (h g).1)
    (fun _ _ he => Subtype.ext he) hK hC (fun g => (h g).2.1) (fun g => (h g).2.2) hSS

/-- The three estimates of (2.5) on concrete planar comparisons. Each observation
is an ordered pair of matches with equal segment lengths. Its motion and the
uniform reference sets for both conditional matches are computed from the points.
The only incidence input is the spatial point-line bound with constant C. -/
theorem planar_comparison_entropy {s : Finset Pairs} {K C A : ℝ} {P : ↥s → ℝ}
    (hz : Function.Injective z) (hn : (2 : ℝ) ≤ Fintype.card X)
    (hc : ∀ q ∈ s, IsComparison z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ Fintype.card X / K)
    (hSS : SpatialBound C)
    (V : Finset X) (hv : ∀ i : ↥s, i.val.1 ∈ V ×ˢ V ∧ i.val.2 ∈ V ×ˢ V)
    (hp : ∀ i, 0 ≤ P i) (hp₁ : ∑ i, P i = 1)
    (hsq : ∑ i, P i ^ 2 ≤ exp A / ((Fintype.card X : ℝ) ^ 3 * log (2 * (Fintype.card X : ℝ))))
    (ha : 1 ≤ A) (hA : A ≤ log K / 6)
    (hL : 12 * log (2 * log (2 * (Fintype.card X : ℝ))) ≤ log K) :
    let n : ℝ := Fintype.card X
    let S := fun g : ↥(motionLabels z s) => allMatches z g ∩ (V ×ˢ V)
    let motion := labelOf z (s := s)
    let a := fun i : ↥s => i.val.1
    let b := fun i : ↥s => i.val.2
    let D := (8 * C) ^ 2
    let B := n ^ 3 * log (2 * n)
    let m := fun g => ∑ i ∈ univ with motion i = g, P i
    let law := fun g y => (∑ i ∈ univ with motion i = g ∧ (a i, b i) = y, P i) / m g
    let marginal := ∑ g, m g * log (m g / (((S g).card : ℝ) ^ 2 / B))
    let cond := ∑ g, m g * ∑ y ∈ S g ×ˢ S g,
      law g y * log (law g y / (((S g).card : ℝ)⁻¹ * ((S g).card : ℝ)⁻¹))
    let p := fun y => ∑ i ∈ univ with a i = y, P i
    let deficit := ∑ y, p y * log (n ^ 2 * p y)
    (∀ g, 0 < m g → ∑ y ∈ S g ×ˢ S g, law g y = 1) ∧
      -log (80 * D ^ 2) ≤ marginal ∧ marginal ≤ A ∧
      0 ≤ cond ∧ cond ≤ A + log (80 * D ^ 2) ∧ marginal + cond ≤ A ∧
      finsetMutualInfo univ p ≤ deficit ∧
      deficit ≤ (4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)) * A := by
  intro n S motion a b
  have geo := comparison_geometry hz hn hc hK hC hr hSS
  have hi : Set.InjOn (fun i => (motion i, a i, b i)) (univ : Finset ↥s) :=
    fun _ _ _ _ e => Subtype.ext (congrArg Prod.snd e)
  have hm (i : ↥s) (_ : i ∈ (univ : Finset ↥s)) : a i ∈ S (motion i) ∧ b i ∈ S (motion i) := by
    have h := (directMotion_spec hz (hc i i.property)).2
    exact ⟨mem_inter.mpr ⟨h.1, (hv i).1⟩, mem_inter.mpr ⟨h.2, (hv i).2⟩⟩
  exact geo.comparison_entropy (S := S) hi (fun _ => inter_subset_left) hm
    (fun i _ => hp i) hp₁ hsq ha hA hL

end PriceEntropy

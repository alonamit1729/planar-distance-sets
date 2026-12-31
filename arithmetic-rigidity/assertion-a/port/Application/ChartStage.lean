module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Application.CommonCoordinates
public import Application.RegularFamily

/-! # The joint invariant for simultaneous normalization

The cells are measured on the set before trimming, except for the lower
occupancy bound. The operators are total on middle motions to allow
use of the eigenbasis test, with estimates only on the retained family.
-/

public section
open Finset Real
namespace PriceEntropy

/-- Both compatible witnesses required by the grid argument. -/
@[expose] def ChartCoverage {Y ι : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y → ℂ) (J : Finset (ℂ × ℂ)) (r : ι → ↥J → ℂ)
    (D : Finset (Y × Y)) (S : Finset Y) (U : Finset ((Y × Y) × (Y × Y)))
    (G : Finset ↥J) : Prop :=
  ∀ q ∈ regularComparisons z S D U, ∃ j ∈ G, ∃ j' ∈ G,
    j.val = directMotion z q ∧
    j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j

/-- Data retained between dimensions in the sup-norm version of §7. -/
@[expose] def ChartStage {Y ι : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (z : Y → ℂ) (L : ℝ) (J : Finset (ℂ × ℂ)) (V : ι → Y → ℂ) (r : ι → ↥J → ℂ)
    (S : Finset Y) (G : Finset ↥J) (idx : Fin m → ι) : Prop :=
  let n := (Fintype.card Y:ℝ)
  let W := log L
  let R := W^400
  let Z := fun x i => V (idx i) x
  ∃ (E : Finset Y) (f : Y → Fin m × Bool → ℤ),
    let X := E.image f
    S ⊆ E ∧
    X.Nonempty ∧ (X.card:ℝ) ≤ exp (L^(3/20:ℝ)) ∧
    (∀ i ∈ X, ((E.filter fun y => f y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
    (∀ i ∈ S.image f, n*exp (-10*W^100) ≤ ((S.filter fun y => f y = i).card:ℝ)*X.card) ∧
    (∀ j ∈ G, ∀ i ∈ X,
      ((((directMatches z j.val.1 j.val.2 ∩ (E ×ˢ E)).image
        fun p => (f p.1,f p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (W^100/100)) ∧
    ∃ (T' : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ)) (c' : Fin m → ℂ)
      (M' : ↥J → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)),
      let w := fun x => T' (Z x) + c'
      (∀ i j, i < j → T' (Pi.single j 1) i = 0) ∧
      (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      (∀ x y, f x = f y → ‖w x-w y‖ ≤ exp (-R)/2) ∧
      (∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ = 1 → ∀ d : ℂ,
        ((S.filter fun x => ‖g (w x)-d‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-(W^200))) ∧
      (∀ j ∈ G, ‖M' j‖ ≤ exp (2*R)) ∧
      (∀ j ∈ G, ∀ x, M' j (T' x) = T' ((fun i => r (idx i) j)*x)) ∧
      (∀ j ∈ G, ∃ b, ∀ p ∈ directMatches z j.val.1 j.val.2,
        w p.2 = M' j (w p.1) + b)

end PriceEntropy

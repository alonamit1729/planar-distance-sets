module
public import Reusable.Algebra.JetSymmetry
import Reusable.Algebra.JetLinear
import Mathlib.Tactic.Ring

/-! # Product rule for tangential jets

Directions are assigned to the two factors position by position. Repetitions
therefore have exactly the multiplicities required by the product rule.
-/

@[expose] public section
namespace List

/-- Sum a function of two lists over the ways to distribute entries of a
list between them, preserving relative order in each part. -/
def sumSplits {α M : Type*} [Add M] (s : List α) (f : List α → List α → M) : M :=
  List.rec (motive := fun _ => (List α → List α → M) → M) (fun g => g [] [])
    (fun x _ recSum g => recSum (fun l r => g (x :: l) r + g l (x :: r))) s f

theorem sumSplits_nil {α M : Type*} [Add M] (f : List α → List α → M) :
    sumSplits [] f = f [] [] := rfl

theorem sumSplits_cons {α M : Type*} [Add M] (x : α) (s : List α) (f : List α → List α → M) :
    sumSplits (x :: s) f = sumSplits s (fun l r => f (x :: l) r + f l (x :: r)) := rfl

end List

namespace MvPolynomial.Surface
variable {σ K : Type*} [Fintype σ] [CommRing K]
local notation "P" => MvPolynomial σ K

/-- When the input orders are added, a single jet step obeys Leibniz's rule. -/
theorem step_mul (G : P) (a : σ) (v : σ → K) (m n : ℕ) (f g : P) :
    step G a v (m + n) (f * g) =
      step G a v m f * g + f * step G a v n g := by
  simp only [step, Nat.cast_add, tang_mul]
  ring

private theorem step_sumSplits (G : P) (a : σ) (v : σ → K) (n : ℕ)
    (s : List (σ → K)) (f g : List (σ → K) → List (σ → K) → P)
    (h : ∀ l r, l.length + r.length = s.length → step G a v n (f l r) = g l r) :
    step G a v n (s.sumSplits f) = s.sumSplits g := by
  induction s generalizing f g with
  | nil => exact h [] [] rfl
  | cons x s ih =>
    rw [List.sumSplits_cons, List.sumSplits_cons]
    apply ih
    intro l r hl
    rw [step_add, h (x :: l) r (by simp only [List.length_cons]; omega),
      h l (x :: r) (by simp only [List.length_cons]; omega)]

/-- Arbitrary-order Leibniz rule for the jet numerators. -/
theorem jet_mul (G : P) (a : σ) (s : List (σ → K)) (f g : P) :
    jet G a s (f * g) =
      s.sumSplits (fun l r => jet G a l f * jet G a r g) := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    rw [jet_cons, ih, List.sumSplits_cons]
    apply step_sumSplits
    intro l r hl
    rw [← hl, step_mul, jet_cons, jet_cons]

/-- Product formula for a jet of order one. -/
theorem jet_mul_one (G : P) (a : σ) (u : σ → K) (f g : P) :
    jet G a [u] (f * g) =
      jet G a [u] f * g +
      f * jet G a [u] g := by
  rw [jet_mul]
  simp only [List.sumSplits_cons, List.sumSplits_nil, jet_nil]

/-- Product formula for a jet of order two. -/
theorem jet_mul_two (G : P) (a : σ) (u v : σ → K) (f g : P) :
    jet G a [u, v] (f * g) =
      jet G a [u, v] f * g +
      jet G a [v] f * jet G a [u] g +
      jet G a [u] f * jet G a [v] g +
      f * jet G a [u, v] g := by
  rw [jet_mul]
  simp only [List.sumSplits_cons, List.sumSplits_nil, jet_nil]
  ac_rfl

/-- Product formula for a jet of order three. -/
theorem jet_mul_three (G : P) (a : σ) (u v w : σ → K) (f g : P) :
    jet G a [u, v, w] (f * g) =
      jet G a [u, v, w] f * g +
      jet G a [v, w] f * jet G a [u] g +
      jet G a [u, w] f * jet G a [v] g +
      jet G a [u, v] f * jet G a [w] g +
      jet G a [w] f * jet G a [u, v] g +
      jet G a [v] f * jet G a [u, w] g +
      jet G a [u] f * jet G a [v, w] g +
      f * jet G a [u, v, w] g := by
  rw [jet_mul]
  simp only [List.sumSplits_cons, List.sumSplits_nil, jet_nil]
  ac_rfl

/-- Product formula for a jet of order four. -/
theorem jet_mul_four (G : P) (a : σ) (u v w x : σ → K) (f g : P) :
    jet G a [u, v, w, x] (f * g) =
      jet G a [u, v, w, x] f * g +
      jet G a [v, w, x] f * jet G a [u] g +
      jet G a [u, w, x] f * jet G a [v] g +
      jet G a [u, v, x] f * jet G a [w] g +
      jet G a [u, v, w] f * jet G a [x] g +
      jet G a [w, x] f * jet G a [u, v] g +
      jet G a [v, x] f * jet G a [u, w] g +
      jet G a [u, x] f * jet G a [v, w] g +
      jet G a [v, w] f * jet G a [u, x] g +
      jet G a [u, w] f * jet G a [v, x] g +
      jet G a [u, v] f * jet G a [w, x] g +
      jet G a [x] f * jet G a [u, v, w] g +
      jet G a [w] f * jet G a [u, v, x] g +
      jet G a [v] f * jet G a [u, w, x] g +
      jet G a [u] f * jet G a [v, w, x] g +
      f * jet G a [u, v, w, x] g := by
  rw [jet_mul]
  simp only [List.sumSplits_cons, List.sumSplits_nil, jet_nil]
  ac_rfl

end MvPolynomial.Surface

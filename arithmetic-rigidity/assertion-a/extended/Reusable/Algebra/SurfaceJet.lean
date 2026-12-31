module
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Polynomial numerators for directional jets on an implicit hypersurface

With pivot partial A, each order n has denominator A^(2n).
The operators below compute the numerators without a localization.
-/
@[expose] public noncomputable section
namespace MvPolynomial.Surface
variable {σ K : Type*} [Fintype σ] [CommRing K]
local notation "P" => MvPolynomial σ K

/-- Constant directional derivative. -/
def along (v : σ → K) (f : P) : P := ∑ i, C (v i) * pderiv i f

/-- Tangential derivative with a single power of the pivot cleared. -/
def tang (G : P) (a : σ) (v : σ → K) (f : P) : P :=
  pderiv a G * along v f - along v G * pderiv a f

/-- Numerator for a further derivative given n preceding derivatives. -/
def step (G : P) (a : σ) (v : σ → K) (n : ℕ) (f : P) : P :=
  pderiv a G * tang G a v f - (2 * (n : P)) * tang G a v (pderiv a G) * f

/-- Ordered tangential derivative with all denominators cleared. -/
def jet (G : P) (a : σ) (s : List (σ → K)) (f : P) : P :=
  List.rec (motive := fun _ => P) f (fun v t e => step G a v t.length e) s

theorem jet_nil (G : P) (a : σ) (f : P) : jet G a [] f = f := rfl

theorem jet_cons (G : P) (a : σ) (v : σ → K) (s : List (σ → K)) (f : P) :
    jet G a (v :: s) f = step G a v s.length (jet G a s f) := rfl

end MvPolynomial.Surface

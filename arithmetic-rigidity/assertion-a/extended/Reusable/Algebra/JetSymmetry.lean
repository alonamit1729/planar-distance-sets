module
public import Reusable.Algebra.SurfaceJet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! # Symmetry of denominator-cleared tangential jets

The tangent derivations themselves need not commute. Their commutator
satisfies an identity with a single pivot factor. This cancels the
extra terms from the order-dependent step, even at a zero pivot.
-/

public section
namespace MvPolynomial.Surface
variable {σ K : Type*} [Fintype σ] [CommRing K]
local notation "P" => MvPolynomial σ K

/-- Product rule for a constant directional derivative. -/
theorem along_mul (v : σ → K) (f g : P) :
    along v (f * g) = along v f * g + f * along v g := by
  simp only [along, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A constant directional derivative commutes with every coordinate derivative. -/
theorem pderiv_along (i : σ) (v : σ → K) (f : P) :
    pderiv i (along v f) = along v (pderiv i f) := by
  simp only [along, map_sum, pderiv_C_mul, pderiv_comm i]

/-- Two constant directional derivatives commute. -/
theorem along_comm (v w : σ → K) (f : P) :
    along v (along w f) = along w (along v f) := by
  simp only [along, map_sum, pderiv_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm j i, mul_left_comm]

private theorem along_sub' (v : σ → K) (f g : P) :
    along v (f - g) = along v f - along v g := by
  simp only [along, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- Product rule for the tangential derivative with one cleared pivot. -/
theorem tang_mul (G : P) (a : σ) (v : σ → K) (f g : P) :
    tang G a v (f * g) = tang G a v f * g + f * tang G a v g := by
  simp only [tang, pderiv_mul, along_mul]
  ring

private theorem tang_sub' (G : P) (a : σ) (v : σ → K) (f g : P) :
    tang G a v (f - g) = tang G a v f - tang G a v g := by
  simp only [tang, along_sub', map_sub]
  ring

private theorem tang_natCast' (G : P) (a : σ) (v : σ → K) (n : ℕ) :
    tang G a v n = 0 := by
  simp [tang, along, Derivation.map_natCast]

/-- The commutator of tangent derivations, with a pivot factor. -/
theorem tang_commutator (G : P) (a : σ) (v w : σ → K) (f : P) :
    pderiv a G * (tang G a v (tang G a w f) - tang G a w (tang G a v f)) =
      tang G a v (pderiv a G) * tang G a w f -
      tang G a w (pderiv a G) * tang G a v f := by
  simp only [tang, pderiv_mul, along_mul, along_sub', map_sub, pderiv_along, along_comm w v]
  ring

/-- Consecutive jet steps commute after incrementing the order. -/
theorem step_comm (G : P) (a : σ) (v w : σ → K) (n : ℕ) (f : P) :
    step G a v (n + 1) (step G a w n f) = step G a w (n + 1) (step G a v n f) := by
  have ht : ∀ x : σ → K, tang G a x 2 = 0 :=
    fun x => by simpa using tang_natCast' G a x 2
  simp only [step, tang_sub', tang_mul, ht, tang_natCast', Nat.cast_add, Nat.cast_one]
  linear_combination pderiv a G * tang_commutator G a v w f -
    2 * (n : P) * f * tang_commutator G a v w (pderiv a G)

/-- The numerator of a surface jet is unchanged by permuting the directions.
No nonvanishing or regularity assumption on the defining equation is needed. -/
theorem jet_perm (G : P) (a : σ) {s t : List (σ → K)} (h : List.Perm s t) (f : P) :
    jet G a s f = jet G a t f := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [jet_cons, jet_cons, ih, h.length_eq]
  | swap x y l => exact step_comm G a y x l.length (jet G a l f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end MvPolynomial.Surface

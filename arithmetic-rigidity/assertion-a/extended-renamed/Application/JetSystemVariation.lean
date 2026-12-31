module
public import Application.JetSystem
public import Application.JetAxis
import Application.ChainCut
import Reusable.Algebra.JetSpanning
import Mathlib.Tactic.Ring

/-! # Variation of a polynomial family in the contact kernel

Differentiate the whole row equation. The term from differentiating the
clearing denominator is a scalar multiple of that very equation. Thus the
identity needs neither a generic point nor a nonzero pivot. -/

public section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "R" => Polynomial ℝ

private theorem system_rate {G : A} {a : Fin 3} {l : ℂ × ℂ} (gl : cut l G = 0)
    (v : Fin 10 → R) (s : List (Fin 3 → ℝ))
    (hv : (∑ i, system G a l s i * v i) = 0) :
    (∑ i, system G a l s i * (cut l (pderiv a G) ^ 2 * Polynomial.derivative (v i))) +
      (∑ i, system G a l (dir l :: s) i * v i) = 0 := by
  let P := cut l (pderiv a G)
  calc
    _ = P ^ 2 * Polynomial.derivative (∑ i, system G a l s i * v i) -
        2 * (s.length : R) * P * Polynomial.derivative P * (∑ i, system G a l s i * v i) := by
      rw [← Finset.sum_add_distrib, map_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [P, Polynomial.derivative_mul, system, jet_cons, cut_step G a l gl]
      ring
    _ = 0 := by rw [hv, map_zero, mul_zero, mul_zero, sub_zero]

/-- A polynomial section of the finite contact kernel yields a contact and
its full first variation along a line contained in the surface. -/
theorem system_variation {G : A} {a : Fin 3} {l : ℂ × ℂ} {p : ℂ × ℝ} {n : ℕ}
    (hl : pt l p.2 = p) (gl : cut l G = 0) (v : Fin 10 → Polynomial ℝ)
    (hv : ∀ s ∈ tests n, (∑ i, system G a l s i * v i) = 0) :
    Contact G a p n (fun i => (v i).eval p.2) ∧
    Variation G a p l n (fun i => (v i).eval p.2)
      (fun i => (eval (coord p) (pderiv a G))^2 * (Polynomial.derivative (v i)).eval p.2) := by
  constructor
  · apply (system_contact hl).mp
    intro s hs
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_zero] using
      congrArg (Polynomial.eval p.2) (hv s hs)
  · let q := fun i => (v i).eval p.2
    let r := fun i => (eval (coord p) (pderiv a G))^2 * (Polynomial.derivative (v i)).eval p.2
    apply ((slots_sample G a (coord p) (quad r)).add
      ((slots_sample G a (coord p) (quad q)).cons (dir l))).of_coordinates n
    intro s hs ht
    change row G a p s r + row G a p (dir l :: s) q = 0
    rw [← system_row hl, ← system_row hl]
    simpa only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, cut_eval, hl, Polynomial.eval_zero, q, r] using
      congrArg (Polynomial.eval p.2) (system_rate gl v s (hv s (mem_tests.mpr ⟨hs,ht⟩)))

end PriceEntropy.Wall

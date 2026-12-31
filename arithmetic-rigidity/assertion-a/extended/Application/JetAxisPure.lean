module
public import Application.JetAxis
public import Application.JetContact
import Application.ChainWall
import Application.QuadricBasisRange
import Mathlib.Tactic.Ring

/-! # Pure tangential contact along a line in the surface -/

public section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ

private theorem cancel_factor (P R : Polynomial ℝ) (n : ℕ) :
    P ^ 2 * Polynomial.derivative (P ^ (2 * n) * R) -
      2 * (n : Polynomial ℝ) * P * Polynomial.derivative P * (P ^ (2 * n) * R) =
        P ^ (2 * (n + 1)) * Polynomial.derivative R := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_eq_natCast,
    Nat.cast_mul, Nat.cast_two]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.mul_succ 2 n, show 2 * n + 2 - 1 = 2 * n + 1 by omega]
    ring

/-- On a contained line the pure order-`n` jet is exactly the ordinary
order-`n` derivative times the pivot to the power `2 * n`. -/
theorem cut_jet_replicate (G : A) (a : Fin 3) (l : ℂ × ℂ) (gl : cut l G = 0)
    (n : ℕ) (P : A) :
    cut l (jet G a (List.replicate n (dir l)) P) =
      (cut l (pderiv a G)) ^ (2 * n) * Polynomial.derivative^[n] (cut l P) := by
  induction n with
  | zero => simp [jet_nil]
  | succ n ih =>
    rw [List.replicate_succ, jet_cons, cut_step G a l gl, List.length_replicate, ih,
      Function.iterate_succ_apply']
    exact cancel_factor _ _ n

variable {G : A} {a : Fin 3} {p : ℂ × ℝ} {l : ℂ × ℂ} {q : Fin 10 → ℝ}

private theorem row_on_line (hl : pt l p.2 = p) (gl : cut l G = 0)
    (a : Fin 3) (q : Fin 10 → ℝ) (n : ℕ) :
    row G a p (List.replicate n (dir l)) q =
      (eval (coord p) (pderiv a G)) ^ (2 * n) *
        (Polynomial.derivative^[n] (cut l (quad q))).eval p.2 := by
  have h (P : A) : eval (coord p) P = (cut l P).eval p.2 := by rw [cut_eval, hl]
  rw [row_apply, h, cut_jet_replicate G a l gl, Polynomial.eval_mul, Polynomial.eval_pow, h]

/-- Any quadric containing the whole line passes every pure test on that
line, including at points with zero pivot. -/
theorem pure_row (hl : pt l p.2 = p) (gl : cut l G = 0) (hz : cut l (quad q) = 0) (n : ℕ) :
    row G a p (List.replicate n (dir l)) q = 0 := by
  rw [row_on_line hl gl, hz, Polynomial.iterate_derivative_zero,
    Polynomial.eval_zero, mul_zero]

private theorem eq_zero_of_three {P : Polynomial ℝ} {x : ℝ} (hd : P.natDegree ≤ 2)
    (h₀ : P.eval x = 0) (h₁ : P.derivative.eval x = 0)
    (h₂ : P.derivative.derivative.eval x = 0) : P = 0 := by
  have const_zero (Q : Polynomial ℝ) (h : Q.natDegree = 0) (he : Q.eval x = 0) : Q = 0 := by
    have heq := Polynomial.eq_C_of_natDegree_eq_zero h
    rw [heq, Polynomial.eval_C] at he
    rw [heq, he, map_zero]
  apply const_zero _ _ h₀
  rw [← Polynomial.derivative_eq_zero]
  apply const_zero _ _ h₁
  rw [← Polynomial.derivative_eq_zero]
  apply const_zero _ _ h₂
  have hu := Polynomial.natDegree_derivative_le P
  have hv := Polynomial.natDegree_derivative_le P.derivative
  omega

/-- Vanishing of just the three pure tests forces a quadric to contain the
whole line if the pivot is nonzero at the contact point. -/
theorem pure_cut (hl : pt l p.2 = p) (gl : cut l G = 0)
    (ha : eval (coord p) (pderiv a G) ≠ 0) (h0 : row G a p [] q = 0)
    (h1 : row G a p [dir l] q = 0) (h2 : row G a p [dir l, dir l] q = 0) :
    cut l (quad q) = 0 := by
  have vanish (n : ℕ) (hn : row G a p (List.replicate n (dir l)) q = 0) :
      (Polynomial.derivative^[n] (cut l (quad q))).eval p.2 = 0 := by
    rw [row_on_line hl gl] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ ha)
  exact eq_zero_of_three ((cut_degree l _).trans (quad_degree q))
    (vanish 0 h0) (vanish 1 h1) (vanish 2 h2)

end PriceEntropy.Wall

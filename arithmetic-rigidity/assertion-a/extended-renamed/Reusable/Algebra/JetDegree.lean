module
public import Reusable.Algebra.SurfaceJet
public import Mathlib.Algebra.MvPolynomial.Degrees
import Reusable.Algebra.ChainDerivative
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Total degree of the cleared tangential jet numerator -/

public section
namespace MvPolynomial.Surface
variable {σ K : Type*} [Fintype σ] [Field K]
local notation "P" => MvPolynomial σ K

omit [Fintype σ] in
private theorem partial_le (a : σ) (f : P) :
    (pderiv a f).totalDegree ≤ f.totalDegree :=
  (totalDegree_pderiv_le' a f).trans (Nat.sub_le _ _)

private theorem along_le (v : σ → K) (f : P) :
    (along v f).totalDegree ≤ f.totalDegree := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact partial_le i f

private theorem tang_le (G : P) (a : σ) (v : σ → K) (f : P) :
    (tang G a v f).totalDegree ≤ G.totalDegree + f.totalDegree := by
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (partial_le a G) (along_le v f)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (along_le v G) (partial_le a f))))

private theorem step_le (G : P) (a : σ) (v : σ → K) (n : ℕ) (f : P) :
    (step G a v n f).totalDegree ≤ f.totalDegree + 2 * G.totalDegree := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine ((totalDegree_mul _ _).trans
      (Nat.add_le_add (partial_le a G) (tang_le G a v f))).trans ?_
    omega
  · have hc : (2 * (n : P)).totalDegree = 0 := by
      rw [← Nat.cast_two (R := P), ← Nat.cast_mul, ← C_eq_natCast, totalDegree_C]
    have hd := (totalDegree_mul (2 * (n : P)) (tang G a v (pderiv a G))).trans
      (Nat.add_le_add_left (tang_le G a v (pderiv a G)) _)
    rw [hc, zero_add] at hd
    refine ((totalDegree_mul _ _).trans (Nat.add_le_add_right hd f.totalDegree)).trans ?_
    have := partial_le a G
    omega

/-- Every differentiation with denominators cleared costs at most twice
the degree of the defining equation, regardless of direction or order. -/
theorem totalDegree_jet_le (G : P) (a : σ) (s : List (σ → K)) (f : P) :
    (jet G a s f).totalDegree ≤ f.totalDegree + 2 * s.length * G.totalDegree := by
  induction s with
  | nil => simp [jet_nil]
  | cons v s ih =>
    rw [jet_cons, List.length_cons, Nat.mul_succ, Nat.add_mul, ← Nat.add_assoc]
    exact (step_le G a v _ _).trans (Nat.add_le_add_right ih _)

end MvPolynomial.Surface

module
public import Application.JetSystemVariation
public import Reusable.LinearAlgebra.KernelDirection
import Mathlib.Tactic.Ring

/-! # One quadric direction per line outside a bounded set of heights -/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "Q" => Fin 10 → ℝ

variable {G : A} {a : Fin 3} {p : ℂ × ℝ} {l k : ℂ × ℂ} {q r : Q}

/-- Degree budget for lifting the equation of order n, per unit degree
of the containing surface. Only orders three and four are used. -/
def liftCost (n : ℕ) : ℕ := 2^(tests n).card * 10

/-- A single exception set suffices for every quadric at every regular
height. Neither the quadric nor the other incident lines enter its choice. -/
theorem lift_along_line {d n : ℕ} (hd : 1 ≤ d) (hg : G.totalDegree ≤ d)
    (gl : cut l G = 0) (a : Fin 3) (hn : n ≤ 4) :
    ∃ E : Finset ℝ, E.card ≤ liftCost n * d ∧
      ∀ p : ℂ × ℝ, pt l p.2 = p → p.2 ∉ E → Lifts G a p l n := by
  obtain ⟨E,he,hlift⟩ := Polynomial.exists_lift_kernel_of_eval (tests n)
    (system G a l) (10*d) (system_degree hd hg a l hn)
  refine ⟨E,?_,?_⟩
  · unfold liftCost
    rw [Nat.mul_assoc]
    exact (Nat.le_add_right _ _).trans he
  intro p hl ht q hq
  obtain ⟨v,hv,_,h⟩ := hlift p.2 ht q ((system_contact hl).mpr hq)
  have e : (fun i => (v i).eval p.2) = q := funext hv
  have hvar := (system_variation hl gl v h).2
  rw [e] at hvar
  exact ⟨_, hvar⟩

private theorem wronskian_of_variation
    (hl : pt l p.2 = p) (gl : cut l G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hs : Stationary G a p l) (v : Fin 10 → Polynomial ℝ)
    (hv : ∀ s ∈ tests 4, (∑ i, system G a l s i * v i) = 0)
    (i j : Fin 10) : (Polynomial.wronskian (v i) (v j)).eval p.2 = 0 := by
  rw [Polynomial.wronskian,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul]
  by_cases h0 : (fun i => (v i).eval p.2) = 0
  · have hz (i) : (v i).eval p.2 = 0 := congrFun h0 i
    rw [hz i,hz j,zero_mul,mul_zero,sub_zero]
  obtain ⟨hc,hvar⟩ := system_variation hl gl v hv
  obtain ⟨c,he⟩ := hs _ _ h0 hc hvar
  let x := eval (coord p) (pderiv a G)
  have eq (k) : x^2 * (Polynomial.derivative (v k)).eval p.2 = c * (v k).eval p.2 :=
    congrFun he k
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  change x^2 * _ = x^2 * 0
  rw [mul_sub, ← mul_assoc, mul_right_comm _ ((v i).eval _), eq, ← mul_assoc,eq]
  ring

/-- The chosen direction is a valid nonzero contact quadric whenever
a contact quadric exists and the variations are projectively stationary. -/
theorem fixed_direction {d : ℕ} (hd : 1 ≤ d) (hg : G.totalDegree ≤ d)
    (gl : cut l G = 0) (a : Fin 3) :
    ∃ (E : Finset ℝ) (c : Q), E.card ≤ 4 * liftCost 4 * d ∧
      ∀ p : ℂ × ℝ, pt l p.2 = p → p.2 ∉ E → eval (coord p) (pderiv a G) ≠ 0 →
        (∃ q, q ≠ 0 ∧ Contact G a p 4 q) → Stationary G a p l →
          c ≠ 0 ∧ Contact G a p 4 c := by
  classical
  obtain ⟨E,c,he,hdirection⟩ := Polynomial.exists_direction_of_stationary_kernel
    (tests 4) (system G a l) (10*d) (system_degree hd hg a l le_rfl) id
  refine ⟨E,c,?_,?_⟩
  · simpa only [liftCost, Nat.mul_assoc] using he
  rintro p hl ht ha ⟨q,hq,hc⟩ hs
  obtain ⟨hne,y,hy,r,hr,hyr⟩ := hdirection p.2 ht
    ⟨q,(system_contact hl).mpr hc, by
      by_contra! h
      exact hq (funext h)⟩
    (fun v _ hv i j => wronskian_of_variation hl gl ha hs v hv i j)
  have eq : y = r • c := funext hyr
  have h := (system_contact hl).mp hy
  rw [eq] at h
  refine ⟨hne, fun s hlen => ?_⟩
  have hz := h s hlen
  rw [map_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hr

end PriceEntropy.Wall

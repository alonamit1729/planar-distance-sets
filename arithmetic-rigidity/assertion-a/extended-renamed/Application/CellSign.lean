module

public import Application.WallData
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! # Signs of factors and the scale of a partition of points -/
public section
namespace PriceEntropy.Wall
open MvPolynomial

/-- All polynomial divisors have constant strict sign on any finite
subset of a connected component away from the product's zero set. -/
theorem factor_sign (A : Finset (ℂ × ℝ)) (F : MvPolynomial (Fin 3) ℝ)
    (hn : ∀ p ∈ A, eval (coord p) F ≠ 0)
    (h : ∀ p ∈ A, ∀ q ∈ A, q ∈ connectedComponentIn
      {x : ℂ × ℝ | eval (coord x) F ≠ 0} p)
    (G : MvPolynomial (Fin 3) ℝ) (hg : G ∣ F) :
    (∀ p ∈ A, 0 < eval (coord p) G) ∨ (∀ p ∈ A, eval (coord p) G < 0) := by
  let S := {x : ℂ × ℝ | eval (coord x) F ≠ 0}
  have hc : Continuous coord := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  by_cases hh : ∀ p ∈ A, 0 < eval (coord p) G
  · exact Or.inl hh
  push Not at hh
  obtain ⟨p,hp,hp'⟩ := hh
  right
  intro q hq
  by_contra! hq'
  have hpc : p ∈ connectedComponentIn S p := mem_connectedComponentIn (hn p hp)
  obtain ⟨x,hx,hx'⟩ := isPreconnected_connectedComponentIn.intermediate_value hpc
    (h p hp q hq) ((G.continuous_eval.comp hc).continuousOn) (Set.mem_Icc.mpr ⟨hp',hq'⟩)
  have hx0 : eval (coord x) F ≠ 0 := connectedComponentIn_subset S p hx
  obtain ⟨H,rfl⟩ := hg
  change eval (coord x) G = 0 at hx'
  exact hx0 (by rw [map_mul,hx',zero_mul])

/-- A dyadic scale for three successive bisections per level. -/
theorem dyadic_degree (d : ℕ) :
    ∃ k : ℕ, 18 * (2^k - 1) ≤ d ∧ d^3 ≤ 36^3 * 8^k := by
  let k := Nat.log 2 (d / 18 + 1)
  have h₁ : 2^k ≤ d / 18 + 1 := Nat.pow_log_le_self _ (by omega)
  have h₂ : d / 18 + 1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  refine ⟨k,by omega,?_⟩
  have hh := Nat.pow_le_pow_left (show d ≤ 36 * 2^k by omega) 3
  rwa [mul_pow, ← pow_mul, Nat.mul_comm k 3, pow_mul, show (2:ℕ)^3 = 8 from rfl] at hh

end PriceEntropy.Wall

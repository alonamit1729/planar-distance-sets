module
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Lifting kernels after univariate specialization

Eliminate one equation at a time. The exceptional parameter set is
uniform over the whole specialized kernel. The bound costs a factor
of two per equation and does not depend on the number of unknowns.
-/

public section
namespace Polynomial
open Finset

variable {K I J : Type*} [Field K] [Fintype I]

private theorem kernel_step (a v w : I → K[X]) (p q : K[X]) (c : K) :
    (∑ i, a i * (C c * (p * v i - q * w i))) =
      C c * (p * (∑ i, a i * v i) - q * (∑ i, a i * w i)) := by
  simp only [mul_sum, mul_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Outside a single finite set of parameters, every element of the kernel
of a specialized polynomial matrix lifts to a polynomial solution of the
original homogeneous system. The number of exceptions and the degrees of
the lifts are both at most `(2 ^ s.card - 1) * d`, even over a finite field.
The result bounds these quantities in additive form to include degree zero. -/
theorem exists_lift_kernel_of_eval (s : Finset J) (A : J → I → K[X]) (d : ℕ)
    (hA : ∀ j ∈ s, ∀ i, (A j i).natDegree ≤ d) :
    ∃ E : Finset K, E.card + d ≤ 2^s.card * d ∧
      ∀ t ∉ E, ∀ y : I → K, (∀ j ∈ s, (∑ i, (A j i).eval t * y i) = 0) →
        ∃ v : I → K[X], (∀ i, (v i).eval t = y i) ∧
          (∀ i, (v i).natDegree + d ≤ 2^s.card * d) ∧
          ∀ j ∈ s, (∑ i, A j i * v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, fun t _ y _ => ⟨fun i => C (y i), ?_, ?_, ?_⟩⟩ <;> simp
  | @insert j s hj ih =>
    obtain ⟨E,hE,lift⟩ := ih (fun l hl => hA l (mem_insert_of_mem hl))
    let n := 2 ^ s.card * d
    change E.card + d ≤ n at hE
    rw [card_insert_of_notMem hj, pow_succ, mul_right_comm, mul_two]
    let r : (I → K[X]) → K[X] := fun v => ∑ i, A j i * v i
    have bound (v : I → K[X]) (hv : ∀ i, (v i).natDegree + d ≤ n) :
        (r v).natDegree ≤ n := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
      rw [add_comm]
      exact (Nat.add_le_add_left (hA j (mem_insert_self j s) i) _).trans (hv i)
    by_cases h : ∃ w : I → K[X], (∀ i, (w i).natDegree + d ≤ n) ∧
        (∀ l ∈ s, (∑ i, A l i * w i) = 0) ∧ r w ≠ 0
    · obtain ⟨w,hw,hw0,hp⟩ := h
      have hpdeg := bound w hw
      refine ⟨E ∪ (r w).roots.toFinset, ?_, ?_⟩
      · have hc := ((r w).roots.toFinset_card_le.trans (card_roots' (r w))).trans hpdeg
        have := card_union_le E (r w).roots.toFinset
        change (E ∪ (r w).roots.toFinset).card + d ≤ n + n
        omega
      intro t ht y hy
      obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr ht)
      obtain ⟨v,hv,hvdeg,hv0⟩ := lift t h₁ y (fun l hl => hy l (mem_insert_of_mem hl))
      have hpt : (r w).eval t ≠ 0 :=
        fun e => h₂ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))
      have hqt : (r v).eval t = 0 := by
        simp only [r, eval_finsetSum, eval_mul, hv]
        exact hy j (mem_insert_self _ _)
      refine ⟨fun i => C ((r w).eval t)⁻¹ * (r w * v i - r v * w i), ?_, ?_, ?_⟩
      · intro i
        simp only [eval_mul, eval_C, eval_sub, hv, hqt, zero_mul, sub_zero]
        rw [← mul_assoc, inv_mul_cancel₀ hpt, one_mul]
      · intro i
        change _ + d ≤ n + n
        refine (Nat.add_le_add_right natDegree_mul_le d).trans ?_
        rw [natDegree_C, zero_add]
        refine (Nat.add_le_add_right (natDegree_sub_le _ _) d).trans ?_
        rw [← max_add_add_right]
        refine max_le ?_ ?_
        · refine (Nat.add_le_add_right natDegree_mul_le d).trans ?_
          rw [Nat.add_assoc]
          exact Nat.add_le_add hpdeg (hvdeg i)
        · refine (Nat.add_le_add_right natDegree_mul_le d).trans ?_
          rw [Nat.add_assoc]
          exact Nat.add_le_add (bound v hvdeg) (hw i)
      · intro l hl
        rw [kernel_step]
        rcases mem_insert.mp hl with rfl | hs
        · unfold r
          rw [mul_comm (∑ i, A l i * w i), sub_self, mul_zero]
        · rw [hv0 l hs, hw0 l hs, mul_zero, mul_zero, sub_self, mul_zero]
    · refine ⟨E, hE.trans (Nat.le_add_right _ _), ?_⟩
      intro t ht y hy
      obtain ⟨v,hv,hvdeg,hv0⟩ := lift t ht y (fun l hl => hy l (mem_insert_of_mem hl))
      refine ⟨v,hv,fun i => (hvdeg i).trans (Nat.le_add_right _ _), ?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl | hs
      · exact by_contra fun e => h ⟨v,hvdeg,hv0,e⟩
      exact hv0 l hs

end Polynomial

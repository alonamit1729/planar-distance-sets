module

public import Reusable.Algebra.WronskianRatio
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Push

/-! # Polynomial vectors with a stationary projective direction -/
public section
namespace Polynomial

/-- Away from at most three times the degree many parameters, the chosen
coordinate is nonzero. If the derivative of the polynomial vector is
parallel to the vector at any one such parameter, the whole vector is
identically a constant vector times the chosen coordinate. The exceptional
set uses just one nonzero Wronskian, independently of the number of entries. -/
theorem exists_exceptional_set_of_wronskian {K ι : Type*} [Field K] [CharZero K]
    (Q : K[X]) (P : ι → K[X]) {d : ℕ} (hq : Q ≠ 0)
    (hqdeg : Q.natDegree ≤ d) (hdeg : ∀ i, (P i).natDegree ≤ d) :
    ∃ (T : Finset K) (c : ι → K), T.card ≤ 3 * d ∧
      ∀ t ∉ T, Q.eval t ≠ 0 ∧
        ((∀ i, (wronskian Q (P i)).eval t = 0) → ∀ i, P i = C (c i) * Q) := by
  classical
  have card (p : K[X]) : p.roots.toFinset.card ≤ p.natDegree :=
    p.roots.toFinset_card_le.trans p.card_roots'
  by_cases hw : ∀ i, wronskian Q (P i) = 0
  · choose c hc using fun i => exists_eq_C_mul_of_wronskian_eq_zero hq (hw i)
    refine ⟨Q.roots.toFinset, c, (card Q).trans (by omega), fun t ht => ⟨?_, fun _ => hc⟩⟩
    exact fun he => ht (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr he))
  push Not at hw
  obtain ⟨i,hi⟩ := hw
  let W := wronskian Q (P i)
  refine ⟨Q.roots.toFinset ∪ W.roots.toFinset, fun _ => 0, ?_, ?_⟩
  · have hw' : W.natDegree < Q.natDegree + (P i).natDegree := natDegree_wronskian_lt_add hi
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (card Q) (card W)).trans
      (by have := hdeg i; omega))
  · intro t ht
    refine ⟨fun he => ht (Finset.mem_union_left _ ?_), fun h => False.elim (ht
        (Finset.mem_union_right _ ?_))⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr he)
    · exact Multiset.mem_toFinset.mpr ((mem_roots hi).mpr (h i))

end Polynomial

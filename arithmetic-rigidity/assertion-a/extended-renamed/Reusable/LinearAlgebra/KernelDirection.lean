module
public import Reusable.LinearAlgebra.PolynomialKernel
public import Reusable.Algebra.PolynomialDirection

/-! # Stationary projections of a polynomial kernel -/
public section
namespace Polynomial
open Finset

/-- A parameter-independent projective direction for a selected block of
coordinates. Outside the exceptional set, if the specialized kernel has
nonzero projection and all bounded polynomial solutions have stationary
projected direction, some solution at that parameter realizes the fixed
direction. No uniqueness is needed, or control of the remaining coordinates. -/
theorem exists_direction_of_stationary_kernel {K I J L : Type*}
    [Field K] [CharZero K] [Fintype I] (s : Finset J) (A : J → I → K[X]) (d : ℕ)
    (hA : ∀ j ∈ s, ∀ i, (A j i).natDegree ≤ d) (b : L → I) :
    let n := 2^s.card * d
    ∃ (E : Finset K) (c : L → K), E.card ≤ 4 * n ∧ ∀ t ∉ E,
      (∃ y : I → K, (∀ j ∈ s, (∑ i, (A j i).eval t * y i) = 0) ∧ ∃ l, y (b l) ≠ 0) →
      (∀ v : I → K[X], (∀ i, (v i).natDegree ≤ n) →
        (∀ j ∈ s, (∑ i, A j i * v i) = 0) →
        ∀ l m, (wronskian (v (b l)) (v (b m))).eval t = 0) →
      c ≠ 0 ∧ ∃ y : I → K, (∀ j ∈ s, (∑ i, (A j i).eval t * y i) = 0) ∧
        ∃ a : K, a ≠ 0 ∧ ∀ l, y (b l) = a * c l := by
  classical
  intro n
  obtain ⟨E,hE,lift⟩ := exists_lift_kernel_of_eval s A d hA
  have he : E.card ≤ n := (Nat.le_add_right _ _).trans hE
  by_cases h : ∃ v : I → K[X], (∀ i, (v i).natDegree ≤ n) ∧
      (∀ j ∈ s, (∑ i, A j i * v i) = 0) ∧ ∃ l, v (b l) ≠ 0
  · obtain ⟨v,hv,hs,l,hp⟩ := h
    obtain ⟨T,c,ht,hw⟩ := exists_exceptional_set_of_wronskian
      (v (b l)) (fun m => v (b m)) hp (hv _) (fun m => hv _)
    refine ⟨E ∪ T,c,?_,?_⟩
    · have := card_union_le E T
      omega
    intro t ht' _ hstat
    obtain ⟨ha,hc⟩ := hw t (fun hh => ht' (mem_union_right _ hh))
    have hv' := hc (hstat v hv hs l)
    refine ⟨?_, fun i => (v i).eval t, ?_, (v (b l)).eval t, ha, ?_⟩
    · intro hz
      have e := hv' l
      rw [hz, Pi.zero_apply, map_zero, zero_mul] at e
      exact hp e
    · intro j hj
      simpa only [eval_finsetSum, eval_mul, eval_zero] using
        congrArg (eval t) (hs j hj)
    · intro m
      simpa only [eval_mul, eval_C, mul_comm] using congrArg (eval t) (hv' m)
  · refine ⟨E,0,by omega,?_⟩
    intro t ht hy _
    obtain ⟨y,hs,l,hl⟩ := hy
    obtain ⟨v,hv,hdeg,hv0⟩ := lift t ht y hs
    exfalso
    refine h ⟨v, fun i => (Nat.le_add_right _ _).trans (hdeg i), hv0, l, ?_⟩
    intro e
    exact hl (by rw [← hv, e, eval_zero])

end Polynomial

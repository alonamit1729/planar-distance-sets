module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Descent by coordinate partial derivatives

In characteristic zero, a monomial of maximal total degree determines a useful
choice of partial derivative. Choosing such variables recursively gives one
sequence of partial derivatives converging to a nonzero constant in precisely
as many steps as the total degree.
-/

public section
namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- A coordinate derivative reduces the total degree by at least one,
with truncated subtraction for constant polynomials. -/
theorem totalDegree_pderiv_le' (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  refine Finset.sup_le fun m hm => ?_
  have h : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hd := le_totalDegree h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hd
  exact Nat.le_sub_one_of_lt hd

variable [NoZeroDivisors R] [CharZero R]

/-- In characteristic zero some partial derivative of any polynomial of
positive total degree is nonzero and drops the degree by exactly one. -/
theorem exists_pderiv_totalDegree_add_one {p : MvPolynomial σ R}
    (hd : 0 < p.totalDegree) :
    ∃ i, pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree + 1 = p.totalDegree := by
  classical
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun m => m.sum fun _ n => n)
  change p.totalDegree = m.sum fun _ n => n at he
  have hm₀ : m ≠ 0 := by rintro rfl; simp [he] at hd
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm₀
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
  have hmem : n ∈ (pderiv i p).support := by
    rw [mem_support_iff, coeff_pderiv, hn]
    refine mul_ne_zero (mem_support_iff.mp hm) ?_
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  refine ⟨i, support_nonempty.mp ⟨n,hmem⟩, le_antisymm ?_ ?_⟩
  · exact (Nat.add_le_add_right (totalDegree_pderiv_le' i p) 1).trans_eq (Nat.sub_add_cancel hd)
  rw [he, ← hn, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl]
  exact Nat.add_le_add_right (le_totalDegree hmem) 1

/-- A nonzero polynomial over a characteristic-zero domain admits a chain
of coordinate partial derivatives with maximal possible length. Every step
through the terminal, nonzero constant has the expected total degree. -/
theorem exists_pderiv_chain [Nonempty σ] {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ (G : ℕ → MvPolynomial σ R) (a : ℕ → σ),
      G 0 = p ∧ (∀ n, G (n + 1) = pderiv (a n) (G n)) ∧
      (∀ n, n ≤ p.totalDegree → G n ≠ 0 ∧ (G n).totalDegree + n = p.totalDegree) ∧
      ∃ c : R, G p.totalDegree = C c ∧ c ≠ 0 := by
  classical
  have step (q : MvPolynomial σ R) :
      ∃ i, 0 < q.totalDegree → pderiv i q ≠ 0 ∧
        (pderiv i q).totalDegree + 1 = q.totalDegree := by
    by_cases h : 0 < q.totalDegree
    · obtain ⟨i, hi⟩ := exists_pderiv_totalDegree_add_one h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary σ, fun hn => (h hn).elim⟩
  let G : ℕ → MvPolynomial σ R := Nat.rec p (fun _ q => pderiv (step q).choose q)
  have aux (n : ℕ) (hn : n ≤ p.totalDegree) :
      G n ≠ 0 ∧ (G n).totalDegree + n = p.totalDegree := by
    induction n with
    | zero => exact ⟨hp, rfl⟩
    | succ n ih =>
      obtain ⟨_, he⟩ := ih (Nat.le_of_succ_le hn)
      have hpos : 0 < (G n).totalDegree := by omega
      obtain ⟨hne, hdeg⟩ := (step (G n)).choose_spec hpos
      refine ⟨hne, ?_⟩
      change (pderiv (step (G n)).choose (G n)).totalDegree + (n + 1) = p.totalDegree
      omega
  refine ⟨G, fun n => (step (G n)).choose, rfl, fun _ => rfl, aux, (G p.totalDegree).coeff 0, ?_⟩
  obtain ⟨hne, hdeg⟩ := aux p.totalDegree le_rfl
  have hc := totalDegree_eq_zero_iff_eq_C.mp
    (show (G p.totalDegree).totalDegree = 0 by omega)
  refine ⟨hc, fun h => hne ?_⟩
  exact hc.trans (by rw [h, map_zero])

end MvPolynomial

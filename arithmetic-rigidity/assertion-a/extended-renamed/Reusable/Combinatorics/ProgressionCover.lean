module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

/-!
# Translating dilates of finite symmetric progressions

Reduce every integer coefficient by a multiple of its radius.
Only the choice of the multiples is counted. This works for zero
radii and does not assume uniqueness of the parametrization.
-/

public section
namespace Finset

private theorem reduce_interval {p n : ℕ} {c : ℤ} (h : |c| ≤ (p : ℤ) * n) :
    ∃ k ∈ Icc (-(p : ℤ)) (p : ℤ), ∃ e : ℤ, |e| ≤ n ∧ c = k * n + e := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  by_cases hn : n = 0
  · subst n
    simp only [Int.natCast_zero, mul_zero, neg_zero] at hl hu
    exact ⟨0,mem_Icc.mpr (by omega),0,by simp,by simp [show c = 0 by omega]⟩
  have hn' : (0 : ℤ) < n := by omega
  refine ⟨c / n,mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le hn').mpr ?_,
    Int.ediv_le_of_le_mul hn' hu⟩,c % n, ?_, ?_⟩
  · rwa [neg_mul]
  · rw [abs_of_nonneg (Int.emod_nonneg _ hn'.ne')]
    exact (Int.emod_lt_of_pos _ hn').le
  · rw [mul_comm,add_comm,Int.emod_add_mul_ediv]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A symmetric box of coordinate radii `p * N i` in the integer lattice
can be covered by at most `(2*p+1)^d` translates of the box of radii `N i`. -/
theorem exists_integer_box_cover (N : ι → ℕ) (p : ℕ) :
    ∃ C : Finset (ι → ℤ), C.card ≤ (2 * p + 1) ^ Fintype.card ι ∧
      ∀ c : ι → ℤ, (∀ i, |c i| ≤ (p : ℤ) * N i) →
        ∃ f ∈ C, ∃ e : ι → ℤ, (∀ i, |e i| ≤ N i) ∧ ∀ i, c i = f i + e i := by
  classical
  let B := Fintype.piFinset (fun _ : ι => Icc (-(p : ℤ)) (p : ℤ))
  let z (k : ι → ℤ) (i : ι) := k i * N i
  refine ⟨B.image z,card_image_le.trans_eq ?_,?_⟩
  · unfold B
    rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
    congr 1
    omega
  · intro c hc
    choose k hk e he hsum using fun i => reduce_interval (hc i)
    exact ⟨z k, mem_image_of_mem _ (Fintype.mem_piFinset.mpr hk),e,he,hsum⟩

/-- A sum of linear images of enlarged integer progressions is covered
by translates of the corresponding sum of the original progressions.
The same translation set works for every admissible coefficient array. -/
theorem exists_progression_sum_cover {R E V : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup V] [Module R V]
    (N : ι → ℕ) (β : ι → E) (A : κ → E →ₗ[R] V) (p : ℕ) :
    ∃ F : Finset V, F.card ≤ ((2 * p + 1) ^ Fintype.card ι) ^ Fintype.card κ ∧
      ∀ c : κ → ι → ℤ, (∀ j i, |c j i| ≤ (p : ℤ) * N i) →
        ∃ f ∈ F, ∃ e : κ → ι → ℤ, (∀ j i, |e j i| ≤ N i) ∧
          ∑ j, A j (∑ i, (c j i : R) • β i) =
            f + ∑ j, A j (∑ i, (e j i : R) • β i) := by
  classical
  obtain ⟨C,hC,h⟩ := exists_integer_box_cover N p
  let B := Fintype.piFinset (fun _ : κ => C)
  let v (c : κ → ι → ℤ) := ∑ j, A j (∑ i, (c j i : R) • β i)
  refine ⟨B.image v,card_image_le.trans ?_,?_⟩
  · unfold B
    rw [Fintype.card_piFinset,prod_const,card_univ]
    exact Nat.pow_le_pow_left hC _
  · intro c hc
    choose f hf e he hsum using fun j => h (c j) (hc j)
    refine ⟨v f,mem_image_of_mem _ (Fintype.mem_piFinset.mpr hf),e,he,?_⟩
    unfold v
    simp_rw [hsum,Int.cast_add,add_smul,sum_add_distrib,map_add,sum_add_distrib]

end Finset


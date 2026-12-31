module

public import Application.WallData
public import Application.OddPolynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import Reusable.Algebra.BisectProduct
import Mathlib.Data.Fintype.Card

/-! # Simultaneous bisections in dimension three

Group each three consecutive cuts. The resulting number of candidate
cells grows by a factor of eight per group, and the degree budget for
the next group grows by a factor of two. -/

public section
namespace PriceEntropy

open Finset MvPolynomial

private theorem cell_count_le (n : ℕ) :
    2 ^ n ≤ 4 * 8 ^ (n / 3) := by
  calc
    _ = 2 ^ (3 * (n / 3) + n % 3) := by rw [Nat.div_add_mod]
    _ = 2 ^ (n % 3) * 8 ^ (n / 3) := by
      rw [pow_add, pow_mul, Nat.mul_comm, show (2 : ℕ) ^ 3 = 8 by decide]
    _ ≤ _ := Nat.mul_le_mul_right _
      (show 2 ^ (n % 3) ≤ 2 ^ 2 from Nat.pow_le_pow_right (by decide) (by omega))

private theorem cut_degree_sum (k : ℕ) :
    (∑ i ∈ range (3 * k), 6 * 2 ^ (i / 3)) = 18 * (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      show (3 * k + 2) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega,
      show 3 * k / 3 = k by omega, pow_succ]
    have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega

/-- Polynomial partition into strict sign cells for a spatial sample.
A subset on which all the polynomial divisors have fixed strict signs
is contained in one final cell. The degree bound is independent of the
sample size and positions, and includes the case of a constant product. -/
theorem odd_partition_sign (P : Finset (ℂ × ℝ)) (k : ℕ) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 18 * (2 ^ k - 1) ∧
      ∀ A : Finset (ℂ × ℝ), A ⊆ P →
        (∀ G : MvPolynomial (Fin 3) ℝ, G ∣ F →
          (∀ p ∈ A, 0 < eval (Wall.coord p) G) ∨ (∀ p ∈ A, eval (Wall.coord p) G < 0)) →
        8 ^ k * A.card ≤ P.card := by
  have hsplit := fun (i : ℕ) (Q : Fin (2 ^ i) → Finset (ℂ × ℝ)) =>
    Real.bisect_poly (i / 3) (show Fintype.card (Fin (2 ^ i)) ≤ 4 * 8 ^ (i / 3) by
      rw [Fintype.card_fin]
      exact cell_count_le i) Q
  obtain ⟨F,hf,hd,hc⟩ := exists_product_partition_of_bisect Wall.coord
    (fun i => 6 * 2 ^ (i / 3)) hsplit P (3 * k)
  rw [cut_degree_sum] at hd
  rw [pow_mul] at hc
  exact ⟨F, hf, hd, hc⟩

end PriceEntropy

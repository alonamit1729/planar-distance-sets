module

public import Erdos89.GridError

@[expose] public section

/-!
# Common grid error bounds for the plane
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {C H T B N : ℝ}

def budget (n D : ℕ) (C H T B N : ℝ) :=
  n + N + sqrt (D * (256*C*n^3*Real.log H + B^2*5*(304*625^3*C*L n*n^3)/T))

structure Budget (P : Finset ℂ) (z : ℂ → ℂ) (H T R : ℝ) : Prop where
  unequal : ∀ s : ℝ, (((planeCells P z s).unequalPairs P H T).card:ℝ) ≤ R
  poor : ∀ (s : ℝ), ∀ U ⊆ P, 625*((planeCells U z s).rows.card:ℝ)*T ≤ H^2 →
    (((planeCells U z s).poor P T).card:ℝ) ≤ R

theorem Coordinate.to_budget {a : Coordinate P} (hl : Listed P a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (ht : 1 ≤ T) (hn : 0 < P.card) :
    Budget P a.val H T (budget P.card (distinctDistances P) C H T B N) := by
  have hv := Real.log_nonneg (show 1 ≤ H by linarith)
  have hh := log_scale_nonneg P.card
  constructor
  · intro s
    obtain ⟨E,he,h⟩ := Coordinate.cover (a:=a) (T:=0) s hl hC hc hH
      (Subset.rfl : P ⊆ P) (by rw [mul_zero]; exact sq_nonneg _)
    apply (h.unequal hC hc ht (by norm_num) hn Subset.rfl hH).trans
    unfold budget
    apply add_le_add (add_le_add le_rfl he)
    apply Real.sqrt_monotone
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add
    · exact le_of_eq (by ring)
    gcongr <;> norm_num
  intro s U hu hr
  obtain ⟨E,he,h⟩ := Coordinate.cover (a:=a) s hl hC hc hH hu hr
  apply (h.poor_le hC hc ht (by norm_num) hn hu).trans
  unfold budget
  apply add_le_add (add_le_add le_rfl he)
  apply Real.sqrt_monotone
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr
  norm_num

end Erdos89.Scale

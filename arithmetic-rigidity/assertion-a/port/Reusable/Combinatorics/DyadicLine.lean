module

public import Reusable.Combinatorics.PopularProgression
import Mathlib.Tactic.Positivity

/-!
# Long one-dimensional progressions
-/

public section
open scoped Pointwise
open Real
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- In an additive group, a sufficiently large set with small difference
constant admits a nonzero step whose first `2^b-1` multiples in both
directions lie in the doubled difference set. Distinctness of the
multiples follows separately in torsion-free groups. -/
theorem exists_line_of_small_difference (X : Finset G) {κ : ℝ} (b : ℕ) (hκ : 1 ≤ κ) (hb : 0 < b)
    (hk : ((X-X).card : ℝ) ≤ exp κ * X.card)
    (hn : 100000 * (b : ℝ)^3 * (κ + log (2*b))^2 < log X.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ n : ℤ, |n| < (2 : ℤ)^b → n • v ∈ (2 : ℕ) • (X-X) := by
  have hp : 0 < (X.card : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hn
    exact hn.not_ge (by positivity)
  obtain ⟨c,hc,hs⟩ := exists_color_signed_sum_of_small_difference X 1 b (card_pos.mp (Nat.cast_pos.mp hp)) hκ one_pos hb hk
  rw [Nat.cast_one,one_pow,mul_one,mul_one] at hc
  have hlt := (hc.trans_lt (exp_lt_exp.mpr hn))
  rw [exp_log hp] at hlt
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_image_lt (Nat.cast_lt.mp hlt)
  refine ⟨x-y,sub_ne_zero.mpr hne,fun n h => ?_⟩
  simpa only [Fin.sum_univ_one] using
    hs (fun _ => x) (fun _ => y) (fun _ => n) (fun _ => hx) (fun _ => hy)
      (fun _ => he) (fun _ => h)

end Finset

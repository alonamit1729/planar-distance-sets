/-
Estimate (12.2) of Price's manuscript (Hexagon 2612.03581v1) in an abelian group, with the projected
sum bounds of Section 11.5 that it uses.

"Every fixed sum and difference of copies of `πX`, `πY` has size at most `|πX|S^{O_C(1)}`,
allowing the exponent also to depend on the fixed number of summands. In the original group this
follows by covering and Plünnecke–Ruzsa as just used. For the projection, add to representatives a
largest fiber of `X`, of size at least `|X|/|πX|`, and apply the original bound with one more
summand. The same reasoning includes a set `sX` for any additive automorphism `s` satisfying
`|X − sX| ≤ S^{O_C(1)}|X|`, by covering it with translates of `X − X`." (Section 11.5)

"For any selection of coordinates denote by `π₋`, `π₊` the projections to their parent and child
depths. If `N` distinct children at zero parent occur in `π₊B`, then
`|π₊X|/|π₋X| ≥ N S^{−O_C(1)}`. (12.2) Indeed add those `N` children to a single representative
per parent in `π₊X` and apply the projected sum bound of §11.5. The same holds using `B + sB` in
place of `B` if `s` is a diagonal unit satisfying `|X − sX| ≤ S^{O_C(1)}|X|`." (Section 12.1)

THIS FILE (Claude). In an abelian group, with `|X − X| ≤ K|X|`:
* `cov_self`, `cov_add`, `cov_neg`, `cov_sub`: sets covered by `F + (mX − nX)` ("covering"):
  `X` is, and sums, negatives and differences of covered sets are;
* `card_le_of_cov`: **(5.2) for covered sets**: `U ⊆ F + (mX − nX)` gives `|U| ≤ |F|K^{m+n}|X|`;
* `card_image_le_of_cov`: **the projected sum bound**: if `U + X ⊆ F + (mX − nX)`, then
  `|πU| ≤ |F|K^{m+n}|πX|` for every additive map `π`;
* `card_parents_mul_children_le_of_cov`: **(12.2)**: if `X + Z + X ⊆ F + (mX − nX)`, the
  parents `|π₋π₊X|` times the children with parent zero in `π₊Z` are at most `|F|K^{m+n}|π₊X|`.
  With `Z = B ⊆ 2(X − X)` and with `Z = B + sB` the right side is `|π₊X|S^{O_C(1)}`.
-/
import ArithmeticRigidity.AssertionB.CosetProgressions
import ArithmeticRigidity.AssertionB.ReferenceMotion

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Covers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `X` is covered by itself: `X ⊆ {0} + (1 • X − 0 • X)`. -/
theorem cov_self (X : Finset G) : X ⊆ {0} + (1 • X - 0 • X) := by
  rw [one_nsmul, zero_nsmul]
  intro x hx
  exact mem_add.2 ⟨0, mem_singleton_self 0, x, mem_sub.2 ⟨x, hx, 0, mem_zero.2 rfl, sub_zero x⟩,
    zero_add x⟩

/-- Sums of covered sets are covered. -/
theorem cov_add {X U U' F F' : Finset G} {m n m' n' : ℕ} (h : U ⊆ F + (m • X - n • X))
    (h' : U' ⊆ F' + (m' • X - n' • X)) :
    U + U' ⊆ (F + F') + ((m + m') • X - (n + n') • X) := by
  calc U + U' ⊆ (F + (m • X - n • X)) + (F' + (m' • X - n' • X)) := add_subset_add h h'
    _ = (F + F') + ((m + m') • X - (n + n') • X) := by
      rw [add_nsmul, add_nsmul, add_add_add_comm, sub_add_sub_comm]

/-- Negatives of covered sets are covered. -/
theorem cov_neg {X U F : Finset G} {m n : ℕ} (h : U ⊆ F + (m • X - n • X)) :
    -U ⊆ -F + (n • X - m • X) := by
  calc -U ⊆ -(F + (m • X - n • X)) := neg_subset_neg h
    _ = -F + (n • X - m • X) := by rw [neg_add, neg_sub]

/-- Differences of covered sets are covered. -/
theorem cov_sub {X U U' F F' : Finset G} {m n m' n' : ℕ} (h : U ⊆ F + (m • X - n • X))
    (h' : U' ⊆ F' + (m' • X - n' • X)) :
    U - U' ⊆ (F - F') + ((m + n') • X - (n + m') • X) := by
  rw [sub_eq_add_neg, sub_eq_add_neg F]
  exact cov_add h (cov_neg h')

/-- **Sizes of covered sets** ((5.2)): if `U ⊆ F + (mX − nX)` and `|X − X| ≤ K|X|`, then
`|U| ≤ |F| K^{m+n}|X|`. -/
theorem card_le_of_cov {X U F : Finset G} (hX : X.Nonempty) {K : ℝ}
    (hK : (#(X - X) : ℝ) ≤ K * #X) {m n : ℕ} (h : U ⊆ F + (m • X - n • X)) :
    (#U : ℝ) ≤ #F * (K ^ (m + n) * #X) := by
  have h1 : #U ≤ #F * #(m • X - n • X) := (card_le_card h).trans card_add_le
  have h2 := card_nsmul_sub_nsmul_le_pow hX hK m n
  calc (#U : ℝ) ≤ #F * #(m • X - n • X) := by exact_mod_cast h1
    _ ≤ #F * (K ^ (m + n) * #X) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- **Projected sizes of covered sets** (Section 11.5: "For the projection, add to
representatives a largest fiber of `X`, of size at least `|X|/|πX|`, and apply the original bound
with one more summand"): if `U + X ⊆ F + (mX − nX)`, then `|πU| ≤ |F| K^{m+n}|πX|`. -/
theorem card_image_le_of_cov {H : Type*} [AddCommGroup H] [DecidableEq H] (π : G →+ H)
    {X U F : Finset G} (hX : X.Nonempty) {K : ℝ} (hK : (#(X - X) : ℝ) ≤ K * #X) {m n : ℕ}
    (h : U + X ⊆ F + (m • X - n • X)) :
    (#(U.image π) : ℝ) ≤ #F * K ^ (m + n) * #(X.image π) := by
  have h1 : #(U.image π) * #X ≤ #(X.image π) * #(U + X) := card_image_mul_card_le π U hX
  have h2 := card_le_of_cov hX hK h
  have hX0 : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have h3 : (#(U.image π) : ℝ) * #X ≤ #(X.image π) * (#F * (K ^ (m + n) * #X)) := by
    calc (#(U.image π) : ℝ) * #X ≤ #(X.image π) * #(U + X) := by exact_mod_cast h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h4 : (#(U.image π) : ℝ) * #X ≤ (#F * K ^ (m + n) * #(X.image π)) * #X := by
    calc _ ≤ _ := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 hX0

/-- **(12.2)** (Section 12.1: "Indeed add those `N` children to a single representative per parent
in `π₊X` and apply the projected sum bound of §11.5"): if `N` children with parent zero occur in
`π₊Z` and `X + Z + X ⊆ F + (mX − nX)`, then `|π₋X| N ≤ |F| K^{m+n} |π₊X|`. -/
theorem card_parents_mul_children_le_of_cov {H H' : Type*} [AddCommGroup H] [DecidableEq H]
    [AddCommGroup H'] [DecidableEq H'] (πc : G →+ H) (πp : H →+ H') {X Z F : Finset G}
    (hX : X.Nonempty) {K : ℝ} (hK : (#(X - X) : ℝ) ≤ K * #X) {m n : ℕ}
    (h : X + Z + X ⊆ F + (m • X - n • X)) :
    (#((X.image πc).image πp) : ℝ) * #((Z.image πc).filter fun c => πp c = 0) ≤
      #F * K ^ (m + n) * #(X.image πc) := by
  have h1 := card_parents_mul_children_le πc πp X Z
  have h2 := card_image_le_of_cov πc hX hK h
  calc (#((X.image πc).image πp) : ℝ) * #((Z.image πc).filter fun c => πp c = 0)
      ≤ #((X + Z).image πc) := by exact_mod_cast h1
    _ ≤ _ := h2

end Covers

end ArithmeticRigidity.AssertionB

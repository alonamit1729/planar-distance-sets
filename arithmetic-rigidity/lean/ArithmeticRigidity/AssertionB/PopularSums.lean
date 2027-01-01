/-
Section 11.4 of Price's manuscript (Hexagon 2612.03581v1): the additive combinatorics of the
popular sums, in any abelian group.

"Call a sum `s ∈ X′ + Y′` popular if it has at least `rS^{−100D}` representations there. [...] By
(11.5) on both sides and Cauchy–Schwarz on this set of pairs, the count of comparisons here is at
most `k_g² S^{−77D/2+8D}`. [...] There are at most `rS^{112D}` popular sums. Any two retained labels
on one side have at least `rS^{−O_C(1)}` common partner labels giving popular sums, by the
population bounds. Each partner gives a distinct representation of their difference by a
difference of popular sums. Hence `|X − X|, |Y − Y| ≤ rS^{O_C(1)}`. For `x ∈ X`, `y ∈ Y`, at least
`r²S^{−O_C(1)}` pairs of labels `x′, y′` give all three sums `x + y′, x′ + y′, x′ + y` popular.
[...] These give distinct representations of `x + y` as the first sum minus the second plus the
third. Hence `|X + Y| ≤ rS^{O_C(1)}`. Cover `Y` by `S^{O_C(1)}` translates of `X − X`, by (5.1),
and use (5.2) to bound `|X − Y|`." (Section 11.4)

THIS FILE (Claude) proves these steps in any abelian group, with every power of `S` an explicit
constant. Ruzsa's covering lemma (5.1) and the Plünnecke–Ruzsa inequality (5.2) are Mathlib's.
* `card_mul_le_of_fibers`: double counting: if every element of `D` has at least `m`
  representations in `T`, then `|D| m ≤ |T|` (the number of popular sums, and the next 2 items).
* `card_sub_mul_le_of_partners`: `|X − X| m ≤ |Π|²` if any two elements of `X` have at least `m`
  common partners whose sums with both lie in `Π`.
* `card_add_mul_le_of_triples`: `|X + Y| m ≤ |Π|³` if every `x + y` has at least `m` pairs
  `x′, y′` with `x + y′, x′ + y′, x′ + y ∈ Π`.
* `card_nsmul_sub_nsmul_le_pow`: (5.2): `|mX − nX| ≤ K^{m+n}|X|` if `|X − X| ≤ K|X|`.
* `exists_cover_of_card_sub_le`: (5.1): if `|X − Z| ≤ K|X|`, then `Z` lies in at most `K`
  translates of `X − X`.
* `card_add_le_of_subset_add`: sums with a covered set.
* `card_sub_le_of_add`: **`|X − Y| ≤ K⁴|X|`** if `|X + Y| ≤ K|X|` and `|X − X| ≤ K|X|`.
* `sq_sum_le_card_support_mul`, `sq_sum_pairs_le`: the 2 uses of Cauchy–Schwarz (the number of
  label pairs from (11.5), and the count of the comparisons at unpopular sums).
-/
import ArithmeticRigidity.Defs

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-- **Double counting of representations**: if every element of `D` is the value of `f` at at
least `m` elements of `T`, then `|D| m ≤ |T|`. -/
theorem card_mul_le_of_fibers {τ γ : Type*} [DecidableEq γ] (T : Finset τ) (f : τ → γ)
    (D : Finset γ) {m : ℕ} (h : ∀ d ∈ D, m ≤ #(T.filter fun t => f t = d)) : #D * m ≤ #T := by
  calc #D * m = ∑ _d ∈ D, m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ D, #(T.filter fun t => f t = d) := sum_le_sum h
    _ = #(T.filter fun t => f t ∈ D) := sum_card_fiberwise_eq_card_filter T D f
    _ ≤ #T := card_filter_le _ _

section Groups

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **`|X − X|` from popular sums** (Section 11.4): if any two elements of `X` have at least `m`
common partners `y ∈ Y` with both sums in `Π`, then `|X − X| m ≤ |Π|²`: each partner gives a
distinct representation of the difference by a difference of elements of `Π`. -/
theorem card_sub_mul_le_of_partners (X Y P : Finset G) {m : ℕ}
    (h : ∀ x₁ ∈ X, ∀ x₂ ∈ X, m ≤ #(Y.filter fun y => x₁ + y ∈ P ∧ x₂ + y ∈ P)) :
    #(X - X) * m ≤ #P ^ 2 := by
  rw [sq, ← card_product]
  refine card_mul_le_of_fibers (P ×ˢ P) (fun q => q.1 - q.2) (X - X) fun d hd => ?_
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_sub.1 hd
  refine (h x₁ hx₁ x₂ hx₂).trans (card_le_card_of_injOn (fun y => (x₁ + y, x₂ + y)) ?_ ?_)
  · intro y hy
    have hy' := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_product.2 ⟨hy'.2.1, hy'.2.2⟩, ?_⟩
    simp only
    abel
  · intro y₁ _ y₂ _ hy
    simp only [Prod.mk.injEq] at hy
    exact add_left_cancel hy.1

/-- **`|X + Y|` from popular sums** (Section 11.4): if for all `x ∈ X`, `y ∈ Y` at least `m`
pairs `(x′, y′) ∈ X′ × Y′` have `x + y′`, `x′ + y′` and `x′ + y` in `Π`, then `|X + Y| m ≤ |Π|³`:
each pair gives a distinct representation `x + y = (x + y′) − (x′ + y′) + (x′ + y)`. -/
theorem card_add_mul_le_of_triples (X Y X' Y' P : Finset G) {m : ℕ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, m ≤ #((X' ×ˢ Y').filter fun q =>
      x + q.2 ∈ P ∧ q.1 + q.2 ∈ P ∧ q.1 + y ∈ P)) :
    #(X + Y) * m ≤ #P ^ 3 := by
  have h3 : #P ^ 3 = #(P ×ˢ P ×ˢ P) := by rw [card_product, card_product]; ring
  rw [h3]
  refine card_mul_le_of_fibers (P ×ˢ P ×ˢ P) (fun q => q.1 - q.2.1 + q.2.2) (X + Y)
    fun s hs => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  refine (h x hx y hy).trans
    (card_le_card_of_injOn (fun q => (x + q.2, q.1 + q.2, q.1 + y)) ?_ ?_)
  · intro q hq
    have hq' := mem_filter.1 hq
    refine mem_filter.2 ⟨mem_product.2 ⟨hq'.2.1, mem_product.2 ⟨hq'.2.2.1, hq'.2.2.2⟩⟩, ?_⟩
    simp only
    abel
  · intro q₁ _ q₂ _ hq
    simp only [Prod.mk.injEq] at hq
    exact Prod.ext (add_right_cancel hq.2.2) (add_left_cancel hq.1)

/-- **(5.2)**, the Plünnecke–Ruzsa inequality (Mathlib's): if `|X − X| ≤ K|X|`, then
`|mX − nX| ≤ K^{m+n}|X|`. -/
theorem card_nsmul_sub_nsmul_le_pow {X : Finset G} (hX : X.Nonempty) {K : ℝ}
    (hK : (#(X - X) : ℝ) ≤ K * #X) (m n : ℕ) :
    (#(m • X - n • X) : ℝ) ≤ K ^ (m + n) * #X := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X m n
  have h' : (#(m • X - n • X) : ℝ) ≤ ((#(X - X) : ℝ) / #X) ^ (m + n) * #X := by
    have := NNRat.cast_le (K := ℝ) |>.2 h
    simpa using this
  have hX0 : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have hratio : (#(X - X) : ℝ) / #X ≤ K := by rwa [div_le_iff₀ hX0]
  calc (#(m • X - n • X) : ℝ) ≤ ((#(X - X) : ℝ) / #X) ^ (m + n) * #X := h'
    _ ≤ K ^ (m + n) * #X := by gcongr

/-- **(5.1)**, Ruzsa's covering lemma (Mathlib's): if `|X − Z| ≤ K|X|`, then `Z` lies in at most
`K` translates of `X − X`. -/
theorem exists_cover_of_card_sub_le {X Z : Finset G} (hX : X.Nonempty) {K : ℝ}
    (hK : (#(X - Z) : ℝ) ≤ K * #X) : ∃ F : Finset G, (#F : ℝ) ≤ K ∧ Z ⊆ F + (X - X) := by
  have h1 : (#(-Z + X) : ℝ) ≤ K * #X := by rwa [add_comm, ← sub_eq_add_neg]
  obtain ⟨F, -, hF, hcov⟩ := ruzsa_covering_add hX h1
  refine ⟨-F, by rwa [card_neg], fun z hz => ?_⟩
  have hz' : -z ∈ F + (X - X) := hcov (neg_mem_neg hz)
  obtain ⟨f, hf, u, hu, hfu⟩ := mem_add.1 hz'
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hu
  refine mem_add.2 ⟨-f, neg_mem_neg hf, b - a, sub_mem_sub hb ha, ?_⟩
  have : z = -(f + (a - b)) := by rw [hfu, neg_neg]
  rw [this]
  abel

/-- Sums with a covered set: if `Z ⊆ F + B`, then `|A + Z| ≤ |F| |A + B|`. -/
theorem card_add_le_of_subset_add {A Z F B : Finset G} (h : Z ⊆ F + B) :
    #(A + Z) ≤ #F * #(A + B) := by
  calc #(A + Z) ≤ #(A + (F + B)) := card_le_card (add_subset_add_left h)
    _ = #(F + (A + B)) := by rw [add_left_comm]
    _ ≤ #F * #(A + B) := card_add_le

/-- **`|X − Y|`** (Section 11.4, by (5.1) and (5.2)): if `|X + Y| ≤ K|X|` and `|X − X| ≤ K|X|`,
then `|X − Y| ≤ K⁴|X|`: `Y` lies in at most `K` translates of `X − X`, and
`|X + X − X| ≤ K³|X|`. -/
theorem card_sub_le_of_add {X Y : Finset G} (hX : X.Nonempty) {K : ℝ}
    (hXY : (#(X + Y) : ℝ) ≤ K * #X) (hXX : (#(X - X) : ℝ) ≤ K * #X) :
    (#(X - Y) : ℝ) ≤ K ^ 4 * #X := by
  have hX0 : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have hK0 : 0 ≤ K := by
    by_contra hK
    push Not at hK
    have : K * #X < 0 := mul_neg_of_neg_of_pos hK hX0
    linarith [(Nat.cast_nonneg (#(X - X)) : (0 : ℝ) ≤ #(X - X))]
  obtain ⟨F, hF, hcov⟩ := exists_cover_of_card_sub_le (Z := -Y) hX (by rwa [sub_neg_eq_add])
  have h1 : #(X - Y) ≤ #F * #(X + (X - X)) := by
    rw [sub_eq_add_neg]
    exact card_add_le_of_subset_add hcov
  have h2 : (#(X + (X - X)) : ℝ) ≤ K ^ 3 * #X := by
    have : X + (X - X) = 2 • X - 1 • X := by rw [two_nsmul, one_nsmul, add_sub_assoc]
    rw [this]
    exact card_nsmul_sub_nsmul_le_pow hX hXX 2 1
  calc (#(X - Y) : ℝ) ≤ #F * #(X + (X - X)) := by exact_mod_cast h1
    _ ≤ K * (K ^ 3 * #X) := mul_le_mul hF h2 (Nat.cast_nonneg _) hK0
    _ = K ^ 4 * #X := by ring

end Groups

/-- **Cauchy–Schwarz on the support** (the number of label pairs from (11.5)):
`(∑ v)² ≤ |{v ≠ 0}| ∑ v²`. -/
theorem sq_sum_le_card_support_mul {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ s, v i) ^ 2 ≤ #(s.filter fun i => v i ≠ 0) * ∑ i ∈ s, v i ^ 2 := by
  rw [← sum_filter_ne_zero]
  calc (∑ i ∈ s.filter (fun i => v i ≠ 0), v i) ^ 2
      ≤ #(s.filter fun i => v i ≠ 0) * ∑ i ∈ s.filter (fun i => v i ≠ 0), v i ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ #(s.filter fun i => v i ≠ 0) * ∑ i ∈ s, v i ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _

/-- **Cauchy–Schwarz on a set of pairs** (the comparisons at unpopular sums, Section 11.4): for a
set `Q ⊆ s × t`, `(∑_{(i,j) ∈ Q} v_i w_j)² ≤ |Q| (∑_s v²)(∑_t w²)`. -/
theorem sq_sum_pairs_le {ι κ : Type*} {s : Finset ι} {t : Finset κ} {Q : Finset (ι × κ)}
    (hQ : Q ⊆ s ×ˢ t) (v : ι → ℝ) (w : κ → ℝ) :
    (∑ q ∈ Q, v q.1 * w q.2) ^ 2 ≤ #Q * ((∑ i ∈ s, v i ^ 2) * ∑ j ∈ t, w j ^ 2) := by
  calc (∑ q ∈ Q, v q.1 * w q.2) ^ 2 ≤ #Q * ∑ q ∈ Q, (v q.1 * w q.2) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ #Q * ∑ q ∈ s ×ˢ t, (v q.1 * w q.2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg hQ fun q _ _ => sq_nonneg _
    _ = #Q * ((∑ i ∈ s, v i ^ 2) * ∑ j ∈ t, w j ^ 2) := by
        rw [sum_product, sum_mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring

end ArithmeticRigidity.AssertionB

/-
Tao's noncommutative Balog–Szemerédi–Gowers theorem as a named hypothesis, and the facts about
approximate groups that Section 14 of Price's manuscript (Hexagon 2612.03581v1) uses.

Section 14.2: "Use Tao's noncommutative Balog–Szemerédi–Gowers theorem [16, Theorem 5.4] with
`S_j^{−1}`, `S_j` and the pairs just selected. We obtain a finite symmetric set `H ⊂ G` containing
the identity, an element `x₀ ∈ G`, and `B ⊂ x₀H ∩ S_j` satisfying
  `|B| ≥ rP^{δ−o(1)},   |H^k| ≤ |B|P^{o(1)}   (k ≥ 1 fixed).`                           (14.5)
We also use that `H^k` is covered by `P^{o(1)}` left translates of `H` for each fixed `k`, from
the approximate group conclusion. The polynomial losses there suffice, since the proportion of
pairs is at least `P^{−o(1)}` and the set of their products has size at most `|S_j|P^{o(1)}`. For
the translate we use `S_j = S_j^{−1}`, by reality of the correlation."
(The text extraction of the manuscript prints `S_j^{−1}` as `Sj−1`.)

[16] T. Tao, Product set estimates for non-commutative groups, Combinatorica 28 (2008), 547–594,
arXiv:math/0601431. Theorem 5.4: "Let `K ≥ 1`, and let `A, B` be multiplicative sets. Then the
following four statements are equivalent, in the sense that if one of them holds for one choice of
implied constant in the `O()` and `≲` notation, then the other statements hold for a different
choice of implied constant in the `O()` and `≲` notation: ...
 (ii) There exists an open subset `E ⊂ A×B` of measure `µ⊗µ(E) ≳ K^{O(1)}µ(A)µ(B)` such that
      `µ({a·b : (a, b) ∈ E}) ≲ K^{O(1)}µ(A)^{1/2}µ(B)^{1/2}`. ...
 (iv) There exists a `O(K^{O(1)})`-approximate group `H` of size
      `µ(H) ∼ K^{O(1)}µ(A)^{1/2}µ(B)^{1/2}`, and elements `x, y ∈ G` such that
      `µ(A ∩ (x·H)) ∼ K^{O(1)}µ(A)` and `µ(B ∩ (H·y)) ∼ K^{O(1)}µ(B)`."
Definition 3.8: "A multiplicative set `H` is said to be a `K`-approximate group if it is symmetric
(so `H^{−1} = H`) and there exists a finite symmetric set `X ⊂ H²` of cardinality at most `K` such
that `H·H ⊆ X·H`." For a discrete group with counting measure the multiplicative sets are the
finite nonempty sets (Example 2.3); `X ≲ Y` means `X ≤ CY` for an absolute constant `C`, and a
lower bound `≳ K^{O(1)}` is a bound below by `K^{−C}/C`.

THIS FILE (Claude):
* `TaoBSGBound C`, `TaoBSG`: (ii) ⟹ (iv) of Theorem 5.4 for finite nonempty sets in a group,
  with the implied constants of (ii) equal to `1` (`|A||B| ≤ K|E|` and
  `|{ab : (a, b) ∈ E}| ≤ K(|A||B|)^{1/2}`) and the losses of (iv) written `C K^C`. Only part of
  (iv) is kept: `H` nonempty and symmetric, `H·H ⊆ Y·H` with `|Y| ≤ CK^C`,
  `|H| ≤ CK^C(|A||B|)^{1/2}` and `|A| ≤ CK^C|A ∩ xH|`. **A named hypothesis**: this is Tao's
  published theorem; it is not proved in this library.
* `approx_insert_one`: adjoining the identity keeps these properties (with `Y ∪ {1}`); this gives
  the set "containing the identity" of §14.2.
* `pow_subset_of_sq`, `card_pow_le_of_sq`: `H^n ⊆ Y^{n−1}H` and `|H^n| ≤ |Y|^{n−1}|H|`, the
  covering of `H^k` by few left translates of `H` and the bound on `|H^k|` in (14.5).
-/
import ArithmeticRigidity.Defs

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-- **Tao's theorem** ((ii) ⟹ (iv) of [Tao, Theorem 5.4], discrete case) with the constant `C`:
for `K ≥ 1`, finite nonempty `A, B` in a group and `E ⊆ A × B` with `|A||B| ≤ K|E|` and
`|{ab : (a, b) ∈ E}| ≤ K(|A||B|)^{1/2}`, there are a nonempty symmetric `H`, a set `Y` with
`H H ⊆ Y H`, `|Y| ≤ CK^C`, `|H| ≤ CK^C(|A||B|)^{1/2}`, and `x` with `|A| ≤ CK^C|A ∩ xH|`. -/
def TaoBSGBound (C : ℝ) : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)) (K : ℝ),
    1 ≤ K → A.Nonempty → B.Nonempty → E ⊆ A ×ˢ B → (#A : ℝ) * #B ≤ K * #E →
    (#(E.image fun e => e.1 * e.2) : ℝ) ≤ K * Real.sqrt (#A * #B) →
    ∃ (H Y : Finset G) (x : G), H.Nonempty ∧ H⁻¹ = H ∧ H * H ⊆ Y * H ∧
      (#Y : ℝ) ≤ C * K ^ C ∧ (#H : ℝ) ≤ C * K ^ C * Real.sqrt (#A * #B) ∧
      (#A : ℝ) ≤ C * K ^ C * #(A ∩ x • H)

/-- **Tao's noncommutative Balog–Szemerédi–Gowers theorem**: some constant works. A named
hypothesis. -/
def TaoBSG : Prop := ∃ C, TaoBSGBound C

section Approx

variable {G : Type*} [Group G] [DecidableEq G]

/-- Adjoining the identity to a symmetric `H` with `H H ⊆ Y H`. -/
theorem approx_insert_one {H Y : Finset G} (hinv : H⁻¹ = H) (hHY : H * H ⊆ Y * H) :
    (insert 1 H)⁻¹ = insert 1 H ∧ insert 1 H * insert 1 H ⊆ insert 1 Y * insert 1 H := by
  refine ⟨?_, ?_⟩
  · rw [Finset.inv_insert, inv_one, hinv]
  · intro z hz
    rw [Finset.mem_mul] at hz ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · exact ⟨1, Finset.mem_insert_self _ _, b, by rw [Finset.mem_insert]; exact hb, rfl⟩
    rcases hb with rfl | hb
    · exact ⟨1, Finset.mem_insert_self _ _, a, Finset.mem_insert_of_mem ha,
        by rw [one_mul, mul_one]⟩
    obtain ⟨y, hy, c, hc, hyc⟩ := Finset.mem_mul.1 (hHY (Finset.mul_mem_mul ha hb))
    exact ⟨y, Finset.mem_insert_of_mem hy, c, Finset.mem_insert_of_mem hc, hyc⟩

/-- `H^n ⊆ Y^{n−1} H` when `H H ⊆ Y H`: `H^n` is covered by `|Y|^{n−1}` left translates of
`H`. -/
theorem pow_subset_of_sq {H Y : Finset G} (hHY : H * H ⊆ Y * H) {n : ℕ} (hn : n ≠ 0) :
    H ^ n ⊆ Y ^ (n - 1) * H :=
  Finset.pow_subset_pow_mul_of_sq_subset_mul (by rwa [pow_two]) hn

/-- `|H^n| ≤ |Y|^{n−1}|H|` when `H H ⊆ Y H`. -/
theorem card_pow_le_of_sq {H Y : Finset G} (hHY : H * H ⊆ Y * H) {n : ℕ} (hn : n ≠ 0) :
    #(H ^ n) ≤ #Y ^ (n - 1) * #H :=
  (Finset.card_le_card (pow_subset_of_sq hHY hn)).trans
    (Finset.card_mul_le.trans (Nat.mul_le_mul_right _ Finset.card_pow_le))

end Approx

end ArithmeticRigidity.AssertionB

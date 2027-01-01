/-
Section 11.4 of Price's manuscript (Hexagon 2612.03581v1): the additive label sets of one
rectangle, from the popular sums.

"The unpopular segments are a disjoint union of at most `exp(O_b(H) + O_C(w))` label rectangles.
Comparing them with themselves and using the rectangle bound shows their area is `< S^{−0.02}`.
Apart from rectangles of total area `O(S^{−0.015})`, at most a fraction `S^{−0.005}` in each are
unpopular. Delete points with unpopular sums to at least `1/10` of the opposite side. This retains
`1 − o(1)` of each side and whole labels. Write `X`, `Y` for the retained labels.
There are at most `rS^{112D}` popular sums. Any two retained labels on one side have at least
`rS^{−O_C(1)}` common partner labels giving popular sums, by the population bounds. Each partner
gives a distinct representation of their difference by a difference of popular sums. Hence
`|X − X|, |Y − Y| ≤ rS^{O_C(1)}`. For `x ∈ X`, `y ∈ Y`, at least `r²S^{−O_C(1)}` pairs of labels
`x′, y′` give all three sums `x + y′, x′ + y′, x′ + y` popular. Indeed for independent points on
the two sides before deletion, each of the three failures has probability `≤ 1/10`, and we use
the upper bounds on label masses. These give distinct representations of `x + y` as the first sum
minus the second plus the third. Hence `|X + Y| ≤ rS^{O_C(1)}`. Cover `Y` by `S^{O_C(1)}`
translates of `X − X`, by (5.1), and use (5.2) to bound `|X − Y|`. Since `|X|` is within
`S^{O_C(1)}` of `r`, this proves (11.1) with `r_ρ = |X|` as asserted." (Section 11.4)

THIS FILE (Claude). One rectangle `A⁰ × B⁰` (the sides of (11.2) at the joint depth), labels `ℓ`
in an abelian group, populations within the factor `T⁴` of `v`, at most `n` points per side; a
sum is popular when it has at least `m₀ = n/(T⁹⁹v)` representations (`repCount`, as in
`UnpopularSums.lean`), and `Pop` is the set of popular sums.
* `unpopSegs`: the segments of `A⁰ × B⁰` with an unpopular label sum; `keepFst`, `keepSnd`: the
  points with unpopular sums to fewer than a tenth of the opposite side (whole labels,
  `filter_keepFst_label`, `filter_keepSnd_label`).
* `card_markov_ge`: if at most `ε|A⁰||B⁰|` segments are unpopular, the kept points are at least
  `1 − 10ε` of each side.
* `card_popSums_mul_le`: `|Pop| m₀ ≤ |X⁰||Y⁰|`.
* `card_sub_kept_le`: common popular partners, `|X − X| (4/5)|B⁰| ≤ T⁴v |Pop|²`.
* `card_add_kept_le`: popular triples, `|X + Y| (4/5 − ε)|A⁰||B⁰| ≤ (T⁴v)² |Pop|³`.
* `sub_arith`, `add_arith`: the arithmetic, `|X − X| ≤ (5/2)T²²²|X|` and `|X + Y| ≤ 3T³³³|X|`.
* `AddExtraction`: the conclusions of (11.1) on one rectangle; `addExtraction_keep`: they hold for
  the kept points, with `δ = 10ε` when `ε ≤ 1/20`, and `|X − X|`, `|Y − Y|`, `|X + Y|`, `|X − Y|`
  at most `81T¹³³²` times `|X|` (`|Y|` for `Y − Y`); `|X − Y|` by `card_sub_le_of_add` (5.2).
  `AddExtraction.enlarge`: the same conclusions relative to larger sides.
-/
import ArithmeticRigidity.AssertionB.UnpopularSums

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Extraction

variable {α Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]

/-- The segments of `A × B` whose label sum has fewer than `m₀` representations. -/
noncomputable def unpopSegs (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) : Finset (α × α) :=
  (A ×ˢ B).filter fun p => (repCount (A.image ℓ) (B.image ℓ) (ℓ p.1 + ℓ p.2) : ℝ) < m₀

/-- The points of `A` with unpopular sums to fewer than a tenth of `B`. -/
noncomputable def keepFst (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) : Finset α :=
  A.filter fun x =>
    10 * #(B.filter fun y => (repCount (A.image ℓ) (B.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀) < #B

/-- The points of `B` with unpopular sums to fewer than a tenth of `A`. -/
noncomputable def keepSnd (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) : Finset α :=
  B.filter fun y =>
    10 * #(A.filter fun x => (repCount (A.image ℓ) (B.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀) < #A

/-- The popular sums: those with at least `m₀` representations. -/
noncomputable def popSums (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) : Finset Λ :=
  (A.image ℓ + B.image ℓ).filter fun s => m₀ ≤ (repCount (A.image ℓ) (B.image ℓ) s : ℝ)

theorem notMem_popSums_iff {A B : Finset α} {ℓ : α → Λ} {m₀ : ℝ} {x y : α} (hx : x ∈ A)
    (hy : y ∈ B) :
    ℓ x + ℓ y ∉ popSums A B ℓ m₀ ↔
      (repCount (A.image ℓ) (B.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀ := by
  rw [popSums, mem_filter, not_and, not_le]
  exact ⟨fun h => h (add_mem_add (mem_image_of_mem ℓ hx) (mem_image_of_mem ℓ hy)), fun h _ => h⟩

/-- The unpopular segments counted from the first side. -/
theorem card_unpopSegs_eq_sum_fst (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) :
    #(unpopSegs A B ℓ m₀) =
      ∑ x ∈ A, #(B.filter fun y => (repCount (A.image ℓ) (B.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀) := by
  rw [unpopSegs, card_filter, sum_product]
  simp only [card_filter]

/-- The unpopular segments counted from the second side. -/
theorem card_unpopSegs_eq_sum_snd (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) :
    #(unpopSegs A B ℓ m₀) =
      ∑ y ∈ B, #(A.filter fun x => (repCount (A.image ℓ) (B.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀) := by
  rw [unpopSegs, card_filter, sum_product_right]
  simp only [card_filter]

/-- **Markov**: if `∑_{x ∈ s} f(x) ≤ ε|s|N` with `N > 0`, the points with `10 f(x) < N` number
at least `(1 − 10ε)|s|`. -/
theorem card_markov_ge (s : Finset α) (f : α → ℕ) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (h : (∑ x ∈ s, (f x : ℝ)) ≤ ε * #s * N) :
    (1 - 10 * ε) * #s ≤ #(s.filter fun x => 10 * f x < N) := by
  have hsplit := card_filter_add_card_filter_not (s := s) (fun x => 10 * f x < N)
  have hbad : (#(s.filter fun x => ¬ 10 * f x < N) : ℝ) * N ≤ 10 * ∑ x ∈ s, (f x : ℝ) := by
    calc (#(s.filter fun x => ¬ 10 * f x < N) : ℝ) * N
        = ∑ _x ∈ s.filter fun x => ¬ 10 * f x < N, (N : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s.filter fun x => ¬ 10 * f x < N, (10 * f x : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          have hx' := (mem_filter.1 hx).2
          push Not at hx'
          exact_mod_cast hx'
      _ = 10 * ∑ x ∈ s.filter fun x => ¬ 10 * f x < N, (f x : ℝ) := by rw [mul_sum]
      _ ≤ 10 * ∑ x ∈ s, (f x : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => by positivity) (by norm_num)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : (#(s.filter fun x => ¬ 10 * f x < N) : ℝ) ≤ 10 * ε * #s := by
    have h2 : (#(s.filter fun x => ¬ 10 * f x < N) : ℝ) * N ≤ (10 * ε * #s) * N := by
      calc (#(s.filter fun x => ¬ 10 * f x < N) : ℝ) * N ≤ 10 * ∑ x ∈ s, (f x : ℝ) := hbad
        _ ≤ 10 * (ε * #s * N) := by linarith
        _ = (10 * ε * #s) * N := by ring
    exact le_of_mul_le_mul_right h2 hN0
  have hs : (#s : ℝ) =
      #(s.filter fun x => 10 * f x < N) + #(s.filter fun x => ¬ 10 * f x < N) := by
    exact_mod_cast hsplit.symm
  linarith

/-- The kept points of `A` are whole labels of `A`. -/
theorem filter_keepFst_label {A B : Finset α} {ℓ : α → Λ} {m₀ : ℝ} {x : α}
    (hx : x ∈ keepFst A B ℓ m₀) :
    (keepFst A B ℓ m₀).filter (fun x' => ℓ x' = ℓ x) = A.filter fun x' => ℓ x' = ℓ x := by
  ext x'
  simp only [keepFst, mem_filter]
  constructor
  · rintro ⟨⟨hx', -⟩, he⟩
    exact ⟨hx', he⟩
  · rintro ⟨hx', he⟩
    refine ⟨⟨hx', ?_⟩, he⟩
    rw [he]
    exact (mem_filter.1 hx).2

/-- The kept points of `B` are whole labels of `B`. -/
theorem filter_keepSnd_label {A B : Finset α} {ℓ : α → Λ} {m₀ : ℝ} {y : α}
    (hy : y ∈ keepSnd A B ℓ m₀) :
    (keepSnd A B ℓ m₀).filter (fun y' => ℓ y' = ℓ y) = B.filter fun y' => ℓ y' = ℓ y := by
  ext y'
  simp only [keepSnd, mem_filter]
  constructor
  · rintro ⟨⟨hy', -⟩, he⟩
    exact ⟨hy', he⟩
  · rintro ⟨hy', he⟩
    refine ⟨⟨hy', ?_⟩, he⟩
    rw [he]
    exact (mem_filter.1 hy).2

/-- `|s| ≤ |f(s)| M` when every fiber of `f` on `s` has at most `M` points. -/
theorem card_le_card_image_mul {β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) {M : ℝ}
    (h : ∀ b ∈ s.image f, (#(s.filter fun a => f a = b) : ℝ) ≤ M) :
    (#s : ℝ) ≤ #(s.image f) * M := by
  rw [card_eq_sum_card_image f s]
  push_cast
  calc ∑ b ∈ s.image f, (#(s.filter fun a => f a = b) : ℝ) ≤ ∑ _b ∈ s.image f, M :=
        sum_le_sum h
    _ = #(s.image f) * M := by rw [sum_const, nsmul_eq_mul]

/-- `|Pop| m₀ ≤ |X⁰||Y⁰|`: every popular sum has at least `m₀` representations. -/
theorem card_popSums_mul_le (A B : Finset α) (ℓ : α → Λ) (m₀ : ℝ) :
    (#(popSums A B ℓ m₀) : ℝ) * m₀ ≤ #(A.image ℓ) * #(B.image ℓ) := by
  have h := card_mul_le_of_fibers_real (A.image ℓ ×ˢ B.image ℓ) (fun p => p.1 + p.2)
    (popSums A B ℓ m₀) (m := m₀) fun s hs => (mem_filter.1 hs).2
  rwa [card_product, Nat.cast_mul] at h

/-- **Differences from common popular partners** (Section 11.4: "Any two retained labels on one
side have at least `rS^{−O_C(1)}` common partner labels giving popular sums ... Each partner gives
a distinct representation of their difference by a difference of popular sums"): if every kept
point of `A₁` has sums outside `Pop` with fewer than a tenth of `B`, and the labels of `B` have at
most `M` points, then `|X − X| (4/5)|B| ≤ M|Pop|²`. -/
theorem card_sub_kept_le [DecidableEq α] {A₁ B : Finset α} {ℓ : α → Λ} {Pop : Finset Λ} {M : ℝ}
    (hM : 0 < M)
    (hA₁ : ∀ x ∈ A₁, 10 * #(B.filter fun y => ℓ x + ℓ y ∉ Pop) < #B)
    (hB : ∀ y ∈ B, (#(B.filter fun y' => ℓ y' = ℓ y) : ℝ) ≤ M) :
    (#(A₁.image ℓ - A₁.image ℓ) : ℝ) * (4 / 5 * #B) ≤ M * #Pop ^ 2 := by
  set m := ⌈4 / 5 * (#B : ℝ) / M⌉₊ with hm
  have key : ∀ x₁ ∈ A₁.image ℓ, ∀ x₂ ∈ A₁.image ℓ,
      m ≤ #((B.image ℓ).filter fun y => x₁ + y ∈ Pop ∧ x₂ + y ∈ Pop) := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨a₁, ha₁, rfl⟩ := mem_image.1 hx₁
    obtain ⟨a₂, ha₂, rfl⟩ := mem_image.1 hx₂
    set S := B.filter fun y => ℓ a₁ + ℓ y ∈ Pop ∧ ℓ a₂ + ℓ y ∈ Pop with hS
    have hS1 : 4 * #B < 5 * #S := by
      have h1 := hA₁ a₁ ha₁
      have h2 := hA₁ a₂ ha₂
      have hsub : B ⊆ S ∪ (B.filter fun y => ℓ a₁ + ℓ y ∉ Pop) ∪
          (B.filter fun y => ℓ a₂ + ℓ y ∉ Pop) := by
        intro y hy
        by_cases e1 : ℓ a₁ + ℓ y ∈ Pop
        · by_cases e2 : ℓ a₂ + ℓ y ∈ Pop
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hy, e1, e2⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨hy, e2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hy, e1⟩))
      have c1 := card_le_card hsub
      have c2 := card_union_le (S ∪ (B.filter fun y => ℓ a₁ + ℓ y ∉ Pop))
        (B.filter fun y => ℓ a₂ + ℓ y ∉ Pop)
      have c3 := card_union_le S (B.filter fun y => ℓ a₁ + ℓ y ∉ Pop)
      omega
    have himg : S.image ℓ ⊆ (B.image ℓ).filter fun y => ℓ a₁ + y ∈ Pop ∧ ℓ a₂ + y ∈ Pop := by
      intro j hj
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
      obtain ⟨hyB, hy1, hy2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_image_of_mem ℓ hyB, hy1, hy2⟩
    have hfib : (#S : ℝ) ≤ #(S.image ℓ) * M := card_le_card_image_mul S ℓ fun j hj => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
      refine le_trans ?_ (hB y (mem_filter.1 hy).1)
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    rw [Nat.ceil_le]
    have hS' : 4 / 5 * (#B : ℝ) ≤ #S := by
      have : (4 * #B : ℝ) ≤ 5 * #S := by exact_mod_cast hS1.le
      linarith
    calc 4 / 5 * (#B : ℝ) / M ≤ #S / M := div_le_div_of_nonneg_right hS' hM.le
      _ ≤ #(S.image ℓ) := by rw [div_le_iff₀ hM]; exact hfib
      _ ≤ _ := by exact_mod_cast card_le_card himg
  have h := card_sub_mul_le_of_partners (A₁.image ℓ) (B.image ℓ) Pop key
  have h' : (#(A₁.image ℓ - A₁.image ℓ) : ℝ) * m ≤ #Pop ^ 2 := by exact_mod_cast h
  have hm' : 4 / 5 * (#B : ℝ) / M ≤ m := Nat.le_ceil _
  have hd0 : (0 : ℝ) ≤ #(A₁.image ℓ - A₁.image ℓ) := Nat.cast_nonneg _
  calc (#(A₁.image ℓ - A₁.image ℓ) : ℝ) * (4 / 5 * #B)
      = M * ((#(A₁.image ℓ - A₁.image ℓ) : ℝ) * (4 / 5 * #B / M)) := by
        field_simp
    _ ≤ M * ((#(A₁.image ℓ - A₁.image ℓ) : ℝ) * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' hd0) hM.le
    _ ≤ M * #Pop ^ 2 := mul_le_mul_of_nonneg_left h' hM.le

/-- **Sums from popular triples** (Section 11.4: "For `x ∈ X`, `y ∈ Y`, at least `r²S^{−O_C(1)}`
pairs of labels `x′, y′` give all three sums `x + y′, x′ + y′, x′ + y` popular ... These give
distinct representations of `x + y` as the first sum minus the second plus the third"): if at most
`ε|A||B|` segments of `A × B` have a sum outside `Pop`, every kept point of `A₁` (of `B₁`) has such
sums with fewer than a tenth of `B` (of `A`), and the labels have at most `M` points, then
`|X + Y| (4/5 − ε)|A||B| ≤ M²|Pop|³`. -/
theorem card_add_kept_le [DecidableEq α] {A B A₁ B₁ : Finset α} {ℓ : α → Λ} {Pop : Finset Λ}
    {M ε : ℝ} (hM : 0 < M)
    (hA₁ : ∀ x ∈ A₁, 10 * #(B.filter fun y => ℓ x + ℓ y ∉ Pop) < #B)
    (hB₁ : ∀ y ∈ B₁, 10 * #(A.filter fun x => ℓ x + ℓ y ∉ Pop) < #A)
    (hU : (#((A ×ˢ B).filter fun p => ℓ p.1 + ℓ p.2 ∉ Pop) : ℝ) ≤ ε * #A * #B)
    (hpopA : ∀ x ∈ A, (#(A.filter fun x' => ℓ x' = ℓ x) : ℝ) ≤ M)
    (hpopB : ∀ y ∈ B, (#(B.filter fun y' => ℓ y' = ℓ y) : ℝ) ≤ M) :
    (#(A₁.image ℓ + B₁.image ℓ) : ℝ) * ((4 / 5 - ε) * #A * #B) ≤ M ^ 2 * #Pop ^ 3 := by
  set m := ⌈(4 / 5 - ε) * #A * #B / M ^ 2⌉₊ with hm
  have hM2 : 0 < M ^ 2 := by positivity
  have key : ∀ x ∈ A₁.image ℓ, ∀ y ∈ B₁.image ℓ, m ≤ #((A.image ℓ ×ˢ B.image ℓ).filter
      fun q => x + q.2 ∈ Pop ∧ q.1 + q.2 ∈ Pop ∧ q.1 + y ∈ Pop) := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    set S := (A ×ˢ B).filter fun p =>
      ℓ a + ℓ p.2 ∈ Pop ∧ ℓ p.1 + ℓ p.2 ∈ Pop ∧ ℓ p.1 + ℓ b ∈ Pop with hS
    set F1 := (A ×ˢ B).filter fun p => ℓ a + ℓ p.2 ∉ Pop with hF1
    set F2 := (A ×ˢ B).filter fun p => ℓ p.1 + ℓ p.2 ∉ Pop with hF2
    set F3 := (A ×ˢ B).filter fun p => ℓ p.1 + ℓ b ∉ Pop with hF3
    have hsub : A ×ˢ B ⊆ S ∪ F1 ∪ F2 ∪ F3 := by
      intro p hp
      by_cases e1 : ℓ a + ℓ p.2 ∈ Pop
      · by_cases e2 : ℓ p.1 + ℓ p.2 ∈ Pop
        · by_cases e3 : ℓ p.1 + ℓ b ∈ Pop
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_filter.2 ⟨hp, e1, e2, e3⟩)))
          · exact mem_union_right _ (mem_filter.2 ⟨hp, e3⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hp, e2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hp, e1⟩)))
    have e1 : F1 = A ×ˢ B.filter fun y => ℓ a + ℓ y ∉ Pop := by
      rw [hF1]
      exact filter_product_right (fun y => ℓ a + ℓ y ∉ Pop)
    have e3 : F3 = A.filter (fun x => ℓ x + ℓ b ∉ Pop) ×ˢ B := by
      rw [hF3]
      exact filter_product_left (fun x => ℓ x + ℓ b ∉ Pop)
    have c1 := card_le_card hsub
    have c2 := card_union_le (S ∪ F1 ∪ F2) F3
    have c3 := card_union_le (S ∪ F1) F2
    have c4 := card_union_le S F1
    have hc : (#A : ℝ) * #B ≤ #S + #F1 + #F2 + #F3 := by
      have : #A * #B ≤ #S + #F1 + #F2 + #F3 := by
        rw [← card_product]
        omega
      exact_mod_cast this
    have h1 : (10 * #F1 : ℝ) ≤ #A * #B := by
      rw [e1, card_product]
      have := hA₁ a ha
      have h10 : (10 * #(B.filter fun y => ℓ a + ℓ y ∉ Pop) : ℝ) ≤ #B := by
        exact_mod_cast this.le
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) #A]
    have h3 : (10 * #F3 : ℝ) ≤ #A * #B := by
      rw [e3, card_product]
      have := hB₁ b hb
      have h10 : (10 * #(A.filter fun x => ℓ x + ℓ b ∉ Pop) : ℝ) ≤ #A := by
        exact_mod_cast this.le
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    have hSge : (4 / 5 - ε) * #A * #B ≤ (#S : ℝ) := by linarith
    have himg : S.image (fun p => (ℓ p.1, ℓ p.2)) ⊆ (A.image ℓ ×ˢ B.image ℓ).filter
        fun q => ℓ a + q.2 ∈ Pop ∧ q.1 + q.2 ∈ Pop ∧ q.1 + ℓ b ∈ Pop := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      obtain ⟨hpAB, hp1, hp2, hp3⟩ := mem_filter.1 hp
      obtain ⟨hpA, hpB⟩ := mem_product.1 hpAB
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem ℓ hpA, mem_image_of_mem ℓ hpB⟩,
        hp1, hp2, hp3⟩
    have hfib : (#S : ℝ) ≤ #(S.image fun p => (ℓ p.1, ℓ p.2)) * M ^ 2 :=
      card_le_card_image_mul S _ fun q hq => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
        obtain ⟨hpA, hpB⟩ := mem_product.1 (mem_filter.1 hp).1
        have hsub' : (S.filter fun p' => (ℓ p'.1, ℓ p'.2) = (ℓ p.1, ℓ p.2)) ⊆
            (A.filter fun x' => ℓ x' = ℓ p.1) ×ˢ (B.filter fun y' => ℓ y' = ℓ p.2) := by
          intro p' hp'
          obtain ⟨hp'S, he⟩ := mem_filter.1 hp'
          obtain ⟨hp'A, hp'B⟩ := mem_product.1 (mem_filter.1 hp'S).1
          obtain ⟨he1, he2⟩ := Prod.mk.inj he
          exact mem_product.2 ⟨mem_filter.2 ⟨hp'A, he1⟩, mem_filter.2 ⟨hp'B, he2⟩⟩
        calc (#(S.filter fun p' => (ℓ p'.1, ℓ p'.2) = (ℓ p.1, ℓ p.2)) : ℝ)
            ≤ #((A.filter fun x' => ℓ x' = ℓ p.1) ×ˢ (B.filter fun y' => ℓ y' = ℓ p.2)) := by
              exact_mod_cast card_le_card hsub'
          _ = (#(A.filter fun x' => ℓ x' = ℓ p.1) : ℝ) * #(B.filter fun y' => ℓ y' = ℓ p.2) := by
              rw [card_product, Nat.cast_mul]
          _ ≤ M * M := mul_le_mul (hpopA _ hpA) (hpopB _ hpB) (Nat.cast_nonneg _) hM.le
          _ = M ^ 2 := by ring
    rw [Nat.ceil_le]
    calc (4 / 5 - ε) * #A * #B / M ^ 2 ≤ #S / M ^ 2 := div_le_div_of_nonneg_right hSge hM2.le
      _ ≤ #(S.image fun p => (ℓ p.1, ℓ p.2)) := by rw [div_le_iff₀ hM2]; exact hfib
      _ ≤ _ := by exact_mod_cast card_le_card himg
  have h := card_add_mul_le_of_triples (A₁.image ℓ) (B₁.image ℓ) (A.image ℓ) (B.image ℓ) Pop key
  have h' : (#(A₁.image ℓ + B₁.image ℓ) : ℝ) * m ≤ #Pop ^ 3 := by exact_mod_cast h
  have hm' : (4 / 5 - ε) * #A * #B / M ^ 2 ≤ m := Nat.le_ceil _
  have hs0 : (0 : ℝ) ≤ #(A₁.image ℓ + B₁.image ℓ) := Nat.cast_nonneg _
  calc (#(A₁.image ℓ + B₁.image ℓ) : ℝ) * ((4 / 5 - ε) * #A * #B)
      = M ^ 2 * ((#(A₁.image ℓ + B₁.image ℓ) : ℝ) * ((4 / 5 - ε) * #A * #B / M ^ 2)) := by
        field_simp
    _ ≤ M ^ 2 * ((#(A₁.image ℓ + B₁.image ℓ) : ℝ) * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' hs0) hM2.le
    _ ≤ M ^ 2 * #Pop ^ 3 := mul_le_mul_of_nonneg_left h' hM2.le

/-- **The count of popular sums** (Section 11.4: "There are at most `rS^{112D}` popular sums"):
from `p m₀ ≤ x₀y₀` with `m₀ = n/(T⁹⁹v)` and the populations `x₀v ≤ T⁴a`, `y₀v ≤ T⁴b`:
`pnv ≤ T¹⁰⁷ab`. -/
theorem pop_arith {a b p x₀ y₀ n v T m₀ : ℝ} (hT : 1 ≤ T) (hv : 0 < v) (ha : 0 ≤ a)
    (hy₀ : 0 ≤ y₀) (hm₀ : m₀ = n / (T ^ 99 * v)) (F2 : p * m₀ ≤ x₀ * y₀)
    (F3a : x₀ * v ≤ T ^ 4 * a) (F3b : y₀ * v ≤ T ^ 4 * b) :
    p * n * v ≤ T ^ 107 * (a * b) := by
  have hT0 : 0 < T := by linarith
  have e1 : p * n = T ^ 99 * v * (p * m₀) := by
    rw [hm₀]
    field_simp
  have e2 : v ^ 2 * (x₀ * y₀) ≤ T ^ 8 * (a * b) := by
    have := mul_le_mul F3a F3b (by positivity) (by positivity)
    calc v ^ 2 * (x₀ * y₀) = (x₀ * v) * (y₀ * v) := by ring
      _ ≤ (T ^ 4 * a) * (T ^ 4 * b) := this
      _ = T ^ 8 * (a * b) := by ring
  calc p * n * v = T ^ 99 * v * (p * m₀) * v := by rw [e1]
    _ ≤ T ^ 99 * v * (x₀ * y₀) * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left F2 (by positivity)) hv.le
    _ = T ^ 99 * (v ^ 2 * (x₀ * y₀)) := by ring
    _ ≤ T ^ 99 * (T ^ 8 * (a * b)) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = T ^ 107 * (a * b) := by ring

/-- **The arithmetic of the differences** (Section 11.4: "Hence `|X − X|, |Y − Y| ≤
rS^{O_C(1)}`"): from `d(4/5)b ≤ T⁴vp²` (common partners), `pnv ≤ T¹⁰⁷ab` (`pop_arith`),
`a ≤ 2xT⁴v` (the kept labels) and `a, b ≤ n`: `d ≤ (5/2)T²²²x`. -/
theorem sub_arith {a b p x d n v T : ℝ} (hT : 1 ≤ T) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (hp : 0 ≤ p) (F1 : d * (4 / 5 * b) ≤ T ^ 4 * v * p ^ 2)
    (G1 : p * n * v ≤ T ^ 107 * (a * b)) (F4 : a ≤ 2 * (x * (T ^ 4 * v))) :
    d ≤ 5 / 2 * T ^ 222 * x := by
  have hT0 : 0 < T := by linarith
  have hn : 0 < n := by linarith
  have G2 : (d * (4 / 5) * v * n ^ 2) * b ≤ (T ^ 218 * a ^ 2 * b) * b := by
    have hpnv : 0 ≤ p * n * v := by positivity
    calc (d * (4 / 5) * v * n ^ 2) * b = (d * (4 / 5 * b)) * (v * n ^ 2) := by ring
      _ ≤ (T ^ 4 * v * p ^ 2) * (v * n ^ 2) :=
          mul_le_mul_of_nonneg_right F1 (by positivity)
      _ = T ^ 4 * (p * n * v) ^ 2 := by ring
      _ ≤ T ^ 4 * (T ^ 107 * (a * b)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpnv G1 2) (by positivity)
      _ = (T ^ 218 * a ^ 2 * b) * b := by ring
  have G3 : d * (4 / 5) * v * n ^ 2 ≤ T ^ 218 * a ^ 2 * b := le_of_mul_le_mul_right G2 hb
  have hx0 : 0 ≤ 2 * (x * (T ^ 4 * v)) := by linarith
  have G4 : a ^ 2 * b ≤ 2 * (x * (T ^ 4 * v)) * n ^ 2 := by
    calc a ^ 2 * b = a * (a * b) := by ring
      _ ≤ (2 * (x * (T ^ 4 * v))) * (n * n) :=
          mul_le_mul F4 (mul_le_mul han hbn hb.le hn.le) (by positivity) hx0
      _ = 2 * (x * (T ^ 4 * v)) * n ^ 2 := by ring
  have G5 : d * (4 / 5 * v * n ^ 2) ≤ (5 / 2 * T ^ 222 * x) * (4 / 5 * v * n ^ 2) := by
    calc d * (4 / 5 * v * n ^ 2) = d * (4 / 5) * v * n ^ 2 := by ring
      _ ≤ T ^ 218 * a ^ 2 * b := G3
      _ = T ^ 218 * (a ^ 2 * b) := by ring
      _ ≤ T ^ 218 * (2 * (x * (T ^ 4 * v)) * n ^ 2) :=
          mul_le_mul_of_nonneg_left G4 (by positivity)
      _ = (5 / 2 * T ^ 222 * x) * (4 / 5 * v * n ^ 2) := by ring
  exact le_of_mul_le_mul_right G5 (by positivity)

/-- **The arithmetic of the sums** (Section 11.4: "Hence `|X + Y| ≤ rS^{O_C(1)}`"): from
`s(4/5 − ε)ab ≤ (T⁴v)²p³` (popular triples), `pnv ≤ T¹⁰⁷ab` (`pop_arith`), `a ≤ 2xT⁴v`,
`a, b ≤ n` and `ε ≤ 1/20`: `s ≤ 3T³³³x`. -/
theorem add_arith {a b p x s n v T ε : ℝ} (hT : 1 ≤ T) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s) (hε : ε ≤ 1 / 20)
    (H1 : s * ((4 / 5 - ε) * a * b) ≤ (T ^ 4 * v) ^ 2 * p ^ 3)
    (G1 : p * n * v ≤ T ^ 107 * (a * b)) (F4 : a ≤ 2 * (x * (T ^ 4 * v))) :
    s ≤ 3 * T ^ 333 * x := by
  have hT0 : 0 < T := by linarith
  have hn : 0 < n := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have K1 : s * (3 / 4) * (a * b) ≤ (T ^ 4 * v) ^ 2 * p ^ 3 := by
    have : s * (3 / 4) * (a * b) ≤ s * ((4 / 5 - ε) * a * b) := by
      have h34 : 3 / 4 * (a * b) ≤ (4 / 5 - ε) * a * b := by nlinarith
      calc s * (3 / 4) * (a * b) = s * (3 / 4 * (a * b)) := by ring
        _ ≤ s * ((4 / 5 - ε) * a * b) := mul_le_mul_of_nonneg_left h34 hs
    linarith
  have K2 : (s * (3 / 4) * n ^ 3 * v) * (a * b) ≤ (T ^ 329 * a ^ 2 * b ^ 2) * (a * b) := by
    have hpnv : 0 ≤ p * n * v := by positivity
    calc (s * (3 / 4) * n ^ 3 * v) * (a * b) = (s * (3 / 4) * (a * b)) * (n ^ 3 * v) := by ring
      _ ≤ ((T ^ 4 * v) ^ 2 * p ^ 3) * (n ^ 3 * v) :=
          mul_le_mul_of_nonneg_right K1 (by positivity)
      _ = T ^ 8 * (p * n * v) ^ 3 := by ring
      _ ≤ T ^ 8 * (T ^ 107 * (a * b)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpnv G1 3) (by positivity)
      _ = (T ^ 329 * a ^ 2 * b ^ 2) * (a * b) := by ring
  have K3 : s * (3 / 4) * n ^ 3 * v ≤ T ^ 329 * a ^ 2 * b ^ 2 := le_of_mul_le_mul_right K2 hab
  have hx0 : 0 ≤ 2 * (x * (T ^ 4 * v)) := by linarith
  have K4 : a ^ 2 * b ^ 2 ≤ 2 * (x * (T ^ 4 * v)) * n ^ 3 := by
    calc a ^ 2 * b ^ 2 = a * (a * b ^ 2) := by ring
      _ ≤ (2 * (x * (T ^ 4 * v))) * (n * n ^ 2) :=
          mul_le_mul F4 (mul_le_mul han (pow_le_pow_left₀ hb.le hbn 2) (by positivity) hn.le)
            (by positivity) hx0
      _ = 2 * (x * (T ^ 4 * v)) * n ^ 3 := by ring
  have K5 : s * (3 / 4 * n ^ 3 * v) ≤ (8 / 3 * T ^ 333 * x) * (3 / 4 * n ^ 3 * v) := by
    calc s * (3 / 4 * n ^ 3 * v) = s * (3 / 4) * n ^ 3 * v := by ring
      _ ≤ T ^ 329 * a ^ 2 * b ^ 2 := K3
      _ = T ^ 329 * (a ^ 2 * b ^ 2) := by ring
      _ ≤ T ^ 329 * (2 * (x * (T ^ 4 * v)) * n ^ 3) :=
          mul_le_mul_of_nonneg_left K4 (by positivity)
      _ = (8 / 3 * T ^ 333 * x) * (3 / 4 * n ^ 3 * v) := by ring
  have K6 : s ≤ 8 / 3 * T ^ 333 * x := le_of_mul_le_mul_right K5 (by positivity)
  have hTx : 0 ≤ T ^ 333 * x := by
    have : 0 ≤ x * (T ^ 4 * v) := by linarith
    have hx : 0 ≤ x := by
      by_contra hneg
      push Not at hneg
      have : x * (T ^ 4 * v) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    positivity
  linarith

/-- **The conclusions of (11.1) on one rectangle** (Proposition 11.1: "there are positive depths
per coordinate and subsets of each side retaining `1 − o(1)` of that side. Write `X_ρ`, `Y_ρ` for
their two label sets at those depths and `r_ρ = |X_ρ|`. Then `log r_ρ ≤ O_b(H)`, `|X_ρ − X_ρ|,
|X_ρ − Y_ρ|, |Y_ρ − Y_ρ| ≤ S^{O_C(1)}r_ρ`, mass of each retained label `∈ [S^{−O_C(1)}/r_ρ,
S^{O_C(1)}/r_ρ]`"): subsets `A ⊆ A₀`, `B ⊆ B₀` retaining `1 − δ` of each side, the populations
of their labels within the factor `T⁴` of `v` (so `|A| ≤ T⁴v|X|` and `|X|v ≤ T⁴|A|` for the label
set `X = ℓ(A)`, and likewise for `Y = ℓ(B)`), and `|X − X|`, `|Y − Y|`, `|X + Y|`, `|X − Y|` at
most `81T¹³³²` times `|X|` (`|Y|` for `Y − Y`). -/
structure AddExtraction (A₀ B₀ : Finset α) (ℓ : α → Λ) (T δ v : ℝ) (A B : Finset α) :
    Prop where
  fst_subset : A ⊆ A₀
  snd_subset : B ⊆ B₀
  card_fst : (1 - δ) * #A₀ ≤ #A
  card_snd : (1 - δ) * #B₀ ≤ #B
  mass_fst : ∀ x ∈ A, MassIn (T ^ 4) v (#(A.filter fun x' => ℓ x' = ℓ x))
  mass_snd : ∀ y ∈ B, MassIn (T ^ 4) v (#(B.filter fun y' => ℓ y' = ℓ y))
  card_le_fst : (#A : ℝ) ≤ T ^ 4 * v * #(A.image ℓ)
  card_le_snd : (#B : ℝ) ≤ T ^ 4 * v * #(B.image ℓ)
  labels_le_fst : (#(A.image ℓ) : ℝ) * v ≤ T ^ 4 * #A
  labels_le_snd : (#(B.image ℓ) : ℝ) * v ≤ T ^ 4 * #B
  sub_fst : (#(A.image ℓ - A.image ℓ) : ℝ) ≤ 81 * T ^ 1332 * #(A.image ℓ)
  sub_snd : (#(B.image ℓ - B.image ℓ) : ℝ) ≤ 81 * T ^ 1332 * #(B.image ℓ)
  add : (#(A.image ℓ + B.image ℓ) : ℝ) ≤ 81 * T ^ 1332 * #(A.image ℓ)
  sub_mixed : (#(A.image ℓ - B.image ℓ) : ℝ) ≤ 81 * T ^ 1332 * #(A.image ℓ)

omit [AddCommGroup Λ] in
/-- The sizes of a label set from the populations: `|A| ≤ T⁴v|ℓ(A)|` and `|ℓ(A)|v ≤ T⁴|A|` when
every label of `A` has between `v/T⁴` and `T⁴v` points. -/
theorem card_labels_of_mass {A : Finset α} {ℓ : α → Λ} {T v : ℝ} (hT : 0 < T)
    (h : ∀ x ∈ A, MassIn (T ^ 4) v (#(A.filter fun x' => ℓ x' = ℓ x))) :
    (#A : ℝ) ≤ T ^ 4 * v * #(A.image ℓ) ∧ (#(A.image ℓ) : ℝ) * v ≤ T ^ 4 * #A := by
  have hT4 : 0 < T ^ 4 := by positivity
  constructor
  · have := card_le_card_image_mul A ℓ (M := T ^ 4 * v) fun i hi => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      exact (h x hx).2
    linarith
  · have := card_mul_le_of_fibers_real A ℓ (A.image ℓ) (m := v / T ^ 4) fun i hi => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      rw [div_le_iff₀ hT4, mul_comm]
      exact (h x hx).1
    rw [mul_div_assoc', div_le_iff₀ hT4] at this
    linarith

/-- **(11.1) on one rectangle** (Section 11.4, "Delete points with unpopular sums to at least
`1/10` of the opposite side ... this proves (11.1)"): if at most `ε|A₀||B₀|` segments of
`A₀ × B₀` have a sum with fewer than `m₀ = n/(T⁹⁹v)` representations, `ε ≤ 1/20`, and the labels
of both sides have populations within the factor `T⁴` of `v`, then the kept points satisfy the
conclusions of (11.1) with `δ = 10ε`. -/
theorem addExtraction_keep [DecidableEq α] {A₀ B₀ : Finset α} {ℓ : α → Λ} {T v n ε m₀ : ℝ}
    (hT : 1 ≤ T) (hv : 0 < v) (hε : ε ≤ 1 / 20) (hA : 0 < #A₀) (hB : 0 < #B₀)
    (hAn : (#A₀ : ℝ) ≤ n) (hBn : (#B₀ : ℝ) ≤ n) (hm₀ : m₀ = n / (T ^ 99 * v))
    (hpopA : ∀ x ∈ A₀, MassIn (T ^ 4) v (#(A₀.filter fun x' => ℓ x' = ℓ x)))
    (hpopB : ∀ y ∈ B₀, MassIn (T ^ 4) v (#(B₀.filter fun y' => ℓ y' = ℓ y)))
    (hU : (#(unpopSegs A₀ B₀ ℓ m₀) : ℝ) ≤ ε * #A₀ * #B₀) :
    AddExtraction A₀ B₀ ℓ T (10 * ε) v (keepFst A₀ B₀ ℓ m₀) (keepSnd A₀ B₀ ℓ m₀) := by
  set Pop := popSums A₀ B₀ ℓ m₀ with hPop
  have hT0 : 0 < T := by linarith
  have hT4 : 0 < T ^ 4 := by positivity
  have hM : 0 < T ^ 4 * v := by positivity
  have hA0 : (0 : ℝ) < #A₀ := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < #B₀ := by exact_mod_cast hB
  -- Markov on both sides
  have hsumA : (∑ x ∈ A₀, ((#(B₀.filter fun y =>
      (repCount (A₀.image ℓ) (B₀.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀) : ℕ) : ℝ)) =
      #(unpopSegs A₀ B₀ ℓ m₀) := by
    rw [card_unpopSegs_eq_sum_fst]
    push_cast
    rfl
  have hsumB : (∑ y ∈ B₀, ((#(A₀.filter fun x =>
      (repCount (A₀.image ℓ) (B₀.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀) : ℕ) : ℝ)) =
      #(unpopSegs A₀ B₀ ℓ m₀) := by
    rw [card_unpopSegs_eq_sum_snd]
    push_cast
    rfl
  have hcA : (1 - 10 * ε) * #A₀ ≤ #(keepFst A₀ B₀ ℓ m₀) :=
    card_markov_ge A₀ (fun x => #(B₀.filter fun y =>
      (repCount (A₀.image ℓ) (B₀.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀)) hB (by rw [hsumA]; exact hU)
  have hcB : (1 - 10 * ε) * #B₀ ≤ #(keepSnd A₀ B₀ ℓ m₀) :=
    card_markov_ge B₀ (fun y => #(A₀.filter fun x =>
      (repCount (A₀.image ℓ) (B₀.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀)) hA
      (by rw [hsumB]; linarith)
  -- the kept points, the populations
  have hmassA : ∀ x ∈ keepFst A₀ B₀ ℓ m₀,
      MassIn (T ^ 4) v (#((keepFst A₀ B₀ ℓ m₀).filter fun x' => ℓ x' = ℓ x)) := by
    intro x hx
    rw [filter_keepFst_label hx]
    exact hpopA x (mem_filter.1 hx).1
  have hmassB : ∀ y ∈ keepSnd A₀ B₀ ℓ m₀,
      MassIn (T ^ 4) v (#((keepSnd A₀ B₀ ℓ m₀).filter fun y' => ℓ y' = ℓ y)) := by
    intro y hy
    rw [filter_keepSnd_label hy]
    exact hpopB y (mem_filter.1 hy).1
  have hfibA : ∀ x ∈ A₀, (#(A₀.filter fun x' => ℓ x' = ℓ x) : ℝ) ≤ T ^ 4 * v :=
    fun x hx => (hpopA x hx).2
  have hfibB : ∀ y ∈ B₀, (#(B₀.filter fun y' => ℓ y' = ℓ y) : ℝ) ≤ T ^ 4 * v :=
    fun y hy => (hpopB y hy).2
  obtain ⟨hX₀, hX₀'⟩ := card_labels_of_mass hT0 hpopA
  obtain ⟨hY₀, hY₀'⟩ := card_labels_of_mass hT0 hpopB
  obtain ⟨hX, hX'⟩ := card_labels_of_mass hT0 hmassA
  obtain ⟨hY, hY'⟩ := card_labels_of_mass hT0 hmassB
  -- the kept points in terms of `Pop`
  have hkA : ∀ x ∈ keepFst A₀ B₀ ℓ m₀, 10 * #(B₀.filter fun y => ℓ x + ℓ y ∉ Pop) < #B₀ := by
    intro x hx
    obtain ⟨hxA, hx'⟩ := mem_filter.1 hx
    have e : (B₀.filter fun y => ℓ x + ℓ y ∉ Pop) = B₀.filter fun y =>
        (repCount (A₀.image ℓ) (B₀.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀ :=
      filter_congr fun y hy => notMem_popSums_iff hxA hy
    rw [e]
    exact hx'
  have hkB : ∀ y ∈ keepSnd A₀ B₀ ℓ m₀, 10 * #(A₀.filter fun x => ℓ x + ℓ y ∉ Pop) < #A₀ := by
    intro y hy
    obtain ⟨hyB, hy'⟩ := mem_filter.1 hy
    have e : (A₀.filter fun x => ℓ x + ℓ y ∉ Pop) = A₀.filter fun x =>
        (repCount (A₀.image ℓ) (B₀.image ℓ) (ℓ x + ℓ y) : ℝ) < m₀ :=
      filter_congr fun x hx => notMem_popSums_iff hx hyB
    rw [e]
    exact hy'
  have hkB' : ∀ y ∈ keepSnd A₀ B₀ ℓ m₀, 10 * #(A₀.filter fun x => ℓ y + ℓ x ∉ Pop) < #A₀ := by
    intro y hy
    have e : (A₀.filter fun x => ℓ y + ℓ x ∉ Pop) = A₀.filter fun x => ℓ x + ℓ y ∉ Pop :=
      filter_congr fun x _ => by rw [add_comm]
    rw [e]
    exact hkB y hy
  have hU' : (#((A₀ ×ˢ B₀).filter fun p => ℓ p.1 + ℓ p.2 ∉ Pop) : ℝ) ≤ ε * #A₀ * #B₀ := by
    have e : ((A₀ ×ˢ B₀).filter fun p => ℓ p.1 + ℓ p.2 ∉ Pop) = unpopSegs A₀ B₀ ℓ m₀ :=
      filter_congr fun p hp => notMem_popSums_iff (mem_product.1 hp).1 (mem_product.1 hp).2
    rw [e]
    exact hU
  -- the bounds of Section 11.4
  have hd1 := card_sub_kept_le (A₁ := keepFst A₀ B₀ ℓ m₀) (B := B₀) (Pop := Pop) hM hkA hfibB
  have hd2 := card_sub_kept_le (A₁ := keepSnd A₀ B₀ ℓ m₀) (B := A₀) (Pop := Pop) hM hkB' hfibA
  have hs := card_add_kept_le (A := A₀) (B := B₀) (A₁ := keepFst A₀ B₀ ℓ m₀)
    (B₁ := keepSnd A₀ B₀ ℓ m₀) (Pop := Pop) hM hkA hkB hU' hfibA hfibB
  have hP := card_popSums_mul_le A₀ B₀ ℓ m₀
  have G1 : (#Pop : ℝ) * n * v ≤ T ^ 107 * (#A₀ * #B₀) :=
    pop_arith hT hv hA0.le (Nat.cast_nonneg _) hm₀ hP (by linarith) (by linarith)
  have G1' : (#Pop : ℝ) * n * v ≤ T ^ 107 * (#B₀ * #A₀) := by linarith [mul_comm (#A₀ : ℝ) #B₀]
  have hε2 : (1 : ℝ) / 2 ≤ 1 - 10 * ε := by linarith
  have hhA : (1 / 2 : ℝ) * #A₀ ≤ (1 - 10 * ε) * #A₀ := mul_le_mul_of_nonneg_right hε2 hA0.le
  have hhB : (1 / 2 : ℝ) * #B₀ ≤ (1 - 10 * ε) * #B₀ := mul_le_mul_of_nonneg_right hε2 hB0.le
  have F4 : (#A₀ : ℝ) ≤ 2 * (#((keepFst A₀ B₀ ℓ m₀).image ℓ) * (T ^ 4 * v)) := by
    linarith only [hhA, hcA, hX]
  have F4' : (#B₀ : ℝ) ≤ 2 * (#((keepSnd A₀ B₀ ℓ m₀).image ℓ) * (T ^ 4 * v)) := by
    linarith only [hhB, hcB, hY]
  have hsub1 := sub_arith hT hv hA0 hB0 hAn hBn (Nat.cast_nonneg _) hd1 G1 F4
  have hsub2 := sub_arith hT hv hB0 hA0 hBn hAn (Nat.cast_nonneg _) hd2 G1' F4'
  have hadd := add_arith hT hv hA0 hB0 hAn hBn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε hs G1 F4
  -- `|X − Y|` by (5.2)
  have hXne : ((keepFst A₀ B₀ ℓ m₀).image ℓ).Nonempty := by
    refine Nonempty.image (card_pos.1 ?_) ℓ
    have : (0 : ℝ) < #(keepFst A₀ B₀ ℓ m₀) := by linarith only [hhA, hcA, hA0]
    exact_mod_cast this
  have hx0 : (0 : ℝ) ≤ #((keepFst A₀ B₀ ℓ m₀).image ℓ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ #((keepSnd A₀ B₀ ℓ m₀).image ℓ) := Nat.cast_nonneg _
  have hp1 : T ^ 222 ≤ T ^ 333 := pow_le_pow_right₀ hT (by norm_num)
  have hp2 : T ^ 222 ≤ T ^ 1332 := pow_le_pow_right₀ hT (by norm_num)
  have hp3 : T ^ 333 ≤ T ^ 1332 := pow_le_pow_right₀ hT (by norm_num)
  have h222 : (0 : ℝ) ≤ T ^ 222 := by positivity
  have h333 : (0 : ℝ) ≤ T ^ 333 := by positivity
  have k1 : 5 / 2 * T ^ 222 ≤ 3 * T ^ 333 := by linarith only [hp1, h222]
  have k2 : 5 / 2 * T ^ 222 ≤ 81 * T ^ 1332 := by linarith only [hp2, h222]
  have k3 : 3 * T ^ 333 ≤ 81 * T ^ 1332 := by linarith only [hp3, h333]
  have hXX : (#((keepFst A₀ B₀ ℓ m₀).image ℓ - (keepFst A₀ B₀ ℓ m₀).image ℓ) : ℝ) ≤
      3 * T ^ 333 * #((keepFst A₀ B₀ ℓ m₀).image ℓ) :=
    hsub1.trans (mul_le_mul_of_nonneg_right k1 hx0)
  have hmix := card_sub_le_of_add hXne hadd hXX
  have e81 : (3 * T ^ 333) ^ 4 = 81 * T ^ 1332 := by ring
  rw [e81] at hmix
  exact
    { fst_subset := filter_subset _ _
      snd_subset := filter_subset _ _
      card_fst := hcA
      card_snd := hcB
      mass_fst := hmassA
      mass_snd := hmassB
      card_le_fst := hX
      card_le_snd := hY
      labels_le_fst := hX'
      labels_le_snd := hY'
      sub_fst := hsub1.trans (mul_le_mul_of_nonneg_right k2 hx0)
      sub_snd := hsub2.trans (mul_le_mul_of_nonneg_right k2 hy0)
      add := hadd.trans (mul_le_mul_of_nonneg_right k3 hx0)
      sub_mixed := hmix }

/-- **The conclusions of (11.1) relative to larger sides**: if `A₀ ⊆ A₁`, `B₀ ⊆ B₁` retain
`1 − δ′` of them, an extraction from `A₀ × B₀` retaining `1 − δ` is one from `A₁ × B₁` retaining
`1 − δ − δ′`. -/
theorem AddExtraction.enlarge {A₀ B₀ A₁ B₁ A B : Finset α} {ℓ : α → Λ} {T δ δ' v : ℝ}
    (hE : AddExtraction A₀ B₀ ℓ T δ v A B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ' : 0 ≤ δ')
    (hA : A₀ ⊆ A₁) (hB : B₀ ⊆ B₁) (hcA : (1 - δ') * #A₁ ≤ #A₀) (hcB : (1 - δ') * #B₁ ≤ #B₀) :
    AddExtraction A₁ B₁ ℓ T (δ + δ') v A B where
  fst_subset := hE.fst_subset.trans hA
  snd_subset := hE.snd_subset.trans hB
  card_fst := by
    have h1 := hE.card_fst
    have h2 : (1 - δ) * ((1 - δ') * #A₁) ≤ (1 - δ) * #A₀ :=
      mul_le_mul_of_nonneg_left hcA (by linarith)
    have h3 : 0 ≤ δ * δ' * #A₁ := by positivity
    nlinarith
  card_snd := by
    have h1 := hE.card_snd
    have h2 : (1 - δ) * ((1 - δ') * #B₁) ≤ (1 - δ) * #B₀ :=
      mul_le_mul_of_nonneg_left hcB (by linarith)
    have h3 : 0 ≤ δ * δ' * #B₁ := by positivity
    nlinarith
  mass_fst := hE.mass_fst
  mass_snd := hE.mass_snd
  card_le_fst := hE.card_le_fst
  card_le_snd := hE.card_le_snd
  labels_le_fst := hE.labels_le_fst
  labels_le_snd := hE.labels_le_snd
  sub_fst := hE.sub_fst
  sub_snd := hE.sub_snd
  add := hE.add
  sub_mixed := hE.sub_mixed

end Extraction

end ArithmeticRigidity.AssertionB

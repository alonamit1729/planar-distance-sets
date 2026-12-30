/-
Assertion B of Price's manuscript: from retained pairs to points.

Manuscript: T. Price, Hexagon 2612.03581v1, Section 22.6 (the last two steps of the proof of
Proposition 22.1). Report: `arithmetic-rigidity/assertion-b/assertion-b.pdf` in this
repository, Lemma 1 ("Proposition 22.1 with its constants") and its proof, Steps 1 to 4.

Proposition 22.1 is printed with the conclusion that `≫ n` points are put into a box. The
proportion of points is decided by a finite count, and this file proves that count, with
every constant explicit and with no assumption from outside. It does not prove
Proposition 22.1: the estimates that the count takes as hypotheses (the bound (22.2) for
passing pairs, the number of comparisons outside the relation, the structure of the labels)
come from Sections 22.1 to 22.5 and 25 of the manuscript, and the box for the points that
the count produces is built in Section 22.7. None of that is formalized here.

The setting, in the words of the report. `P` is a finite set of `n` points. Each point has a
label, `lab p`. A set `E` of pairs of labels defines a relation on `P`,

  `rel P lab E = {(p, q) ∈ P × P : (lab p, lab q) ∈ E}`,

the set called `ℰ` in the manuscript, where it is defined by (22.12). It is a disjoint union
of products of label classes. `pass` is the set of passing pairs and `ω` their density.

Main results.

* `card_pass_inter_rel_le` (Step 3): the number of passing pairs inside the relation is at
  most `C₁ ω |rel| + (N Δ B ε₂ ^ s + 2 Δ B ε₁) ω n²`, if the three lines of (22.2) hold on
  the products of label classes, there are at most `N` labels, and every label is in at
  most `Δ` pairs of `E` on either side. The constant `C₁` of the first line of (22.2) is
  applied once to each product; nothing is multiplied by the number of labels.
* `sq_card_le_card_image_mul` (Cauchy–Schwarz for colours) and `outside_le` (Step 1): the
  retained pairs outside the relation number at most `√(c₂ C* R^(-0.15)) ω n²`. This is
  the only place where the constant `C*` of the hypothesis `D(P) ≤ C* n / √L` enters.
* `exists_card_rel_le` (Step 4): some point is the second member of at least `|rel| / n`
  pairs of the relation.
* `pairs_to_points`: the count as a whole. If at least `θ ω n²` passing pairs are retained,
  some point `q` has at least `(θ - errors) n / C₁` points `p` with `(p, q)` in the relation.
* `pairs_to_points_explicit`: the same with the parameters of the manuscript
  (`ε₁ = e^{-R^0.32}`, `ε₂ = e^{-R^30}`, `s = 0.95`, `B = R^C₀`, `N = e^{R^11}`,
  `Δ = e^{c R^0.01}`), for all `R` above an explicit bound: the errors are at most
  `√(c₂ C* R^(-0.15)) + e^{-R} + 2 e^{-R^0.01}`, and `tendsto_error` shows that this tends
  to `0` as `R → ∞`.
-/
import Mathlib

open Finset

namespace ArithmeticRigidity.AssertionB

variable {α Λ : Type*} [DecidableEq Λ]

/-! ### Labels, classes, and the relation -/

/-- The class of the label `l`: the points of `P` with that label. -/
def cls (P : Finset α) (lab : α → Λ) (l : Λ) : Finset α := P.filter (fun p => lab p = l)

/-- The relative size `|P_l| / |P|` of the class of the label `l`. -/
noncomputable def dens (P : Finset α) (lab : α → Λ) (l : Λ) : ℝ :=
  ((cls P lab l).card : ℝ) / P.card

/-- The relation on `P` defined by a set `E` of pairs of labels: the pairs of points of `P`
whose pair of labels lies in `E`. -/
def rel (P : Finset α) (lab : α → Λ) (E : Finset (Λ × Λ)) : Finset (α × α) :=
  (P ×ˢ P).filter (fun pq => (lab pq.1, lab pq.2) ∈ E)

theorem mem_cls {P : Finset α} {lab : α → Λ} {l : Λ} {p : α} :
    p ∈ cls P lab l ↔ p ∈ P ∧ lab p = l := by
  simp [cls]

theorem mem_rel {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pq : α × α} :
    pq ∈ rel P lab E ↔ (pq.1 ∈ P ∧ pq.2 ∈ P) ∧ (lab pq.1, lab pq.2) ∈ E := by
  simp [rel]

theorem cls_subset (P : Finset α) (lab : α → Λ) (l : Λ) : cls P lab l ⊆ P :=
  filter_subset _ _

theorem rel_subset (P : Finset α) (lab : α → Λ) (E : Finset (Λ × Λ)) :
    rel P lab E ⊆ P ×ˢ P :=
  filter_subset _ _

theorem dens_nonneg (P : Finset α) (lab : α → Λ) (l : Λ) : 0 ≤ dens P lab l := by
  unfold dens
  positivity

theorem dens_le_one (P : Finset α) (lab : α → Λ) (l : Λ) : dens P lab l ≤ 1 := by
  unfold dens
  apply div_le_one_of_le₀
  · exact_mod_cast card_le_card (cls_subset P lab l)
  · positivity

/-- Distinct label classes are disjoint: the classes of any set of labels have at most `|P|`
points in all. -/
theorem sum_card_cls_le (P : Finset α) (lab : α → Λ) (T : Finset Λ) :
    ∑ l ∈ T, (cls P lab l).card ≤ P.card := by
  have hmaps : ((P.filter (fun p => lab p ∈ T) : Finset α) : Set α).MapsTo lab T := by
    intro p hp
    exact mem_coe.2 (mem_filter.1 (mem_coe.1 hp)).2
  have h := card_eq_sum_card_fiberwise hmaps
  have h2 : ∑ l ∈ T, (cls P lab l).card
      = ∑ l ∈ T, ((P.filter (fun p => lab p ∈ T)).filter (fun p => lab p = l)).card := by
    refine sum_congr rfl fun l hl => ?_
    congr 1
    ext p
    simp only [mem_cls, mem_filter]
    constructor
    · rintro ⟨hp, rfl⟩
      exact ⟨⟨hp, hl⟩, rfl⟩
    · rintro ⟨⟨hp, _⟩, h⟩
      exact ⟨hp, h⟩
  rw [h2, ← h]
  exact card_le_card (filter_subset _ _)

/-- The relative sizes of the classes of any set of labels add up to at most `1`. -/
theorem sum_dens_le_one (P : Finset α) (lab : α → Λ) (T : Finset Λ) :
    ∑ l ∈ T, dens P lab l ≤ 1 := by
  unfold dens
  rw [← sum_div]
  apply div_le_one_of_le₀
  · exact_mod_cast sum_card_cls_le P lab T
  · positivity

/-! ### Every label is in few pairs -/

/-- If every label is the second member of at most `Δ` pairs of `E`, then a sum over `E` of
a nonnegative function of the second label is at most `Δ` times its sum over the labels. -/
theorem sum_comp_snd_le {E : Finset (Λ × Λ)} {Δ : ℝ} {f : Λ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (hΔ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Δ) :
    ∑ e ∈ E, f e.2 ≤ Δ * ∑ m ∈ E.image Prod.snd, f m := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := E.image Prod.snd)
    (fun e he => mem_image_of_mem _ he) (fun e => f e.2), mul_sum]
  refine sum_le_sum fun m _ => ?_
  calc ∑ e ∈ E.filter (fun e => e.2 = m), f e.2
      = ∑ _e ∈ E.filter (fun e => e.2 = m), f m := by
        refine sum_congr rfl fun e he => ?_
        rw [(mem_filter.1 he).2]
    _ = (E.filter (fun e => e.2 = m)).card * f m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Δ * f m := mul_le_mul_of_nonneg_right (hΔ m) (hf m)

/-- The same for the first label. -/
theorem sum_comp_fst_le {E : Finset (Λ × Λ)} {Δ : ℝ} {f : Λ → ℝ} (hf : ∀ l, 0 ≤ f l)
    (hΔ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Δ) :
    ∑ e ∈ E, f e.1 ≤ Δ * ∑ l ∈ E.image Prod.fst, f l := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := E.image Prod.fst)
    (fun e he => mem_image_of_mem _ he) (fun e => f e.1), mul_sum]
  refine sum_le_sum fun l _ => ?_
  calc ∑ e ∈ E.filter (fun e => e.1 = l), f e.1
      = ∑ _e ∈ E.filter (fun e => e.1 = l), f l := by
        refine sum_congr rfl fun e he => ?_
        rw [(mem_filter.1 he).2]
    _ = (E.filter (fun e => e.1 = l)).card * f l := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Δ * f l := mul_le_mul_of_nonneg_right (hΔ l) (hf l)

theorem sum_dens_snd_le {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Δ) :
    ∑ e ∈ E, dens P lab e.2 ≤ Δ :=
  calc ∑ e ∈ E, dens P lab e.2 ≤ Δ * ∑ m ∈ E.image Prod.snd, dens P lab m :=
        sum_comp_snd_le (fun m => dens_nonneg P lab m) hΔ
    _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left (sum_dens_le_one P lab _) hΔ0
    _ = Δ := mul_one Δ

theorem sum_dens_fst_le {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Δ) :
    ∑ e ∈ E, dens P lab e.1 ≤ Δ :=
  calc ∑ e ∈ E, dens P lab e.1 ≤ Δ * ∑ l ∈ E.image Prod.fst, dens P lab l :=
        sum_comp_fst_le (fun l => dens_nonneg P lab l) hΔ
    _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left (sum_dens_le_one P lab _) hΔ0
    _ = Δ := mul_one Δ

/-- If every label is the first member of at most `Δ` pairs of `E`, at most `|I| Δ` pairs of
`E` have their first label in `I`. -/
theorem card_filter_fst_mem_le {E : Finset (Λ × Λ)} {Δ : ℝ} (I : Finset Λ)
    (hΔ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Δ) :
    ((E.filter (fun e => e.1 ∈ I)).card : ℝ) ≤ I.card * Δ := by
  have hmaps : ((E.filter (fun e => e.1 ∈ I) : Finset (Λ × Λ)) : Set (Λ × Λ)).MapsTo
      Prod.fst I := by
    intro e he
    exact mem_coe.2 (mem_filter.1 (mem_coe.1 he)).2
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ l ∈ I, (((E.filter (fun e => e.1 ∈ I)).filter (fun e => e.1 = l)).card : ℝ)
      ≤ ∑ _l ∈ I, Δ := by
        refine sum_le_sum fun l _ => ?_
        refine le_trans ?_ (hΔ l)
        exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    _ = I.card * Δ := by rw [sum_const, nsmul_eq_mul]

/-! ### The relation as a disjoint union of products -/

variable [DecidableEq α]

/-- A set `Q` of pairs meets the relation in the disjoint union of its intersections with the
products of label classes. -/
theorem card_inter_rel (P : Finset α) (lab : α → Λ) (E : Finset (Λ × Λ))
    (Q : Finset (α × α)) :
    (Q ∩ rel P lab E).card = ∑ e ∈ E, (Q ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card := by
  have hmaps : ((Q ∩ rel P lab E : Finset (α × α)) : Set (α × α)).MapsTo
      (fun pq : α × α => (lab pq.1, lab pq.2)) E := by
    intro pq hpq
    exact mem_coe.2 (mem_rel.1 (mem_inter.1 (mem_coe.1 hpq)).2).2
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨l, m⟩ := e
  congr 1
  ext ⟨p, q⟩
  simp only [mem_filter, mem_inter, mem_rel, mem_product, mem_cls, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hQ, ⟨hp, hq⟩, _⟩, h1, h2⟩
    exact ⟨hQ, ⟨hp, h1⟩, ⟨hq, h2⟩⟩
  · rintro ⟨hQ, ⟨hp, h1⟩, ⟨hq, h2⟩⟩
    refine ⟨⟨hQ, ⟨hp, hq⟩, ?_⟩, h1, h2⟩
    rw [h1, h2]
    exact he

/-- The relation is a disjoint union of products of label classes. -/
theorem card_rel (P : Finset α) (lab : α → Λ) (E : Finset (Λ × Λ)) :
    (rel P lab E).card = ∑ e ∈ E, (cls P lab e.1).card * (cls P lab e.2).card := by
  have h := card_inter_rel P lab E (P ×ˢ P)
  rw [inter_eq_right.2 (rel_subset P lab E)] at h
  rw [h]
  refine sum_congr rfl fun e _ => ?_
  rw [inter_eq_right.2 (product_subset_product (cls_subset P lab e.1) (cls_subset P lab e.2)),
    card_product]

/-! ### Step 3: the passing pairs inside the relation -/

/-- **Step 3 of the count.** Suppose that the three lines of (22.2) hold on the products of
label classes that make up the relation: with constant `C₁` when both classes have relative
size at least `ε₁`, with constant `B` when both have relative size at least `ε₂`, and with
constant `B` and exponent `s` always. Suppose that the points of `P` carry at most `N`
labels and that every label is in at most `Δ` pairs of `E` on either side. Then the passing
pairs inside the relation number at most

  `C₁ ω |rel| + (N Δ B ε₂ ^ s + 2 Δ B ε₁) ω n²`.

In the manuscript `ε₁ = e^{-R^0.32}`, `ε₂ = e^{-R^30}`, `s = 0.95`, `B = R^C₀`,
`N = e^{R^11}` and `Δ = e^{O(R^0.01)}`, so the second term is `o(ω n²)`. -/
theorem card_pass_inter_rel_le
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass : Finset (α × α)}
    {ω C₁ B s ε₁ ε₂ Δ N : ℝ}
    (hP : 0 < P.card) (hω : 0 ≤ ω) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hΔ : 0 ≤ Δ)
    (hN : ((P.image lab).card : ℝ) ≤ N)
    (hΔ₁ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Δ)
    (hΔ₂ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Δ)
    (h₁ : ∀ e ∈ E, ε₁ ≤ dens P lab e.1 → ε₁ ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, ε₂ ≤ dens P lab e.1 → ε₂ ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) ^ s * (ω * (P.card : ℝ) ^ 2)) :
    ((pass ∩ rel P lab E).card : ℝ) ≤
      C₁ * ω * (rel P lab E).card
        + (N * Δ * B * ε₂ ^ s + 2 * Δ * B * ε₁) * (ω * (P.card : ℝ) ^ 2) := by
  have hnpos : (0 : ℝ) < P.card := by exact_mod_cast hP
  have hU0 : 0 ≤ ω * (P.card : ℝ) ^ 2 := by positivity
  have hεs : 0 ≤ ε₂ ^ s := Real.rpow_nonneg hε₂ s
  -- the bound for one product of label classes
  have hterm : ∀ e ∈ E, ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
      C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        + B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        + (if e.1 ∈ P.image lab then B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) else 0) := by
    intro e he
    have ha0 := dens_nonneg P lab e.1
    have hb0 := dens_nonneg P lab e.2
    have ha1 := dens_le_one P lab e.1
    have hb1 := dens_le_one P lab e.2
    have hite : 0 ≤ (if e.1 ∈ P.image lab then B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    have hT1 : 0 ≤ C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2) := by
      positivity
    have hT2 : 0 ≤ B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2) := by
      positivity
    by_cases hc1 : ε₁ ≤ dens P lab e.1 ∧ ε₁ ≤ dens P lab e.2
    · -- both classes are large: the first line of (22.2)
      have := h₁ e he hc1.1 hc1.2
      linarith
    by_cases hc2 : ε₂ ≤ dens P lab e.1 ∧ ε₂ ≤ dens P lab e.2
    · -- both at least `ε₂`, one below `ε₁`: the second line
      have h := h₂ e he hc2.1 hc2.2
      have hab : dens P lab e.1 * dens P lab e.2
          ≤ ε₁ * (dens P lab e.1 + dens P lab e.2) := by
        rcases not_and_or.1 hc1 with h' | h'
        · have h' := (not_le.1 h').le
          nlinarith
        · have h' := (not_le.1 h').le
          nlinarith
      have hle : B * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
          ≤ B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hB) hU0
        calc B * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
            ≤ B * (ε₁ * (dens P lab e.1 + dens P lab e.2)) * (ω * (P.card : ℝ) ^ 2) := h1
          _ = B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2) := by ring
      linarith
    · -- one class below `ε₂`: the third line, or an empty class
      by_cases hI : e.1 ∈ P.image lab
      · have h := h₃ e he
        have hab : dens P lab e.1 * dens P lab e.2 ≤ ε₂ := by
          rcases not_and_or.1 hc2 with h' | h'
          · have h' := (not_le.1 h').le
            nlinarith
          · have h' := (not_le.1 h').le
            nlinarith
        have hpow : (dens P lab e.1 * dens P lab e.2) ^ s ≤ ε₂ ^ s :=
          Real.rpow_le_rpow (mul_nonneg ha0 hb0) hab hs
        have hle : B * (dens P lab e.1 * dens P lab e.2) ^ s * (ω * (P.card : ℝ) ^ 2)
            ≤ B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) hU0
        rw [ite_eq_left hI]
        linarith
      · have hempty : cls P lab e.1 = ∅ := by
          rw [cls, filter_eq_empty_iff]
          intro p hp hlab
          exact hI (hlab ▸ mem_image_of_mem lab hp)
        rw [hempty, empty_product, inter_empty, card_empty, Nat.cast_zero, ite_eq_right hI]
        linarith
  -- the three sums
  have hsum1 : ∑ e ∈ E, C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
      = C₁ * ω * (rel P lab E).card := by
    rw [card_rel]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    unfold dens
    field_simp
  have hsum2 : ∑ e ∈ E, B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
      ≤ 2 * Δ * B * ε₁ * (ω * (P.card : ℝ) ^ 2) := by
    have h1 := sum_dens_fst_le (P := P) (lab := lab) hΔ hΔ₁
    have h2 := sum_dens_snd_le (P := P) (lab := lab) hΔ hΔ₂
    have heq : ∑ e ∈ E, B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        = B * ε₁ * (ω * (P.card : ℝ) ^ 2)
          * (∑ e ∈ E, dens P lab e.1 + ∑ e ∈ E, dens P lab e.2) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      ring
    rw [heq]
    have hc : 0 ≤ B * ε₁ * (ω * (P.card : ℝ) ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
    linarith
  have hsum3 : ∑ e ∈ E,
      (if e.1 ∈ P.image lab then B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) else 0)
      ≤ N * Δ * B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := card_filter_fst_mem_le (E := E) (P.image lab) hΔ₁
    have hc : 0 ≤ B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) := by positivity
    have hIN : ((P.image lab).card : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right hN hΔ
    have := mul_le_mul_of_nonneg_right (le_trans hcard hIN) hc
    linarith
  calc ((pass ∩ rel P lab E).card : ℝ)
      = ∑ e ∈ E, ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) := by
        rw [card_inter_rel]
        push_cast
        rfl
    _ ≤ ∑ e ∈ E, (C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        + B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        + (if e.1 ∈ P.image lab then B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) else 0)) :=
        sum_le_sum hterm
    _ = ∑ e ∈ E, C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        + ∑ e ∈ E, B * ε₁ * (dens P lab e.1 + dens P lab e.2) * (ω * (P.card : ℝ) ^ 2)
        + ∑ e ∈ E,
          (if e.1 ∈ P.image lab then B * ε₂ ^ s * (ω * (P.card : ℝ) ^ 2) else 0) := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ C₁ * ω * (rel P lab E).card
        + (N * Δ * B * ε₂ ^ s + 2 * Δ * B * ε₁) * (ω * (P.card : ℝ) ^ 2) := by
        rw [hsum1]
        linarith

/-! ### Step 1: the retained pairs outside the relation -/

section Colours

variable {β γ : Type*} [DecidableEq γ]

/-- The ordered pairs of elements of `T` of one colour. The pair of an element with itself
is included. In the manuscript these are the comparisons of segments of one colour. -/
def monoPairs (T : Finset β) (col : β → γ) : Finset (β × β) :=
  (T ×ˢ T).filter (fun st => col st.1 = col st.2)

/-- **The Cauchy–Schwarz inequality for colours.** If the elements of `T` have `K` colours,
at least `|T|² / K` ordered pairs of them have one colour. -/
theorem sq_card_le_card_image_mul (T : Finset β) (col : β → γ) :
    T.card ^ 2 ≤ (T.image col).card * (monoPairs T col).card := by
  have h1 : T.card = ∑ c ∈ T.image col, (T.filter (fun t => col t = c)).card :=
    card_eq_sum_card_image col T
  have hmaps : ((monoPairs T col : Finset (β × β)) : Set (β × β)).MapsTo
      (fun st => col st.1) (T.image col) := by
    intro st hst
    exact mem_coe.2 (mem_image_of_mem col
      (mem_product.1 (mem_filter.1 (mem_coe.1 hst)).1).1)
  have h2 : (monoPairs T col).card
      = ∑ c ∈ T.image col, (T.filter (fun t => col t = c)).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl fun c _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨s, t⟩
    simp only [monoPairs, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hs, ht⟩, hst⟩, hc⟩
      exact ⟨⟨hs, hc⟩, ⟨ht, hst.symm.trans hc⟩⟩
    · rintro ⟨⟨hs, hc⟩, ⟨ht, hc'⟩⟩
      exact ⟨⟨⟨hs, ht⟩, hc.trans hc'.symm⟩, hc⟩
  have h3 := sq_sum_le_card_mul_sum_sq (s := T.image col)
    (f := fun c => (T.filter (fun t => col t = c)).card)
  rw [h2]
  calc T.card ^ 2 = (∑ c ∈ T.image col, (T.filter (fun t => col t = c)).card) ^ 2 := by
        rw [← h1]
    _ ≤ (T.image col).card * ∑ c ∈ T.image col, (T.filter (fun t => col t = c)).card ^ 2 := by
        simpa using h3

end Colours

/-- **Step 1 of the count**, the arithmetic. Let `M` retained segments lie outside the
relation, with at most `K` colours and at most `Q` comparisons of one colour, so that
`M² ≤ K Q` by the Cauchy–Schwarz inequality. If `K ≤ D R^0.04`, `D ≤ C* n / √L`,
`Q ≤ c₂ ω n³ R^0.21` and `ω √L ≥ R^0.4`, then `M ≤ √(c₂ C* R^(-0.15)) ω n²`.

This is the only place in the count where the constant `C*` of the hypothesis on the number
of distances enters, and it enters a term that tends to `0` as `R → ∞`. -/
theorem outside_le {M K Q D n L R ω Cs c₂ : ℝ}
    (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hω : 0 < ω)
    (hCs : 0 ≤ Cs) (hc₂ : 0 ≤ c₂)
    (hCS : M ^ 2 ≤ K * Q)
    (hK : K ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * n / Real.sqrt L)
    (hQ : Q ≤ c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ)))
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    M ≤ Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) * (ω * n ^ 2) := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hr1 : 0 < R ^ (0.04 : ℝ) := Real.rpow_pos_of_pos hR _
  have hr2 : 0 < R ^ (0.21 : ℝ) := Real.rpow_pos_of_pos hR _
  have hr3 : 0 < R ^ (-0.15 : ℝ) := Real.rpow_pos_of_pos hR _
  have hmul1 : R ^ (0.04 : ℝ) * R ^ (0.21 : ℝ) = R ^ (0.25 : ℝ) := by
    rw [← Real.rpow_add hR]
    norm_num
  have hmul2 : R ^ (-0.15 : ℝ) * R ^ (0.4 : ℝ) = R ^ (0.25 : ℝ) := by
    rw [← Real.rpow_add hR]
    norm_num
  have hQmax : 0 ≤ c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ)) := by positivity
  -- `M² ≤ c₂ C* ω n⁴ R^0.25 / √L`
  have h1 : M ^ 2 ≤ Cs * n / Real.sqrt L * R ^ (0.04 : ℝ)
      * (c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ))) := by
    calc M ^ 2 ≤ K * Q := hCS
      _ ≤ K * (c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ))) := mul_le_mul_of_nonneg_left hQ hK0
      _ ≤ D * R ^ (0.04 : ℝ) * (c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ))) :=
          mul_le_mul_of_nonneg_right hK hQmax
      _ ≤ Cs * n / Real.sqrt L * R ^ (0.04 : ℝ) * (c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hr1.le) hQmax
  have h2 : Cs * n / Real.sqrt L * R ^ (0.04 : ℝ) * (c₂ * (ω * n ^ 3 * R ^ (0.21 : ℝ)))
      = c₂ * Cs * ω * n ^ 4 * (R ^ (0.25 : ℝ) / Real.sqrt L) := by
    rw [← hmul1]
    field_simp
  -- `R^0.25 / √L ≤ R^(-0.15) ω`
  have h3 : R ^ (0.25 : ℝ) / Real.sqrt L ≤ R ^ (-0.15 : ℝ) * ω := by
    rw [div_le_iff₀ hsL, ← hmul2]
    calc R ^ (-0.15 : ℝ) * R ^ (0.4 : ℝ) ≤ R ^ (-0.15 : ℝ) * (ω * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hωL hr3.le
      _ = R ^ (-0.15 : ℝ) * ω * Real.sqrt L := by ring
  have h4 : M ^ 2 ≤ c₂ * Cs * R ^ (-0.15 : ℝ) * (ω * n ^ 2) ^ 2 := by
    have hc : 0 ≤ c₂ * Cs * ω * n ^ 4 := by positivity
    calc M ^ 2 ≤ c₂ * Cs * ω * n ^ 4 * (R ^ (0.25 : ℝ) / Real.sqrt L) := h2 ▸ h1
      _ ≤ c₂ * Cs * ω * n ^ 4 * (R ^ (-0.15 : ℝ) * ω) := mul_le_mul_of_nonneg_left h3 hc
      _ = c₂ * Cs * R ^ (-0.15 : ℝ) * (ω * n ^ 2) ^ 2 := by ring
  have hX : 0 ≤ c₂ * Cs * R ^ (-0.15 : ℝ) := by positivity
  have hU : 0 ≤ ω * n ^ 2 := by positivity
  calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM).symm
    _ ≤ Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ) * (ω * n ^ 2) ^ 2) := Real.sqrt_le_sqrt h4
    _ = Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) * (ω * n ^ 2) := by
        rw [Real.sqrt_mul hX, Real.sqrt_sq hU]

/-! ### Step 4: a point with many partners -/

/-- **Step 4 of the count.** Some point `q` of `P` is the second member of at least
`|rel| / |P|` pairs of the relation. -/
theorem exists_card_rel_le {P : Finset α} (hP : P.Nonempty) (lab : α → Λ)
    (E : Finset (Λ × Λ)) :
    ∃ q ∈ P, (rel P lab E).card ≤ P.card * (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
  have hmaps : ((rel P lab E : Finset (α × α)) : Set (α × α)).MapsTo Prod.snd P := by
    intro pq hpq
    exact mem_coe.2 (mem_rel.1 (mem_coe.1 hpq)).1.2
  have hfib : ∀ q ∈ P, ((rel P lab E).filter (fun pq => pq.2 = q)).card
      = (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
    intro q hq
    rw [← card_image_of_injective (P.filter (fun p => (lab p, lab q) ∈ E))
      (f := fun p => (p, q)) (fun a b h => (Prod.ext_iff.1 h).1)]
    congr 1
    ext ⟨p, q'⟩
    simp only [mem_filter, mem_rel, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, hE⟩, rfl⟩
      exact ⟨p, ⟨hp, hE⟩, rfl, rfl⟩
    · rintro ⟨p', ⟨hp, hE⟩, rfl, rfl⟩
      exact ⟨⟨⟨hp, hq⟩, hE⟩, rfl⟩
  have hsum : (rel P lab E).card
      = ∑ q ∈ P, (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    exact sum_congr rfl hfib
  obtain ⟨q, hq, hmax⟩ :=
    exists_max_image P (fun q => (P.filter (fun p => (lab p, lab q) ∈ E)).card) hP
  refine ⟨q, hq, ?_⟩
  rw [hsum]
  calc ∑ q' ∈ P, (P.filter (fun p => (lab p, lab q') ∈ E)).card
      ≤ ∑ _q' ∈ P, (P.filter (fun p => (lab p, lab q) ∈ E)).card := sum_le_sum hmax
    _ = P.card * (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
        rw [sum_const, smul_eq_mul]

/-! ### The count as a whole -/

/-- **From retained pairs to points**: Steps 3 and 4. Under the hypotheses of
`card_pass_inter_rel_le`, let `S` be a set of at least `θ ω n²` passing pairs (the retained
pairs), of which at most `η ω n²` lie outside the relation. Then some point `q` of `P` has

  `(θ - η - N Δ B ε₂ ^ s - 2 Δ B ε₁) n ≤ C₁ · #{p ∈ P : (p, q) in the relation}`. -/
theorem pairs_to_points
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass S : Finset (α × α)}
    {ω θ η C₁ B s ε₁ ε₂ Δ N : ℝ}
    (hP : 0 < P.card) (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hΔ : 0 ≤ Δ)
    (hN : ((P.image lab).card : ℝ) ≤ N)
    (hΔ₁ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Δ)
    (hΔ₂ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Δ)
    (h₁ : ∀ e ∈ E, ε₁ ≤ dens P lab e.1 → ε₁ ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, ε₂ ≤ dens P lab e.1 → ε₂ ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) ^ s * (ω * (P.card : ℝ) ^ 2))
    (hS : S ⊆ pass)
    (hθ : θ * (ω * (P.card : ℝ) ^ 2) ≤ S.card)
    (hη : ((S \ rel P lab E).card : ℝ) ≤ η * (ω * (P.card : ℝ) ^ 2)) :
    ∃ q ∈ P, (θ - η - N * Δ * B * ε₂ ^ s - 2 * Δ * B * ε₁) * P.card
      ≤ C₁ * (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
  have hnpos : (0 : ℝ) < P.card := by exact_mod_cast hP
  have h3 := card_pass_inter_rel_le hP hω.le hC₁ hB hs hε₁ hε₂ hΔ hN hΔ₁ hΔ₂ h₁ h₂ h₃
  -- the retained pairs inside the relation are passing pairs inside the relation
  have hsplit : (S.card : ℝ) = (S \ rel P lab E).card + (S ∩ rel P lab E).card := by
    exact_mod_cast (card_sdiff_add_card_inter S (rel P lab E)).symm
  have hin : ((S ∩ rel P lab E).card : ℝ) ≤ (pass ∩ rel P lab E).card := by
    exact_mod_cast card_le_card (inter_subset_inter hS (Subset.refl _))
  -- `(θ - η - errors) n² ≤ C₁ |rel|`
  have hrel : (θ - η - N * Δ * B * ε₂ ^ s - 2 * Δ * B * ε₁) * (P.card : ℝ) ^ 2
      ≤ C₁ * (rel P lab E).card := by
    have h : ω * ((θ - η - N * Δ * B * ε₂ ^ s - 2 * Δ * B * ε₁) * (P.card : ℝ) ^ 2)
        ≤ ω * (C₁ * (rel P lab E).card) := by nlinarith
    exact le_of_mul_le_mul_left h hω
  obtain ⟨q, hq, hle⟩ := exists_card_rel_le (card_pos.1 hP) lab E
  refine ⟨q, hq, ?_⟩
  have hle' : ((rel P lab E).card : ℝ)
      ≤ P.card * (P.filter (fun p => (lab p, lab q) ∈ E)).card := by exact_mod_cast hle
  have h : (P.card : ℝ) * ((θ - η - N * Δ * B * ε₂ ^ s - 2 * Δ * B * ε₁) * P.card)
      ≤ P.card * (C₁ * (P.filter (fun p => (lab p, lab q) ∈ E)).card) := by
    have := mul_le_mul_of_nonneg_left hle' hC₁
    nlinarith
  exact le_of_mul_le_mul_left h hnpos

section Coloured

variable {γ : Type*} [DecidableEq γ]

/-- **Lemma 1 of the report in finite form**: Steps 1, 3 and 4 together. `S` is the set of
retained pairs, at least `θ ω n²` of them, all passing; `col` is their colouring, with at
most `D R^0.04` colours, where `D ≤ C* n / √L`; at most `c₂ ω n³ R^0.21` comparisons of one
colour are between retained pairs outside the relation; and `ω √L ≥ R^0.4`. With the
hypotheses of `card_pass_inter_rel_le` on the labels and on the passing pairs, some point
`q` of `P` has

  `(θ - √(c₂ C* R^(-0.15)) - N Δ B ε₂ ^ s - 2 Δ B ε₁) n ≤ C₁ · #{p ∈ P : (p, q) in the relation}`.

The constant `C*` occurs only under the square root. -/
theorem pairs_to_points_coloured
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass S : Finset (α × α)}
    {col : α × α → γ}
    {ω θ C₁ B s ε₁ ε₂ Δ N D L R Cs c₂ : ℝ}
    (hP : 0 < P.card) (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hΔ : 0 ≤ Δ)
    (hL : 0 < L) (hR : 0 < R) (hCs : 0 ≤ Cs) (hc₂ : 0 ≤ c₂)
    (hN : ((P.image lab).card : ℝ) ≤ N)
    (hΔ₁ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Δ)
    (hΔ₂ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Δ)
    (h₁ : ∀ e ∈ E, ε₁ ≤ dens P lab e.1 → ε₁ ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, ε₂ ≤ dens P lab e.1 → ε₂ ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        B * (dens P lab e.1 * dens P lab e.2) ^ s * (ω * (P.card : ℝ) ^ 2))
    (hS : S ⊆ pass)
    (hθ : θ * (ω * (P.card : ℝ) ^ 2) ≤ S.card)
    (hcol : ((S.image col).card : ℝ) ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * P.card / Real.sqrt L)
    (hQ : ((monoPairs (S \ rel P lab E) col).card : ℝ)
      ≤ c₂ * (ω * (P.card : ℝ) ^ 3 * R ^ (0.21 : ℝ)))
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    ∃ q ∈ P, (θ - Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) - N * Δ * B * ε₂ ^ s
        - 2 * Δ * B * ε₁) * P.card
      ≤ C₁ * (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
  have hCS : (((S \ rel P lab E).card : ℝ)) ^ 2
      ≤ (((S \ rel P lab E).image col).card : ℝ) * (monoPairs (S \ rel P lab E) col).card := by
    exact_mod_cast sq_card_le_card_image_mul (S \ rel P lab E) col
  have hK : (((S \ rel P lab E).image col).card : ℝ) ≤ D * R ^ (0.04 : ℝ) :=
    le_trans (by exact_mod_cast card_le_card (image_subset_image sdiff_subset)) hcol
  have hη := outside_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hP : (0 : ℝ) < P.card) hL hR hω hCs hc₂ hCS hK hD hQ hωL
  exact pairs_to_points hP hω hC₁ hB hs hε₁ hε₂ hΔ hN hΔ₁ hΔ₂ h₁ h₂ h₃ hS hθ hη

end Coloured

/-! ### The bound (22.2) for all pairs of subsets -/

/-- The bound (22.2) of the manuscript for the passing pairs, as it is stated there: for all
subsets `P₁`, `P₂` of `P`, of relative sizes `x₁ = |P₁| / n` and `x₂ = |P₂| / n`,

  `|(P₁ × P₂) ∩ pass| / (ω n²) ≤ C₁ x₁ x₂` if `min (x₁, x₂) ≥ ε₁`,
  `… ≤ B x₁ x₂` if `min (x₁, x₂) ≥ ε₂`, and `… ≤ B (x₁ x₂) ^ s` always.

It is written here without the division by `ω n²`. -/
def PassBound (P : Finset α) (pass : Finset (α × α)) (ω C₁ B s ε₁ ε₂ : ℝ) : Prop :=
  ∀ P₁ ⊆ P, ∀ P₂ ⊆ P,
    (ε₁ ≤ (P₁.card : ℝ) / P.card → ε₁ ≤ (P₂.card : ℝ) / P.card →
      ((pass ∩ (P₁ ×ˢ P₂)).card : ℝ) ≤
        C₁ * ((P₁.card : ℝ) / P.card * ((P₂.card : ℝ) / P.card)) * (ω * (P.card : ℝ) ^ 2)) ∧
    (ε₂ ≤ (P₁.card : ℝ) / P.card → ε₂ ≤ (P₂.card : ℝ) / P.card →
      ((pass ∩ (P₁ ×ˢ P₂)).card : ℝ) ≤
        B * ((P₁.card : ℝ) / P.card * ((P₂.card : ℝ) / P.card)) * (ω * (P.card : ℝ) ^ 2)) ∧
    ((pass ∩ (P₁ ×ˢ P₂)).card : ℝ) ≤
      B * ((P₁.card : ℝ) / P.card * ((P₂.card : ℝ) / P.card)) ^ s * (ω * (P.card : ℝ) ^ 2)

/-- The bound (22.2) for all pairs of subsets gives the three hypotheses of
`card_pass_inter_rel_le` on the products of label classes. -/
theorem PassBound.on_classes {P : Finset α} {pass : Finset (α × α)} {ω C₁ B s ε₁ ε₂ : ℝ}
    (h : PassBound P pass ω C₁ B s ε₁ ε₂) (lab : α → Λ) (l m : Λ) :
    (ε₁ ≤ dens P lab l → ε₁ ≤ dens P lab m →
      ((pass ∩ (cls P lab l ×ˢ cls P lab m)).card : ℝ) ≤
        C₁ * (dens P lab l * dens P lab m) * (ω * (P.card : ℝ) ^ 2)) ∧
    (ε₂ ≤ dens P lab l → ε₂ ≤ dens P lab m →
      ((pass ∩ (cls P lab l ×ˢ cls P lab m)).card : ℝ) ≤
        B * (dens P lab l * dens P lab m) * (ω * (P.card : ℝ) ^ 2)) ∧
    ((pass ∩ (cls P lab l ×ˢ cls P lab m)).card : ℝ) ≤
      B * (dens P lab l * dens P lab m) ^ s * (ω * (P.card : ℝ) ^ 2) :=
  h (cls P lab l) (cls_subset P lab l) (cls P lab m) (cls_subset P lab m)

/-! ### The count with the parameters of the manuscript -/

/-- The products with a side of relative size below `e^{-R^30}`: for `R ≥ 2 (c + C₀ + 2)`,

  `e^{R^11} · e^{c R^0.01} · R^C₀ · (e^{-R^30})^0.95 ≤ e^{-R}`. -/
theorem error_small_classes {R c C₀ : ℝ} (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hR : 2 * (c + C₀ + 2) ≤ R) :
    Real.exp (R ^ 11) * Real.exp (c * R ^ (0.01 : ℝ)) * R ^ C₀
        * Real.exp (-R ^ 30) ^ (0.95 : ℝ)
      ≤ Real.exp (-R) := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have e1 : Real.exp (-R ^ 30) ^ (0.95 : ℝ) = Real.exp (-R ^ 30 * 0.95) :=
    (Real.exp_mul _ _).symm
  have e2 : R ^ C₀ ≤ Real.exp (R * C₀) := by
    rw [Real.rpow_def_of_pos hR0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Real.log_le_self hR0.le) hC₀)
  have e3 : Real.exp (c * R ^ (0.01 : ℝ)) ≤ Real.exp (c * R) := by
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ hc
    calc R ^ (0.01 : ℝ) ≤ R ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  have hexp : R ^ 11 + c * R + R * C₀ + -R ^ 30 * 0.95 ≤ -R := by
    have h29 : (0 : ℝ) ≤ R ^ 29 := by positivity
    have h30pos : (0 : ℝ) ≤ R ^ 30 := by positivity
    have h11 : R ^ 11 ≤ R ^ 29 := pow_le_pow_right₀ hR1 (by norm_num)
    have h1 : R ≤ R ^ 29 := le_self_pow₀ hR1 (by norm_num)
    have h30 : R ^ 30 = R * R ^ 29 := by ring
    have hk : 0 ≤ c + C₀ + 1 := by linarith
    have hA := mul_le_mul_of_nonneg_left h1 hk
    have hB := mul_le_mul_of_nonneg_right hR h29
    nlinarith
  have hab : Real.exp (c * R ^ (0.01 : ℝ)) * R ^ C₀ ≤ Real.exp (c * R) * Real.exp (R * C₀) :=
    mul_le_mul e3 e2 (Real.rpow_nonneg hR0.le _) (Real.exp_nonneg _)
  calc Real.exp (R ^ 11) * Real.exp (c * R ^ (0.01 : ℝ)) * R ^ C₀
        * Real.exp (-R ^ 30) ^ (0.95 : ℝ)
      = Real.exp (R ^ 11) * (Real.exp (c * R ^ (0.01 : ℝ)) * R ^ C₀)
        * Real.exp (-R ^ 30 * 0.95) := by
        rw [e1]
        ring
    _ ≤ Real.exp (R ^ 11) * (Real.exp (c * R) * Real.exp (R * C₀))
        * Real.exp (-R ^ 30 * 0.95) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = Real.exp (R ^ 11 + c * R + R * C₀ + -R ^ 30 * 0.95) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp (-R) := Real.exp_le_exp.2 hexp

/-- The other products with a side of relative size below `e^{-R^0.32}`: for
`R^0.01 ≥ c + 100 C₀ + 1`, that is, for `R ≥ (c + 100 C₀ + 1)^100`,

  `2 · e^{c R^0.01} · R^C₀ · e^{-R^0.32} ≤ 2 e^{-R^0.01}`. -/
theorem error_medium_classes {R c C₀ : ℝ} (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hR0 : 0 < R)
    (hR : c + 100 * C₀ + 1 ≤ R ^ (0.01 : ℝ)) :
    2 * Real.exp (c * R ^ (0.01 : ℝ)) * R ^ C₀ * Real.exp (-R ^ (0.32 : ℝ))
      ≤ 2 * Real.exp (-R ^ (0.01 : ℝ)) := by
  have hκ1 : 1 ≤ c + 100 * C₀ + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = R ^ (0.01 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.rpow_pos_of_pos hR0 _
  have htκ : c + 100 * C₀ + 1 ≤ t := by
    rw [ht]
    exact hR
  have ht1 : 1 ≤ t := le_trans hκ1 htκ
  have e32 : R ^ (0.32 : ℝ) = t ^ 32 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have elog : Real.log R = 100 * Real.log t := by
    rw [ht, Real.log_rpow hR0]
    ring
  have e2 : R ^ C₀ ≤ Real.exp (100 * t * C₀) := by
    rw [Real.rpow_def_of_pos hR0, elog]
    apply Real.exp_le_exp.2
    have h := Real.log_le_self ht0.le
    nlinarith
  have hexp : c * t + 100 * t * C₀ + -t ^ 32 ≤ -t := by
    have h31 : t ≤ t ^ 31 := le_self_pow₀ ht1 (by norm_num)
    have h32 : t ^ 32 = t * t ^ 31 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h31 ht0.le, mul_le_mul_of_nonneg_right htκ ht0.le]
  rw [← ht, e32]
  calc 2 * Real.exp (c * t) * R ^ C₀ * Real.exp (-t ^ 32)
      ≤ 2 * Real.exp (c * t) * Real.exp (100 * t * C₀) * Real.exp (-t ^ 32) := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left e2 (Real.exp_nonneg (c * t))) (Real.exp_nonneg (-t ^ 32))
        linarith
    _ = 2 * Real.exp (c * t + 100 * t * C₀ + -t ^ 32) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ 2 * Real.exp (-t) := by
        have h := Real.exp_le_exp.2 hexp
        linarith

section Explicit

variable {γ : Type*} [DecidableEq γ]

/-- **Lemma 1 of the report with the parameters of the manuscript.** In
`pairs_to_points_coloured` take `ε₁ = e^{-R^0.32}`, `ε₂ = e^{-R^30}`, `s = 0.95`,
`B = R^C₀`, at most `e^{R^11}` labels, and every label in at most `e^{c R^0.01}` pairs of
`E` on either side. Then for every `R` with `R ≥ 2 (c + C₀ + 2)` and
`R^0.01 ≥ c + 100 C₀ + 1`, that is, for `R ≥ max (2 (c + C₀ + 2), (c + 100 C₀ + 1)^100)`, some
point `q` of `P` has

  `(θ - √(c₂ C* R^(-0.15)) - e^{-R} - 2 e^{-R^0.01}) n ≤ C₁ · #{p ∈ P : (p, q) in the relation}`.

By `tendsto_error` the three error terms tend to `0` as `R → ∞`, for fixed `c₂` and `C*`. So
the proportion of points is `θ / C₁ - o(1)`: with `θ = 9/10 - o(1)` and `C₁ = 1 + o(1)` it is
`9/10 - o(1)`, for every fixed constant `C*`. -/
theorem pairs_to_points_explicit
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass S : Finset (α × α)}
    {col : α × α → γ}
    {ω θ C₁ c C₀ D L R Cs c₂ : ℝ}
    (hP : 0 < P.card) (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hL : 0 < L) (hCs : 0 ≤ Cs) (hc₂ : 0 ≤ c₂)
    (hR₁ : 2 * (c + C₀ + 2) ≤ R) (hR₂ : c + 100 * C₀ + 1 ≤ R ^ (0.01 : ℝ))
    (hN : ((P.image lab).card : ℝ) ≤ Real.exp (R ^ 11))
    (hΔ₁ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Real.exp (c * R ^ (0.01 : ℝ)))
    (hΔ₂ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Real.exp (c * R ^ (0.01 : ℝ)))
    (h₁ : ∀ e ∈ E, Real.exp (-R ^ (0.32 : ℝ)) ≤ dens P lab e.1 →
      Real.exp (-R ^ (0.32 : ℝ)) ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, Real.exp (-R ^ 30) ≤ dens P lab e.1 →
      Real.exp (-R ^ 30) ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        R ^ C₀ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        R ^ C₀ * (dens P lab e.1 * dens P lab e.2) ^ (0.95 : ℝ) * (ω * (P.card : ℝ) ^ 2))
    (hS : S ⊆ pass)
    (hθ : θ * (ω * (P.card : ℝ) ^ 2) ≤ S.card)
    (hcol : ((S.image col).card : ℝ) ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * P.card / Real.sqrt L)
    (hQ : ((monoPairs (S \ rel P lab E) col).card : ℝ)
      ≤ c₂ * (ω * (P.card : ℝ) ^ 3 * R ^ (0.21 : ℝ)))
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    ∃ q ∈ P, (θ - Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) - Real.exp (-R)
        - 2 * Real.exp (-R ^ (0.01 : ℝ))) * P.card
      ≤ C₁ * (P.filter (fun p => (lab p, lab q) ∈ E)).card := by
  have hR0 : 0 < R := by linarith
  obtain ⟨q, hq, h⟩ := pairs_to_points_coloured hP hω hC₁ (Real.rpow_nonneg hR0.le C₀)
    (by norm_num : (0 : ℝ) ≤ 0.95) (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_nonneg _)
    hL hR0 hCs hc₂ hN hΔ₁ hΔ₂ h₁ h₂ h₃ hS hθ hcol hD hQ hωL
  refine ⟨q, hq, le_trans ?_ h⟩
  have e1 := error_small_classes hc hC₀ hR₁
  have e2 := error_medium_classes hc hC₀ hR0 hR₂
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

end Explicit

/-- The error terms of `pairs_to_points_explicit` tend to `0` as `R → ∞`, for fixed `c₂` and
fixed `C*`. -/
theorem tendsto_error (c₂ Cs : ℝ) :
    Filter.Tendsto (fun R : ℝ => Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)) + Real.exp (-R)
      + 2 * Real.exp (-R ^ (0.01 : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun R : ℝ => R ^ (-0.15 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.15)
  have h2 : Filter.Tendsto (fun R : ℝ => Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (h1.const_mul (c₂ * Cs)).sqrt
    simpa using h
  have h3 : Filter.Tendsto (fun R : ℝ => Real.exp (-R)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h4 : Filter.Tendsto (fun R : ℝ => Real.exp (-R ^ (0.01 : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01))
  have h := (h2.add h3).add (h4.const_mul 2)
  simpa using h

end ArithmeticRigidity.AssertionB

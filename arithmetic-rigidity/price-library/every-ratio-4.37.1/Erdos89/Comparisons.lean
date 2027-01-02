module

public import Erdos89.Basic

@[expose] public section

/-!
# Equal-color comparisons and the law of §2.2

A single finite lemma covers the unsieved segments and the later comparison
count with an extra color. The random experiment first chooses a point of S
uniformly, then resamples within its fiber, also uniformly.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89

variable {α β : Type*} [DecidableEq β]

/-- Ordered pairs in S with matching labels. -/
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2

theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]

theorem comparisons_mono {S T : Finset α} (h : S ⊆ T) (f : α → β) :
    comparisons S f ⊆ comparisons T f := by
  intro z hz
  obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h hx,h hy,e⟩

/-- A comparison over a color consists of two arbitrary members of its fiber. -/
theorem comparisons_fiber (S : Finset α) (f : α → β) (b : β) :
    ((comparisons S f).filter fun z => f z.1 = b) =
      (S.filter (fun x => f x = b)) ×ˢ (S.filter (fun x => f x = b)) := by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩

theorem comparisons_card {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x => f x = b).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := B)
    (s := comparisons S f) (fun z hz => h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _ => by rw [comparisons_fiber, card_product, sq]

/-- The finite Cauchy–Schwarz step in the introduction and in §27. -/
theorem comparisons_cs {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    S.card ^ 2 ≤ B.card * (comparisons S f).card := by
  rw [comparisons_card h, card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h]
  exact sq_sum_le_card_mul_sum_sq

/-- Sum a class function over the ordered comparisons of a subset. -/
theorem comparisons_sum {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) (w : β → ℝ) :
    ∑ z ∈ comparisons S f, w (f z.1) =
      ∑ b ∈ B, ((S.filter fun x => f x = b).card : ℝ) ^ 2 * w b := by
  have hm : ∀ z ∈ comparisons S f, (fun z : α × α => f z.1) z ∈ B :=
    fun z hz => h _ (mem_comparisons.mp hz).1
  rw [← sum_fiberwise_of_maps_to' hm w]
  refine sum_congr rfl fun b _ => ?_
  rw [comparisons_fiber, sum_const, nsmul_eq_mul, card_product,Nat.cast_mul,sq]

def labelWeight (S : Finset α) (f : α → β) (b : β) : ℝ :=
  ((S.card : ℝ) * (S.filter fun x => f x = b).card)⁻¹

/-- On the support of comparisons, this is the resampling probability Π₀. -/
def prob (S : Finset α) (f : α → β) (z : α × α) : ℝ :=
  labelWeight S f (f z.1)

theorem prob_nonneg (S : Finset α) (f : α → β) (z : α × α) :
    0 ≤ prob S f z := by
  unfold prob labelWeight
  positivity

theorem prob_swap {S : Finset α} {f : α → β} {z : α × α}
    (h : z ∈ comparisons S f) : prob S f z.swap = prob S f z := by
  simp only [prob, Prod.fst_swap,(mem_comparisons.mp h).2.2]

theorem prob_fst (S : Finset α) (f : α → β) {x : α} (hx : x ∈ S) :
    ∑ z ∈ (comparisons S f).filter (fun z => z.1 = x), prob S f z =
      (S.card : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < (S.filter fun y => f y = f x).card := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have h : ((comparisons S f).filter fun z => z.1 = x) =
      ({x} : Finset α) ×ˢ (S.filter fun y => f y = f x) := by
    ext z
    simp only [mem_filter,mem_comparisons,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨_,hy,e⟩,hx'⟩
      exact ⟨hx',hy,e.symm.trans (congrArg f hx')⟩
    · rintro ⟨hx',hy,e⟩
      exact ⟨⟨hx' ▸ hx,hy,(congrArg f hx').trans e.symm⟩,hx'⟩
  rw [h,sum_product,sum_singleton]
  simp only [prob,labelWeight,sum_const,nsmul_eq_mul,mul_inv_rev]
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne',one_mul]

theorem prob_total {S : Finset α} (hS : S.Nonempty) (f : α → β) :
    ∑ z ∈ comparisons S f, prob S f z = 1 := by
  have h : ∀ z ∈ comparisons S f, z.1 ∈ S := fun _ hz => (mem_comparisons.mp hz).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) h]
  calc
    _ = ∑ _x ∈ S, (S.card : ℝ)⁻¹ := sum_congr rfl fun _ hx => prob_fst S f hx
    _ = 1 := by
      rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀]
      exact_mod_cast (card_pos.mpr hS).ne'

/-- Exactly one contribution of 1 / |S|² for every nonempty label. -/
theorem prob_sq_sum (S : Finset α) (f : α → β) :
    ∑ z ∈ comparisons S f, prob S f z ^ 2 = ((S.image f).card : ℝ) / (S.card : ℝ)^2 := by
  have h : ∀ x ∈ S, f x ∈ S.image f := fun _ hx => mem_image_of_mem f hx
  unfold prob
  rw [comparisons_sum h (fun b => labelWeight S f b ^ 2)]
  calc
    _ = ∑ _b ∈ S.image f, ((S.card : ℝ)^2)⁻¹ := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have hp : (0 : ℝ) < (S.filter fun y => f y = f x).card := by
        exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      unfold labelWeight
      rw [inv_pow, mul_pow,mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]

/-- Cauchy–Schwarz for a specified event in the comparison space. -/
theorem prob_event {S : Finset α} {f : α → β} {E : Finset (α × α)}
    (hE : E ⊆ comparisons S f) :
    (∑ z ∈ E, prob S f z) ^ 2 ≤
      (E.card : ℝ) * (((S.image f).card : ℝ) / (S.card : ℝ)^2) := by
  rw [← prob_sq_sum]
  apply le_trans (sq_sum_le_card_mul_sum_sq (s := E) (f := prob S f))
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)) (by positivity)

/-- If the first and second segments are both required to lie in A, the
probability is at least the square of its density. The proof sums a
completed square in each fiber. -/
theorem prob_both {S A : Finset α} (h : A ⊆ S) (f : α → β) :
    ((A.card : ℝ) / S.card) ^ 2 ≤ ∑ z ∈ comparisons A f, prob S f z := by
  by_cases he : S.Nonempty
  · have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr he
    let B := S.image f
    let N : ℝ := S.card
    let M : ℝ := A.card
    let s (b : β) : ℝ := (S.filter fun x => f x = b).card
    let a (b : β) : ℝ := (A.filter fun x => f x = b).card
    have hs : ∀ x ∈ S, f x ∈ B := fun _ hx => mem_image_of_mem f hx
    have ha : ∀ x ∈ A, f x ∈ B := fun _ hx => mem_image_of_mem f (h hx)
    have hsumS : ∑ b ∈ B, s b = N := by
      unfold s N
      exact_mod_cast (card_eq_sum_card_fiberwise (s := S) (f := f) (t := B) hs).symm
    have hsumA : ∑ b ∈ B, a b = M := by
      unfold a M
      exact_mod_cast (card_eq_sum_card_fiberwise (s := A) (f := f) (t := B) ha).symm
    have hn' : 0 < N := hn
    unfold prob
    rw [comparisons_sum ha (labelWeight S f)]
    calc
      (M / N)^2 = ∑ b ∈ B, ((2 * M / N^2) * a b - (M^2 / N^3) * s b) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsumS,hsumA]
        field_simp
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        have hp : 0 < s b := by
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
          unfold s
          exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
        change _ ≤ (a b)^2 * (N * s b)⁻¹
        field_simp
        nlinarith only [sq_nonneg (N * a b - M * s b)]
  · have h0 := not_nonempty_iff_eq_empty.mp he
    subst S
    have ha0 := subset_empty.mp h
    subst A
    simp [comparisons]

section Distances

variable {X : Type*} [MetricSpace X]

def lengthOf (p : X × X) : ℝ := dist p.1 p.2

def energy (P : Finset X) : ℕ := (comparisons P.offDiag lengthOf).card

theorem energy_eq (P : Finset X) :
    energy P = ∑ d ∈ distanceSet P, (P.offDiag.filter fun p => dist p.1 p.2 = d).card ^ 2 :=
  comparisons_card (f := lengthOf) (fun _ hx => mem_image_of_mem _ hx)

theorem energy_inequality (P : Finset X) :
    P.offDiag.card ^ 2 ≤ distinctDistances P * energy P :=
  comparisons_cs (f := lengthOf) (B := distanceSet P) (fun _ hx => mem_image_of_mem _ hx)

theorem segment_prob_sq (P : Finset X) :
    ∑ z ∈ comparisons P.offDiag lengthOf, prob P.offDiag lengthOf z ^ 2 =
      (distinctDistances P : ℝ) / (P.offDiag.card : ℝ) ^ 2 :=
  prob_sq_sum _ _

end Distances
end Erdos89

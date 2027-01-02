module

public import Erdos89.Selective

@[expose] public section

/-!
# A weighted partition of potential matches

The weight of a part accounts for its size and the contribution of
small multiplicities. Only the total weight *seen by a motion* enters
the estimate. In particular the two sets of parent cells need not have
comparable cardinalities.
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {ι : Type*} [DecidableEq ι] {C H δ D : ℝ}
    {P : Finset ℂ} {G : Finset Motion} {E : Finset Segment} {g : Motion}


def loadPart (P : Finset ℂ) (H : ℝ) (E : Finset Segment) :=
  Real.sqrt E.card + 2*(P.card/H)

def largePart (P : Finset ℂ) (H : ℝ) (E : Finset Segment) (g : Motion) :=
  if H ≤ pop E g then pop E g ^ 2 / loadPart P H E else 0

theorem load_pos (hp : 0 < P.card) (hH : 2 ≤ H) (E : Finset Segment) :
    0 < loadPart P H E := by
  have h : 0 < H := by linarith
  unfold loadPart
  positivity

theorem SparseCount.large_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hp : 0 < P.card)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P) :
    ∑ g ∈ G, largePart P H E g ≤ 16*C*L P.card * E.card := by
  unfold largePart
  rw [← sum_filter,← sum_div,div_le_iff₀ (load_pos hp hH E)]
  exact (hC.middle_high hc hH (fun _ hx => hg _ (mem_filter.mp hx).1) he
    (fun _ hx => (mem_filter.mp hx).2)).trans_eq (by unfold loadPart; ring)

theorem low_load (hH : 2 ≤ H) (hp : 0 < P.card) (hg : Middle P H g) (h : pop E g < H) :
    pop E g * P.card ≤ loadPart P H E * mass P g := by
  have h₁ : 0 < H := by linarith
  calc
    _ ≤ H * P.card := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)
    _ = (P.card/H) * H^2 := by field_simp
    _ ≤ _ := mul_le_mul (by unfold loadPart; linarith [Real.sqrt_nonneg (E.card:ℝ),
      show 0 ≤ (P.card:ℝ)/H by positivity]) hg.2.1 (sq_nonneg _) (load_pos hp hH _).le

theorem part_moment {I J : Finset ι} (A : ι → Finset Segment)
    (hH : 2 ≤ H) (hp : 0 < P.card) (hg : Middle P H g)
    (hs : I ⊆ J)
    (hb : ∑ i ∈ I, loadPart P H (A i) ≤ D*P.card) (hd : 0 ≤ D) :
    (∑ i ∈ I, pop (A i) g)^2 ≤
      2*(D*mass P g)^2 + 2*(D*P.card)*∑ i ∈ J, largePart P H (A i) g := by
  let R := I.filter fun i => H ≤ pop (A i) g
  let S := I.filter fun i => ¬ H ≤ pop (A i) g
  have hw : ∀ B ⊆ I, ∑ i ∈ B, loadPart P H (A i) ≤ D*P.card := by
    intro B h
    exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (load_pos hp hH _).le)).trans hb
  have hl : ∑ i ∈ S, pop (A i) g ≤ D*mass P g := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
    rw [sum_mul]
    apply (sum_le_sum fun _ hi => low_load hH hp hg (lt_of_not_ge (mem_filter.mp hi).2)).trans
    rw [← sum_mul,mul_right_comm D]
    exact mul_le_mul_of_nonneg_right (hw S (filter_subset _ _)) (mass_nonneg ..)
  have hn (i) : 0 ≤ largePart P H (A i) g := by
    unfold largePart
    split
    · exact div_nonneg (sq_nonneg _) (load_pos hp hH _).le
    exact le_rfl
  have hu : (∑ i ∈ R, pop (A i) g)^2 ≤ (D*P.card)*∑ i ∈ J, largePart P H (A i) g := by
    rcases eq_empty_or_nonempty R with he|he
    · rw [he,sum_empty,zero_pow (by decide)]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => hn i)
    have h₁ := sq_sum_div_le_sum_sq_div R (fun i => pop (A i) g)
      (g:=fun i => loadPart P H (A i)) (fun _ _ => load_pos hp hH _)
    have h₂ : 0 < ∑ i ∈ R, loadPart P H (A i) :=
      sum_pos (fun _ _ => load_pos hp hH _) he
    apply ((div_le_iff₀ h₂).mp h₁).trans
    rw [mul_comm]
    apply mul_le_mul (hw R (filter_subset _ _)) _ _
      (mul_nonneg hd (Nat.cast_nonneg _))
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((show R ⊆ I from filter_subset _ _).trans hs)
        (fun i _ _ => hn i))
      exact sum_le_sum fun i hi => by rw [largePart,if_pos (mem_filter.mp hi).2]
    exact sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (load_pos hp hH _).le
  rw [← sum_filter_add_sum_filter_not I (fun i => H ≤ pop (A i) g)]
  change ((∑ i ∈ R, pop (A i) g) + ∑ i ∈ S, pop (A i) g)^2 ≤ _
  have hl' := pow_le_pow_left₀ (sum_nonneg (s:=S) (fun i _ => pop_nonneg (A i) g)) hl 2
  linarith [sq_nonneg ((∑ i ∈ R, pop (A i) g) - ∑ i ∈ S, pop (A i) g)]


def part (E : Finset Segment) (f : Segment → ι) (i : ι) := E.filter fun x => f x = i

theorem pop_decomp (E : Finset Segment) (f : Segment → ι) (g : Motion) :
    pop E g = ∑ i ∈ (matchesOf E g).image f, pop (part E f i) g := by
  have hh (i) : matchesOf (part E f i) g = (matchesOf E g).filter fun x => f x = i := by
    ext x
    simp [part,mem_matchesOf,and_assoc,and_left_comm,and_comm]
  simp_rw [pop,hh]
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

theorem SparseCount.partition (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hp : 0 < P.card)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P)
    (f : Segment → ι) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (hb : ∀ g ∈ G, ∑ i ∈ (matchesOf E g).image f, loadPart P H (part E f i) ≤ D*P.card) :
    ∑ g ∈ G, pop E g ^ 2 ≤ 64*D*C*L P.card*P.card^3 := by
  let J := E.image f
  have hh (g) (h : g ∈ G) : pop E g ^ 2 ≤ 2*(D*mass P g)^2 +
      2*(D*P.card)*∑ i ∈ J, largePart P H (part E f i) g := by
    rw [pop_decomp E f]
    exact part_moment _ hH hp (hg _ h) (image_mono f (filter_subset _ _)) (hb _ h) hd
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s:=G) (t:=J)]
  have hq := hC.second hc (fun g h => (hg g h).unit)
    (fun g h => (show 2 ≤ H^2 by nlinarith).trans (hg g h).2.1)
  have hl := log_scale_nonneg P.card
  have hs : (∑ i ∈ J, ∑ g ∈ G, largePart P H (part E f i) g) ≤
      16*C*L P.card * (P.card:ℝ)^2 := by
    apply (sum_le_sum fun i _ => hC.large_bound hc hH hp hg
      (show part E f i ⊆ P ×ˢ P from (filter_subset _ _).trans he)).trans
    rw [← mul_sum,← Nat.cast_sum]
    unfold part
    rw [← card_eq_sum_card_fiberwise (show ∀ a ∈ E, f a ∈ J from fun _ hx => mem_image_of_mem _ hx)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (card_le_card he).trans_eq (by rw [card_product,sq])
  simp_rw [mul_pow D,← mul_sum]
  have hu := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(D*P.card) by positivity)
  have hv := mul_le_mul (show D^2 ≤ D by nlinarith) hq
    (sum_nonneg (fun _ _ => sq_nonneg _)) hd
  linarith

end Erdos89.Motion

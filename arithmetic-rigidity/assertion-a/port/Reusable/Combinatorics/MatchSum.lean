module

public import Reusable.Combinatorics.MatchMass
public import Reusable.Combinatorics.MatchSumBounds
import Mathlib.Tactic.Ring

/-!
# Pairs with small convolution mass

The observations have two labels. A pair of observations carries an
additional witness relation whose product mass controls its first source
weight. A bound on how many different sums can use any given witness
controls the total convolution mass of rare sums.
-/

public section

open Finset Real
namespace MatchMass

variable {α I J : Type*} [AddCommGroup I] [DecidableEq I] [DecidableEq J]

/-- For each distinct sum charge its convolution mass to all cells in a
witness relation. Each witness cell is charged at most `b` times, even if
there are many different relations certifying the same sum. -/
theorem sum_convolution_le_of_ambiguous_witnesses
    (X : Finset I) (Z : Finset J) (μ : I → ℝ) (ν : J → ℝ)
    (B : Finset α) (f : α → I) (W : α → Finset (I × J)) {b R : ℝ}
    (hb : 0 ≤ b) (hR : 0 < R) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hm : ∑ i ∈ X, μ i ≤ 1) (hn : ∑ j ∈ Z, ν j ≤ 1)
    (hW : ∀ q ∈ B, W q ⊆ X ×ˢ Z)
    (h : ∀ q ∈ B, (∑ i ∈ X, μ i * μ (f q - i)) * R ≤ mass (W q) μ ν)
    (hamb : ∀ p ∈ X ×ˢ Z, (((B.filter fun q => p ∈ W q).image f).card : ℝ) ≤ b) :
    (∑ s ∈ B.image f, ∑ i ∈ X, μ i * μ (s-i)) ≤ b / R := by
  rw [le_div_iff₀ hR, sum_mul]
  refine (sum_image_le_of_bounded_ambiguity B f W (X ×ˢ Z)
    (fun s => (∑ i ∈ X, μ i * μ (s-i)) * R) (fun p => μ p.1 * ν p.2)
    (fun _ _ => mul_nonneg (hμ _) (hν _)) hW h hamb).trans ?_
  rw [sum_product, ← sum_mul_sum]
  have ht := mul_le_mul hm hn (sum_nonneg fun _ _ => hν _) zero_le_one
  rw [one_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht hb).trans_eq (mul_one b)

/-- Count pairs of observations whose source sums have small convolution
mass relative to the first observation's weight. The bound uses only the
quadratic cost on the chosen cells `U`. The source degrees of the observed
cells and the ambiguity of the witness cells are bounded by `b`. -/
theorem card_le_of_rare_sums
    (D : Finset α) (c : α → I × J) (U : Finset (I × J)) (X : Finset I) (Z : Finset J)
    (μ : I → ℝ) (ν : J → ℝ) (B : Finset (α × α)) (W : α × α → Finset (I × J))
    {b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hm : ∑ i ∈ X, μ i ≤ 1) (hn : ∑ j ∈ Z, ν j ≤ 1)
    (hpos : ∀ p ∈ D.image c, 0 < μ p.1) (hX : ∀ p ∈ D.image c, p.1 ∈ X)
    (hdeg : ∀ i, (((D.image c).filter fun p => p.1 = i).card : ℝ) ≤ b)
    (hU : U ⊆ D.image c)
    (hB : ∀ q ∈ B, q.1 ∈ D ∧ q.2 ∈ D ∧ c q.1 ∈ U ∧ c q.2 ∈ U)
    (hW : ∀ q ∈ B, W q ⊆ X ×ˢ Z)
    (hmass : ∀ q ∈ B, μ (c q.1).1 ≤ T^2 * mass (W q) μ ν)
    (hfail : ∀ q ∈ B, (∑ i ∈ X, μ i * μ ((c q.1).1 + (c q.2).1 - i)) < μ (c q.1).1 / T^8)
    (hamb : ∀ p ∈ X ×ˢ Z, (((B.filter fun q => p ∈ W q).image
      fun q => (c q.1).1 + (c q.2).1).card : ℝ) ≤ b) :
    (B.card : ℝ) ≤ (∑ p ∈ U, (mult D c p : ℝ)^2 / μ p.1) * b * √b / T^3 := by
  let f (q : α × α) := (c q.1).1 + (c q.2).1
  let P := B.image fun q => (c q.1,c q.2)
  let C := ∑ p ∈ U, (mult D c p : ℝ)^2 / μ p.1
  have hC : 0 ≤ C := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (hμ _)
  have h (q) (hq : q ∈ B) : (∑ i ∈ X, μ i * μ (f q - i)) * T^6 ≤ mass (W q) μ ν := by
    apply le_of_mul_le_mul_left _ (pow_pos hT 2)
    rw [mul_left_comm, ← pow_add]
    exact ((lt_div_iff₀ (pow_pos hT 8)).mp (hfail q hq)).le.trans (hmass q hq)
  have hs := sum_convolution_le_of_ambiguous_witnesses X Z μ ν B f W hb
    (pow_pos hT 6) hμ hν hm hn hW h hamb
  have hP : ∀ p ∈ P, p.1 ∈ D.image c ∧ p.2 ∈ D.image c ∧ p.1.1 + p.2.1 ∈ B.image f := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy,_⟩ := hB q hq
    exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy, mem_image_of_mem _ hq⟩
  have hw := (sum_mul_le_convolution_of_bounded_fibers (D.image c) Prod.fst X (B.image f)
    μ P hμ hX hdeg hP).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  apply le_of_sq_le_sq _ (div_nonneg (mul_nonneg (mul_nonneg hC hb) (sqrt_nonneg _))
    (pow_pos hT 3).le)
  calc
    _ ≤ C^2 * ∑ p ∈ P, μ p.1.1 * μ p.2.1 :=
      card_sq_le_weighted_fiber_product D c U (fun p => μ p.1) B hB
        (fun p hp => hpos p (hU hp))
    _ ≤ C^2 * (b^2 * (b / T^6)) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
    _ = (C * b * √b / T^3)^2 := by
      rw [div_pow, mul_pow, sq_sqrt hb]
      ring

end MatchMass

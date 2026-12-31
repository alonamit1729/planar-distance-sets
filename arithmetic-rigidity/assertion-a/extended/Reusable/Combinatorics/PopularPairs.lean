module

public import Reusable.Combinatorics.MatchLoss
public import Reusable.Combinatorics.MatchSum
public import Reusable.Combinatorics.PairPresentations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Popular sums for two orders of a finite correspondence

Each pair of orders uses the same target system. Charge unusually heavy
sources by the product measure of the entire swapped relation. This avoids
decomposing the cells into population ranges.
-/
public section
open Finset Real
namespace MatchMass

variable {α β γ τ I J : Type*} [AddCommGroup I] [DecidableEq I] [DecidableEq J]
  [DecidableEq α] [DecidableEq β] [Fintype γ] [DecidableEq γ]

local notation "Pairs" => ((α × β) × (α × β))

/-- Swap just the target entries in a pair of observations. -/
@[expose] def reverseTargets (q : Pairs) : Pairs := ((q.1.1,q.2.2),(q.2.1,q.1.2))

/-- The source weights are comparable and the sum has large convolution mass. -/
@[expose] def Popular (X : Finset I) (μ : I → ℝ) (T : ℝ) (i j : I) : Prop :=
  1 / T^2 ≤ μ i / μ j ∧ μ i / μ j ≤ T^2 ∧
    μ i / T^8 ≤ ∑ v ∈ X, μ v * μ (i + j - v)

noncomputable instance (X : Finset I) (μ : I → ℝ) (T : ℝ) (i j : I) : Decidable (Popular X μ T i j) := by
  unfold Popular
  infer_instance

private theorem ratio_of_common_entry {x y z T : ℝ} (hy : 0 < y) (ht : 0 < T)
    (hxz : x ≤ T * z) (hzx : z ≤ T * x) (hyz : y ≤ T * z) (hzy : z ≤ T * y) :
    1 / T^2 ≤ x / y ∧ x / y ≤ T^2 := by
  constructor
  · rw [div_le_div_iff₀ (sq_pos_of_pos ht) hy, one_mul, mul_comm x, sq, mul_assoc]
    exact hyz.trans (mul_le_mul_of_nonneg_left hzx ht.le)
  · rw [div_le_iff₀ hy, sq, mul_assoc]
    exact hxz.trans (mul_le_mul_of_nonneg_left hzy ht.le)

/-- An ambiguity bound on all incidences in the second order and three
aggregate moments control the number of failures in the first order.
The size bound `k` may include observations outside the sample. -/
theorem card_not_popular_le (Q : Finset Pairs) (a a' : Pairs → γ) (D : γ → Finset (α × β))
    (f : α → I) (g : τ → β → J) (sys : γ → τ)
    (X : Finset I) (Z : τ → Finset J) (μ : I → ℝ) (ν : τ → J → ℝ)
    (k : γ → ℝ) {b R t H₁ H₂ H₃ : ℝ}
    (ht : 0 < t) (hb : 0 ≤ b) (hR : (X.card : ℝ) ≤ R)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ s j, 0 ≤ ν s j)
    (hμ₁ : ∑ i ∈ X, μ i ≤ 1) (hν₁ : ∀ s, ∑ j ∈ Z s, ν s j ≤ 1)
    (hD : ∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q))
    (hD' : ∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q))
    (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q))
    (hk : ∀ j, ((D j).card : ℝ) ≤ k j)
    (h₁ : ∑ j, k j ≤ H₁) (h₂ : ∑ j, k j ^ 2 ≤ H₂) :
    let c := fun j (p : α × β) => (f p.1, g (sys j) p.2)
    let U := fun j => (D j).image (c j)
    (∀ j, U j ⊆ X ×ˢ Z (sys j)) →
    (∀ j, ∀ p ∈ U j, 0 < μ p.1 ∧ 0 < ν (sys j) p.2) →
    (∀ j i, (((U j).filter fun p => p.1 = i).card : ℝ) ≤ b) →
    (∀ j i, (((U j).filter fun p => p.2 = i).card : ℝ) ≤ b) →
    (∀ j, ∀ p ∈ X ×ˢ Z (sys j), (((Q.filter fun q => a q = j ∧ p ∈ U (a' q)).image
      fun q => f q.1.1 + f q.2.1).card : ℝ) ≤ b) →
    (∑ j, energy (D j) (c j) μ (ν (sys j))) ≤ H₃ →
    ((Q.filter fun q => ¬ Popular X μ (t^4) (f q.1.1) (f q.2.1)).card : ℝ) ≤
      4 * (b * R * H₁ + √(2*b+1) / t * (√H₂ * √H₃)) + (t^2 * b * √b / (t^4)^3) * H₃ := by
  intro c U hsub hpos hI hJ hamb h₃
  let r j := Regular (D j) (c j) μ (ν (sys j)) (t^4)
  let E j := energy (D j) (c j) μ (ν (sys j))
  have hE (j) : 0 ≤ E j := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sqrt_nonneg _)
  have hr (j) : (((D j).filter fun z => ¬ r j z).card : ℝ) ≤ b * R + √(2*b+1) / t * √(E j) :=
    (card_not_regular_le ht hb hR (hsub j) (hpos j) hμ (hν _) hμ₁ (hν₁ _) (hI j)
      (hJ j)).trans_eq (by unfold E; ring)
  have hr₀ := (Nat.cast_nonneg _).trans hR
  have hinj : Function.Injective (reverseTargets (α := α) (β := β)) :=
    Function.LeftInverse.injective (g := reverseTargets) (fun _ => rfl)
  refine card_le_of_two_pair_presentations _ a a' id reverseTargets D r k E
    (mul_nonneg hb hr₀) (by positivity) (by positivity) Function.injective_id hinj
    (fun q h => hD q (mem_filter.mp h).1) (fun q h => hD' q (mem_filter.mp h).1)
    hk hE hr h₁ h₂ h₃ ?_
  intro j B hB hreg
  have hQ (q) (h : q ∈ B) := (mem_filter.mp (hB h)).1
  have hsys' (q) (h : q ∈ B) : sys (a' q) = sys j :=
    (hsys q (hQ q h)).trans (congrArg sys (hreg q h).1)
  have hpair (q) (h : q ∈ B) : q.1 ∈ D j ∧ q.2 ∈ D j := by
    rw [← (hreg q h).1]
    exact hD q (hQ q h)
  let V := (U j).filter (Good (D j) (c j) μ (ν (sys j)) (t^4))
  have hgood (q) (h : q ∈ B) :
      q.1 ∈ D j ∧ q.2 ∈ D j ∧ c j q.1 ∈ V ∧ c j q.2 ∈ V := by
    obtain ⟨hx,hy⟩ := hpair q h
    obtain ⟨_,rx,ry,_⟩ := hreg q h
    exact ⟨hx,hy,mem_filter.mpr ⟨mem_image_of_mem _ hx, rx.1⟩,
      mem_filter.mpr ⟨mem_image_of_mem _ hy, ry.1⟩⟩
  have hm (q) (h : q ∈ B) : μ (f q.1.1) ≤ (t^4)^2 * mass (U (a' q)) μ (ν (sys j)) := by
    rw [← hsys' q h]
    exact (hreg q h).2.2.2.1.2
  have hf (q) (h : q ∈ B) : (∑ i ∈ X, μ i * μ (f q.1.1 + f q.2.1 - i)) <
      μ (f q.1.1) / (t^4)^8 := by
    obtain ⟨_,rx,_,_,ry⟩ := hreg q h
    have hy := (hpos j (c j q.2) (mem_image_of_mem _ (hpair q h).2)).1
    have hc : μ (f q.2.1) ≤ t^4 * ν (sys (a' q)) (g (sys (a' q)) q.1.2) ∧
        ν (sys (a' q)) (g (sys (a' q)) q.1.2) ≤ t^4 * μ (f q.2.1) := ry.1.2
    rw [hsys' q h] at hc
    have hratio := ratio_of_common_entry hy (pow_pos ht 4) rx.1.2.1 rx.1.2.2 hc.1 hc.2
    exact lt_of_not_ge (fun hle => (mem_filter.mp (hB h)).2 ⟨hratio.1,hratio.2,hle⟩)
  refine (card_le_of_rare_sums (D j) (c j) V X (Z (sys j)) μ (ν (sys j)) B
    (fun q => U (a' q)) hb (pow_pos ht 4) hμ (hν _) hμ₁ (hν₁ _)
    (fun p hp => (hpos j p hp).1) (fun _ hp => (mem_product.mp (hsub j hp)).1)
    (hI j) (filter_subset _ _) hgood (fun q h => by rw [← hsys' q h]; exact hsub _)
    hm hf ?_).trans ?_
  · intro p hp
    refine le_trans (Nat.cast_le.mpr (card_le_card (image_mono (fun q : Pairs =>
      f q.1.1 + f q.2.1) ?_))) (hamb j p hp)
    intro q hq
    obtain ⟨hq,hp'⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hQ q hq,(hreg q hq).1,hp'⟩
  · have hg := good_cost_le t (hpos j)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg hb) (sqrt_nonneg _)) (by positivity)).trans_eq ?_
    unfold E
    ring

end MatchMass

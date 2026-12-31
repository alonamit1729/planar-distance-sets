module

public import Application.CoarseSlope
import Reusable.Combinatorics.BoundedLabels
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic mean weights in the within-parent estimate (2.9)

Give each part the arithmetic mean of its two populations, padded
by `n/R`. This dominates the geometric mean and charges the padding
only on parts actually seen by the motion. The positive lower bound
allows the same plane bound for all parts.
-/

@[expose] public section

open Real Finset
namespace PriceEntropy.SlopePartition

variable {α γ : Type*} {A : Finset α} {M : γ → Finset (α × α)} {U : Finset γ}
  {R r : ℝ} (P : SlopePartition A M U R r)
local notation "Label" => Fin 2 → ℤ
local notation "Triple" => (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)

/-- A part is identified by both parent labels and the local part label. -/
def key (p : α × α) : Triple := (P.source p.1,P.target p.2,P.part p)

/-- The average of the source and target populations plus the common
padding allocated using the bound for the number of source parents. -/
noncomputable def weight (n : ℝ) (k : Triple) : ℝ :=
  (((A.filter fun x => P.source x = k.1).card : ℝ) +
    (A.filter fun y => P.target y = k.2.1).card) / 2 + n/R

/-- Every part receives the padding, including unoccupied parts. -/
theorem weight_lower (n : ℝ) (k : Triple) : n/R ≤ P.weight n k := by
  unfold weight
  exact le_add_of_nonneg_left (by positivity)

/-- Bounding a part by a fraction of its parent product gives the
square-root bound for the arithmetic mean weight. -/
theorem sqrt_card_le {n : ℝ} (hR : 0 < R) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (k : Triple) :
    √(((A ×ˢ A).filter fun p => P.key p = k).card : ℝ) ≤ √r * P.weight n k := by
  obtain ⟨i,j,l⟩ := k
  let B := A.filter fun x => P.source x = i
  let D := A.filter fun y => P.target y = j
  have hs : ((A ×ˢ A).filter fun p => P.key p = (i,j,l)) ⊆
      ((B ×ˢ D).filter fun p => P.part p = l) := by
    intro p hp
    obtain ⟨ha,he⟩ := mem_filter.mp hp
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    obtain ⟨hi,hj,hl⟩ := (show P.source p.1 = i ∧ P.target p.2 = j ∧ P.part p = l by
      simpa only [key,Prod.mk.injEq] using he)
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨ha₁,hi⟩,mem_filter.mpr ⟨ha₂,hj⟩⟩,hl⟩
  have hm : (B.card : ℝ)*D.card ≤ P.weight n (i,j,l)^2 := by
    calc
      _ ≤ (((B.card : ℝ) + D.card)/2)^2 := by
        linarith only [sq_nonneg ((B.card:ℝ)-D.card)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (div_nonneg hn hR.le)) _
  have hw := (div_nonneg hn hR.le).trans (P.weight_lower n (i,j,l))
  apply (sqrt_le_iff.mpr ⟨mul_nonneg (sqrt_nonneg _) hw,?_⟩)
  rw [mul_pow,sq_sqrt hr]
  refine (Nat.mono_cast (card_le_card hs)).trans ((P.small i j l).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hr

private theorem pop_sum (A : Finset α) (f : α → Label) :
    ∑ i ∈ A.image f, ((A.filter fun x => f x = i).card : ℝ) = A.card := by
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise
    (show Set.MapsTo f (A : Set α) (A.image f : Set Label) from fun _ h => mem_image_of_mem _ h)]

/-- The total weight of distinct occupied parts at one motion is
linear in the point population, independently of the target label count. -/
theorem sum_weight_le {n : ℝ} (hR : 0 < R) (hn : (A.card : ℝ) ≤ n)
    (g : γ) (hg : g ∈ U) (hm : M g ⊆ A ×ˢ A) :
    ∑ k ∈ (M g).image P.key, P.weight n k ≤ 20000 * n := by
  have hn₀ := (Nat.cast_nonneg _).trans hn
  have hs (w : Label → ℝ) (hw : ∀ i ∈ A.image P.source, 0 ≤ w i) :
      ∑ k ∈ (M g).image P.key, w k.1 ≤ 100*100 * ∑ i ∈ A.image P.source, w i :=
    sum_image_le_of_coordinate_degrees (M g) (A.image P.source) P.key
      Prod.fst (fun k => k.2.1) (fun k => k.2.2) (fun _ _ e => e)
      (fun p hp => mem_image_of_mem _ (mem_product.mp (hm hp)).1)
      (by norm_num) (P.forward g hg) (P.occupied g hg) w hw
  have ht (w : Label → ℝ) (hw : ∀ j ∈ A.image P.target, 0 ≤ w j) :
      ∑ k ∈ (M g).image P.key, w k.2.1 ≤ 100*100 * ∑ j ∈ A.image P.target, w j := by
    refine sum_image_le_of_coordinate_degrees (M g) (A.image P.target) P.key
      (fun k => k.2.1) Prod.fst (fun k => k.2.2) ?_
      (fun p hp => mem_image_of_mem _ (mem_product.mp (hm hp)).2)
      (by norm_num) (P.backward g hg) ?_ w hw
    · rintro ⟨i,j,l⟩ ⟨i',j',l'⟩ he
      simpa only [Prod.mk.injEq,and_left_comm] using he
    · intro j i
      simpa only [key,and_comm] using P.occupied g hg i j
  have h₁ := hs (fun i => ((A.filter fun x => P.source x = i).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
  have h₂ := ht (fun j => ((A.filter fun y => P.target y = j).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
  have h₃ := hs (fun _ => n/R) (fun _ _ => div_nonneg hn₀ hR.le)
  rw [pop_sum] at h₁ h₂
  have h₄ : ∑ _ ∈ A.image P.source, n/R ≤ n := by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right P.count (div_nonneg hn₀ hR.le)).trans_eq
      (mul_div_cancel₀ _ hR.ne')
  unfold weight
  rw [sum_add_distrib,← Finset.sum_div,sum_add_distrib]
  linarith only [h₁,h₂,h₃,h₄,hn]

end PriceEntropy.SlopePartition

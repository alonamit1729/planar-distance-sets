module

public import Reusable.InformationTheory.CrossFiberPairs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted multiplicity in a family of finite relations

Suppose that for every rectangle, the total number of ordered pairs of distinct
entries in a common relation is bounded by the number of pairs of row and column
edges with a common key. Then a cubic bound on internal collisions of the key
controls the weighted squared multiplicity in every pair of partitions.

No injectivity of an individual relation or uniformity of a partition is needed.
-/

public section

open Finset Real

namespace InformationTheory

/-- A set with at least two elements has at least half its squared size
in ordered pairs of distinct elements. -/
theorem card_sq_le_twice_offDiag {α : Type*} {A : Finset α} (ha : 2 ≤ A.card) :
    (A.card : ℝ)^2 ≤ 2 * A.offDiag.card := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have h₂ : 2 ≤ (A.card : ℝ) := by exact_mod_cast ha
  nlinarith only [h₂]

variable {Y Z G H : Type*} [DecidableEq Z] [DecidableEq G] [DecidableEq H]
  {K n : ℝ} {key : Y × Y → Z}

private theorem cross_cost (A B : Finset Y) (hn : 0 < n) (hK : 0 ≤ K)
    (ha : 0 < (A.card : ℝ)) (hb : 0 < (B.card : ℝ))
    (heA : ((sameFiberPairs A.offDiag A.offDiag key).card : ℝ) ≤ K * A.card^3)
    (heB : ((sameFiberPairs B.offDiag B.offDiag key).card : ℝ) ≤ K * B.card^3) :
    ((sameFiberPairs A.offDiag B.offDiag key).card : ℝ) /
      √((A.card/n) * (B.card/n)) ≤ K * n * A.card * B.card := by
  rw [div_le_iff₀ (sqrt_pos.mpr (by positivity)), ← sq_le_sq₀ (by positivity) (by positivity)]
  refine le_trans ?_ ((mul_le_mul heA heB (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
  · exact_mod_cast card_sameFiberPairs_sq_le A.offDiag B.offDiag key
  · rw [mul_pow, sq_sqrt (by positivity)]
    field_simp

private theorem fiber_pos (S : Finset Y) (f : Y → G) {i : G} (hi : i ∈ S.image f) :
    0 < ((S.filter fun p => f p = i).card : ℝ) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)

private theorem sum_fiber_card (S : Finset Y) (f : Y → G) :
    (∑ i ∈ S.image f, ((S.filter fun p => f p = i).card : ℝ)) = S.card := by
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo f (S : Set Y) (S.image f)
    from fun _ hy => mem_image_of_mem _ hy), Nat.cast_sum]

variable [DecidableEq Y]

private theorem repeated_cost (M : Finset (Y × Y)) (S T : Finset Y)
    (f : Y → G) (g : Y → H) (μ : G → ℝ) (ν : H → ℝ) :
    let A := fun i => S.filter fun p => f p = i
    let B := fun j => T.filter fun p => g p = j
    let D := M ∩ (S ×ˢ T)
    let code := fun p : Y × Y => (f p.1, g p.2)
    let l := fun v => (D.filter fun p => code p = v).card
    (∑ v ∈ D.image code with 2 ≤ l v, (l v : ℝ)^2 / √(μ v.1 * ν v.2)) ≤
      ∑ v ∈ S.image f ×ˢ T.image g,
        2 * ((M ∩ (A v.1 ×ˢ B v.2)).offDiag.card : ℝ) / √(μ v.1 * ν v.2) := by
  intro A B D code l
  have hsub : ((D.image code).filter fun v => 2 ≤ l v) ⊆ S.image f ×ˢ T.image g := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    have he := mem_product.mp (mem_inter.mp hp).2
    exact mem_product.mpr ⟨mem_image_of_mem _ he.1, mem_image_of_mem _ he.2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine sum_le_sum fun v hv => div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  have hcell : M ∩ (A v.1 ×ˢ B v.2) = D.filter fun p => code p = v := by
    ext p
    simp only [D, A, B, code, mem_inter, mem_product, mem_filter, Prod.ext_iff]
    tauto
  rw [hcell]
  exact card_sq_le_twice_offDiag (mem_filter.mp hv).2

/-- For any pair of finite partitions, bound the total weighted square of
repeated cell multiplicities by counting ordered pairs within rectangles.
The two sets, partitions and label types are independent. Both cell masses
are in units of the positive real `n`. -/
theorem sum_sq_fibers_div_sqrt_le {γ : Type*} [Fintype γ]
    (M : γ → Finset (Y × Y)) (S T : Finset Y) (f : Y → G) (g : Y → H)
    (hn : 0 < n) (hK : 0 ≤ K)
    (hp : ∀ A B : Finset Y, (∑ a, (M a ∩ (A ×ˢ B)).offDiag.card)
      ≤ (sameFiberPairs A.offDiag B.offDiag key).card)
    (he : ∀ A : Finset Y, ((sameFiberPairs A.offDiag A.offDiag key).card : ℝ) ≤ K * A.card^3) :
    let D := fun a => M a ∩ (S ×ˢ T)
    let code := fun p : Y × Y => (f p.1,g p.2)
    let μ := fun i => ((S.filter fun p => f p = i).card : ℝ) / n
    let ν := fun j => ((T.filter fun p => g p = j).card : ℝ) / n
    let l := fun a v => ((D a).filter fun p => code p = v).card
    (∑ a, ∑ v ∈ (D a).image code with 2 ≤ l a v,
      (l a v : ℝ)^2 / √(μ v.1 * ν v.2)) ≤ 2 * (K * n * S.card * T.card) := by
  intro D code μ ν l
  let A := fun i => S.filter fun p => f p = i
  let B := fun j => T.filter fun p => g p = j
  refine (sum_le_sum (fun a _ => repeated_cost (M a) S T f g μ ν)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ S.image f ×ˢ T.image g, 2 * (K * n * (A v.1).card * (B v.2).card) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hi,hj⟩ := mem_product.mp hv
      rw [← sum_div, ← mul_sum, ← Nat.cast_sum, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hp (A v.1) (B v.2)))
        (sqrt_nonneg _)).trans
          (cross_cost _ _ hn hK (fiber_pos _ _ hi) (fiber_pos _ _ hj) (he _) (he _))
    _ = _ := by
      rw [sum_product]
      simp only [A, B, ← mul_sum, sum_fiber_card, ← sum_mul]

end InformationTheory

module

public import Application.UniformSegments
public import Reusable.InformationTheory.CrossFiberPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Aggregate cost of cell collisions for one system

Price v1 §5.2. The external incidence input is the internal segment energy
bound for each cell. The proof counts two distinct matches by their two
ordered segments and separates the two cell energies by Cauchy–Schwarz.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {x : Y → ℂ}

local notation "flipPairs" => Equiv.prodProdProdComm Y Y Y Y

variable {s : Finset ((Y × Y) × (Y × Y))}

omit [DecidableEq Y] in
private theorem two_matches (hx : Function.Injective x)
    (hc : ∀ q ∈ s, IsComparison x q) (j : ↥(motionLabels x s))
    {p q : Y × Y} (hp : p ∈ allMatches x j) (hq : q ∈ allMatches x j) (hne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ segmentLength x (p.1,q.1) = segmentLength x (p.2,q.2) ∧
      directMotion x (p,q) = j.val := by
  have hu : ‖j.val.1‖ = 1 := by
    obtain ⟨a,ha,e⟩ := mem_image.mp j.property
    rw [← e]
    exact (directMotion_spec hx (hc a ha)).1
  have he := mem_directMatches.mp hp
  have he' := mem_directMatches.mp hq
  have h₁ : p.1 ≠ q.1 := by
    intro eq
    rw [eq] at he
    exact hne (Prod.ext eq (hx (he.symm.trans he')))
  have hdiff : x q.2 - x p.2 = j.val.1 * (x q.1 - x p.1) := by
    rw [← he', ← he, add_sub_add_right_eq_sub, mul_sub]
  have h₂ : x q.1 - x p.1 ≠ 0 := sub_ne_zero.mpr (hx.ne h₁.symm)
  have h₃ : p.2 ≠ q.2 := by
    intro eq
    rw [eq, sub_self] at hdiff
    exact mul_ne_zero (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) h₂ hdiff.symm
  refine ⟨h₁,h₃,?_,?_⟩
  · simp only [segmentLength, hdiff, norm_mul, hu, one_mul]
  · simp only [directMotion, hdiff, mul_div_cancel_right₀ _ h₂]
    exact Prod.ext rfl (sub_eq_iff_eq_add'.mpr he.symm)

/-- Each ordered pair of distinct matches at an occurring motion is determined
by its two ordered equal-length segments. Fixed points and repeated endpoints
between the two segments are allowed. -/
theorem sum_offDiag_matches_le (hx : Function.Injective x)
    (hc : ∀ q ∈ s, IsComparison x q) (A B : Finset Y) :
    (∑ j : ↥(motionLabels x s), (allMatches x j ∩ (A ×ˢ B)).offDiag.card)
      ≤ (sameFiberPairs A.offDiag B.offDiag (segmentLength x)).card := by
  let T := fun j : ↥(motionLabels x s) => (allMatches x j ∩ (A ×ˢ B)).offDiag
  have hdis : (↑(univ : Finset ↥(motionLabels x s)) : Set _).PairwiseDisjoint T := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hi hj => hij (Subtype.ext ?_)
    obtain ⟨hi₁,hi₂,hi₃⟩ := mem_offDiag.mp hi
    obtain ⟨hj₁,hj₂,hj₃⟩ := mem_offDiag.mp hj
    exact (two_matches hx hc i (mem_inter.mp hi₁).1 (mem_inter.mp hi₂).1 hi₃).2.2.2.symm.trans
      (two_matches hx hc j (mem_inter.mp hj₁).1 (mem_inter.mp hj₂).1 hj₃).2.2.2
  rw [← card_biUnion hdis]
  refine card_le_card_of_injOn flipPairs ?_ (flipPairs).injective.injOn
  intro p hp
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
  obtain ⟨hj₁,hj₂,hj₃⟩ := mem_offDiag.mp hj
  obtain ⟨ha,hb,he,_⟩ := two_matches hx hc j (mem_inter.mp hj₁).1 (mem_inter.mp hj₂).1 hj₃
  have hp₁ := mem_product.mp (mem_inter.mp hj₁).2
  have hp₂ := mem_product.mp (mem_inter.mp hj₂).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨hp₁.1,hp₂.1,ha⟩,
    mem_offDiag.mpr ⟨hp₁.2,hp₂.2,hb⟩⟩, he⟩

variable {K n : ℝ}

omit [Fintype Y] [DecidableEq Y] in
private theorem cross_cell_cost (A B : Finset Y) (hn : 0 < n) (hK : 0 ≤ K)
    (ha : 0 < (A.card : ℝ)) (hb : 0 < (B.card : ℝ))
    (heA : ((sameFiberPairs A.offDiag A.offDiag (segmentLength x)).card : ℝ) ≤ K * A.card^3)
    (heB : ((sameFiberPairs B.offDiag B.offDiag (segmentLength x)).card : ℝ) ≤ K * B.card^3) :
    ((sameFiberPairs A.offDiag B.offDiag (segmentLength x)).card : ℝ) /
      √((A.card/n) * (B.card/n)) ≤ K * n * A.card * B.card := by
  rw [div_le_iff₀ (sqrt_pos.mpr (by positivity)), ← sq_le_sq₀ (by positivity) (by positivity)]
  refine le_trans ?_ ((mul_le_mul heA heB (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
  · exact_mod_cast card_sameFiberPairs_sq_le A.offDiag B.offDiag (segmentLength x)
  · rw [mul_pow, sq_sqrt (by positivity)]
    field_simp

omit [Fintype Y] in
private theorem repeated_weight_le {G : Type*} [DecidableEq G] {M : Finset (Y × Y)}
    (E : Finset Y) (cell : Y → G) (k : ℝ) (μ : G → ℝ) :
    let X := E.image cell
    let C := fun i => E.filter fun p => cell p = i
    let R := M ∩ (E ×ˢ E)
    let f := fun p : Y × Y => (cell p.1, cell p.2)
    let U := R.image f
    let l := fun i => (R.filter fun p => f p = i).card
    k^2 * (∑ v ∈ U with 2 ≤ l v, (l v : ℝ)^2 / (k^2 * √(μ v.1 * μ v.2))) ≤
      ∑ v ∈ X ×ˢ X, 2 * ((M ∩ (C v.1 ×ˢ C v.2)).offDiag.card : ℝ) / √(μ v.1 * μ v.2) := by
  intro X C R f U l
  have hsub : (U.filter fun v => 2 ≤ l v) ⊆ X ×ˢ X := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    have he := mem_product.mp (mem_inter.mp hp).2
    exact mem_product.mpr ⟨mem_image_of_mem _ he.1, mem_image_of_mem _ he.2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  by_cases hk : k = 0
  · rw [hk, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    positivity
  rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hk)]
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  have he : M ∩ (C v.1 ×ˢ C v.2) = R.filter fun p => f p = v := by
    ext p
    simp only [R, C, f, mem_inter, mem_product, mem_filter, Prod.ext_iff]
    tauto
  rw [he, offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have h₂ : 2 ≤ (l v : ℝ) := by exact_mod_cast (mem_filter.mp hv).2
  change (l v : ℝ)^2 ≤ 2 * ((l v : ℝ) * l v - l v)
  nlinarith only [h₂]

/-- The one-system aggregate bound (5.4). The sole incidence input is the
internal energy estimate for each occupied cell with a common factor `K`
(e.g. a constant times the logarithm of the full population size).
The conclusion sums over actual occurring motions with their full multiplicity
weights and counts only repeated cell pairs in the restricted sample. -/
theorem sum_weighted_cell_cost_le {G : Type*} [DecidableEq G]
    (E : Finset Y) (cell : Y → G) (hn : 0 < n) (hen : (E.card : ℝ) ≤ n)
    (hK : 0 ≤ K) (hx : Function.Injective x) (hc : ∀ q ∈ s, IsComparison x q) :
    let X := E.image cell
    let C := fun i => E.filter fun p => cell p = i
    let μ := fun i => ((C i).card : ℝ)/n
    let f := fun p : Y × Y => (cell p.1, cell p.2)
    let k := fun j : ↥(motionLabels x s) => ((allMatches x j).card : ℝ)
    let R := fun j : ↥(motionLabels x s) => allMatches x j ∩ (E ×ˢ E)
    let U := fun j => (R j).image f
    let l := fun j i => ((R j).filter fun p => f p = i).card
    (∀ i ∈ X, ((sameFiberPairs (C i).offDiag (C i).offDiag (segmentLength x)).card : ℝ)
        ≤ K * (C i).card^3) →
    (∑ j, k j ^ 2 * (∑ v ∈ U j with 2 ≤ l j v,
      (l j v : ℝ)^2 / (k j ^ 2 * √(μ v.1 * μ v.2)))) ≤ 2 * K * n^3 := by
  intro X C μ f k R U l he
  have hp (i) (hi : i ∈ X) : 0 < ((C i).card : ℝ) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)
  have hsum : (∑ i ∈ X, ((C i).card : ℝ)) = (E.card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo cell (E : Set Y) X
      from fun _ hy => mem_image_of_mem _ hy), Nat.cast_sum]
  refine (sum_le_sum (fun j _ =>
    repeated_weight_le (M := allMatches x j) E cell (k j) μ)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ X ×ˢ X, 2 * (K * n * (C v.1).card * (C v.2).card) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hi,hj⟩ := mem_product.mp hv
      rw [← sum_div, ← mul_sum, ← Nat.cast_sum, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (sum_offDiag_matches_le hx hc (C v.1) (C v.2))) (sqrt_nonneg _)).trans
          (cross_cell_cost _ _ hn hK (hp _ hi) (hp _ hj) (he _ hi) (he _ hj))
    _ = 2 * (K * n * E.card * E.card) := by
      rw [sum_product]
      simp only [← mul_sum, hsum, ← sum_mul]
    _ ≤ _ := by
      rw [show 2 * K * n^3 = 2 * (K * n * n * n) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hen (by positivity)) hen (by positivity)
          (by positivity)) (by positivity)

end PriceEntropy

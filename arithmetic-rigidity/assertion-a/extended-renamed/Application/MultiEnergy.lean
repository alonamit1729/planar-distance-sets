module

public import Application.InternalCellEnergy
public import Reusable.InformationTheory.MultiEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multisystem cell costs for direct motions

Price §5.2, (5.4). The motions may be any injective finite list. For two
distinct matches the corresponding relation is indexed by the unique
motion of the comparison. This embeds the required count into the earlier
off-diagonal estimate on occurring motions. A motion with at most one match
contributes zero even if it does not occur in any comparison.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {Y γ : Type*} [Fintype Y] {z : Y → ℂ}

/-- Two distinct matches of a direct Euclidean motion form a comparison and
recover the exact motion, allowing fixed points and translations. -/
theorem directMotion_of_two_matches {v w : ℂ} (hz : Function.Injective z) (hv : ‖v‖ = 1)
    {p q : Y × Y} (hp : p ∈ directMatches z v w) (hq : q ∈ directMatches z v w)
    (hne : p ≠ q) :
    IsComparison z (p,q) ∧ directMotion z (p,q) = (v,w) := by
  have he := mem_directMatches.mp hp
  have he' := mem_directMatches.mp hq
  have h₁ : p.1 ≠ q.1 := by
    intro eq
    rw [eq] at he
    exact hne (Prod.ext eq (hz (he.symm.trans he')))
  have hdiff : z q.2 - z p.2 = v * (z q.1 - z p.1) := by
    rw [← he', ← he, add_sub_add_right_eq_sub, mul_sub]
  have h₂ : z q.1 - z p.1 ≠ 0 := sub_ne_zero.mpr (hz.ne h₁.symm)
  refine ⟨⟨h₁,?_⟩,?_⟩
  · simp only [hdiff, norm_mul, hv, one_mul]
  · simp only [directMotion, hdiff, mul_div_cancel_right₀ _ h₂]
    exact Prod.ext rfl (sub_eq_iff_eq_add'.mpr he.symm)

variable [DecidableEq Y] [Fintype γ] {u t : γ → ℂ} {K n : ℝ}

/-- Rectangle count for a finite list of distinct unit direct motions.
Every ordered pair of distinct matches contributes to a pair of equal-length
segments and determines the motion. -/
theorem sum_offDiag_directMatches_le (hz : Function.Injective z) (hu : ∀ a, ‖u a‖ = 1)
    (hinj : Function.Injective fun a => (u a,t a)) (A B : Finset Y) :
    (∑ a, (directMatches z (u a) (t a) ∩ (A ×ˢ B)).offDiag.card)
      ≤ (sameFiberPairs A.offDiag B.offDiag (segmentLength z)).card := by
  let W := fun a => (u a,t a)
  let N := fun w : ℂ × ℂ => (directMatches z w.1 w.2 ∩ (A ×ˢ B)).offDiag.card
  have h := sum_offDiag_matches_le hz (s := allComparisons z)
    (fun _ hq => (mem_allComparisons hz).mp hq) A B
  change (∑ j : ↥(motionLabels z (allComparisons z)), N j.val) ≤ _ at h
  rw [sum_coe_sort] at h
  change (∑ a, N (W a)) ≤ _
  rw [← sum_image (show Set.InjOn W (↑(univ : Finset γ)) from hinj.injOn)]
  refine le_trans (sum_le_sum_of_ne_zero ?_) h
  intro w hw hn
  obtain ⟨a,_,rfl⟩ := mem_image.mp hw
  obtain ⟨p,hp⟩ := card_ne_zero.mp hn
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hp
  have hq := directMotion_of_two_matches hz (hu a) (mem_inter.mp h₁).1 (mem_inter.mp h₂).1 hne
  exact mem_image.mpr ⟨_,(mem_allComparisons hz).mpr hq.1,hq.2⟩

/-- The sum of squared multiplicities on a set of size at most `n`, when
every motion has at least two matches on that set. Taking `S = univ` gives
the full-population estimate used in the comparison cost. -/
theorem sum_sq_directMatches_le (S : Finset Y) (hs : (S.card : ℝ) ≤ n) (hK : 0 ≤ K)
    (hz : Function.Injective z) (hu : ∀ a, ‖u a‖ = 1)
    (hinj : Function.Injective fun a => (u a,t a))
    (he : ∀ A : Finset Y,
      ((sameFiberPairs A.offDiag A.offDiag (segmentLength z)).card : ℝ) ≤ K * A.card^3)
    (hk : ∀ a, 2 ≤ (directMatches z (u a) (t a) ∩ (S ×ˢ S)).card) :
    (∑ a, ((directMatches z (u a) (t a) ∩ (S ×ˢ S)).card : ℝ)^2) ≤ 2 * K * n^3 := by
  refine (sum_le_sum (fun a _ => card_sq_le_twice_offDiag (hk a))).trans ?_
  rw [← mul_sum, ← Nat.cast_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Nat.cast_le.mpr (sum_offDiag_directMatches_le hz hu hinj S S)).trans ((he S).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _) hK

/-- The weighted energy bound (5.4) for an arbitrary source partition and
one designated target partition per motion. The only incidence hypothesis
is cubic internal length energy on subsets. Neither a lower multiplicity
bound on motions nor degree bounds on the cell relations are needed. -/
theorem sum_multi_cell_energy_le {τ G H : Type*} [Fintype τ] [DecidableEq G] [DecidableEq H]
    (S : Finset Y) (f : Y → G) (g : τ → Y → H) (sys : γ → τ)
    (hn : 0 < n) (hs : (S.card : ℝ) ≤ n) (hK : 0 ≤ K)
    (hz : Function.Injective z) (hu : ∀ a, ‖u a‖ = 1)
    (hinj : Function.Injective fun a => (u a,t a))
    (he : ∀ A : Finset Y,
      ((sameFiberPairs A.offDiag A.offDiag (segmentLength z)).card : ℝ) ≤ K * A.card^3) :
    let D := fun a => directMatches z (u a) (t a) ∩ (S ×ˢ S)
    let code := fun a (p : Y × Y) => (f p.1,g (sys a) p.2)
    let μ := fun i => ((S.filter fun x => f x = i).card : ℝ) / n
    let ν := fun a j => ((S.filter fun x => g (sys a) x = j).card : ℝ) / n
    let l := fun a ij => ((D a).filter fun p => code a p = ij).card
    (∑ a, ∑ ij ∈ (D a).image (code a) with 2 ≤ l a ij,
      (l a ij : ℝ)^2 / √(μ ij.1 * ν a ij.2)) ≤ 2 * K * Fintype.card τ * n^3 := by
  intro D code μ ν l
  let c := fun b (p : Y × Y) => (f p.1,g b p.2)
  let mass := fun b j => ((S.filter fun x => g b x = j).card : ℝ) / n
  let count := fun b a ij => ((D a).filter fun p => c b p = ij).card
  let cost := fun b a => ∑ ij ∈ (D a).image (c b) with 2 ≤ count b a ij,
    (count b a ij : ℝ)^2 / √(μ ij.1 * mass b ij.2)
  have hpos (b a) : 0 ≤ cost b a := sum_nonneg fun _ _ => by positivity
  have hbound (b) : ∑ a, cost b a ≤ 2 * K * n^3 := by
    refine (sum_sq_fibers_div_sqrt_le (fun a => directMatches z (u a) (t a)) S S f (g b)
      hn hK (sum_offDiag_directMatches_le hz hu hinj) he).trans ?_
    rw [show 2 * K * n^3 = 2 * (K * n * n * n) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hs (by positivity)
        (by positivity)) (by positivity)
  calc
    _ ≤ ∑ a, ∑ b, cost b a :=
      sum_le_sum fun a _ => single_le_sum (fun b _ => hpos b a) (mem_univ (sys a))
    _ = ∑ b, ∑ a, cost b a := sum_comm
    _ ≤ ∑ _b : τ, 2 * K * n^3 := sum_le_sum fun b _ => hbound b
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end PriceEntropy

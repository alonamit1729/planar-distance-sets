module

public import Application.PrescribedSlope
public import Application.PartitionIncidence
import Application.PartitionWeights
import Application.PartitionBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the middle-motion incidence inputs to a prescribed slope

The slopes are complex multipliers in an arbitrary affine coordinate.
The hypotheses on label populations are at the retuned terminal scale.
The spatial point-line and rich-motion inputs are those of
`MiddleGeometry`. There is no additional incidence input for partitions.
-/

public section

open Real Filter Finset
open Complex (planeCoords)
open scoped Pointwise
namespace PriceEntropy

/-- Estimate (2.9) at degree 100 from the ambient middle-motion
incidence estimates. Uniform over all partitions and subsets of
motions. Here `T` denotes the translations among all middle motions. -/
theorem eventually_within_parent (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ {α γ : Type*} [Fintype α] [DecidableEq α]
      [Fintype γ] [DecidableEq γ] (n : ℝ) (M : γ → Finset (α × α)) (T : Finset γ),
      L = log (2*n) → MiddleGeometry M T n (exp (L^(3/20:ℝ))) B →
      ∀ (A : Finset α) (U : Finset γ) (r : ℝ),
      let N := fun g => M g ∩ (A ×ˢ A)
      0 ≤ r → Nonempty (SlopePartition A N U (exp (L^(3/20:ℝ)/10)) r) →
      (∑ g ∈ U, ((N g).card : ℝ)^2) ≤
        10^9 * B^3 * n^3 * (L * √r + exp (-(L^(3/20:ℝ))/4)) := by
  filter_upwards [partition_budget B hB,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).eventually
      (eventually_ge_atTop (16*B))] with L cost hl hb
  intro α γ _ _ _ _ n M T hL h A U r N hr hp'
  obtain ⟨P⟩ := hp'
  have hn : 0 < n := by linarith only [h.size]
  have hl₀ := zero_lt_one.trans_le hl
  rcases U.eq_empty_or_nonempty with hU|⟨g,_⟩
  · rw [hU,sum_empty]
    positivity
  have hk : exp (L^(3/20:ℝ)) ^ 2 ≤ n := by
    rw [sq]
    exact (le_div_iff₀ (exp_pos _)).mp ((h.lower g).trans (h.upper g))
  have hA : (A.card : ℝ) ≤ n := by
    have he := h.area
    rw [Fintype.card_prod,Nat.cast_mul,← sq] at he
    exact (Nat.mono_cast (card_le_univ A)).trans (by
      nlinarith only [he,hn,Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  have h₁ : 8*B ≤ exp (L^(3/20:ℝ)/2) := by
    linarith only [hb,add_one_le_exp (L^(3/20:ℝ)/2)]
  have h₂ : exp (L^(3/20:ℝ)/2) ≤ exp (L^(3/20:ℝ)) :=
    exp_le_exp.mpr (by linarith only [hb,hB])
  have h₃ := exp_pos (L^(3/20:ℝ)/10)
  have hsum := fun g (hg : g ∈ U) =>
    P.sum_weight_le h₃ hA g hg (show N g ⊆ A ×ˢ A from inter_subset_right)
  have ht := MiddleGeometry.partition_estimate h (A ×ˢ A) U P.key (P.weight n)
    h₁ h₂ hk h₃ hr (P.weight_lower n) (P.sqrt_card_le h₃ hn.le hr) hsum
  rw [← hL] at ht
  exact ht.trans (cost r n hr hn)

/-- Price (6.2) for a single retained set, from the retuned (6.3)
on `E`. The affine action is required only on matches with both
endpoints in `E`. The final sum ranges over all middle motions whose
multipliers lie in the prescribed disk, including translations. -/
theorem eventually_prescribed_slope_spatial (C B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ {α γ : Type*} [Fintype α] [DecidableEq α]
      [Fintype γ] [DecidableEq γ] (E : Finset α) (Z : α → ℂ) (a : Fin 2 → ℝ)
      (δ n : ℝ) (M : γ → Finset (α × α)) (T : Finset γ) (v t : γ → ℂ),
      let z := fun x => Real.gridIndex a δ (planeCoords (Z x))
      let X := E.image z
      let N := fun A : Finset α => fun g => M g ∩ (A ×ˢ A)
      L = log (2*n) → MiddleGeometry M T n (exp (L^(3/20:ℝ))) B →
      E.Nonempty → 0 < δ →
      |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
      ((X-X).card : ℝ) ≤ L ^ C * X.card →
      (∀ u ∈ X, ((E.filter fun x => z x = u).card : ℝ) * X.card ≤ n * L^C) →
      (∀ g, ∀ p ∈ N E g, Z p.2 = v g * Z p.1 + t g) →
      ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ n * exp (-(log L)^2) ∧
      ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
      ∀ u : ℂ, u ≠ 0 →
        (∑ g with ‖v g/u-1‖ ≤ exp (-1025*H), ((N A g).card : ℝ)^2) ≤
          n^3 * exp (-100*H) := by
  have hb : 1 ≤ 10^9 * B^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)
  filter_upwards [eventually_prescribed_slope C hb,eventually_within_parent B hB] with L hs hp₀
  intro α γ _ _ _ _ E Z a δ n M T v t z X N hL h hE hδ hx hk hf hact
  refine hs E Z a δ n M univ v t hE hδ (by linarith only [h.size]) hx hk hf
    (fun g _ => hact g) ?_
  intro A _ U _ r hr _ _ hpart
  exact hp₀ n M T hL h A U r hr hpart

end PriceEntropy

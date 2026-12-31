module

public import Application.CoarseSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The relative disk estimate conditional on the within-cell incidence theorem

Price §6.3, with the terminal exponent in (6.3) raised from 0.03 to
0.08. The hypothesis `hinc` below is (2.9) at degree 100. It quantifies
over all subfamilies and partitions, with no slopes or disk conditions.
The threshold in L is uniform over all point sets and coordinates.
-/

public section

open Finset Real Filter
open Complex (planeCoords)
open scoped Pointwise
namespace PriceEntropy

private theorem slope_cost {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ log L ∧ L ≤ exp (L^(3/20:ℝ)/100) ∧
      ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
        C * (L * √(exp (-256*H)) + exp (-(L^(3/20:ℝ))/4)) ≤ exp (-100*H) := by
  have ho := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 3/20)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (log C))),
    ho.bound (by norm_num : (0:ℝ) < 1/100),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/50)).eventually
      (eventually_ge_atTop (408:ℝ))] with L hL hw ho' ht
  have hl := (le_max_left _ _).trans hw
  have hl₀ := zero_lt_one.trans_le hL
  have hc₀ := zero_lt_one.trans_le hC
  refine ⟨hl,?_,?_⟩
  · rw [← log_le_log_iff hl₀ (exp_pos _),log_exp]
    rw [rpow_one,norm_of_nonneg (zero_le_one.trans hl),
      norm_of_nonneg (rpow_nonneg hl₀.le _)] at ho'
    linarith only [ho']
  intro H hh hu
  have h₁ : log L ≤ H := (le_self_pow₀ hl (by decide : 3 ≠ 0)).trans hh
  have h₂ := (le_max_right _ _).trans (hw.trans h₁)
  have h₃ := hl.trans h₁
  have ht' : 408 * H ≤ L ^ (3/20:ℝ) := by
    refine (mul_le_mul ht hu (zero_le_one.trans h₃) (by linarith only [ht])).trans_eq ?_
    rw [← rpow_add hl₀]
    congr 1
    norm_num
  have h₄ : C * (L * √(exp (-256*H))) ≤ exp (-101*H) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul hc₀.ne' (by positivity),log_mul hl₀.ne' (by positivity),
      log_sqrt (exp_pos _).le,log_exp,log_exp]
    linarith only [h₁,h₂,h₃]
  have h₅ : C * exp (-(L^(3/20:ℝ))/4) ≤ exp (-101*H) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul hc₀.ne' (exp_pos _).ne',log_exp,log_exp]
    linarith only [h₂,ht']
  rw [mul_add]
  refine (add_le_add h₄ h₅).trans ?_
  rw [← two_mul,show -100*H = H + -101*H by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₃,add_one_le_exp H]) (exp_pos _).le

/-- The prescribed-slope inequality (6.2) on the retained set. This
uses the three retuned (6.3) hypotheses on `E` and explicitly assumes
the combinatorial estimate (2.9), with cutoff `exp (L^0.15)`.
The family `T` indexes the middle motions. A motion may have matches
outside the terminal set and need only act affinely on the matches inside. -/
theorem eventually_prescribed_slope (C : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ {α γ : Type*} [DecidableEq α]
      (E : Finset α) (Z : α → ℂ) (a : Fin 2 → ℝ) (δ n : ℝ)
      (M : γ → Finset (α × α)) (T : Finset γ) (v t : γ → ℂ),
      let z := fun x => Real.gridIndex a δ (planeCoords (Z x))
      let X := E.image z
      let N := fun A : Finset α => fun g => M g ∩ (A ×ˢ A)
      E.Nonempty → 0 < δ → 0 ≤ n →
      |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
      ((X-X).card : ℝ) ≤ L ^ C * X.card →
      (∀ u ∈ X, ((E.filter fun x => z x = u).card : ℝ) * X.card ≤ n * L^C) →
      (∀ g ∈ T, ∀ p ∈ N E g, Z p.2 = v g * Z p.1 + t g) →
      (∀ A ⊆ E, ∀ U ⊆ T, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        L ≤ exp (L^(3/20:ℝ)/100) →
        Nonempty (SlopePartition A (N A) U (exp (L^(3/20:ℝ)/10)) r) →
        (∑ g ∈ U, ((N A g).card : ℝ)^2) ≤
          B * n^3 * (L * √r + exp (-(L^(3/20:ℝ))/4))) →
      ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ n * exp (-(log L)^2) ∧
      ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
      ∀ u : ℂ, u ≠ 0 →
        (∑ g ∈ T with ‖v g/u-1‖ ≤ exp (-1025*H), ((N A g).card : ℝ)^2) ≤
          n^3 * exp (-100*H) := by
  filter_upwards [eventually_slope_partition C,slope_cost hB] with L h hc
  intro α γ _ E Z a δ n M T v t z X N hE hδ hn hx hk hf hact hinc
  obtain ⟨A,hA,hloss,hp⟩ := h (γ := γ) E Z a δ n hE hδ hn hx hk hf
  refine ⟨A,hA,hloss,?_⟩
  intro H hh hu u hu'
  let U := T.filter fun g => ‖v g/u-1‖ ≤ exp (-1025*H)
  have hpart : Nonempty (SlopePartition A (N A) U (exp (L^(3/20:ℝ)/10)) (exp (-256*H))) := by
    refine hp H hh hu u hu' (N A) U ?_
    intro g hg
    obtain ⟨hg₀,hg₁⟩ := mem_filter.mp hg
    refine ⟨v g,t g,hg₁,fun p hmatch => hact g hg₀ p ?_⟩
    obtain ⟨hm,ha⟩ := mem_inter.mp hmatch
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    exact mem_inter.mpr ⟨hm,mem_product.mpr ⟨hA ha₁,hA ha₂⟩⟩
  have hh₀ := (zero_le_one.trans (one_le_pow₀ hc.1)).trans hh
  refine (hinc A hA U (filter_subset _ _) _ (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith only [hh₀])) hc.2.1 hpart).trans ?_
  rw [mul_comm B,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.2.2 H hh hu) (by positivity)

end PriceEntropy

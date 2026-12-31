module

public import Application.CoarseChildren
public import Reusable.Order.GridOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed system of translated parents for §6.3
-/

public section
open scoped Pointwise
open Finset Filter Real
namespace PriceEntropy

private theorem refine_geom {ι : Type*} (a v : ι → ℝ) (δ : ℝ) (j : ℕ) :
    Int.gridIndex (2^j) (Real.gridIndex a δ v) = Real.gridIndex a (δ * 2^j) v := by
  funext i
  change ⌊(v i - a i)/δ⌋ / (2:ℤ)^j = ⌊(v i - a i)/(δ*2^j)⌋
  rw [← div_div,show (2:ℝ)^j = ((2^j:ℕ):ℝ) by simp,Int.floor_div_natCast]
  simp

/-- Geometric parent count and simultaneous child estimate in translated
half-open grids, with the same retained set at every depth. -/
theorem eventually_geometric_children (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {α : Type*} [DecidableEq α] (E : Finset α)
      (v : α → Fin 2 → ℝ) (a : Fin 2 → ℝ) (δ n : ℝ),
      let z := fun x => Real.gridIndex a δ (v x)
      let X := E.image z
      E.Nonempty → 0 ≤ n →
      |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
      ((X-X).card : ℝ) ≤ L ^ C * X.card →
      (∀ u ∈ X, ((E.filter fun x => z x = u).card : ℝ) * X.card ≤ n * L^C) →
      ∃ D : ℕ, ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ n * exp (-(log L)^2) ∧
        ((E.image fun x => Real.gridIndex a (δ * 2^D) (v x)).card : ℝ) ≤
          exp (L^(3/20:ℝ)/10) ∧
        ∀ m : ℕ, log L ^ 3 ≤ (m : ℝ) → (m : ℝ) ≤ L^(19/1000:ℝ) → m ≤ D ∧
        ∀ x ∈ A, ((A.filter fun y => Real.gridIndex a (δ * 2^(D-m)) (v y) =
            Real.gridIndex a (δ * 2^(D-m)) (v x)).card : ℝ) ≤
          exp (-(m:ℝ)/4) * (A.filter fun y => Real.gridIndex a (δ * 2^D) (v y) =
            Real.gridIndex a (δ * 2^D) (v x)).card := by
  have ho := isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 2/25)
  filter_upwards [eventually_coarse_children C, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max C 1)),
    ho.bound (by norm_num : (0:ℝ) < 1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/100)).eventually
      (eventually_ge_atTop (20 : ℝ))] with L h hL hW hr ht
  intro α _ E v a δ n z X hE hn hs hk hf
  obtain ⟨D,A,hA,he,hg⟩ := h E z n hE hn hs hk hf
  refine ⟨D,A,hA,he,?_,?_⟩
  · have h₀ := (zero_lt_one.trans_le hL).le
    have hw := (zero_lt_one.trans_le ((le_max_right _ _).trans hW)).le
    rw [rpow_natCast,norm_of_nonneg (pow_nonneg hw _),one_mul,norm_of_nonneg
      (rpow_nonneg h₀ _)] at hr
    have hu : (X.card : ℝ) ≤ exp (L^(3/20:ℝ)/10) := by
      have hx : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr (hE.image z)
      rw [← log_le_log_iff hx (exp_pos _),log_exp,
        show (3/20:ℝ) = 2/25 + 7/100 by norm_num, rpow_add (zero_lt_one.trans_le hL)]
      linarith only [(abs_le.mp hs).2,hr,mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans hW) hw,mul_le_mul_of_nonneg_left ht (rpow_nonneg h₀ (2/25:ℝ))]
    have hi : ((X.image (Int.gridIndex (2^D))).card : ℝ) ≤ X.card :=
      Nat.cast_le.mpr card_image_le
    simpa only [X,z,image_image,Function.comp_def,refine_geom] using hi.trans hu
  · simpa only [z,refine_geom] using hg

end PriceEntropy

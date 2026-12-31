module

public import Application.PlanarComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Slope disks for ordered comparison samples

The concentration estimate (6.2) weights motions by squared match counts.
We convert it to a uniform disk estimate on observations, allowing arbitrary
multiplicities of the map from comparisons to their motion labels.
-/

public section

open Finset Real Filter

namespace PriceEntropy

private theorem relative_slope_disk {W C : ℝ} (hW : 1 ≤ W) (hc : C + 1 ≤ W)
    {u z : ℂ} (hu : exp (-(W^4)) ≤ ‖u‖) (hz : ‖u - z‖ < exp (-(W^308))) :
    ‖z / u - 1‖ ≤ exp (-(C * W^305)) := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.mp ((exp_pos _).trans_le hu).ne'
  rw [← div_self h0, ← sub_div, norm_div, norm_sub_rev]
  refine (div_le_div₀ (exp_pos _).le hz.le (exp_pos _) hu).trans ?_
  rw [← exp_sub, exp_le_exp]
  have h₁ := pow_le_pow_right₀ hW (by decide : 4 ≤ 305)
  have h₂ : (C+1)*W^305 ≤ W^308 := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ W^305)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hW (by decide : 306 ≤ 308)
  linarith only [h₁, h₂]

private theorem comparison_fiber_count {Y : Type*} [Fintype Y] [DecidableEq Y]
    (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
    (hx : Function.Injective x) (hc : ∀ q ∈ s, IsComparison x q)
    (hv : ∀ q : ↥s, q.val.1 ∈ S ×ˢ S ∧ q.val.2 ∈ S ×ˢ S)
    (D : Finset ↥s) (U : Finset ↥(motionLabels x s)) (hu : ∀ a ∈ D, labelOf x a ∈ U) :
    (D.card : ℝ) ≤ ∑ j ∈ U, ((allMatches x j ∩ (S ×ˢ S)).card : ℝ)^2 := by
  have hmap : Set.MapsTo (labelOf x (s := s)) (D : Set ↥s) U := fun a ha => hu a ha
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  let T := allMatches x j ∩ (S ×ˢ S)
  have ht : (D.filter fun a => labelOf x a = j).card ≤ (T ×ˢ T).card := by
    refine card_le_card_of_injOn (fun a : ↥s => a.val) ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro q hq
    obtain ⟨_, he⟩ := mem_filter.mp hq
    unfold T
    rw [← he]
    have h := (directMotion_spec hx (hc q q.property)).2
    exact mem_product.mpr ⟨mem_inter.mpr ⟨h.1, (hv q).1⟩, mem_inter.mpr ⟨h.2, (hv q).2⟩⟩
  rw [card_product] at ht
  exact (Nat.cast_le.mpr ht).trans_eq (by rw [Nat.cast_mul, sq])

/-- Relative concentration on occurring motion labels with the (6.2) match weights
implies absolute disk bounds on the comparisons themselves. The threshold on
`L` depends only on the fixed constant `C`. -/
theorem eventually_slope_disk_count (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, let W := log L
    ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (n : ℝ) (x : Y → ℂ)
      (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y) (m : ↥(motionLabels x s) → ℂ),
    0 ≤ n → Function.Injective x → (∀ q ∈ s, IsComparison x q) →
    (∀ q : ↥s, q.val.1 ∈ S ×ˢ S ∧ q.val.2 ∈ S ×ˢ S) →
    (∀ j, exp (-(W^4)) ≤ ‖m j‖) →
    (∀ H : ℝ, W^3 ≤ H → H ≤ L^(1/100 : ℝ) → ∀ u : ℂ, u ≠ 0 →
      (∑ j with ‖m j / u - 1‖ ≤ exp (-(C * H)), ((allMatches x j ∩ (S ×ˢ S)).card : ℝ)^2)
        ≤ n^3 * exp (-(100 * H))) →
    ∀ a : ↥s, ((univ.filter fun b : ↥s =>
      ‖m (labelOf x a) - m (labelOf x b)‖ < exp (-(W^308))).card : ℝ)
      ≤ n^3 * exp (-(W^304)) := by
  have ho := isLittleO_log_rpow_rpow_atTop ((305 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (C + 1)),
    ho.bound (by norm_num : (0 : ℝ) < 1)] with L hL hW hc hb
  rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hL) _), one_mul] at hb
  intro W Y _ _ n x s S m hn hx hcomp hv hm hsum a
  let u := m (labelOf x a)
  have hu : exp (-(W^4)) ≤ ‖u‖ := hm _
  have h0 : u ≠ 0 := norm_ne_zero_iff.mp ((exp_pos _).trans_le hu).ne'
  refine le_trans ?_ ((hsum (W^305) (pow_le_pow_right₀ hW (by decide : 3 ≤ 305)) hb u h0).trans ?_)
  · apply comparison_fiber_count x s S hx hcomp hv
    intro b hb'
    exact mem_filter.mpr ⟨mem_univ _, relative_slope_disk hW hc hu (mem_filter.mp hb').2⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    change -(100 * log L ^ 305) ≤ -(log L ^ 304)
    linarith only [pow_le_pow_right₀ hW (by decide : 304 ≤ 305), one_le_pow₀ hW (n := 305)]

end PriceEntropy

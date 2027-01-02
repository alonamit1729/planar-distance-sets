module

-- Modified by Alon Amit’s PriceC48 campaign for fixed distance coefficients (2027-01-01).

public import Erdos89.NormalizeBox
public import Erdos89.JointSieve

@[expose] public section

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial
set_option maxHeartbeats 800000

variable {P Q V : Finset ℂ} {t d : ℝ}

/-! ## The improvement assertion

In this file t = log T is the *old* scale of the manuscript. The
parameter X used in the rotation model is t / 10000. We use residual
room in the estimates when replacing the old size by the size of a subset.
-/

def innerScale (t : ℝ) := (1/10000)*t

theorem innerScale_top : Tendsto innerScale atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id

theorem old_inner (t : ℝ) : old (innerScale t) = t := by unfold old innerScale; ring

theorem layout_bound :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Finset ℂ) (n : ℕ), 0 < V.card → n ≤ 2*V.card →
      ((V-V).card:ℝ) ≤ n*big 0.00000000001 t →
      Nonempty (Layout V (exp (0.00001 * innerScale t))) := by
  have hb : (0:ℝ) < 0.00000000001 := by norm_num
  filter_upwards [(loss_rate hb).le (b:=0.000000001) (by norm_num),
    (rank_rate hb).le (b:=0.000000001) (by norm_num)] with t hs hr V n hv hn hd
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact layout (spread_small hv hn hd) hs hr

theorem loss_rates (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, exp (-d*t) ≤ 1/2 ∧
      exp (-d*t) + exp (-0.03*innerScale t) ≤ 1 / t^4 := by
  have ha : ∀ᶠ t : ℝ in atTop, 2*t^4 ≤ exp (d*t) := by rate_bound
  have hb : ∀ᶠ t : ℝ in atTop, 2*t^4 ≤ exp (0.000003*t) := by rate_bound
  filter_upwards [ha,hb,eventually_ge_atTop 1] with t h₁ h₂ ht
  have hp : 0 < t := by linarith
  have hh : 1 ≤ t^4 := one_le_pow₀ ht
  rw [neg_mul,exp_neg,innerScale,← mul_assoc (-0.03),
    show (-0.03:ℝ)*(1/10000) = -0.000003 by norm_num,neg_mul,exp_neg]
  have he : (exp (d*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₁
  have he' : (exp (0.000003*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₂
  refine ⟨he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
  exact (add_le_add he he').trans_eq (by field_simp; ring)

theorem new_block :
    ∀ᶠ t : ℝ in atTop, ∀ {P V : Finset ℂ} {F : StableField}, Start P F t →
      ratio P ≤ exp (0.000001*t)/2 → V ⊆ P → P.card ≤ 2*V.card →
      ((V-V).card:ℝ) ≤ P.card * big 0.00000000001 t →
      Nonempty (BlockData V F (innerScale t)) := by
  have hd : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (0.000000001*t) := by rate_bound
  filter_upwards [hd,layout_bound,innerScale_top.eventually (eventually_ge_atTop 1)]
    with t hd hL ht P V F s hr hv hn hΔ
  have h₀ := s.many
  obtain ⟨l⟩ := hL V P.card (by omega) hn hΔ
  have h₁ : ratio V ≤ exp (0.000001*t) :=
    (ratio_half hv (by omega) hn hr (by positivity)).trans (by linarith)
  obtain ⟨ctx⟩ := s.conditions hv hn h₁
  have hh : Nonempty (Conditions V F (old (innerScale t))) := by
    rw [old_inner]
    exact ⟨ctx⟩
  obtain ⟨ctx'⟩ := hh
  refine ⟨l,ctx',s.deg.trans ?_,ht⟩
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact hd

theorem retained (hv : V ⊆ P) (hx : ((P \ V).card:ℝ) ≤ exp (-d*t)*P.card)
    (hs : (1-exp (-0.03*innerScale t))*V.card ≤ (Q.card:ℝ))
    (hl : exp (-d*t) + exp (-0.03*innerScale t) ≤ 1/t^4) :
    (P.card:ℝ)*(1-1/t^4) ≤ Q.card := by
  rw [card_sdiff_of_subset hv,Nat.cast_sub (card_le_card hv)] at hx
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv))
    (exp_pos (-0.03*innerScale t)).le
  have hp := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) P.card)
  linarith only [hx,hs,hn,hp]

theorem improve_normalized :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Start P F t → ratio P ≤ exp (0.000001*t)/2 →
      ∃ Q ⊆ P, (P.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox Q (exp (t/2)) ((t/2)^3) := by
  obtain ⟨d,hd,hset⟩ := Orders.difference_set (b:=0.00000000001) (by norm_num)
  filter_upwards [hset,Obstruction.inner_degree,new_block,innerScale_top.eventually rebox,
    loss_rates hd] with t hset hdeg hB hmodel hl P F s hr
  obtain ⟨ctx⟩ := s.conditions Subset.rfl (by omega) (hr.trans (half_le_self (exp_pos _).le))
  obtain ⟨V,hv,hx,hΔ⟩ := hset ctx
  have hn := retain_half hv (hx.trans (mul_le_mul_of_nonneg_right hl.1 (Nat.cast_nonneg _)))
  obtain ⟨q⟩ := hB s hr hv hn hΔ
  obtain ⟨Q,hq,hs,G,_,hG,hbox⟩ := hmodel q
  have hg : (G.degree:ℝ) ≤ (t/2)^3 := (Nat.cast_le.mpr hG).trans (hdeg ctx)
  have hb : InBox Q (exp (20*innerScale t)) ((t/2)^3) := ⟨G,hg,hbox⟩
  exact ⟨Q,hq.trans hv,retained hv hx hs hl.2,hb.mono
    (exp_le_exp.mpr (by unfold innerScale; linarith [s.large])) le_rfl⟩

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox

namespace Erdos89
open Rotation.Signal.Wide.Terminal.Rebox

/-- Proposed extension with threshold depending on the distance coefficient. -/
theorem box_improvement_fixed (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ C →
      ∃ Q ⊆ P, (P.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox Q (exp (t/2)) ((t/2)^3) := by
  filter_upwards [normalize_admissible,improve_normalized,eventually_ge_atTop (2000000*C)]
    with t hn hi ht P ha hC
  have hr : ratio P ≤ exp (0.000001*t)/2 :=
    hC.trans (by linarith [add_one_le_exp (0.000001*t)])
  obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn P ha (hr.trans (half_le_self (exp_pos _).le))
  obtain ⟨Q,hQ,hc,hb⟩ := hi s ((Progress.scaled_ratio P hu v).trans hr)
  obtain ⟨V,hV,he,hbox⟩ := Rotation.Signal.Initial.lift_box hu hQ hb
  rw [Progress.copy_card P hu] at hc
  exact ⟨V,hV,by rwa [he],hbox⟩

theorem box_improvement : Improvement exponent 1 :=
  box_improvement_fixed (1/2)

end Erdos89

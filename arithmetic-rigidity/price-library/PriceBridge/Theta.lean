/-
Assertion C of Price's Lean library for every ratio bound `θ < 1`.

This file is adapted from `Erdos89/BoxImprovement.lean` of Liam Price's repository
https://github.com/Leeham06972452/erdos-89 (commit `67b7fdf2b2a0d928684fc9c16f3d07635a594814`),
which is licensed under the Apache License 2.0 (a copy is in `LICENSE-erdos-89` in this folder).
Changes: `new_block'` is `new_block` of that file with the hypothesis `ratio V ≤ 1` in place
of `ratio P ≤ 1/2` (from which `new_block` derives it); `improve_normalized_theta` and
`box_improvement_theta` are `improve_normalized` and `box_improvement` with `ratio P ≤ θ`, for
any `θ < 1`, in place of `ratio P ≤ 1/2`; the lemma `ratio_le_one_of_dense` is new.

The library's `box_improvement` is Assertion C of Price's manuscript for sets with
`ratio P ≤ 1/2`. Its proof passes to a subset `V` that misses at most `exp(-d t)` of the points
and then needs `ratio V ≤ 1`; it gets this from `ratio P ≤ 1/2` and `|P| ≤ 2|V|`. Here we get
it from `ratio P ≤ θ` and `|V| ≥ θ |P|`, which holds once `exp(-d t) ≤ 1 - θ`, that is, for
all large `t`. Nothing else changes, and the loss stays `1/t⁴`.
-/
import Erdos89

set_option autoImplicit false

open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial

set_option maxHeartbeats 800000

/-- `new_block` with the hypothesis `ratio V ≤ 1` in place of `ratio P ≤ 1/2`. -/
theorem new_block' :
    ∀ᶠ t : ℝ in atTop, ∀ {P V : Finset ℂ} {F : StableField}, Start P F t →
      V ⊆ P → P.card ≤ 2*V.card → ratio V ≤ 1 →
      ((V-V).card:ℝ) ≤ P.card * big 0.00000000001 t →
      Nonempty (BlockData V F (innerScale t)) := by
  have hd : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (0.000000001*t) := by rate_bound
  filter_upwards [hd,layout_bound,innerScale_top.eventually (eventually_ge_atTop 1)]
    with t hd hL ht P V F s hv hn h₁ hΔ
  have h₀ := s.many
  obtain ⟨l⟩ := hL V P.card (by omega) hn hΔ
  obtain ⟨ctx⟩ := s.conditions hv hn h₁
  have hh : Nonempty (Conditions V F (old (innerScale t))) := by
    rw [old_inner]
    exact ⟨ctx⟩
  obtain ⟨ctx'⟩ := hh
  refine ⟨l,ctx',s.deg.trans ?_,ht⟩
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact hd

/-- A subset with at least `θ |P|` points of a set with `ratio P ≤ θ` has ratio at most 1. -/
theorem ratio_le_one_of_dense {P V : Finset ℂ} {θ : ℝ} (hv : V ⊆ P) (hV : 1 ≤ V.card)
    (hr : ratio P ≤ θ) (hc : θ * P.card ≤ V.card) : ratio V ≤ 1 := by
  have h := ratio_subset hv hV
  have hV' : (0:ℝ) < V.card := by exact_mod_cast hV
  have hP : (0:ℝ) ≤ P.card := Nat.cast_nonneg _
  have h2 : ratio P * P.card ≤ θ * P.card := mul_le_mul_of_nonneg_right hr hP
  have h3 : ratio V * V.card ≤ 1 * V.card := by linarith
  exact le_of_mul_le_mul_right h3 hV'

/-- `improve_normalized` for every ratio bound `θ < 1`. -/
theorem improve_normalized_theta {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Start P F t → ratio P ≤ θ →
      ∃ Q ⊆ P, (P.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox Q (exp (t/2)) ((t/2)^3) := by
  obtain ⟨d,hd,hset⟩ := Orders.difference_set (b:=0.00000000001) (by norm_num)
  have hsmall : ∀ᶠ t : ℝ in atTop, exp (-d*t) ≤ 1 - θ := by
    have h0 : Tendsto (fun t : ℝ => exp (-d*t)) atTop (nhds 0) := by
      have : Tendsto (fun t : ℝ => -d*t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact tendsto_exp_atBot.comp this
    exact h0.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hset,Obstruction.inner_degree,new_block',innerScale_top.eventually rebox,
    loss_rates hd,hsmall] with t hset hdeg hB hmodel hl hs' P F s hr
  obtain ⟨ctx⟩ := s.conditions Subset.rfl (by omega) (hr.trans hθ.le)
  obtain ⟨V,hv,hx,hΔ⟩ := hset ctx
  have hn := retain_half hv (hx.trans (mul_le_mul_of_nonneg_right hl.1 (Nat.cast_nonneg _)))
  have h4 := s.many
  have hV1 : 1 ≤ V.card := by omega
  have hc : θ * P.card ≤ V.card := by
    have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hv)
    rw [Nat.cast_add] at he
    have hm : exp (-d*t) * P.card ≤ (1 - θ) * P.card :=
      mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
    linarith
  obtain ⟨q⟩ := hB s hv hn (ratio_le_one_of_dense hv hV1 hr hc) hΔ
  obtain ⟨Q,hq,hs,G,_,hG,hbox⟩ := hmodel q
  have hg : (G.degree:ℝ) ≤ (t/2)^3 := (Nat.cast_le.mpr hG).trans (hdeg ctx)
  have hb : InBox Q (exp (20*innerScale t)) ((t/2)^3) := ⟨G,hg,hbox⟩
  exact ⟨Q,hq.trans hv,retained hv hx hs hl.2,hb.mono
    (exp_le_exp.mpr (by unfold innerScale; linarith [s.large])) le_rfl⟩

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox

namespace Erdos89
open Rotation.Signal.Wide.Terminal.Rebox

/-- **Assertion C for every ratio bound `θ < 1`**, with the loss `1/t⁴` of `box_improvement`. -/
theorem box_improvement_theta {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ θ →
      ∃ Q ⊆ P, (P.card : ℝ) * (1 - 1 / t ^ 4) ≤ Q.card ∧
        InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3) := by
  filter_upwards [normalize_admissible,improve_normalized_theta hθ] with t hn hi P ha hr
  obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn P ha (hr.trans hθ.le)
  obtain ⟨Q,hQ,hc,hb⟩ := hi s ((Progress.scaled_ratio P hu v).trans hr)
  obtain ⟨V,hV,he,hbox⟩ := Rotation.Signal.Initial.lift_box hu hQ hb
  rw [Progress.copy_card P hu] at hc
  exact ⟨V,hV,by rwa [he],hbox⟩

end Erdos89


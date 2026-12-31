module

public import Reusable.Analysis.BlockScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the lower blocks at the test scale

The two alternatives for the unscaled error cover the separated regime
and the other three orbit classes respectively. All dimensions and
operators share the same threshold.
-/

public section
open Real PiLp Filter
namespace PriceEntropy

private theorem block_gap {W : ℝ} (hw : 10000 ≤ W) {a b : ℕ} (hab : a < b) :
    10000 * W^a ≤ W^b := by
  have hW : 1 ≤ W := by linarith only [hw]
  apply (mul_le_mul_of_nonneg_right hw (pow_nonneg (zero_le_one.trans hW) a)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hW hab

set_option maxHeartbeats 900000 in
private theorem block_cost {W A T δ : ℝ} {r : ℕ} (hw : 10000 ≤ W)
    (hr : 1 ≤ (r:ℝ)) (hr' : (r:ℝ) ≤ 10 * W^2) (ha : W^10 ≤ A)
    (ht : 10 * r * A ≤ T) (hd : δ ≤ exp (-20*T)) :
    let n := (r:ℝ)^2 * (exp (-A) * exp (A/4))
    let e := (r:ℝ)^2 * (exp (r*A) * δ)
    let u := exp (3000 * W^3)
    n ≤ exp (-A/2) ∧ e ≤ exp (-10*T) ∧ 2*u ≤ exp (W^5) ∧
      2*u*(n+e) ≤ 1 := by
  intro n e u
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have h₃ := (block_gap hw (show 3 < 10 from by decide)).trans ha
  have h₄ : 1 ≤ W^3 := one_le_pow₀ hW
  have ha' := (pow_nonneg hW₀ _).trans ha
  have ht' : 10 * A ≤ T := by
    linarith only [ht, le_mul_of_one_le_left ha' hr]
  have hsq : (r:ℝ)^2 ≤ exp (W^3 + W^3) := by
    have hb : (r:ℝ) ≤ exp (W^3) := by
      linarith only [hr', sq_nonneg W, block_gap hw (show 2 < 3 from by decide), add_one_le_exp (W^3)]
    rw [exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) hb _
  have hn : n ≤ exp (-A/2) := by
    refine (mul_le_mul_of_nonneg_right hsq (by positivity :
      0 ≤ exp (-A) * exp (A/4))).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only [h₃, h₄]
  have he : e ≤ exp (-10*T) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
      (sq_nonneg (r:ℝ))).trans ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans ?_)
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only [ht, ht', h₃, h₄]
  have hu : 2*u ≤ exp (1 + 3000 * W^3) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
  refine ⟨hn,he,hu.trans (exp_le_exp.mpr ?_),?_⟩
  · linarith only [block_gap hw (show 3 < 5 from by decide), h₄]
  have hne : n + e ≤ exp (1 + -A/2) := by
    rw [exp_add]
    have hh := he.trans (exp_le_exp.mpr (show -10*T ≤ -A/2 by linarith only [ht',ha']))
    exact (add_le_add hn hh).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le))
  refine (mul_le_mul_of_nonneg_left hne
    (by unfold u; positivity : 0 ≤ 2 * u)).trans
      ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_one_iff]
  linarith only [h₃, h₄]


set_option maxHeartbeats 1200000 in
/-- The decomposition (8.2), with an inverse estimate on the range.
The same expanding map works on every motion. The hypotheses require
bounds on the original block entries before scaling. -/
theorem eventually_block_scale :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℕ} {E : Fin r → Type*}
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
      (A T δ : ℝ),
      let W := log L
      let U := exp (3000 * W^3)
      let S := blockScale E (fun i => ((r:ℝ)-i.val)*A)
      1 ≤ (r:ℝ) → (r:ℝ) ≤ 10 * W^2 → 0 ≤ δ →
      ((A = L ^ (3/10000:ℝ) ∧ T = L ^ (1/1000:ℝ) ∧ δ = 0) ∨
       (A = W^3000 ∧ T = L ^ (1/20000:ℝ) ∧ δ ≤ exp (-(L^(1/10000:ℝ))/2))) →
      W^5100 ≤ T ∧ T ≤ L^(1/100:ℝ) ∧ 10 * r * A ≤ T ∧
      (∀ x, ‖x‖ ≤ ‖S x‖) ∧
      (∀ x, ‖x‖ ≤ exp (9*r*A) → ‖S x‖ ≤ exp (10*r*A)) ∧
      ∀ (M D : PiLp 2 E →L[ℝ] PiLp 2 E),
      (∀ x : PiLp 2 E, ∀ i, ‖D x i‖ ≤ U * ‖x i‖ ∧ ‖x i‖ ≤ U * ‖D x i‖) →
      (∀ i j : Fin r, j < i → ∀ v, ‖(M-D) (single 2 j v) i‖ ≤ exp (A/4) * ‖v‖) →
      (∀ i j : Fin r, i ≤ j → ∀ v, ‖(M-D) (single 2 j v) i‖ ≤ δ * ‖v‖) →
      ∃ N R : PiLp 2 E →L[ℝ] PiLp 2 E,
        (∀ x, S (M x) = (D + N + R) (S x)) ∧
        (∀ i j : Fin r, i ≤ j → ∀ v, N (single 2 j v) i = 0) ∧
        ‖N‖ ≤ exp (-A/2) ∧ ‖R‖ ≤ exp (-10*T) ∧
        ‖D + N + R‖ ≤ exp (W^5) ∧ ∀ x, ‖x‖ ≤ exp (W^5) * ‖(D + N + R) x‖ := by
  have ho := isLittleO_log_rpow_rpow_atTop ((5100:ℕ):ℝ) (by norm_num : (0:ℝ)<1/20000)
  filter_upwards [eventually_ge_atTop (1:ℝ), ho.bound zero_lt_one,
    tendsto_log_atTop.eventually (eventually_ge_atTop (10000:ℝ))] with L hL ho hw
  intro r E _ _ A T δ W U S hr hr' hδ h
  change 10000 ≤ W at hw
  have h₁ : 1 ≤ W := by linarith only [hw]
  have h₀ := zero_le_one.trans h₁
  have hl := zero_lt_one.trans_le hL
  rw [rpow_natCast, norm_of_nonneg (pow_nonneg h₀ _), one_mul,
    norm_of_nonneg (rpow_nonneg hl.le _)] at ho
  change W^5100 ≤ L^(1/20000:ℝ) at ho
  have h₁₀ : W^10 ≤ W^5100 := pow_le_pow_right₀ h₁ (by decide)
  have hp : W^5100 ≤ T ∧ T ≤ L^(1/100:ℝ) ∧ W^10 ≤ A ∧
      10 * r * A ≤ T ∧ δ ≤ exp (-20*T) := by
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,he⟩
    · refine ⟨ho.trans (rpow_le_rpow_of_exponent_le hL (by norm_num)),
        rpow_le_rpow_of_exponent_le hL (by norm_num),
        h₁₀.trans (ho.trans (rpow_le_rpow_of_exponent_le hL (by norm_num))),
        ?_, (exp_pos _).le⟩
      have hc : 10 * (r:ℝ) ≤ W^5100 := by
        linarith only [hr', sq_nonneg W, block_gap hw (show 2 < 5100 from by decide)]
      refine (mul_le_mul_of_nonneg_right (hc.trans ho)
        (rpow_nonneg hl.le (3/10000:ℝ))).trans ?_
      rw [← rpow_add hl]
      exact rpow_le_rpow_of_exponent_le hL (by norm_num)
    · refine ⟨ho, rpow_le_rpow_of_exponent_le hL (by norm_num),
        pow_le_pow_right₀ h₁ (by decide), ?_, he.trans (exp_le_exp.mpr ?_)⟩
      · have hc : 10 * (r:ℝ) ≤ 10000 * W^2 := by linarith only [hr',sq_nonneg W]
        refine (mul_le_mul_of_nonneg_right hc (pow_nonneg h₀ _)).trans ?_
        rw [mul_assoc, ← pow_add]
        exact (block_gap hw (by decide : 2+3000 < 5100)).trans ho
      · have hy : 40 ≤ L^(1/20000:ℝ) := by
          refine le_trans ?_ ho
          linarith only [hw, le_self_pow₀ h₁ (show 5100 ≠ 0 from by decide)]
        have hq := mul_le_mul_of_nonneg_right hy (rpow_nonneg hl.le (1/20000:ℝ))
        rw [← rpow_add hl, show (1/20000:ℝ)+1/20000 = 1/10000 by norm_num] at hq
        linarith only [hq]
  obtain ⟨ht,ht',ha,hT,hd⟩ := hp
  have ha' := (pow_nonneg h₀ _).trans ha
  have hb (i : Fin r) : 0 ≤ ((r:ℝ)-i.val)*A ∧ ((r:ℝ)-i.val)*A ≤ r*A := by
    constructor
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast i.isLt.le)) ha'
    · exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) ha'
  refine ⟨ht,ht',hT,fun x => (blockScale_bounds hb x).1,?_,?_⟩
  · intro x hx
    refine (blockScale_bounds hb x).2.trans
      ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  intro M D hD hlo hhi
  obtain ⟨hn,he,hu,hs⟩ := block_cost hw hr hr' ha hT hd
  obtain ⟨N,R,heq,hstrict,hn',he',hf,hi⟩ := exists_blockScale_decomposition M D ha'
    (one_le_exp (by positivity)) (exp_pos _).le hδ hD hlo hhi hs
  exact ⟨N,R,heq,hstrict,hn'.trans hn,he'.trans he,hf.trans hu,
    fun x => (hi x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))⟩

end PriceEntropy

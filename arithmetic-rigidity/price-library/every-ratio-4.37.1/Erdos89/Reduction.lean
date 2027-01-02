module

public import Erdos89.Iteration

@[expose] public section

/-!
# Reduction of the planar conjecture to the four assertions of §1.2

This module proves an implication. It keeps the mathematical hypotheses visible
as arguments and makes no declarations postulating the four assertions.
-/

noncomputable section
open Filter Finset
open scoped Topology Classical

namespace Erdos89

/-- Increasing a box parameter from exp(δ W) is unnecessary once W is
large enough, since 100 W² ≤ (δ W)³. -/
theorem first_box_on_bad_sequence (hA : Degree) (hB : FirstBox)
    {P : ℕ → Finset ℂ} (bad : BadSequence P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ δ₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ i in atTop, ∃ Q ⊆ P i, c * (P i).card ≤ (Q.card : ℝ) ∧
        InBox Q (Real.exp (δ * W (P i).card)) ((δ * W (P i).card) ^ 3) := by
  have hf : ∀ᶠ i in atTop, FieldModel (P i) (100 * W (P i).card ^ 2) := by
    filter_upwards [bad.1.eventually hA, bad.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with i ha hr
    exact ha (P i) rfl (le_of_lt hr)
  obtain ⟨δ₁,hδ₁,h⟩ := hB P bad hf
  let δ := min δ₁ (δ₀ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₀)
  obtain ⟨c,hc,hfreq⟩ := h δ hδ (min_le_left ..)
  refine ⟨δ,hδ,by linarith [show δ ≤ δ₀ / 2 from min_le_right ..],c,hc,?_⟩
  refine (hfreq.and_eventually (bad.1.eventually (initial_degree hδ))).mono ?_
  rintro i ⟨⟨Q,hQ,hn,hb⟩,hd⟩
  exact ⟨Q,hQ,hn,hb.mono le_rfl hd⟩

/-- The shrinking boxes contradict the terminal lower bound. -/
theorem no_bad_sequence (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀)
    (P : ℕ → Finset ℂ) (bad : BadSequence P) : False := by
  obtain ⟨B,hBpos,loss,step,term⟩ := common_cutoff hC himp hterm
  obtain ⟨δ,hδ,hδ',c,hc,hfreq⟩ := first_box_on_bad_sequence hA hB bad hδ₀
  let b := Real.exp (-(Real.exp (2*B)) ^ 110)
  have hb : 0 < b := Real.exp_pos _
  let a := c/2
  have ha : 0 < a := half_pos hc
  have hlarge := (tendsto_W.comp bad.1).eventually (eventually_ge_atTop (B / δ))
  have hcard := bad.1.eventually (dense_card ha)
  have hsmall := bad.2.eventually (gt_mem_nhds (show 0 < a * min (1/2) b from
    mul_pos ha (lt_min (by norm_num) hb)))
  obtain ⟨i,⟨Q,hQ,hn,hbox⟩,hl,hv,hr⟩ :=
    (hfreq.and_eventually (hlarge.and (hcard.and hsmall))).exists
  let n := (P i).card
  let t₀ := δ * W n
  change B / δ ≤ W n at hl
  change ratio (P i) < a * min (1/2) b at hr
  change c * (n : ℝ) ≤ (Q.card : ℝ) at hn
  have ht : B ≤ t₀ := (div_le_iff₀' hδ).mp hl
  have small (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
      2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R < min (1/2) b := by
    have hsize : a * n ≤ (R.card : ℝ) := by unfold a; linarith
    obtain ⟨h2,hw⟩ := hv R.card hsize
    have hwn : 0 ≤ W n := by linarith [div_pos hBpos hδ]
    change W n ≤ 2 * W R.card at hw
    refine ⟨h2, ?_, ratio_subset_lt hR (by omega) hsize (le_min (by norm_num) hb.le) hr⟩
    calc
      t₀ ≤ (δ₀ / 2) * W n := mul_le_mul_of_nonneg_right (by linarith) hwn
      _ ≤ (δ₀ / 2) * (2 * W R.card) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have valid (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
      2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R ≤ 1/2 := by
    obtain ⟨h2,hw,hmin⟩ := small R hR hrn
    exact ⟨h2,hw,hmin.le.trans (min_le_left ..)⟩
  have hstart : (Q.card : ℝ) * (1 - C / t₀ ^ 4) ≤ Q.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  obtain ⟨R,hR,hrn,u,hu,h2b,hadm⟩ :=
    descend hBpos (Nat.cast_nonneg Q.card) hC loss step valid ht le_rfl hQ hstart hbox
  have hlow : b ≤ ratio R := by
    refine le_trans ?_ (term u hu R hadm)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h2b) _)
  exact (not_lt_of_ge hlow) (lt_of_lt_of_le (small R hR hrn).2.2 (min_le_right ..))

/-- Section 1.2 with the uniform conclusion, conditional on A–D. -/
theorem planar_of_assertions (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀) : PlanarBound := by
  rw [planar_iff_complex]
  by_contra h
  obtain ⟨P,bad⟩ := counterexamples h
  exact no_bad_sequence hA hB hδ₀ hC himp hterm P bad

/-- The corresponding conditional asymptotic statement. -/
theorem erdos89_of_assertions (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀) : ErdosBound :=
  planar_iff_bigO.mp (planar_of_assertions hA hB hδ₀ hC himp hterm)

end Erdos89

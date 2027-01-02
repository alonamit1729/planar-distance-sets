module

public import Erdos89.Reduction

@[expose] public section

/-!
# A reduction with a qualitative terminal estimate

Only bounded box parameters occur at the end of the descent. In particular
the analytic estimates at that point may depend arbitrarily on the bounds
for the box and the degree. We can even omit the finitely many small
cardinalities. This separates uniformity in the iteration from uniformity
in the arithmetic of a fixed number field.
-/

noncomputable section
open Filter Finset
open scoped Topology Classical

namespace Erdos89

/-- The fixed-box version of the terminal count. -/
def FixedBoxBound : Prop :=
  ∀ T d : ℝ, 0 < T → 0 < d →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      InBox P T d → c ≤ ratio P

/-- Every bad sequence would have a positive-density subsequence of subsets
in a single bounded range of parameters. The subsets themselves can vary. -/
theorem bounded_boxes_of_bad (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (himp : Improvement δ₀ C)
    {P : ℕ → Finset ℂ} (bad : BadSequence P) :
    ∃ T d a : ℝ, 0 < T ∧ 0 < d ∧ 0 < a ∧
      ∃ᶠ i in atTop, ∃ Q ⊆ P i, a * (P i).card ≤ (Q.card : ℝ) ∧ InBox Q T d := by
  obtain ⟨B,hBpos,_,loss,step⟩ := step_cutoff hC himp 0
  obtain ⟨δ,hδ,hδ',c,hc,hfreq⟩ := first_box_on_bad_sequence hA hB bad hδ₀
  let a := c/2
  have ha : 0 < a := half_pos hc
  have hlarge := (tendsto_W.comp bad.1).eventually (eventually_ge_atTop (B / δ))
  have hcard := bad.1.eventually (dense_card ha)
  have hsmall := bad.2.eventually (gt_mem_nhds (show (0 : ℝ) < a * (1/2) by positivity))
  refine ⟨Real.exp (2*B),(2*B)^3,a,Real.exp_pos _,by positivity,ha,?_⟩
  refine (hfreq.and_eventually (hlarge.and (hcard.and hsmall))).mono ?_
  rintro i ⟨⟨Q,hQ,hn,hbox⟩,hl,hv,hr⟩
  let n := (P i).card
  let t₀ := δ * W n
  change B / δ ≤ W n at hl
  change ratio (P i) < a * (1/2) at hr
  change c * (n : ℝ) ≤ (Q.card : ℝ) at hn
  have ht : B ≤ t₀ := (div_le_iff₀' hδ).mp hl
  have valid (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
      2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R ≤ 1/2 := by
    have hsize : a * n ≤ (R.card : ℝ) := by unfold a; linarith
    obtain ⟨h2,hw⟩ := hv R.card hsize
    have hwn : 0 ≤ W n := by linarith [div_pos hBpos hδ]
    change W n ≤ 2 * W R.card at hw
    refine ⟨h2, ?_, (ratio_subset_lt hR (by omega) hsize (by norm_num) hr).le⟩
    calc
      t₀ ≤ (δ₀ / 2) * W n := mul_le_mul_of_nonneg_right (by linarith) hwn
      _ ≤ (δ₀ / 2) * (2 * W R.card) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have hstart : (Q.card : ℝ) * (1 - C / t₀ ^ 4) ≤ Q.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  obtain ⟨R,hR,hrn,u,hu,h2b,hadm⟩ :=
    descend hBpos (Nat.cast_nonneg Q.card) hC loss step valid ht le_rfl hQ hstart hbox
  refine ⟨R,hR,?_,hadm.2.2.mono (Real.exp_le_exp.mpr h2b)
    (pow_le_pow_left₀ (hBpos.le.trans hu) h2b _)⟩
  change a * n ≤ (R.card : ℝ)
  unfold a
  linarith

/-- The reduction with no uniform number-field estimate at the terminal step. -/
theorem planar_of_fixed_box (hA : Degree) (hB : FirstBox)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (himp : Improvement δ₀ C)
    (fixed : FixedBoxBound) : PlanarBound := by
  rw [planar_iff_complex]
  by_contra h
  obtain ⟨P,bad⟩ := counterexamples h
  obtain ⟨T,d,a,hT,hd,ha,freq⟩ := bounded_boxes_of_bad hA hB hδ₀ hC himp bad
  obtain ⟨b,hb,hbound⟩ := fixed T d hT hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  have small := bad.2.eventually (gt_mem_nhds (mul_pos ha hb))
  have large := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp bad.1).eventually
    (eventually_ge_atTop (((N : ℝ) + 1) / a))
  obtain ⟨i,⟨Q,hQ,hn,hbox⟩,hs,hl⟩ := (freq.and_eventually (small.and large)).exists
  have hc : N + 1 ≤ Q.card := by
    have hreal : (N : ℝ) + 1 ≤ Q.card := ((div_le_iff₀' ha).mp hl).trans hn
    exact_mod_cast hreal
  exact not_lt_of_ge (hN Q.card (by omega) Q rfl hbox)
    (ratio_subset_lt hQ (by omega) hn hb.le hs)

end Erdos89

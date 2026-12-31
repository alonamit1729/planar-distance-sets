module

public import Application.RegularFamily
public import Application.RegularComparisonMass
import Application.EntropyScale
import Application.RegularComparisonRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The actual restricted comparison law and (2.5) -/
public section
open Filter Finset Real InformationTheory
namespace PriceEntropy

private theorem eventually_regular_mass {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (z : Y → ℂ)
      (V : Finset Y) (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let s := regularComparisons z V D U
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n / (L^(9/20:ℝ)) →
      n - V.card ≤ n / L^(1/100:ℝ) → (D.card:ℝ) ≤ n^2 / L^(1/100:ℝ) →
      (U.card:ℝ) ≤ A * L^(4/25:ℝ) * n^3 →
      1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 13/L^(1/100:ℝ) ∧
        1/2 ≤ ∑ q ∈ s, uniformSegmentWeight z q := by
  filter_upwards [eventually_regular_comparison_rate hA, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually
      (eventually_ge_atTop 26)] with L h hl ht
  intro Y _ _ z V D U n s hL hn hz hd hv hD hU
  have hp := zero_lt_two.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  have h₁ := (h (r := 0) (p := n) (d := 0) hn le_rfl (by positivity) le_rfl (Nat.cast_nonneg _)
    (by simp) (by simp) hU).2.1
  simp only [sub_self,mul_zero,zero_div,zero_add] at h₁
  have h₂ := h₁.trans (one_div_le_one_div_of_le (by positivity)
    (rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ)/100 ≤ 1/20)))
  have hm := regular_comparison_mass hz hn (by rw [← hL]; exact hd) V D U
  rw [← hL] at hm
  have hw : 1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 13/L^(1/100:ℝ) := by
    refine hm.trans ((add_le_add (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hp.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num))
        (sq_nonneg _))) h₂).trans_eq ?_)
    change 8*(n/L^(1/100:ℝ))/n + 4*(n^2/L^(1/100:ℝ))/n^2 + 1/L^(1/100:ℝ) = _
    field_simp
    ring
  refine ⟨hw,?_⟩
  have hs : 13/L^(1/100:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change 26 ≤ L^(1/100:ℝ) at ht
    linarith only [ht]
  linarith only [hs,hw]

set_option maxHeartbeats 550000 in
/-- On regular comparisons, both the mass and collision assumptions
of (2.4) and all three estimates of (2.5) follow from the deletion
budgets and in-order coverage. The product reference uses all matches
in the retained set `V`, including matches not used by the event. -/
theorem eventually_regular_comparison_entropy {C F : ℝ}
    (hC : 1 ≤ C) (hSS : SpatialBound C) (hF : 0 ≤ F) :
    ∀ᶠ n : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (z : Y → ℂ)
      (V : Finset Y) (E : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let L := log (2*n)
      let K := exp (L^(3/20:ℝ))
      let A := 2*log L
      let s := regularComparisons z V E U
      let P := conditionedSegmentLaw z s
      n = Fintype.card Y → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n / (L^(9/20:ℝ)) →
      n - V.card ≤ n / L^(1/100:ℝ) → (E.card:ℝ) ≤ n^2 / L^(1/100:ℝ) →
      (U.card:ℝ) ≤ F * L^(4/25:ℝ) * n^3 →
      (∀ q ∈ s, directMotion z q ∈ middleMotions z K) →
      1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 13/L^(1/100:ℝ) ∧
      (∀ q, 0 < P q) ∧ (∑ q, P q) = 1 ∧ (∑ q, P q^2) ≤ exp A / (n^3*L) ∧
      let S := fun g : ↥(motionLabels z s) => allMatches z g ∩ (V ×ˢ V)
      let motion := labelOf z (s := s)
      let a := fun i : ↥s => i.val.1
      let b := fun i : ↥s => i.val.2
      let D := (8 * C) ^ 2
      let B := n ^ 3 * log (2 * n)
      let m := fun g => ∑ i ∈ univ with motion i = g, P i
      let law := fun g y => (∑ i ∈ univ with motion i = g ∧ (a i, b i) = y, P i) / m g
      let marginal := ∑ g, m g * log (m g / (((S g).card : ℝ) ^ 2 / B))
      let cond := ∑ g, m g * ∑ y ∈ S g ×ˢ S g,
        law g y * log (law g y / (((S g).card : ℝ)⁻¹ * ((S g).card : ℝ)⁻¹))
      let p := fun y => ∑ i ∈ univ with a i = y, P i
      let deficit := ∑ y, p y * log (n ^ 2 * p y)
      (∀ g, 0 < m g → ∑ y ∈ S g ×ˢ S g, law g y = 1) ∧
        -log (80 * D ^ 2) ≤ marginal ∧ marginal ≤ A ∧
        0 ≤ cond ∧ cond ≤ A + log (80 * D ^ 2) ∧ marginal + cond ≤ A ∧
        finsetMutualInfo univ p ≤ deficit ∧
        deficit ≤ (4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)) * A := by
  have ht : Tendsto (fun n : ℝ => log (2*n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_entropy_scale_conditions C (n := fun n : ℝ => n) tendsto_id
    (segment_cost_isLittleO tendsto_id), ht.eventually (eventually_regular_mass hF),
    ht.eventually (eventually_ge_atTop (16:ℝ))] with n hsc hb hl
  intro Y _ _ z V E U L K A s P hcard hz hd hv he hu hm
  subst n
  obtain ⟨hn,hK,hA,hL⟩ := hsc
  obtain ⟨hloss,hmass⟩ := hb z V E U rfl hn hz hd hv he hu
  have hc : ∀ q ∈ s, IsComparison z q := fun _ hq =>
    (mem_allComparisons hz).mp (mem_filter.mp hq).1
  have hV : ∀ i : ↥s, i.val.1 ∈ V ×ˢ V ∧ i.val.2 ∈ V ×ˢ V := by
    intro i
    obtain ⟨_,ha,hb',_⟩ := mem_filter.mp i.property
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sdiff.mp ha).1
    obtain ⟨hx',hy'⟩ := mem_product.mp (mem_sdiff.mp hb').1
    exact ⟨mem_product.mpr ⟨hx,hx'⟩,mem_product.mpr ⟨hy,hy'⟩⟩
  obtain ⟨hp,hp₁,hsq,ha⟩ := conditionedSegmentLaw_budget hz hl hd hc hmass
  exact ⟨hloss,hp,hp₁,hsq,planar_comparison_entropy hz hn hc hK hC
    (fun q hq => (middleMotions_spec hz (K := K) ⟨_,hm q hq⟩).2)
    hSS V hV (fun i => (hp i).le) hp₁ hsq ha hA hL⟩

end PriceEntropy

module

public import Application.UniformSegments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioning the comparison law in Price §8.7

Under the distinct distance bound, every event of mass at least one half
satisfies (2.4) after conditioning, with the specific cost `A = 2 log L`
used in §8.7. The event may be specified by any finite set of comparisons.
Only the endpoint information conclusion needs an incidence input.
-/

@[expose] public section

open Finset Real InformationTheory Filter Asymptotics

namespace PriceEntropy

/-- Fixed cutoffs for the stronger distance hypothesis. -/
theorem threshold_gt_sixteen {x : ℝ} (hx : 65537 ≤ x) : 16 < x^(9/20:ℝ) := by
  have h : 1 ≤ x := by linarith only [hx]
  have hp := zero_lt_one.trans_le h
  by_contra! he
  have hh := pow_le_pow_left₀ (rpow_pos_of_pos hp (9/20)).le he 4
  rw [← rpow_mul_natCast hp.le] at hh
  have hl : x ≤ x ^ ((9/20:ℝ) * (↑(4:ℕ):ℝ)) :=
    self_le_rpow_of_one_le h (by norm_num)
  linarith only [hx, hl.trans hh]

variable {X : Type*} [Fintype X] [DecidableEq X] {z : X → ℂ}
local notation "Pairs" => ((X × X) × (X × X))
local notation "n" => (Fintype.card X : ℝ)
local notation "L" => log (2 * n)
variable {s : Finset ((X × X) × (X × X))}

/-- Collision estimate for the full law on an injectively indexed point set
with at most `n / (L^(9/20:ℝ))` distinct lengths. The calculation also allows repeated
point coordinates when the key set includes zero. -/
theorem uniformSegmentWeight_collision_le (hn : 2 ≤ n)
    (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ))) :
    ∑ q ∈ allComparisons z, uniformSegmentWeight z q ^ 2 ≤ 4 / (n ^ 3 * (L^(9/20:ℝ))) := by
  have hn' : 0 < n := by linarith
  have hl : 0 < L := log_pos (by linarith)
  have hm : n ^ 2 / 2 ≤ n * (n - 1) := by nlinarith
  rw [sum_sq_uniformSegmentWeight]
  calc
    _ ≤ (n / (L^(9/20:ℝ))) / (n ^ 2 / 2) ^ 2 :=
      div_le_div₀ (by positivity) hd (by positivity) (pow_le_pow_left₀ (by positivity) hm 2)
    _ = _ := by field_simp; ring

/-- The probability of an arbitrary family of `N` comparisons is at most
`2 √(N/(n³ (L^(9/20:ℝ))))`. This is the count-to-probability step of §§2.3 and 8.1. -/
theorem uniformSegmentWeight_count_le (hz : Function.Injective z) (hn : 2 ≤ n)
    (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ))) (hc : ∀ q ∈ s, IsComparison z q) :
    ∑ q ∈ s, uniformSegmentWeight z q ≤ 2 * √((s.card : ℝ) / (n ^ 3 * (L^(9/20:ℝ)))) := by
  have hs : s ⊆ allComparisons z := fun q hq => (mem_allComparisons hz).mpr (hc q hq)
  refine (sum_le_sqrt_mul_of_card_le_of_sum_sq_le hs le_rfl
    (uniformSegmentWeight_collision_le hn hd)).trans_eq ?_
  rw [show (s.card : ℝ) * (4 / (n ^ 3 * (L^(9/20:ℝ)))) = 2 ^ 2 * (s.card / (n ^ 3 * (L^(9/20:ℝ)))) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The retained comparison law on the subtype used by the planar entropy theorem. -/
noncomputable def conditionedSegmentLaw (z : X → ℂ) (s : Finset Pairs) (q : ↥s) : ℝ :=
  uniformSegmentWeight z q.val / ∑ p ∈ s, uniformSegmentWeight z p

/-- Exact normalization and collision cost for a retained family of positive mass.
No assumption on the middle range or the number of distinct distances is needed. -/
theorem conditionedSegmentLaw_exact (hz : Function.Injective z)
    (hc : ∀ q ∈ s, IsComparison z q) (hm : 0 < ∑ q ∈ s, uniformSegmentWeight z q) :
    let M := ∑ q ∈ s, uniformSegmentWeight z q
    let P := conditionedSegmentLaw z s
    (∀ q, 0 < P q) ∧ (∑ q, P q) = 1 ∧
      (∑ q, P q ^ 2) = (∑ q ∈ s, uniformSegmentWeight z q ^ 2) / M ^ 2 ∧
      (∑ q, P q ^ 2) ≤ (segmentLengths z).card / ((n * (n - 1)) ^ 2 * M ^ 2) := by
  have hs : s ⊆ allComparisons z := fun q hq => (mem_allComparisons hz).mpr (hc q hq)
  obtain ⟨hp, hp₁, he, hb⟩ := condition_positive_weights hs (uniformSegmentWeight_pos z) hm
  rw [sum_sq_uniformSegmentWeight, div_div] at hb
  exact ⟨hp, hp₁, he, hb⟩

private theorem half_mass_bound {a b m : ℝ} (ha : 0 < a) (hb : 16 ≤ b)
    (hm : 1 / 2 ≤ m) :
    (4 / (a ^ 3 * (b^(9/20:ℝ)))) / m ^ 2 ≤ exp (2 * log b) / (a ^ 3 * b) := by
  have hb' : 0 < b := by linarith
  have hr := one_le_rpow (show 1 ≤ b by linarith) (by norm_num : (0:ℝ) ≤ 9/20)
  calc
    _ ≤ (4 / (a ^ 3 * (b^(9/20:ℝ)))) / (1 / 2 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (pow_le_pow_left₀ (by norm_num) hm 2)
    _ = 16 / (a ^ 3 * (b^(9/20:ℝ))) := by ring
    _ ≤ b / (a ^ 3 * 1) := div_le_div₀ hb'.le hb (by positivity)
      (mul_le_mul_of_nonneg_left hr (by positivity))
    _ = _ := by rw [two_mul, exp_add, exp_log hb']; field_simp

private theorem one_le_segment_cost {b : ℝ} (hb : 16 ≤ b) : 1 ≤ 2 * log b := by
  have hb' : 0 < b := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hb')
  rw [log_inv] at h
  have hi : b⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hb' (by norm_num)).mpr (by linarith)
  linarith

/-- Condition Π₀ on any retained family of mass at least one half. Under
the distance hypothesis this gives the exact collision requirement (2.4)
for the choice `A = 2W` of §8.7, with `W = log L`. -/
theorem conditionedSegmentLaw_budget (hz : Function.Injective z) (hL : 16 ≤ L)
    (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ))) (hc : ∀ q ∈ s, IsComparison z q)
    (hm : 1 / 2 ≤ ∑ q ∈ s, uniformSegmentWeight z q) :
    let P := conditionedSegmentLaw z s
    let A := 2 * log L
    (∀ q, 0 < P q) ∧ (∑ q, P q) = 1 ∧ (∑ q, P q ^ 2) ≤ exp A / (n ^ 3 * L) ∧
      1 ≤ A := by
  have hn : 2 ≤ n := by linarith only [hL, log_le_self (by positivity : 0 ≤ 2 * n)]
  obtain ⟨hp, hp₁, he, _⟩ := conditionedSegmentLaw_exact hz hc
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hm)
  have hs : s ⊆ allComparisons z := fun q hq => (mem_allComparisons hz).mpr (hc q hq)
  have hh := (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => sq_nonneg (uniformSegmentWeight z q))).trans
      (uniformSegmentWeight_collision_le hn hd)
  exact ⟨hp, hp₁, he.trans_le ((div_le_div_of_nonneg_right hh (sq_nonneg _)).trans
    (half_mass_bound (by linarith) hL hm)), one_le_segment_cost hL⟩

/-- The explicit collision cost of the retained law has the asymptotic
size required in (2.4) along every sequence of diverging point counts. -/
theorem segment_cost_isLittleO {ι : Type*} {l : Filter ι} {size : ι → ℝ}
    (hn : Tendsto size l atTop) :
    (fun i => 2 * log (log (2 * size i))) =o[l] fun i => log (2 * size i) ^ (3 / 20 : ℝ) :=
  ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp_tendsto
    (tendsto_log_atTop.comp (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))).const_mul_left 2

/-- Endpoint information bound of §8.7 for the conditioned law. The observable
pair consists of the two entries of the first match. The geometric input is
the spatial incidence bound, together with the retained middle range. -/
theorem conditionedSegmentLaw_endpoint {K C : ℝ} (hz : Function.Injective z)
    (hL : 16 ≤ L) (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    (hc : ∀ q ∈ s, IsComparison z q) (hm : 1 / 2 ≤ ∑ q ∈ s, uniformSegmentWeight z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C) (hl : 12 * log (2 * L) ≤ log K)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ n / K)
    (hSS : SpatialBound C) :
    let P := conditionedSegmentLaw z s
    let p := fun a => ∑ q : ↥s with q.val.1 = a, P q
    let D := (8 * C) ^ 2
    finsetMutualInfo univ p ≤ (4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)) * (2 * log L) := by
  have hn : 2 ≤ n := by linarith only [hL, log_le_self (by positivity : 0 ≤ 2 * n)]
  have hA : 2 * log L ≤ log K / 6 := by
    linarith only [hl, log_le_log (by linarith : 0 < L) (by linarith : L ≤ 2 * L)]
  obtain ⟨hp, hp₁, hsq, ha⟩ := conditionedSegmentLaw_budget hz hL hd hc hm
  obtain ⟨_,_,_,_,_,_,hi,hb⟩ := planar_comparison_entropy hz hn hc hK hC hr hSS
    univ (fun i => by simp) (fun q => (hp q).le) hp₁ hsq ha hA hl
  exact hi.trans hb

end PriceEntropy

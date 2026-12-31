module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quantization of a finite family in a normed space

Select a maximal disjoint family of balls, with centers among the sample
values. A volume comparison in the ambient norm gives the cardinality
bound. Repeated values and the zero dimensional space are allowed.
-/

public section

open Finset MeasureTheory Module

namespace Metric

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Volumetric packing bound for disjoint equal-radius open balls. -/
theorem card_le_of_disjoint_ball_family {s : Finset α} {x : α → E} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hx : ∀ i ∈ s, ‖x i‖ ≤ R)
    (hd : (s : Set α).PairwiseDisjoint fun i => ball (x i) r) :
    (s.card : ℝ) ≤ (1 + R / r) ^ finrank ℝ E := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  have hμ (v : E) (t : ℝ) (ht : 0 < t) :
      μ.real (ball v t) = t ^ finrank ℝ E * μ.real (ball 0 1) := by
    rw [measureReal_def, μ.addHaar_ball_of_pos v ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
    rfl
  have hpos : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have hsub : (⋃ i ∈ s, ball (x i) r) ⊆ ball (0 : E) (r + R) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    exact add_le_add le_rfl (hx i hi)
  have h := measureReal_mono (μ := μ) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne), hμ _ _ (by positivity)] at h
  simp only [fun v => hμ v r hr, sum_const, nsmul_eq_mul, ← mul_assoc] at h
  rw [show 1 + R / r = (r + R) / r by rw [add_div, div_self hr.ne'], div_pow]
  exact (le_div_iff₀ (pow_pos hr _)).mpr (le_of_mul_le_mul_right h hpos)

/-- Compress a finite family of points from the radius-`R` ball into a
label taking values among the original indices. Each label class has
diameter at most `ε`. The range bound uses the dimension of the space,
independently of the number of samples. -/
theorem exists_code_of_norm_le [Fintype α] [DecidableEq α]
    (x : α → E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hx : ∀ i, ‖x i‖ ≤ R) :
    ∃ c : α → α, ((univ.image c).card : ℝ) ≤ (1 + 4 * R / ε) ^ finrank ℝ E ∧
      (∀ i, dist (x i) (x (c i)) ≤ ε / 2) ∧
      ∀ i j, c i = c j → dist (x i) (x j) ≤ ε := by
  classical
  let r := ε / 4
  have hr : 0 < r := by unfold r; positivity
  let B (i : α) := ball (x i) r
  let sets := (univ : Finset α).powerset.filter fun s : Finset α => (s : Set α).PairwiseDisjoint B
  have hmem (s : Finset α) : s ∈ sets ↔ (s : Set α).PairwiseDisjoint B := by
    simp [sets]
  obtain ⟨s,hs,hmax⟩ := exists_max_image sets card ⟨∅, (hmem _).mpr (by simp)⟩
  have hd := (hmem s).mp hs
  have hc (i : α) : ∃ j ∈ s, dist (x i) (x j) ≤ ε / 2 := by
    by_contra! h
    have hi : i ∉ s := fun h' => by
      have hh := h i h'
      rw [dist_self] at hh
      linarith
    have hh : insert i s ∈ sets := by
      rw [hmem, coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi]
      refine ⟨hd, fun j hj => Set.disjoint_left.mpr ?_⟩
      intro z hi' hj'
      have hi'' : dist z (x i) < ε / 4 := mem_ball.mp hi'
      have hj'' : dist z (x j) < ε / 4 := mem_ball.mp hj'
      linarith only [h j hj, hi'', hj'', dist_triangle_left (x i) (x j) z]
    have hh' := hmax _ hh
    rw [card_insert_of_notMem hi] at hh'
    exact Nat.not_succ_le_self _ hh'
  choose c hcs hdist using hc
  refine ⟨c, ?_, hdist, ?_⟩
  · have hsub : univ.image c ⊆ s := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact hcs i
    have hpack := card_le_of_disjoint_ball_family hR hr (fun i _ => hx i) hd
    rw [show R / r = 4 * R / ε by unfold r; field_simp] at hpack
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hpack
  · intro i j he
    have hi := hdist i
    rw [he] at hi
    linarith only [hi,hdist j,dist_triangle_right (x i) (x j) (x (c j))]

end Metric


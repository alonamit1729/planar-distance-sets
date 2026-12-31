module

public import Application.UniformSegmentsCondition
public import Application.EndpointTransfer
public import Reusable.InformationTheory.DominatedVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Endpoint variation after restricting the uniform segment law

For the comparison `((x,x'),(y,y'))`, both `x` and `x'` are uniform on
the point set before the restriction. The same retained mass controls
both variation distances after restriction, including for a uniform
reference on a smaller set containing the retained endpoints.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {X ι : Type*} [Fintype X] [DecidableEq X] {z : X → ℂ}
local notation "Pairs" => ((X × X) × (X × X))
local notation "n" => (Fintype.card X : ℝ)
local notation "L" => log (2 * n)
variable {s : Finset ((X × X) × (X × X))}

/-- Each entry of the first ordered match is uniform. Intersect the
corresponding segment marginal with the star of its first point. -/
theorem uniformSegmentWeight_first_match (z : X → ℂ) (hn : 2 ≤ n) (x : X) :
    (∑ q ∈ allComparisons z with q.1.1 = x, uniformSegmentWeight z q) = n⁻¹ ∧
    (∑ q ∈ allComparisons z with q.1.2 = x, uniformSegmentWeight z q) = n⁻¹ := by
  let d := ({x} : Finset X) ×ˢ (univ.erase x)
  have hd : d ⊆ orderedSegments X := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have he : p.1 = x := mem_singleton.mp h₁
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, he.symm ▸ (mem_erase.mp h₂).1.symm⟩
  have he (p : X × X) (hp : p ∈ orderedSegments X) : p ∈ d ↔ p.1 = x := by
    constructor
    · exact fun h => mem_singleton.mp (mem_product.mp h).1
    · intro h
      exact mem_product.mpr ⟨mem_singleton.mpr h, mem_erase.mpr
        ⟨fun h' => (mem_offDiag.mp hp).2.2 (h.trans h'.symm), mem_univ _⟩⟩
  have hratio : (d.card : ℝ) / (orderedSegments X).card = n⁻¹ := by
    have h₁ : (1 : ℕ) ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    have h₂ : 0 < n - 1 := by linarith
    have h₃ : 0 < n := by linarith
    rw [card_orderedSegments, card_product, card_singleton, one_mul,
      card_erase_of_mem (mem_univ x), card_univ, Nat.cast_sub h₁, Nat.cast_one]
    field_simp
  have h := uniformSegmentWeight_subset z hd
  refine ⟨Eq.trans ?_ (h.1.trans hratio), Eq.trans ?_ (h.2.1.trans hratio)⟩
  · refine sum_congr (filter_congr fun q hq => ?_) fun _ _ => rfl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (he _ (mem_product.mp (mem_filter.mp hp).1).1).symm
  · refine sum_congr (filter_congr fun q hq => ?_) fun _ _ => rfl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (he _ (mem_product.mp (mem_filter.mp hp).1).2).symm

/-- Conditioning on a family of mass `w` gives endpoint laws pointwise
dominated after multiplication by `w` by the uniform point law. -/
theorem conditionedSegmentLaw_dominated (hz : Function.Injective z) (hn : 2 ≤ n)
    (hc : ∀ q ∈ s, IsComparison z q) (hm : 0 < ∑ q ∈ s, uniformSegmentWeight z q) :
    let w := ∑ q ∈ s, uniformSegmentWeight z q
    let P := conditionedSegmentLaw z s
    w ≤ 1 ∧
      (∀ x, w * (∑ q : ↥s with q.val.1.1 = x, P q) ≤ n⁻¹) ∧
      (∀ x, w * (∑ q : ↥s with q.val.1.2 = x, P q) ≤ n⁻¹) := by
  intro w P
  have hs : s ⊆ allComparisons z := fun q hq => (mem_allComparisons hz).mpr (hc q hq)
  have h (b : Pairs → X) (x : X)
      (he : (∑ q ∈ allComparisons z with b q = x, uniformSegmentWeight z q) = n⁻¹) :
      w * (∑ q : ↥s with b q.val = x, P q) ≤ n⁻¹ := by
    have hw (i : ↥s) : w * P i = uniformSegmentWeight z i.val := mul_div_cancel₀ _ hm.ne'
    rw [mul_sum]
    simp_rw [hw]
    rw [sum_filter, sum_coe_sort s (fun q => if b q = x then uniformSegmentWeight z q else 0),
      ← sum_filter, ← he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      (fun q hq _ => (uniformSegmentWeight_pos z _ (mem_filter.mp hq).1).le)
  exact ⟨(sum_le_sum_of_subset_of_nonneg hs
    (fun q hq _ => (uniformSegmentWeight_pos z q hq).le)).trans_eq (sum_uniformSegmentWeight z hn),
    fun x => h (fun q => q.1.1) x (uniformSegmentWeight_first_match z hn x).1,
    fun x => h (fun q => q.1.2) x (uniformSegmentWeight_first_match z hn x).2⟩

/-- Each of the first two matched endpoints is within total variation
`1-w` of the uniform law on the original point set. -/
theorem conditionedSegmentLaw_variation (hz : Function.Injective z) (hn : 2 ≤ n)
    (hc : ∀ q ∈ s, IsComparison z q) (hm : 0 < ∑ q ∈ s, uniformSegmentWeight z q) :
    let w := ∑ q ∈ s, uniformSegmentWeight z q
    let P := conditionedSegmentLaw z s
    let tv := fun b : ↥s → X => (∑ x, |(∑ i with b i = x, P i) - n⁻¹|) / 2
    w ≤ 1 ∧ tv (fun i => i.val.1.1) ≤ 1-w ∧ tv (fun i => i.val.1.2) ≤ 1-w := by
  intro w P tv
  obtain ⟨hw,h₁,h₂⟩ := conditionedSegmentLaw_dominated hz hn hc hm
  obtain ⟨hp,hp₁,_⟩ := conditionedSegmentLaw_exact hz hc hm
  have h (b : ↥s → X) (hd : ∀ x, w * (∑ i with b i = x, P i) ≤ n⁻¹) : tv b ≤ 1-w := by
    unfold tv
    rw [← card_univ]
    exact tv_le_one_sub_of_dominated (p := fun x => ∑ i with b i = x, P i)
      (fun _ _ => sum_nonneg fun i _ => (hp i).le) ((sum_fiberwise univ b P).trans hp₁)
      hm hw (fun x _ => by rw [card_univ]; exact hd x)
  exact ⟨hw,h _ h₁,h _ h₂⟩

variable [DecidableEq ι] {S : Finset X}

private theorem segment_entropy_error {P : ↥s → ℝ} {w : ℝ}
    (hp : ∀ i, 0 ≤ P i) (hp₁ : ∑ i, P i = 1) (hw : 0 < w) (hw₁ : w ≤ 1)
    (b : ↥s → X) (hb : ∀ i, b i ∈ S) (hd : ∀ x, w * (∑ i with b i = x, P i) ≤ n⁻¹)
    (cell : X → ι) :
    let t := (∑ x ∈ S, |(∑ i with b i = x, P i) - (S.card : ℝ)⁻¹|) / 2
    (-(t * log t)) - (1-t) * log (1-t) + t * log (S.image cell).card ≤
      2 + (1-w) * log (S.image cell).card := by
  let p := fun x => ∑ i with b i = x, P i
  have hm : ∑ x ∈ S, p x = 1 :=
    (sum_fiberwise_of_maps_to (fun i _ => hb i) P).trans hp₁
  have hS : S.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hm
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hn : (S.card : ℝ) ≤ n := Nat.cast_le.mpr S.card_le_univ
  exact entropy_error_le_of_dominated
    (fun _ _ => sum_nonneg fun i _ => hp i) hm hw hw₁
    (fun x _ => (hd x).trans (by simpa only [one_div] using one_div_le_one_div_of_le hc hn))
    (by exact_mod_cast card_pos.mpr (hS.image cell))

/-- Joint cell entropy for the conditioned comparison law of Section 8.
The discarded mass controls both single-point entropy changes, even if
the uniform reference set is reduced to any set containing the retained
first matches. The geometric input is the spatial incidence bound. -/
theorem conditionedSegmentLaw_cell_entropy {K C : ℝ} (hz : Function.Injective z)
    (hL : 16 ≤ L) (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    (hc : ∀ q ∈ s, IsComparison z q) (hm : 1 / 2 ≤ ∑ q ∈ s, uniformSegmentWeight z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ n / K)
    (hSS : SpatialBound C) (hA : 2 * log L ≤ log K / 6) (hL' : 12 * log (2 * L) ≤ log K)
    (hS : ∀ i : ↥s, i.val.1 ∈ S ×ˢ S) (cell : X → ι) :
    let w := ∑ q ∈ s, uniformSegmentWeight z q
    let P := conditionedSegmentLaw z s
    let D := (8 * C) ^ 2
    2 * finsetLabelEntropy S (fun _ => (S.card : ℝ)⁻¹) cell -
      (4 + 2 * (1-w) * log (S.image cell).card) -
      (4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)) * (2 * log L) ≤
      finsetLabelEntropy univ P (fun i => (cell i.val.1.1,cell i.val.1.2)) := by
  intro w P D
  have hn : 2 ≤ n := by linarith only [hL, log_le_self (by positivity : 0 ≤ 2 * n)]
  have hw : 0 < w := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hm
  obtain ⟨hp,hp₁,hsq,ha⟩ := conditionedSegmentLaw_budget hz hL hd hc hm
  have hp' i := (hp i).le
  obtain ⟨hw₁,h₁,h₂⟩ := conditionedSegmentLaw_dominated hz hn hc hw
  have he := planar_endpoint_entropy_transfer hz hn hc hK hC hr hSS hp' hp₁ hsq ha hA hL' hS cell
  have hl := segment_entropy_error hp' hp₁ hw hw₁ (fun i => i.val.1.1)
    (fun i => (mem_product.mp (hS i)).1) h₁ cell
  have hr' := segment_entropy_error hp' hp₁ hw hw₁ (fun i => i.val.1.2)
    (fun i => (mem_product.mp (hS i)).2) h₂ cell
  refine le_trans ?_ he
  dsimp only [w,D] at hl hr' ⊢
  linarith only [hl,hr']

end PriceEntropy

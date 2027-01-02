module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.FieldLines
public import Erdos89.Asymptotics

@[expose] public section

/-!
# Generating the coordinate field

One can exclude a family of stable subfields simultaneously, with the
cardinality loss paid *before* applying the comparison inequality. This
keeps the estimate independent of how often discarded segments occur.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

open Filter
variable {P : Finset ℂ} {C H : ℝ}

theorem simultaneously (hP : 2 ≤ P.card)
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card : ℝ) ≤ T.card + S.card *
        (192 * (P.card : ℝ)^2 / t + 2 * (distinctDistances P : ℝ) * (P.card * (t : ℝ))) ∧
      ∀ R ⊆ all P, (∀ z ∈ R, z.2 ∈ T) →
        (∀ z ∈ R, ∃ E ∈ S, (ofPair z).u ∈ E) →
        R.card ≤ S.card * (8 * t * P.card^3) := by
  choose! A hA hB hR using fun E h =>
    Beck.field_exclusions hP (he E h).1 (he E h).2 ht
  let B := fun E => P.offDiag \ A E
  refine ⟨P.offDiag \ S.biUnion B,sdiff_subset,?_,?_⟩
  · apply le_trans (b := ((P.offDiag \ S.biUnion B).card : ℝ) + (S.biUnion B).card)
    · exact_mod_cast card_le_card_sdiff_add_card
    apply add_le_add_right
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro E h
    dsimp [B]
    rw [card_sdiff_of_subset (hA E h), Nat.cast_sub (card_le_card (hA E h))]
    linarith [hB E h]
  · intro R hr ht' er
    let F := fun E : Subfield ℂ => R.filter fun z => (ofPair z).u ∈ E
    apply le_trans (b := (S.biUnion F).card)
    · apply card_le_card
      intro z hz
      obtain ⟨E,h,hz'⟩ := er z hz
      exact mem_biUnion.mpr ⟨E,h,mem_filter.mpr ⟨hz,hz'⟩⟩
    apply card_biUnion_le_card_mul
    intro E h
    refine hR E h _ ((filter_subset _ _).trans hr) ?_ (fun _ hz => (mem_filter.mp hz).2)
    intro z hz
    obtain ⟨hz',hne⟩ := mem_sdiff.mp (ht' z (mem_filter.mp hz).1)
    by_contra hy
    exact hne (mem_biUnion.mpr ⟨E,h,mem_sdiff.mpr ⟨hz',hy⟩⟩)

private theorem retained {m n d f a : ℝ}
    (hm : 0 ≤ m) (hn : 4 ≤ n) (hf : 1048576 * (m+1)^2 ≤ f) (hd : d * f ≤ n)
    (h : n*n-n ≤ a + m * (192*n^2/(2048*(m+1)) + 2*d*(n*(2048*(m+1))))) :
    n^2/2 ≤ a := by
  have hn' : 0 ≤ n := by linarith
  have hb : 0 < m+1 := by positivity
  have h₁ : m * (192*n^2/(2048*(m+1))) ≤ n^2/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hm (sq_nonneg n)]
  have h₂ : m * (2*d*(n*(2048*(m+1)))) ≤ n^2/8 := by
    by_cases hh : 0 ≤ d
    · have hh' : 32768*m*(m+1) ≤ f := by
        nlinarith [sq_nonneg m]
      have hh'' := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh' hh).trans hd) hn'
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m * (2*(n*(2048*(m+1)))) by positivity)
        (le_of_not_ge hh)
      nlinarith
  nlinarith

theorem comparison_lower (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    {T : Finset Segment} (ht : T ⊆ P.offDiag) (hc : (P.card:ℝ)^2/2 ≤ T.card) :
    (P.card:ℝ)^3 * Real.sqrt (L P.card) / 4 ≤ (comparisons T lengthOf).card := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have h := comparisons_cs (S := T) (f := lengthOf) (B := distanceSet P)
    fun p h => mem_image_of_mem (fun p => dist p.1 p.2) (ht h)
  have hd := (ratio_le_iff (by omega : 1 ≤ P.card) 1).mp hp
  have hf := Real.sqrt_pos.2 (L_pos (by omega : 1 ≤ P.card))
  have hb : (P.card:ℝ)^4/4 ≤ (P.card:ℝ) / Real.sqrt (L P.card) * (comparisons T lengthOf).card := by
    apply le_trans (b := (T.card : ℝ)^2)
    · nlinarith [pow_le_pow_left₀ (by positivity) hc 2]
    apply le_trans (b := (distinctDistances P : ℝ) * (comparisons T lengthOf).card)
    · unfold distinctDistances
      exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa using hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hf] at hb
  apply le_of_mul_le_mul_left _ hn'
  linarith


/-- `comparison_lower` for `ratio P ≤ K`: `√L` becomes `√L / K`. -/
theorem comparison_lower' (hn : 4 ≤ P.card) {K : ℝ} (hK : 0 < K) (hp : ratio P ≤ K)
    {T : Finset Segment} (ht : T ⊆ P.offDiag) (hc : (P.card:ℝ)^2/2 ≤ T.card) :
    (P.card:ℝ)^3 * (Real.sqrt (L P.card) / K) / 4 ≤ (comparisons T lengthOf).card := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have h := comparisons_cs (S := T) (f := lengthOf) (B := distanceSet P)
    fun p h => mem_image_of_mem (fun p => dist p.1 p.2) (ht h)
  have hd := (ratio_le_iff (by omega : 1 ≤ P.card) K).mp hp
  have hf : 0 < Real.sqrt (L P.card) / K :=
    div_pos (Real.sqrt_pos.2 (L_pos (by omega : 1 ≤ P.card))) hK
  have hd' : (distinctDistances P : ℝ) ≤ (P.card:ℝ) / (Real.sqrt (L P.card) / K) := by
    rw [div_div_eq_mul_div, mul_comm (P.card:ℝ) K]; exact hd
  have hb : (P.card:ℝ)^4/4 ≤
      (P.card:ℝ) / (Real.sqrt (L P.card) / K) * (comparisons T lengthOf).card := by
    apply le_trans (b := (T.card : ℝ)^2)
    · nlinarith [pow_le_pow_left₀ (by positivity) hc 2]
    apply le_trans (b := (distinctDistances P : ℝ) * (comparisons T lengthOf).card)
    · unfold distinctDistances
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hf] at hb
  apply le_of_mul_le_mul_left _ hn'
  linarith

/-- Comparisons realized by intermediate motions whose multipliers avoid the
specified fields. -/
def avoiding (P : Finset ℂ) (H : ℝ) (S : Finset (Subfield ℂ)) : Finset Comparison :=
  (all P).filter fun z => Middle P H (ofPair z) ∧ ∀ E ∈ S, (ofPair z).u ∉ E

set_option maxHeartbeats 800000 in
theorem many_avoiding (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    (hf : 1048576 * ((S.card:ℝ)+1)^2 ≤ Real.sqrt (L P.card)) :
    (P.card:ℝ)^3 * Real.sqrt (L P.card) / 8 ≤ (avoiding P H S).card := by
  let t := 2048 * (S.card + 1)
  obtain ⟨T,ht,hb,hr⟩ := simultaneously (by omega : 2 ≤ P.card) S he
    (show 0 < t by unfold t; omega)
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hp' := (div_le_iff₀ hn').mp hp
  rw [one_mul] at hp'
  have ht' : (P.card:ℝ)^2 / 2 ≤ T.card := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega))] at hb
    unfold t at hb
    push_cast at hb
    exact retained (Nat.cast_nonneg _) (by exact_mod_cast hn) hf hp' hb
  let A := comparisons T lengthOf
  let B := A.filter fun z => ¬ Middle P H (ofPair z)
  let D := A.filter fun z => ∃ E ∈ S, (ofPair z).u ∈ E
  have hs : A ⊆ all P := comparisons_mono ht _
  have hcov : A.card ≤ (avoiding P H S).card + B.card + D.card := by
    apply le_trans (b := ((avoiding P H S ∪ B) ∪ D).card)
    · apply card_le_card
      intro z hz
      by_cases h : Middle P H (ofPair z)
      · by_cases h' : ∃ E ∈ S, (ofPair z).u ∈ E
        · exact mem_union_right _ (mem_filter.mpr ⟨hz,h'⟩)
        push Not at h'
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs hz,h,h'⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hB : (B.card:ℝ) ≤ 64 * C * (P.card:ℝ)^3 * Real.log H :=
    hC.outside hc hH ((filter_subset _ _).trans hs) (fun _ hz => (mem_filter.mp hz).2)
  have hD : D.card ≤ S.card * (8 * t * P.card^3) :=
    hr D ((filter_subset _ _).trans hs)
      (fun _ hz => (mem_comparisons.mp (mem_filter.mp hz).1).2.1)
      (fun _ hz => (mem_filter.mp hz).2)
  have hD' : (D.card:ℝ) ≤ S.card * (8 * (2048 * ((S.card : ℝ)+1)) * (P.card:ℝ)^3) := by
    unfold t at hD
    exact_mod_cast hD
  have hS : (S.card:ℝ) * (8 * (2048 * ((S.card : ℝ)+1))) * 16 ≤ Real.sqrt (L P.card) := by
    nlinarith [(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have hl := (comparison_lower hn hp ht ht').trans (Nat.cast_le.mpr hcov)
  push_cast at hl
  have h0 : 0 ≤ (P.card:ℝ)^3 := by positivity
  linarith [mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hh h0]

set_option maxHeartbeats 800000 in
/-- `many_avoiding` for `ratio P ≤ K`: `√L` becomes `√L / K`. -/
theorem many_avoiding' (hn : 4 ≤ P.card) {K : ℝ} (hK : 0 < K) (hp : ratio P ≤ K)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ (Real.sqrt (L P.card) / K))
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    (hf : 1048576 * ((S.card:ℝ)+1)^2 ≤ (Real.sqrt (L P.card) / K)) :
    (P.card:ℝ)^3 * (Real.sqrt (L P.card) / K) / 8 ≤ (avoiding P H S).card := by
  let t := 2048 * (S.card + 1)
  obtain ⟨T,ht,hb,hr⟩ := simultaneously (by omega : 2 ≤ P.card) S he
    (show 0 < t by unfold t; omega)
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hp' : (distinctDistances P : ℝ) * (Real.sqrt (L P.card) / K) ≤ P.card := by
    have h1 := (div_le_iff₀ hn').mp hp
    rw [← mul_div_assoc, div_le_iff₀ hK]
    linarith
  have ht' : (P.card:ℝ)^2 / 2 ≤ T.card := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega))] at hb
    unfold t at hb
    push_cast at hb
    exact retained (Nat.cast_nonneg _) (by exact_mod_cast hn) hf hp' hb
  let A := comparisons T lengthOf
  let B := A.filter fun z => ¬ Middle P H (ofPair z)
  let D := A.filter fun z => ∃ E ∈ S, (ofPair z).u ∈ E
  have hs : A ⊆ all P := comparisons_mono ht _
  have hcov : A.card ≤ (avoiding P H S).card + B.card + D.card := by
    apply le_trans (b := ((avoiding P H S ∪ B) ∪ D).card)
    · apply card_le_card
      intro z hz
      by_cases h : Middle P H (ofPair z)
      · by_cases h' : ∃ E ∈ S, (ofPair z).u ∈ E
        · exact mem_union_right _ (mem_filter.mpr ⟨hz,h'⟩)
        push Not at h'
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs hz,h,h'⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hB : (B.card:ℝ) ≤ 64 * C * (P.card:ℝ)^3 * Real.log H :=
    hC.outside hc hH ((filter_subset _ _).trans hs) (fun _ hz => (mem_filter.mp hz).2)
  have hD : D.card ≤ S.card * (8 * t * P.card^3) :=
    hr D ((filter_subset _ _).trans hs)
      (fun _ hz => (mem_comparisons.mp (mem_filter.mp hz).1).2.1)
      (fun _ hz => (mem_filter.mp hz).2)
  have hD' : (D.card:ℝ) ≤ S.card * (8 * (2048 * ((S.card : ℝ)+1)) * (P.card:ℝ)^3) := by
    unfold t at hD
    exact_mod_cast hD
  have hS : (S.card:ℝ) * (8 * (2048 * ((S.card : ℝ)+1))) * 16 ≤ (Real.sqrt (L P.card) / K) := by
    nlinarith [(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have hl := (comparison_lower' hn hK hp ht ht').trans (Nat.cast_le.mpr hcov)
  push_cast at hl
  have h0 : 0 ≤ (P.card:ℝ)^3 := by positivity
  linarith [mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hh h0]

end Erdos89.Motion

/-
Three combinatorial tools of Section 17.3 of Price's manuscript (Hexagon 2612.03581v1), "Reducing
to bounded lists by sampling primes".

"Suppose at least `nS^{−β}` points have `|O(x)| ≥ 400a`. By the `O_A(log S)` dyadic ranges, some
set of size `≫_A nS^{−β}/log S` has `k ≤ |O(x)| < 2k` for one `k ≥ 400a`. Sample the good primes
independently with probability `100a/k`. Each point in this set has expected sampled count in
`[100a, 200a]` with variance at most `200a`. Chebyshev and averaging give one sample for which at
least half the points have between `50a` and `400a` sampled outliers. Retain these points and
denote their sampled lists by `O₁(x)`.

Whenever a set of `2a` primes belongs to at least `nS^{−50}` remaining lists, remove those points
as a group and give the group this record. There are at most `S^{50}` records." (Section 17.3)

A sample is a subset `T` of a finite set `G`, with the weight `p^{|T|}(1 − p)^{|G| − |T|}` of the
independent sampling with probability `p`. The weights sum to one, a subset `F ⊆ G` lies in the
sample with total weight `p^{|F|}`, and so the sampled count `|O ∩ T|` of a subset `O ⊆ G` has mean
`p|O|` and variance `p(1 − p)|O|`.

* `sampleWeight`, `sum_sampleWeight`, `sum_sampleWeight_superset`: the weights.
* `sum_sampleWeight_card_inter`, `sum_sampleWeight_sq_card_inter`, `sum_sampleWeight_sq_dev`: the
  first two moments of the sampled count, and its variance.
* `exists_sample`: Chebyshev and averaging: one sample keeps at least half of a set of points
  within `θ` of their means, when every variance is at most `θ²/2`.
* `exists_records`: the records: the points split into groups, each with a record of `r` of its
  points' primes and at least `θ` members, and a remainder in which every set of `r` primes lies in
  fewer than `θ` lists.
* `exists_dyadic`: the dyadic ranges of a function with values at most `M`.
-/
import Mathlib

open Finset

namespace ArithmeticRigidity.AssertionB

section Sampling

variable {ι : Type*} [DecidableEq ι]

/-- The weight of the sample `T ⊆ G` when each element of `G` is sampled independently with
probability `p`: `p^{|T|} (1 − p)^{|G| − |T|}`. -/
noncomputable def sampleWeight (p : ℝ) (G T : Finset ι) : ℝ := p ^ #T * (1 - p) ^ (#G - #T)

omit [DecidableEq ι] in
/-- The weights of the samples sum to one. -/
theorem sum_sampleWeight (p : ℝ) (G : Finset ι) : ∑ T ∈ G.powerset, sampleWeight p G T = 1 := by
  unfold sampleWeight
  rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

omit [DecidableEq ι] in
theorem sampleWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (G T : Finset ι) :
    0 < sampleWeight p G T :=
  mul_pos (pow_pos hp0 _) (pow_pos (by linarith) _)

/-- A subset `F ⊆ G` lies in the sample with total weight `p^{|F|}`: the samples containing `F`
are `F ∪ T'`, `T' ⊆ G \ F`. -/
theorem sum_sampleWeight_superset (p : ℝ) {G F : Finset ι} (hF : F ⊆ G) :
    ∑ T ∈ G.powerset, (if F ⊆ T then sampleWeight p G T else 0) = p ^ #F := by
  rw [← sum_filter]
  have himg : G.powerset.filter (fun T => F ⊆ T) =
      (G \ F).powerset.image (fun T' => F ∪ T') := by
    ext T
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hTG, hFT⟩
      exact ⟨T \ F, sdiff_subset_sdiff hTG le_rfl, union_sdiff_of_subset hFT⟩
    · rintro ⟨T', hT', rfl⟩
      exact ⟨union_subset hF (hT'.trans sdiff_subset), subset_union_left⟩
  have hdisj : ∀ T' ∈ (G \ F).powerset, Disjoint F T' := fun T' hT' =>
    disjoint_of_subset_right (mem_powerset.1 hT') disjoint_sdiff
  have hinj : Set.InjOn (fun T' => F ∪ T') ((G \ F).powerset : Set (Finset ι)) := by
    intro T₁ h₁ T₂ h₂ he
    have e₁ := union_sdiff_cancel_left (hdisj T₁ h₁)
    have e₂ := union_sdiff_cancel_left (hdisj T₂ h₂)
    simp only at he
    rw [← e₁, ← e₂, he]
  rw [himg, sum_image hinj]
  have hw : ∀ T' ∈ (G \ F).powerset, sampleWeight p G (F ∪ T') =
      p ^ #F * (p ^ #T' * (1 - p) ^ (#(G \ F) - #T')) := by
    intro T' hT'
    unfold sampleWeight
    rw [card_union_of_disjoint (hdisj T' hT'), card_sdiff_of_subset hF, pow_add]
    have : #G - (#F + #T') = #G - #F - #T' := by omega
    rw [this]
    ring
  rw [sum_congr rfl hw, ← mul_sum, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

theorem card_inter_eq_sum (O T : Finset ι) :
    (#(O ∩ T) : ℝ) = ∑ i ∈ O, if i ∈ T then (1 : ℝ) else 0 := by
  rw [← filter_mem_eq_inter, natCast_card_filter]

/-- The mean of the sampled count: `∑_T w(T) |O ∩ T| = p|O|`. -/
theorem sum_sampleWeight_card_inter (p : ℝ) {G O : Finset ι} (hO : O ⊆ G) :
    ∑ T ∈ G.powerset, sampleWeight p G T * #(O ∩ T) = p * #O := by
  have h : ∀ T ∈ G.powerset, sampleWeight p G T * (#(O ∩ T) : ℝ) =
      ∑ i ∈ O, if {i} ⊆ T then sampleWeight p G T else 0 := by
    intro T _
    rw [card_inter_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [singleton_subset_iff, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl h, sum_comm]
  have h2 : ∀ i ∈ O, ∑ T ∈ G.powerset, (if {i} ⊆ T then sampleWeight p G T else 0) = p := by
    intro i hi
    rw [sum_sampleWeight_superset p (singleton_subset_iff.2 (hO hi)), card_singleton, pow_one]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]

/-- The second moment of the sampled count: `∑_T w(T) |O ∩ T|² = |O|²p² + |O|p − |O|p²`. -/
theorem sum_sampleWeight_sq_card_inter (p : ℝ) {G O : Finset ι} (hO : O ⊆ G) :
    ∑ T ∈ G.powerset, sampleWeight p G T * (#(O ∩ T) : ℝ) ^ 2 =
      (#O : ℝ) ^ 2 * p ^ 2 + #O * p - #O * p ^ 2 := by
  have h : ∀ T ∈ G.powerset, sampleWeight p G T * (#(O ∩ T) : ℝ) ^ 2 =
      ∑ i ∈ O, ∑ j ∈ O, if {i, j} ⊆ T then sampleWeight p G T else 0 := by
    intro T _
    rw [card_inter_eq_sum, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [insert_subset_iff, singleton_subset_iff]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
  rw [sum_congr rfl h, sum_comm]
  have h2 : ∀ i ∈ O, ∑ T ∈ G.powerset, (∑ j ∈ O, if {i, j} ⊆ T then sampleWeight p G T else 0) =
      #O * p ^ 2 + (p - p ^ 2) := by
    intro i hi
    rw [sum_comm]
    have h3 : ∀ j ∈ O, ∑ T ∈ G.powerset, (if {i, j} ⊆ T then sampleWeight p G T else 0) =
        p ^ 2 + if i = j then p - p ^ 2 else 0 := by
      intro j hj
      rw [sum_sampleWeight_superset p (insert_subset (hO hi) (singleton_subset_iff.2 (hO hj)))]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, insert_eq_of_mem (mem_singleton_self i), card_singleton]
        ring
      · rw [ite_eq_right hij, card_pair hij]
        ring
    rw [sum_congr rfl h3, sum_add_distrib, sum_const, sum_ite_eq, ite_eq_left hi, nsmul_eq_mul]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
  ring

/-- **The variance of the sampled count**: `∑_T w(T) (|O ∩ T| − p|O|)² = p(1 − p)|O|`. -/
theorem sum_sampleWeight_sq_dev (p : ℝ) {G O : Finset ι} (hO : O ⊆ G) :
    ∑ T ∈ G.powerset, sampleWeight p G T * ((#(O ∩ T) : ℝ) - p * #O) ^ 2 = p * (1 - p) * #O := by
  have h : ∀ T ∈ G.powerset, sampleWeight p G T * ((#(O ∩ T) : ℝ) - p * #O) ^ 2 =
      sampleWeight p G T * (#(O ∩ T) : ℝ) ^ 2 -
        2 * (p * #O) * (sampleWeight p G T * #(O ∩ T)) + (p * #O) ^ 2 * sampleWeight p G T := by
    intro T _
    ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_sampleWeight_sq_card_inter p hO, sum_sampleWeight_card_inter p hO, sum_sampleWeight]
  ring

/-- **Chebyshev and averaging.** Let each point `x` of `X` have a list `O x ⊆ G`, and sample `G`
with probability `p ∈ (0, 1)`. If every variance `p(1 − p)|O x|` is at most `θ²/2`, some sample
`T ⊆ G` has at least half the points of `X` with `(|O x ∩ T| − p|O x|)² < θ²`. -/
theorem exists_sample {α : Type*} (X : Finset α) (O : α → Finset ι) {G : Finset ι}
    (hO : ∀ x ∈ X, O x ⊆ G) {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ)
    (hvar : ∀ x ∈ X, 2 * (p * (1 - p) * #(O x)) ≤ θ ^ 2) :
    ∃ T ⊆ G, (#X : ℝ) ≤
      2 * #(X.filter fun x => ((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2) := by
  by_contra hcon
  push Not at hcon
  have hθ2 : 0 < θ ^ 2 := by positivity
  -- every sample leaves more than half of the points bad
  have hbad : ∀ T ∈ G.powerset, (#X : ℝ) / 2 <
      #(X.filter fun x => ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2)) := by
    intro T hT
    have h1 := hcon T (mem_powerset.1 hT)
    have h2 := card_filter_add_card_filter_not (s := X)
      (fun x => ((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2)
    have h3 : (#(X.filter fun x => ((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2) : ℝ) +
        #(X.filter fun x => ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2)) = #X := by
      exact_mod_cast h2
    linarith
  -- the weighted count of the bad points, by Chebyshev
  have hsum : ∑ T ∈ G.powerset, sampleWeight p G T *
      (#(X.filter fun x => ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2)) : ℝ) ≤ #X / 2 := by
    have e1 : ∀ T ∈ G.powerset, sampleWeight p G T *
        (#(X.filter fun x => ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2)) : ℝ) =
        ∑ x ∈ X, if ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2) then sampleWeight p G T
          else 0 := by
      intro T _
      rw [natCast_card_filter, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_ite, mul_one, mul_zero]
    rw [sum_congr rfl e1, sum_comm]
    have e2 : ∀ x ∈ X, ∑ T ∈ G.powerset,
        (if ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2) then sampleWeight p G T else 0) ≤
          1 / 2 := by
      intro x hx
      calc _ ≤ ∑ T ∈ G.powerset, sampleWeight p G T *
            (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 / θ ^ 2) := by
            refine sum_le_sum fun T _ => ?_
            have hw := (sampleWeight_pos hp0 hp1 G T).le
            by_cases h : ((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2
            · rw [ite_eq_right (not_not.2 h)]
              exact mul_nonneg hw (div_nonneg (sq_nonneg _) hθ2.le)
            · rw [ite_eq_left h]
              have h1 : 1 ≤ ((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 / θ ^ 2 :=
                (one_le_div hθ2).2 (not_lt.1 h)
              nlinarith
        _ = (∑ T ∈ G.powerset, sampleWeight p G T * ((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2) /
            θ ^ 2 := by
            rw [sum_div]
            exact sum_congr rfl fun T _ => by ring
        _ = p * (1 - p) * #(O x) / θ ^ 2 := by rw [sum_sampleWeight_sq_dev p (hO x hx)]
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hθ2]
            linarith [hvar x hx]
    calc _ ≤ ∑ _x ∈ X, (1 / 2 : ℝ) := sum_le_sum e2
      _ = #X / 2 := by rw [sum_const, nsmul_eq_mul]; ring
  have hlt : ∑ T ∈ G.powerset, sampleWeight p G T * ((#X : ℝ) / 2) <
      ∑ T ∈ G.powerset, sampleWeight p G T *
        (#(X.filter fun x => ¬ (((#(O x ∩ T) : ℝ) - p * #(O x)) ^ 2 < θ ^ 2)) : ℝ) :=
    sum_lt_sum_of_nonempty ⟨∅, empty_mem_powerset G⟩ fun T hT =>
      mul_lt_mul_of_pos_left (hbad T hT) (sampleWeight_pos hp0 hp1 G T)
  rw [← sum_mul, sum_sampleWeight, one_mul] at hlt
  linarith

/-- **The records.** Remove, while possible, the group of points whose lists contain a common set
`R` of `r` elements, when the group has at least `θ` points, and give the group the record `R`.
The groups `Ug` and the remainder `Wf` cover the points; each point of `Ug` has a record
`Rf x ⊆ O₁ x` of `r` elements; the records number at most `|Ug|/θ`; in the remainder every set of
`r` elements lies in fewer than `θ` lists. -/
theorem exists_records {α : Type*} [DecidableEq α] (O₁ : α → Finset ι) (r : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (W₀ : Finset α) :
    ∃ (Ug Wf : Finset α) (Rf : α → Finset ι), Ug ⊆ W₀ ∧ Wf ⊆ W₀ ∧ #W₀ ≤ #Ug + #Wf ∧
      (∀ x ∈ Ug, Rf x ⊆ O₁ x ∧ #(Rf x) = r) ∧ θ * #(Ug.image Rf) ≤ #Ug ∧
      ∀ R : Finset ι, #R = r → (#(Wf.filter fun x => R ⊆ O₁ x) : ℝ) < θ := by
  induction W₀ using Finset.strongInduction with
  | H W₀ ih =>
    by_cases h : ∃ R : Finset ι, #R = r ∧ θ ≤ #(W₀.filter fun x => R ⊆ O₁ x)
    · obtain ⟨R₀, hR₀, hθR⟩ := h
      set grp := W₀.filter fun x => R₀ ⊆ O₁ x with hgrp
      have hgrpW : grp ⊆ W₀ := filter_subset _ _
      have hne : grp.Nonempty := by
        rw [← card_pos]
        exact_mod_cast hθ.trans_le hθR
      obtain ⟨Ug, Wf, Rf, hUg, hWf, hcov, hR, himg, hterm⟩ := ih _ (sdiff_ssubset hgrpW hne)
      have hUgd : Disjoint Ug grp := disjoint_of_subset_left hUg sdiff_disjoint
      refine ⟨Ug ∪ grp, Wf, fun x => if x ∈ grp then R₀ else Rf x,
        union_subset (hUg.trans sdiff_subset) hgrpW, hWf.trans sdiff_subset, ?_, ?_, ?_, hterm⟩
      · have h1 := card_sdiff_add_card_eq_card hgrpW
        rw [card_union_of_disjoint hUgd]
        omega
      · intro x hx
        by_cases hxg : x ∈ grp
        · simp only [hxg, ↓reduceIte]
          exact ⟨(mem_filter.1 hxg).2, hR₀⟩
        · simp only [hxg, ↓reduceIte]
          exact hR x ((mem_union.1 hx).resolve_right hxg)
      · have hsub : (Ug ∪ grp).image (fun x => if x ∈ grp then R₀ else Rf x) ⊆
            insert R₀ (Ug.image Rf) := by
          intro R hR
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hR
          by_cases hxg : x ∈ grp
          · simp only [hxg, ↓reduceIte]
            exact mem_insert_self _ _
          · simp only [hxg, ↓reduceIte]
            exact mem_insert_of_mem (mem_image_of_mem _ ((mem_union.1 hx).resolve_right hxg))
        have h1 : #((Ug ∪ grp).image (fun x => if x ∈ grp then R₀ else Rf x)) ≤
            #(Ug.image Rf) + 1 := (card_le_card hsub).trans (card_insert_le _ _)
        have h2 : (#((Ug ∪ grp).image (fun x => if x ∈ grp then R₀ else Rf x)) : ℝ) ≤
            #(Ug.image Rf) + 1 := by exact_mod_cast h1
        have h3 := mul_le_mul_of_nonneg_left h2 hθ.le
        rw [card_union_of_disjoint hUgd]
        push_cast
        linarith
    · push Not at h
      exact ⟨∅, W₀, fun _ => ∅, empty_subset _, subset_rfl, by simp, by simp, by simp, h⟩

end Sampling

/-- **The dyadic ranges.** If `f ≤ M` on `X`, one dyadic range `⌊log₂ f⌋ = i`, `i ≤ ⌊log₂ M⌋`,
holds at least a `1/(⌊log₂ M⌋ + 1)` share of `X`. -/
theorem exists_dyadic {α : Type*} (X : Finset α) (f : α → ℕ) {M : ℕ} (hf : ∀ x ∈ X, f x ≤ M) :
    ∃ i ≤ Nat.log 2 M,
      #X ≤ (Nat.log 2 M + 1) * #(X.filter fun x => Nat.log 2 (f x) = i) := by
  have hmaps : Set.MapsTo (fun x => Nat.log 2 (f x)) X (range (Nat.log 2 M + 1)) := by
    intro x hx
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (hf x hx)))
  have hX : #X = ∑ i ∈ range (Nat.log 2 M + 1), #(X.filter fun x => Nat.log 2 (f x) = i) :=
    card_eq_sum_card_fiberwise hmaps
  have hle : ∑ _i ∈ range (Nat.log 2 M + 1), #X ≤
      ∑ i ∈ range (Nat.log 2 M + 1),
        (Nat.log 2 M + 1) * #(X.filter fun x => Nat.log 2 (f x) = i) := by
    refine le_of_eq ?_
    rw [sum_const, card_range, smul_eq_mul, ← mul_sum, ← hX]
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le ⟨0, mem_range.2 (Nat.succ_pos _)⟩ hle
  exact ⟨i, Nat.lt_succ_iff.1 (mem_range.1 hi), h⟩

end ArithmeticRigidity.AssertionB

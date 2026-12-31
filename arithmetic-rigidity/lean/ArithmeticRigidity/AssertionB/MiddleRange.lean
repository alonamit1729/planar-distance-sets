/-
Estimate (13.1) of Price's manuscript (Hexagon 2612.03581v1) in the middle range, and the two
ends of the middle range, for points of a number field `K ⊆ ℂ`.

"We use the range `K₀ ≤ k_g ≤ n/K₀`, called the middle range, for several `K₀ ≥ 2`." (Section 2.1)

"In the middle range, if the first match has to belong to one prescribed part per motion of a
fixed partition of a subset of point pairs, with parts of mass in `P²` at most `λ`, the comparison
cost is `O(n³L(λ^{1/4} + K₀^{−1/8}))`. (13.1) Use Cauchy–Schwarz against `k_g`. Either match can
be prescribed. When summing over many tests we impose the middle range once and count the ends
only once." (Section 13)

Price derives (13.1) from (2.8) by Cauchy–Schwarz. Here it comes from (2.7), a theorem of this
library (`level_bound`, `MarkedParts.lean`, on the point-line bound and the bound (2.1) of Guth and
Katz), summed over the dyadic ranges `2^s ≤ k_g < 2^{s+1}` of the middle range. This gives the
stronger bound `O(n³(λ^{1/4}L + K₀^{−1/3}))`. The translations of the middle range cost at most
`n³/K₀` by their first moment.

* `card_translations_mid_le`: the comparisons whose motion is a translation with at most `n/K₀`
  matches number at most `n³/K₀`.
* `card_mid_marked_C`: (13.1) for a finite set of complex numbers, in the vocabulary of (2.6)
  (`MarkedPartsWith`): partitions `lab i`, marked parts `mk g i`.
* `MidRange`: the middle range `K₀ ≤ k_g ≤ n/K₀` for a motion of points of `K`.
* `card_mid_marked_le`, `card_mid_marked_snd_le`: **(13.1)** for points of `K`, one partition with
  labels in any type, one marked part per motion, the first or the second match prescribed.
* `card_cmp_gt_le`, `card_cmp_swap_gt_le`, `card_cmp_not_mid_le`: the upper end of the middle range
  (by (2.1)), and both ends in both target orders together: at most `4Cn³(4 + 6 log K₀)`.
-/
import ArithmeticRigidity.AssertionB.HeavyClasses

open Finset

namespace ArithmeticRigidity.AssertionB

/-! ### The translations of the middle range -/

section Complex

variable {Q : Finset ℂ}

/-- The comparisons whose motion is a translation with at most `n/K₀` matches number at most
`n³/K₀`: each such motion `g` has at most `k_g² ≤ (n/K₀) k_g` comparisons, and the matches of
the translations number at most `n²` together. -/
theorem card_translations_mid_le {K₀ : ℝ} (hK₀ : 0 < K₀) :
    (#((comparisons Q).filter fun q => (motionOf q).1 = 1 ∧
      (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀) : ℝ) ≤ #Q ^ 3 / K₀ := by
  set 𝒬 := (comparisons Q).filter fun q => (motionOf q).1 = 1 ∧
      (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀ with h𝒬
  set Gs := 𝒬.image motionOf with hGs
  have hGs1 : ∀ g ∈ Gs, g.1 = 1 ∧ (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀ := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    exact (mem_filter.1 hq).2
  -- each motion: at most `k_g²` comparisons
  have h1 : #𝒬 ≤ ∑ g ∈ Gs, #(matchSet Q g.1 g.2) * #(matchSet Q g.1 g.2) := by
    rw [card_eq_sum_card_image motionOf 𝒬]
    refine sum_le_sum fun g _ => ?_
    rw [← card_product]
    refine card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
    · intro q hqf
      obtain ⟨hq, hg⟩ := mem_filter.1 hqf
      have hq0 : q ∈ comparisons Q := (mem_filter.1 hq).1
      obtain ⟨⟨h1, h2, -⟩, ⟨h3, h4, -⟩, -⟩ := mem_comparisons.1 hq0
      refine mem_product.2 ⟨mem_filter.2 ⟨h1, ?_⟩, mem_filter.2 ⟨h2, ?_⟩⟩
      · rw [← hg, motionOf_apply_fst]; exact h3
      · rw [← hg, motionOf_apply_snd hq0]; exact h4
    · intro q hq q' hq' he
      obtain ⟨hq, hg⟩ := mem_filter.1 hq
      obtain ⟨hq', hg'⟩ := mem_filter.1 hq'
      have hq0 : q ∈ comparisons Q := (mem_filter.1 hq).1
      have hq0' : q' ∈ comparisons Q := (mem_filter.1 hq').1
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have k1 := motionOf_apply_fst q
      have k1' := motionOf_apply_fst q'
      have k2 := motionOf_apply_snd hq0
      have k2' := motionOf_apply_snd hq0'
      rw [hg] at k1 k2
      rw [hg'] at k1' k2'
      refine Prod.ext (Prod.ext e1 e2) (Prod.ext ?_ ?_)
      · rw [← k1, ← k1', e1]
      · rw [← k2, ← k2', e2]
  -- `k_g² ≤ (n/K₀) k_g`
  have h2 : ∑ g ∈ Gs, (#(matchSet Q g.1 g.2) : ℝ) * #(matchSet Q g.1 g.2) ≤
      (#Q / K₀) * ∑ g ∈ Gs, (#(matchSet Q g.1 g.2) : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hGs1 g hg).2 (Nat.cast_nonneg _)
  -- the translations: at most `n²` matches together
  have h3 : ∑ g ∈ Gs, #(matchSet Q g.1 g.2) ≤ #Q ^ 2 := by
    have hinj : Set.InjOn (fun g : ℂ × ℂ => g.2) ↑Gs := by
      intro g hg g' hg' he
      exact Prod.ext ((hGs1 g hg).1.trans (hGs1 g' hg').1.symm) he
    have h := sum_card_matchSet_le Q 1 (Gs.image fun g => g.2)
    rw [sum_image hinj] at h
    refine le_trans (le_of_eq (sum_congr rfl fun g hg => ?_)) h
    rw [(hGs1 g hg).1]
  have h3' : ∑ g ∈ Gs, (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q ^ 2 := by exact_mod_cast h3
  have hQ0 : (0 : ℝ) ≤ #Q / K₀ := by positivity
  calc (#𝒬 : ℝ) ≤ ∑ g ∈ Gs, (#(matchSet Q g.1 g.2) : ℝ) * #(matchSet Q g.1 g.2) := by
        exact_mod_cast h1
    _ ≤ (#Q / K₀) * ∑ g ∈ Gs, (#(matchSet Q g.1 g.2) : ℝ) := h2
    _ ≤ (#Q / K₀) * #Q ^ 2 := mul_le_mul_of_nonneg_left h3' hQ0
    _ = #Q ^ 3 / K₀ := by ring

/-- The four sums over the dyadic ranges `2^s`, `s₀ ≤ s ≤ t`, of the middle range
`2^{s₀} ≤ K₀ < 2^{s₀+1}`, `2^t ≤ n/K₀`, `t ≤ 2 log(2n)`. -/
theorem mid_dyadic_sums {K₀ n A B C : ℝ} {s₀ t : ℕ} (hK₀ : 2 ≤ K₀) (hn : 0 < n)
    (hs₀ : K₀ < 2 ^ (s₀ + 1)) (ht : (2 : ℝ) ^ t ≤ n / K₀) (htl : (t : ℝ) ≤ 2 * Real.log (2 * n))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∑ s ∈ Ico s₀ (t + 1), (A + B * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) + C / 2 ^ s + 2 ^ s / n) ≤
      A * (2 * Real.log (2 * n) + 1) + 10 * B * K₀ ^ (-(1 / 3) : ℝ) + 4 * C / K₀ + 2 / K₀ := by
  have hK0 : 0 < K₀ := by linarith
  have h2s₀ : K₀ / 2 < 2 ^ s₀ := by rw [pow_succ] at hs₀; linarith
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  -- the number of ranges
  have e1 : ∑ s ∈ Ico s₀ (t + 1), A ≤ A * (2 * Real.log (2 * n) + 1) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc ((t + 1 - s₀ : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ = t + 1 := by push_cast; ring
      _ ≤ _ := by linarith
  -- `∑ 2^{−s/3} ≤ 5 · 2^{−s₀/3} ≤ 10 K₀^{−1/3}`
  have e2 : ∑ s ∈ Ico s₀ (t + 1), B * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) ≤
      10 * B * K₀ ^ (-(1 / 3) : ℝ) := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    have hs : ∀ s : ℕ, ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) = r ^ s := fun s => by
      rw [hr, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
        Real.rpow_mul_natCast (by norm_num)]
    have hr3 : r ^ 3 = 1 / 2 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have hr45 : r ≤ 4 / 5 := by
      rcases le_or_gt r (4 / 5) with h | h
      · exact h
      · have : (4 / 5 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        rw [hr3] at this
        norm_num at this
    have hgeo : ∑ s ∈ Ico s₀ (t + 1), r ^ s ≤ r ^ s₀ / (1 - r) :=
      geom_sum_Ico_le_of_lt_one hr0.le (by linarith)
    have h5 : r ^ s₀ / (1 - r) ≤ 5 * r ^ s₀ := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ r ^ s₀ := by positivity
      nlinarith
    -- `r^{s₀} = (2^{s₀})^{−1/3} ≤ (K₀/2)^{−1/3} ≤ 2 K₀^{−1/3}`
    have h6 : r ^ s₀ ≤ 2 * K₀ ^ (-(1 / 3) : ℝ) := by
      rw [← hs]
      have h7 : ((2 : ℝ) ^ s₀) ^ (-(1 / 3) : ℝ) ≤ (K₀ / 2) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2s₀.le (by norm_num)
      have h8 : (K₀ / 2) ^ (-(1 / 3) : ℝ) = K₀ ^ (-(1 / 3) : ℝ) / 2 ^ (-(1 / 3) : ℝ) :=
        Real.div_rpow hK0.le (by norm_num) _
      have h9 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) := by
        rw [← hr]
        have : (1 / 2 : ℝ) ^ 3 ≤ r ^ 3 := by rw [hr3]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) hr0.le this
      have hK3 : 0 < K₀ ^ (-(1 / 3) : ℝ) := by positivity
      rw [h8] at h7
      refine h7.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [← mul_sum]
    simp only [hs]
    calc B * ∑ s ∈ Ico s₀ (t + 1), r ^ s ≤ B * (5 * r ^ s₀) :=
          mul_le_mul_of_nonneg_left (hgeo.trans h5) hB
      _ ≤ B * (5 * (2 * K₀ ^ (-(1 / 3) : ℝ))) := by gcongr
      _ = 10 * B * K₀ ^ (-(1 / 3) : ℝ) := by ring
  -- `∑ 2^{−s} ≤ 2 · 2^{−s₀} ≤ 4/K₀`
  have e3 : ∑ s ∈ Ico s₀ (t + 1), C / 2 ^ s ≤ 4 * C / K₀ := by
    have hs : ∀ s : ℕ, C / (2 : ℝ) ^ s = C * (1 / 2) ^ s := fun s => by
      rw [one_div_pow, mul_one_div]
    simp only [hs]
    rw [← mul_sum]
    have hgeo : ∑ s ∈ Ico s₀ (t + 1), (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ s₀ / (1 - 1 / 2) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    have h1 : (1 / 2 : ℝ) ^ s₀ / (1 - 1 / 2) ≤ 4 / K₀ := by
      rw [one_div_pow, div_le_div_iff₀ (by norm_num) hK0]
      have : (0 : ℝ) < 2 ^ s₀ := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ this]
      nlinarith
    calc C * ∑ s ∈ Ico s₀ (t + 1), (1 / 2 : ℝ) ^ s ≤ C * (4 / K₀) :=
          mul_le_mul_of_nonneg_left (hgeo.trans h1) hC
      _ = 4 * C / K₀ := by ring
  -- `∑ 2^s ≤ 2^{t+1} ≤ 2n/K₀`
  have e4 : ∑ s ∈ Ico s₀ (t + 1), (2 : ℝ) ^ s / n ≤ 2 / K₀ := by
    rw [← sum_div, div_le_iff₀ hn]
    calc ∑ s ∈ Ico s₀ (t + 1), (2 : ℝ) ^ s ≤ ∑ s ∈ range (t + 1), (2 : ℝ) ^ s :=
          sum_le_sum_of_subset_of_nonneg (fun s hs => mem_range.2 (mem_Ico.1 hs).2)
            (fun s _ _ => by positivity)
      _ ≤ 2 ^ (t + 1) := by rw [geom_sum_eq (by norm_num)]; norm_num
      _ = 2 * 2 ^ t := by ring
      _ ≤ 2 * (n / K₀) := by linarith
      _ = 2 / K₀ * n := by ring
  linarith

/-- **Estimate (13.1) for a finite set of complex numbers**, in the vocabulary of (2.6): for
partitions `lab i`, `i ∈ I`, of subsets of `Q²` with parts of at most `λn²` pairs and at most
`J₂` marked parts per partition for each motion, the comparisons whose motion is in the middle
range `K₀ ≤ k_g ≤ n/K₀` and whose first match lies in a marked part number at most
`n³ (1/K₀ + 2C_I|I| ((J₂C)^{1/2} λ^{1/4} (2 log 2n + 1) + 10 (J₂C)^{2/3} K₀^{−1/3} + 4J₂C/K₀
+ 2/K₀))`,
where `C_I` is the constant of the point-line bound and `C` that of (2.1). -/
theorem card_mid_marked_C {CI CG lam K₀ : ℝ} (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail Q CG) (hCG : 0 ≤ CG) (hl : 0 ≤ lam) (hK₀ : 2 ≤ K₀)
    {ι : Type} {I : Finset ι} {lab : ι → ℂ × ℂ → Option ℤ} {mk : ℂ × ℂ → ι → Finset ℤ}
    {J₂ : ℕ} (hpart : ∀ i ∈ I, ∀ j : ℤ, (#(partOf lab Q i j) : ℝ) ≤ lam * #Q ^ 2)
    (hmk : ∀ g, ∀ i ∈ I, #(mk g i) ≤ J₂) :
    (#((comparisons Q).filter fun q =>
        K₀ ≤ (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ∧
        (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀ ∧
        ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i, lab i (q.1.1, q.2.1) = some j) : ℝ) ≤
      (#Q : ℝ) ^ 3 * (1 / K₀ + 2 * CI * #I * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ) * (2 * Real.log (2 * #Q) + 1) +
        10 * ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * ((J₂ : ℝ) * CG) / K₀ +
        2 / K₀)) := by
  classical
  have hK0 : 0 < K₀ := by linarith
  rcases Nat.eq_zero_or_pos #Q with hQ0 | hQpos
  · have hQe : Q = ∅ := card_eq_zero.1 hQ0
    subst hQe
    have : comparisons (∅ : Finset ℂ) = ∅ := by simp [comparisons]
    simp [this]
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = #Q := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn_def]; exact_mod_cast hQpos
  have hn0 : 0 < n := by linarith
  -- the marks, emptied outside the middle range
  set mk' : ℂ × ℂ → ι → Finset ℤ := fun g i =>
    if K₀ ≤ (#(matchSet Q g.1 g.2) : ℝ) ∧ (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀ then mk g i
    else ∅ with hmk'_def
  have hmk' : ∀ g, ∀ i ∈ I, #(mk' g i) ≤ J₂ := by
    intro g i hi
    simp only [hmk'_def]
    split_ifs
    · exact hmk g i hi
    · simp
  -- translations, and the rest counted by motions
  set G' := ((comparisons Q).filter fun q => (motionOf q).1 ≠ 1).image motionOf with hG'
  have hsplit : (#((comparisons Q).filter fun q =>
        K₀ ≤ (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ∧
        (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀ ∧
        ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i, lab i (q.1.1, q.2.1) = some j) : ℝ) ≤
      #Q ^ 3 / K₀ + ∑ g ∈ G', (#(markedMatches I lab mk' Q g) : ℝ) * #(matchSet Q g.1 g.2) := by
    have hsub : ((comparisons Q).filter fun q =>
        K₀ ≤ (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ∧
        (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀ ∧
        ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i, lab i (q.1.1, q.2.1) = some j) ⊆
        (comparisons Q).filter (fun q => (motionOf q).1 = 1 ∧
          (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀) ∪
        (comparisons Q).filter (fun q => (motionOf q).1 ≠ 1 ∧ ∃ i ∈ I,
          ∃ j ∈ mk' (motionOf q) i, lab i (q.1.1, q.2.1) = some j) := by
      intro q hq
      obtain ⟨hq, h1, h2, i, hi, j, hj, hlab⟩ := mem_filter.1 hq
      by_cases hu : (motionOf q).1 = 1
      · exact mem_union_left _ (mem_filter.2 ⟨hq, hu, h2⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨hq, hu, i, hi, j, ?_, hlab⟩)
        simp only [hmk'_def]
        rw [ite_eq_left ⟨h1, h2⟩]
        exact hj
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_translations_mid_le (Q := Q) hK0
    have h3 := card_marked_le_sum (Q := Q) (I := I) (lab := lab) (mk := mk')
    rw [← hG'] at h3
    calc _ ≤ (#((comparisons Q).filter (fun q => (motionOf q).1 = 1 ∧
            (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀)) : ℝ) +
          #((comparisons Q).filter (fun q => (motionOf q).1 ≠ 1 ∧ ∃ i ∈ I,
            ∃ j ∈ mk' (motionOf q) i, lab i (q.1.1, q.2.1) = some j)) := by exact_mod_cast h1
      _ ≤ _ := add_le_add h2 h3
  have hGp : ∀ g ∈ G', ‖g.1‖ = 1 ∧ g.1 ≠ 1 ∧ 2 ≤ #(matchSet Q g.1 g.2) := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨hq, hu⟩ := mem_filter.1 hq
    exact ⟨norm_motionOf hq, hu, two_le_card_matchSet hq⟩
  -- outside the middle range no match is marked
  have hzero : ∀ g ∈ G', ¬ (K₀ ≤ (#(matchSet Q g.1 g.2) : ℝ) ∧
      (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀) →
      (#(markedMatches I lab mk' Q g) : ℝ) * #(matchSet Q g.1 g.2) = 0 := by
    intro g _ hg
    have : markedMatches I lab mk' Q g = ∅ := by
      refine eq_empty_of_forall_notMem fun m hm => ?_
      obtain ⟨-, -, i, -, j, hj, -⟩ := mem_filter.1 hm
      simp only [hmk'_def] at hj
      rw [ite_eq_right hg] at hj
      exact notMem_empty _ hj
    rw [this, card_empty, Nat.cast_zero, zero_mul]
  set GM := G'.filter fun g => K₀ ≤ (#(matchSet Q g.1 g.2) : ℝ) ∧
      (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀ with hGM
  have hsumM : ∑ g ∈ G', (#(markedMatches I lab mk' Q g) : ℝ) * #(matchSet Q g.1 g.2) =
      ∑ g ∈ GM, (#(markedMatches I lab mk' Q g) : ℝ) * #(matchSet Q g.1 g.2) := by
    rw [hGM, sum_filter_of_ne]
    intro g hg hne
    by_contra h
    exact hne (hzero g hg h)
  -- the middle range, dyadic range by dyadic range
  have hc0 : 0 ≤ CI * #I * (2 * n ^ 3) := by positivity
  have hbound : ∑ g ∈ GM, (#(markedMatches I lab mk' Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      CI * #I * (2 * n ^ 3) * ((((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ)) *
        (2 * Real.log (2 * n) + 1) + 10 * ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) +
        4 * ((J₂ : ℝ) * CG) / K₀ + 2 / K₀) := by
    rcases GM.eq_empty_or_nonempty with hGM0 | ⟨g₀, hg₀⟩
    · rw [hGM0, sum_empty]
      have : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
      positivity
    -- the cutoffs
    set s₀ := Nat.log 2 ⌊K₀⌋₊ with hs₀
    set t := Nat.log 2 ⌊#Q / K₀⌋₊ with ht
    have hfl0 : ⌊K₀⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊K₀⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    have hpow₀ : ((2 ^ s₀ : ℕ) : ℝ) ≤ K₀ :=
      (Nat.cast_le.2 (Nat.pow_log_le_self 2 hfl0)).trans (Nat.floor_le hK0.le)
    have hK₀s : K₀ < 2 ^ (s₀ + 1) := by
      have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊K₀⌋₊
      have h2 : K₀ < ⌊K₀⌋₊ + 1 := Nat.lt_floor_add_one K₀
      have h3 : ((⌊K₀⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (s₀ + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h3
      linarith
    obtain ⟨hg₀G, hg₀1, hg₀2⟩ := mem_filter.1 hg₀
    have hfln : ⌊(#Q : ℝ) / K₀⌋₊ ≠ 0 := by
      have h2 : (2 : ℝ) ≤ #(matchSet Q g₀.1 g₀.2) := by exact_mod_cast (hGp g₀ hg₀G).2.2
      have : 1 ≤ ⌊(#Q : ℝ) / K₀⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    have hpowt : (2 : ℝ) ^ t ≤ #Q / K₀ := by
      have h1 := Nat.pow_log_le_self 2 hfln
      have h2 : ((2 ^ t : ℕ) : ℝ) ≤ ((⌊(#Q : ℝ) / K₀⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2.trans (Nat.floor_le (by positivity))
    have htl : (t : ℝ) ≤ 2 * Real.log (2 * n) := by
      have h1 : t ≤ Nat.log 2 (#Q / 1 ^ 2) := by
        rw [one_pow, Nat.div_one]
        refine Nat.log_mono_right ?_
        refine Nat.floor_le_of_le ?_
        rw [div_le_iff₀ hK0]
        have : (0 : ℝ) ≤ #Q := Nat.cast_nonneg _
        nlinarith
      have h2 := log_cutoff_le #Q 1 hQpos
      rw [← hn_def] at h2
      exact (Nat.cast_le.2 h1).trans h2
    have hmaps : ∀ g ∈ GM, Nat.log 2 #(matchSet Q g.1 g.2) ∈ Ico s₀ (t + 1) := by
      intro g hg
      obtain ⟨-, hg1, hg2⟩ := mem_filter.1 hg
      have hk0 : #(matchSet Q g.1 g.2) ≠ 0 := by
        have : (0 : ℝ) < #(matchSet Q g.1 g.2) := by linarith
        exact_mod_cast this.ne'
      refine mem_Ico.2 ⟨Nat.le_log_of_pow_le (by norm_num) ?_, Nat.lt_succ_of_le ?_⟩
      · have : ((2 ^ s₀ : ℕ) : ℝ) ≤ #(matchSet Q g.1 g.2) := hpow₀.trans hg1
        exact_mod_cast this
      · exact Nat.log_mono_right (Nat.le_floor hg2)
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hlev : ∀ s ∈ Ico s₀ (t + 1), ∑ g ∈ GM.filter (fun g =>
        Nat.log 2 #(matchSet Q g.1 g.2) = s),
        (#(markedMatches I lab mk' Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
        CI * #I * (2 * n ^ 3 * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) +
          ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
          (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / n)) := by
      intro s hs
      have hs1 : 1 ≤ s := by
        have h1 := (mem_Ico.1 hs).1
        have h2 : 1 ≤ s₀ := by
          rw [hs₀]
          refine Nat.le_log_of_pow_le (by norm_num) ?_
          have : (2 : ℝ) ≤ ⌊K₀⌋₊ := by
            have := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ K₀ by push_cast; linarith)
            exact_mod_cast this
          simpa using (show ((2 ^ 1 : ℕ) : ℝ) ≤ ⌊K₀⌋₊ by push_cast; linarith)
        omega
      rw [hn_def]
      refine level_bound hPL hCI hGK hCG hl hpart hmk' hs1 hQpos _ ?_
      intro g hg
      obtain ⟨hgM, hgs⟩ := mem_filter.1 hg
      have hgG := (mem_filter.1 hgM).1
      have hk0 : #(matchSet Q g.1 g.2) ≠ 0 := by have := (hGp g hgG).2.2; omega
      refine ⟨(hGp g hgG).1, (hGp g hgG).2.1, ?_, ?_⟩
      · have := Nat.pow_log_le_self 2 hk0
        rw [hgs] at this
        exact_mod_cast this
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) #(matchSet Q g.1 g.2)
        rw [hgs] at this
        exact_mod_cast this
    refine (sum_le_sum hlev).trans ?_
    rw [← mul_sum, mul_assoc (CI * #I), ← mul_sum (Ico s₀ (t + 1))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    have := mid_dyadic_sums (s₀ := s₀) (t := t) (A := ((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
      lam ^ (1 / 4 : ℝ)) (B := ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ)) (C := (J₂ : ℝ) * CG) hK₀ hn0
      hK₀s (by rw [hn_def]; exact hpowt) htl (by positivity) (by positivity) (by positivity)
    exact this
  rw [hsumM] at hsplit
  rw [← hn_def] at hsplit ⊢
  calc _ ≤ n ^ 3 / K₀ + CI * #I * (2 * n ^ 3) * ((((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ)) * (2 * Real.log (2 * n) + 1) +
        10 * ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) +
        4 * ((J₂ : ℝ) * CG) / K₀ + 2 / K₀) := hsplit.trans (add_le_add le_rfl hbound)
    _ = _ := by ring

end Complex

/-! ### Points of a number field -/

section Field

variable {K : IntermediateField ℚ ℂ}

/-- The middle range `K₀ ≤ k_g ≤ n/K₀` for a motion `g = (u, t)` of points of `K`. -/
def MidRange (P : Finset K) (K₀ : ℝ) (g : K × K) : Prop :=
  K₀ ≤ (#(matchSet P g.1 g.2) : ℝ) ∧ (#(matchSet P g.1 g.2) : ℝ) ≤ #P / K₀

noncomputable instance (P : Finset K) (K₀ : ℝ) (g : K × K) : Decidable (MidRange P K₀ g) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The comparison of complex numbers that a comparison of points of `K` gives. -/
noncomputable def cmpC (q : (K × K) × (K × K)) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ((algebraMap K ℂ q.1.1, algebraMap K ℂ q.1.2), (algebraMap K ℂ q.2.1, algebraMap K ℂ q.2.2))

theorem cmpC_injective : Function.Injective (cmpC (K := K)) := by
  intro q q' h
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  simp only [cmpC, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact Prod.ext (Prod.ext (hinj h1) (hinj h2)) (Prod.ext (hinj h3) (hinj h4))

theorem cmpC_mem {P : Finset K} {q : (K × K) × (K × K)}
    (hq : q ∈ cmpBetween P.offDiag P.offDiag) :
    cmpC q ∈ comparisons (P.image (algebraMap K ℂ)) := by
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h1
  obtain ⟨hx', hy', hxy'⟩ := mem_offDiag.1 h2
  refine mem_comparisons.2 ⟨⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy, fun e => hxy (hinj e)⟩,
    ⟨mem_image_of_mem _ hx', mem_image_of_mem _ hy', fun e => hxy' (hinj e)⟩, ?_⟩
  simp only [cmpC, dist_eq_norm]
  exact hd

theorem motionOf_cmpC (q : (K × K) × (K × K)) :
    motionOf (cmpC q) = (algebraMap K ℂ (motK q).1, algebraMap K ℂ (motK q).2) := by
  simp only [motionOf, cmpC, motK, map_sub, map_div₀, map_mul]

/-- **Estimate (13.1)** for points of `K`: one partition of `P²` (labels `lab` in any type), with
parts of at most `λn²` pairs, and one marked part `mk g` for each motion. The comparisons in the
middle range whose first match lies in the marked part of their motion number at most
`n³ (1/K₀ + 2C_I (C^{1/2} λ^{1/4} (2 log 2n + 1) + 10 C^{2/3} K₀^{−1/3} + 4C/K₀ + 2/K₀))`. -/
theorem card_mid_marked_le {P : Finset K} {CI CG lam K₀ : ℝ} (hPL : PointLineBound CI)
    (hCI : 0 ≤ CI) (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG)
    (hl : 0 ≤ lam) (hK₀ : 2 ≤ K₀) {β : Type*} [DecidableEq β] (lab : K × K → Option β)
    (mk : K × K → β)
    (hpart : ∀ j : β, (#((P ×ˢ P).filter fun m => lab m = some j) : ℝ) ≤ lam * #P ^ 2)
    {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : 𝒬 ⊆ cmpBetween P.offDiag P.offDiag)
    (hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q))
    (hmk : ∀ q ∈ 𝒬, lab (q.1.1, q.2.1) = some (mk (motK q))) :
    (#𝒬 : ℝ) ≤ #P ^ 3 * (1 / K₀ + 2 * CI * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) *
      (2 * Real.log (2 * #P) + 1) + 10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ +
      2 / K₀)) := by
  classical
  set ι := algebraMap K ℂ with hι
  have hinj : Function.Injective ι := ι.injective
  set Q := P.image ι with hQ
  have hQP : #Q = #P := card_image_of_injective _ hinj
  -- the labels that occur, and an injective code for them
  set Lset : Finset β := (P ×ˢ P).biUnion fun m => (lab m).toFinset with hLset
  set enc : β → ℤ := fun j => if h : j ∈ Lset then ((Lset.equivFin ⟨j, h⟩ : ℕ) : ℤ) else -1
    with henc
  have henc_inj : ∀ j ∈ Lset, ∀ j' ∈ Lset, enc j = enc j' → j = j' := by
    intro j hj j' hj' he
    simp only [henc, hj, hj', ↓reduceDIte, Nat.cast_inj] at he
    have := Lset.equivFin.injective (Fin.ext he)
    exact congrArg Subtype.val this
  have hmemL : ∀ m ∈ P ×ˢ P, ∀ j, lab m = some j → j ∈ Lset := by
    intro m hm j hj
    exact mem_biUnion.2 ⟨m, hm, by rw [hj]; exact Option.mem_toFinset.2 rfl⟩
  -- the partition and the marks for complex numbers
  set labC : Unit → ℂ × ℂ → Option ℤ := fun _ m => (lab (toK m.1, toK m.2)).map enc with hlabC
  set mkC : ℂ × ℂ → Unit → Finset ℤ := fun g _ => {enc (mk (toK g.1, toK g.2))} with hmkC
  have hpartC : ∀ i ∈ (univ : Finset Unit), ∀ z : ℤ,
      (#(partOf labC Q i z) : ℝ) ≤ lam * #Q ^ 2 := by
    intro i _ z
    rw [hQP]
    by_cases hz : ∃ j ∈ Lset, enc j = z
    · obtain ⟨j, hjL, rfl⟩ := hz
      have hsub : partOf labC Q i (enc j) ⊆
          ((P ×ˢ P).filter fun m => lab m = some j).image (Prod.map ι ι) := by
        intro m hm
        obtain ⟨hmQ, hml⟩ := mem_filter.1 hm
        obtain ⟨hm1, hm2⟩ := mem_product.1 hmQ
        obtain ⟨x, hx, hxm⟩ := mem_image.1 hm1
        obtain ⟨y, hy, hym⟩ := mem_image.1 hm2
        have hm' : m = (ι x, ι y) := Prod.ext hxm.symm hym.symm
        subst hm'
        simp only [hlabC, hι, toK_algebraMap] at hml
        obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.1 hml
        have hj'L := hmemL (x, y) (mem_product.2 ⟨hx, hy⟩) j' hj'
        have hjj := henc_inj j' hj'L j hjL he
        subst hjj
        exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hj'⟩, rfl⟩
      calc (#(partOf labC Q i (enc j)) : ℝ)
          ≤ #(((P ×ˢ P).filter fun m => lab m = some j).image (Prod.map ι ι)) := by
            exact_mod_cast card_le_card hsub
        _ ≤ #((P ×ˢ P).filter fun m => lab m = some j) := by exact_mod_cast card_image_le
        _ ≤ lam * #P ^ 2 := hpart j
    · have h0 : partOf labC Q i z = ∅ := by
        refine eq_empty_of_forall_notMem fun m hm => hz ?_
        obtain ⟨hmQ, hml⟩ := mem_filter.1 hm
        obtain ⟨hm1, hm2⟩ := mem_product.1 hmQ
        obtain ⟨x, hx, hxm⟩ := mem_image.1 hm1
        obtain ⟨y, hy, hym⟩ := mem_image.1 hm2
        have hm' : m = (ι x, ι y) := Prod.ext hxm.symm hym.symm
        subst hm'
        simp only [hlabC, hι, toK_algebraMap] at hml
        obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.1 hml
        exact ⟨j', hmemL (x, y) (mem_product.2 ⟨hx, hy⟩) j' hj', he⟩
      rw [h0, card_empty, Nat.cast_zero]
      positivity
  have hmkC1 : ∀ g, ∀ i ∈ (univ : Finset Unit), #(mkC g i) ≤ 1 := by
    intro g i _
    simp [hmkC]
  have hC := card_mid_marked_C hPL hCI (Q := Q) hGK hCG hl hK₀ hpartC hmkC1
  -- the comparisons of `𝒬` as comparisons of complex numbers
  have hsub : 𝒬.image cmpC ⊆ (comparisons Q).filter fun q =>
      K₀ ≤ (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ∧
      (#(matchSet Q (motionOf q).1 (motionOf q).2) : ℝ) ≤ #Q / K₀ ∧
      ∃ i ∈ (univ : Finset Unit), ∃ j ∈ mkC (motionOf q) i, labC i (q.1.1, q.2.1) = some j := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
    have hk : #(matchSet Q (motionOf (cmpC q)).1 (motionOf (cmpC q)).2) =
        #(matchSet P (motK q).1 (motK q).2) := by
      rw [motionOf_cmpC, hQ]
      exact card_matchSet_image ι P _ _
    obtain ⟨hm1, hm2⟩ := hmid q hq
    refine mem_filter.2 ⟨cmpC_mem (h𝒬 hq), ?_, ?_, (), mem_univ _, enc (mk (motK q)), ?_, ?_⟩
    · rw [hk]; exact hm1
    · rw [hk, hQP]; exact hm2
    · simp only [hmkC, motionOf_cmpC, toK_algebraMap]
      exact mem_singleton_self _
    · simp only [hlabC, cmpC, toK_algebraMap]
      rw [hmk q hq]
      rfl
  have hcard : (#𝒬 : ℝ) = #(𝒬.image cmpC) := by
    rw [card_image_of_injective _ cmpC_injective]
  rw [hcard]
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (hC.trans (le_of_eq ?_))
  rw [hQP, card_univ, Fintype.card_unit]
  push_cast
  ring_nf

/-- Reversing both segments of a comparison keeps its motion. -/
theorem motK_rev {q : (K × K) × (K × K)} (h : q.1.1 ≠ q.1.2) :
    motK (q.1.swap, q.2.swap) = motK q := by
  have hd : q.1.1 - q.1.2 ≠ 0 := sub_ne_zero.2 h
  have hd' : q.1.2 - q.1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [motK, Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq]
  constructor
  · rw [← neg_sub q.2.1, ← neg_sub q.1.1, neg_div_neg_eq]
  · rw [← neg_sub q.2.1, ← neg_sub q.1.1, neg_div_neg_eq]
    field_simp
    ring

theorem rev_mem_cmp {P : Finset K} {q : (K × K) × (K × K)}
    (hq : q ∈ cmpBetween P.offDiag P.offDiag) :
    (q.1.swap, q.2.swap) ∈ cmpBetween P.offDiag P.offDiag := by
  obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h1
  obtain ⟨hx', hy', hxy'⟩ := mem_offDiag.1 h2
  refine mem_cmpBetween.2 ⟨mem_offDiag.2 ⟨hy, hx, Ne.symm hxy⟩,
    mem_offDiag.2 ⟨hy', hx', Ne.symm hxy'⟩, ?_⟩
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev, hd, norm_sub_rev]

/-- **Estimate (13.1) with the second match prescribed** ("Either match can be prescribed"):
reverse both segments. -/
theorem card_mid_marked_snd_le {P : Finset K} {CI CG lam K₀ : ℝ} (hPL : PointLineBound CI)
    (hCI : 0 ≤ CI) (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG)
    (hl : 0 ≤ lam) (hK₀ : 2 ≤ K₀) {β : Type*} [DecidableEq β] (lab : K × K → Option β)
    (mk : K × K → β)
    (hpart : ∀ j : β, (#((P ×ˢ P).filter fun m => lab m = some j) : ℝ) ≤ lam * #P ^ 2)
    {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : 𝒬 ⊆ cmpBetween P.offDiag P.offDiag)
    (hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q))
    (hmk : ∀ q ∈ 𝒬, lab (q.1.2, q.2.2) = some (mk (motK q))) :
    (#𝒬 : ℝ) ≤ #P ^ 3 * (1 / K₀ + 2 * CI * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) *
      (2 * Real.log (2 * #P) + 1) + 10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ +
      2 / K₀)) := by
  classical
  set rev : (K × K) × (K × K) → (K × K) × (K × K) := fun q => (q.1.swap, q.2.swap) with hrev
  have hrevinj : Function.Injective rev := by
    intro q q' h
    simp only [hrev, Prod.mk.injEq, Prod.swap_inj] at h
    exact Prod.ext h.1 h.2
  have hne : ∀ q ∈ 𝒬, q.1.1 ≠ q.1.2 := fun q hq =>
    (mem_offDiag.1 (mem_cmpBetween.1 (h𝒬 hq)).1).2.2
  have hcard : (#𝒬 : ℝ) = #(𝒬.image rev) := by rw [card_image_of_injective _ hrevinj]
  rw [hcard]
  refine card_mid_marked_le hPL hCI hGK hCG hl hK₀ lab mk hpart ?_ ?_ ?_
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
    exact rev_mem_cmp (h𝒬 hq)
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
    simp only [hrev]
    rw [motK_rev (hne q hq)]
    exact hmid q hq
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
    simp only [hrev, Prod.fst_swap]
    rw [motK_rev (hne q hq)]
    exact hmk q hq

/-- **The upper end of the middle range**: the comparisons whose motion has more than `n/K₀`
matches number at most `C n³ (4 + 6 log K₀)`, by (2.1). -/
theorem card_cmp_gt_le {P : Finset K} {C K₀ : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) C) (hK₀ : 1 ≤ K₀) :
    (#((cmpBetween P.offDiag P.offDiag).filter fun q =>
      (#P : ℝ) / K₀ < #(matchSet P (motK q).1 (motK q).2)) : ℝ) ≤
      C * #P ^ 3 * (4 + 6 * Real.log K₀) := by
  set 𝒬 := (cmpBetween P.offDiag P.offDiag).filter fun q =>
    (#P : ℝ) / K₀ < #(matchSet P (motK q).1 (motK q).2) with h𝒬
  have hlog0 : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀
  rcases 𝒬.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  have hmem : ∀ q ∈ 𝒬, q ∈ cmpBetween P.offDiag P.offDiag := fun q hq => (mem_filter.1 hq).1
  have htwo : ∀ q ∈ 𝒬, 2 ≤ #(matchSet P (motK q).1 (motK q).2) := by
    intro q hq
    have hq' := hmem q hq
    have hxy := (mem_offDiag.1 (mem_cmpBetween.1 hq').1).2.2
    have hsub : ({q.1.1, q.1.2} : Finset K) ⊆ matchSet P (motK q).1 (motK q).2 := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact (mem_matchSet_of_cmp hq').1
      · rw [mem_singleton.1 hw]; exact (mem_matchSet_of_cmp hq').2
    have := card_le_card hsub
    rwa [card_pair hxy] at this
  have hP2 : (2 : ℝ) ≤ #P := by
    have h1 : (2 : ℝ) ≤ #(matchSet P (motK q₀).1 (motK q₀).2) := by exact_mod_cast htwo q₀ hq₀
    have h2 : (#(matchSet P (motK q₀).1 (motK q₀).2) : ℝ) ≤ #P := by
      exact_mod_cast card_le_card (matchSet_subset P _ _)
    linarith
  have hP0 : (0 : ℝ) < #P := by linarith
  have h1 := card_le_sum_motions (𝒬 := 𝒬)
    (fun q hq => (mem_offDiag.1 (mem_cmpBetween.1 (hmem q hq)).1).2.2)
    (fun g => matchSet P g.1 g.2) (fun g => matchSet P g.1 g.2)
    (fun q hq => (mem_matchSet_of_cmp (hmem q hq)).1)
    (fun q hq => (mem_matchSet_of_cmp (hmem q hq)).2)
  have hl2 : (2 : ℝ) ≤ max 2 (#P / K₀) := le_max_left _ _
  have hlu : max 2 ((#P : ℝ) / K₀) ≤ #P := max_le hP2 (div_le_self hP0.le hK₀)
  have h2 := sum_sq_matchSet_le_range hC hGK hl2 hlu (𝒬.image motK) (by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨h1, -, hd⟩ := mem_cmpBetween.1 (hmem q hq)
    have hxy := (mem_offDiag.1 h1).2.2
    refine ⟨norm_motK hxy hd, max_le (by exact_mod_cast htwo q hq) (mem_filter.1 hq).2.le, ?_⟩
    exact_mod_cast card_le_card (matchSet_subset P _ _))
  have hlog : Real.log (#P / max 2 ((#P : ℝ) / K₀)) ≤ Real.log K₀ := by
    have hm0 : 0 < max 2 ((#P : ℝ) / K₀) := by positivity
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hm0]
    have : (#P : ℝ) / K₀ ≤ max 2 ((#P : ℝ) / K₀) := le_max_right _ _
    have hK0 : 0 < K₀ := by linarith
    rw [div_le_iff₀ hK0] at this
    linarith
  calc (#𝒬 : ℝ) ≤ ∑ g ∈ 𝒬.image motK, (#(matchSet P g.1 g.2) : ℝ) ^ 2 := by
        have := (Nat.cast_le (α := ℝ)).2 h1
        push_cast at this
        simpa [sq] using this
    _ ≤ C * #P ^ 3 * (4 + 6 * Real.log (#P / max 2 ((#P : ℝ) / K₀))) := h2
    _ ≤ C * #P ^ 3 * (4 + 6 * Real.log K₀) := by gcongr

/-- The swap of the target segment, a bijection of the comparisons. -/
theorem swap_mem_cmp {P : Finset K} {q : (K × K) × (K × K)}
    (hq : q ∈ cmpBetween P.offDiag P.offDiag) :
    (q.1, q.2.swap) ∈ cmpBetween P.offDiag P.offDiag := by
  obtain ⟨h1, h2, hd⟩ := mem_cmpBetween.1 hq
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h2
  refine mem_cmpBetween.2 ⟨h1, mem_offDiag.2 ⟨hy, hx, Ne.symm hxy⟩, ?_⟩
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hd, norm_sub_rev]

/-- The same for the motion of the other target order. -/
theorem card_cmp_swap_gt_le {P : Finset K} {C K₀ : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) C) (hK₀ : 1 ≤ K₀) :
    (#((cmpBetween P.offDiag P.offDiag).filter fun q =>
      (#P : ℝ) / K₀ < #(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2)) : ℝ) ≤
      C * #P ^ 3 * (4 + 6 * Real.log K₀) := by
  refine le_trans (le_of_eq (Nat.cast_inj.2 ?_)) (card_cmp_gt_le hC hGK hK₀)
  refine card_bij (fun q _ => (q.1, q.2.swap)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨swap_mem_cmp hq, hlt⟩
  · intro q _ q' _ he
    simp only [Prod.mk.injEq, Prod.swap_inj] at he
    exact Prod.ext he.1 he.2
  · intro q hq
    obtain ⟨hq, hlt⟩ := mem_filter.1 hq
    refine ⟨(q.1, q.2.swap), mem_filter.2 ⟨swap_mem_cmp hq, ?_⟩, by simp⟩
    simpa using hlt

/-- **Both ends of the middle range in both target orders**: the comparisons whose motion, or the
motion of the other target order, is outside the middle range number at most
`4Cn³(4 + 6 log K₀)`. -/
theorem card_cmp_not_mid_le {P : Finset K} {C K₀ : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) C) (hK₀ : 2 ≤ K₀) :
    (#((cmpBetween P.offDiag P.offDiag).filter fun q =>
      ¬ (MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap)))) : ℝ) ≤
      4 * (C * #P ^ 3 * (4 + 6 * Real.log K₀)) := by
  have h1 := card_cmp_lt_le hC hGK hK₀ (P := P)
  have h2 := card_cmp_gt_le hC hGK (by linarith : (1 : ℝ) ≤ K₀) (P := P)
  have h3 := card_cmp_swap_lt_le hC hGK hK₀ (P := P)
  have h4 := card_cmp_swap_gt_le hC hGK (by linarith : (1 : ℝ) ≤ K₀) (P := P)
  set 𝒞 := cmpBetween P.offDiag P.offDiag with h𝒞
  set A₁ := 𝒞.filter fun q => (#(matchSet P (motK q).1 (motK q).2) : ℝ) < K₀ with hA₁
  set A₂ := 𝒞.filter fun q => (#P : ℝ) / K₀ < #(matchSet P (motK q).1 (motK q).2) with hA₂
  set A₃ := 𝒞.filter fun q =>
    (#(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) : ℝ) < K₀ with hA₃
  set A₄ := 𝒞.filter fun q =>
    (#P : ℝ) / K₀ < #(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) with hA₄
  have hsub : 𝒞.filter (fun q => ¬ (MidRange P K₀ (motK q) ∧
      MidRange P K₀ (motK (q.1, q.2.swap)))) ⊆ (A₁ ∪ A₂) ∪ (A₃ ∪ A₄) := by
    intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.1 hq
    simp only [MidRange, not_and_or, not_le] at hn
    rcases hn with (h | h) | (h | h)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hq, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, h⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hq, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hq, h⟩))
  have hc : #(𝒞.filter (fun q => ¬ (MidRange P K₀ (motK q) ∧
      MidRange P K₀ (motK (q.1, q.2.swap))))) ≤ #A₁ + #A₂ + (#A₃ + #A₄) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hc' : (#(𝒞.filter (fun q => ¬ (MidRange P K₀ (motK q) ∧
      MidRange P K₀ (motK (q.1, q.2.swap))))) : ℝ) ≤
      (#A₁ : ℝ) + #A₂ + (#A₃ + #A₄) := by exact_mod_cast hc
  have hlow : Real.log (K₀ / 2) ≤ Real.log K₀ :=
    Real.log_le_log (by linarith) (by linarith)
  have hP : 0 ≤ C * (#P : ℝ) ^ 3 := by positivity
  have h1' : C * (#P : ℝ) ^ 3 * (4 + 6 * Real.log (K₀ / 2)) ≤
      C * #P ^ 3 * (4 + 6 * Real.log K₀) :=
    mul_le_mul_of_nonneg_left (by linarith) hP
  linarith

end Field

end ArithmeticRigidity.AssertionB

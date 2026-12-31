/-
Estimate (2.6) of Section 2.3 of Price's manuscript (Hexagon 2612.03581v1), the count of the
comparisons with a marked first match, as a theorem of this library.

"For a family of comparisons suppose we have `J₁` partitions of subsets of `P²`, each part of
size at most `λn²`. For each motion mark at most `J₂` parts per partition. Count only comparisons
whose first match belongs to a marked part for their motion. The number of these comparisons is
`≪ n³(log(2J) + J^{3/2}λ^{1/4}L)`, `J = max(1, J₁, J₂)`. (2.6) More precisely their count for
`k ≤ k_g < 2k`, `k ≥ 2`, omitting translations, is at most
`Cn³J₁(J₂^{1/2}λ^{1/4} + J₂^{2/3}/k^{1/3} + J₂/k + k/n)`. (2.7) For one partition let `M_i` be
the sizes of its parts and `N_i` the numbers of motions in the range marking each part. Then
`∑M_i ≤ n²`, `∑M_i^{3/2} ≤ √λ n³`, `∑N_i ≪ J₂n³/k²`. Apply the point-line theorem of §2.1
between the `N_i` motion points and the `M_i` lines. Each incidence allows at most `2k` second
matches. Summing by Cauchy–Schwarz and Hölder proves (2.7). Sum this estimate over dyadic
`J⁶ ≤ k ≤ n/J²` and use (2.1) on the other ranges, of which there are `O(log(2J))`, even if the
middle is empty. Translations cost at most `n³` by their first moment. This proves (2.6)."
(Section 2.3)

The proof follows the manuscript. Its two inputs are theorems of this library that come from
the Lean package of Assertion A: the point-line theorem of Section 2.1 (`pointLineBound`,
`PointLineBound.lean`) and the bound (2.1) of Guth and Katz (`guthKatz`, `GuthKatzBound.lean`).
The dyadic ranges are `2^s ≤ k_g < 2^{s+1}`. The middle ones start at `2^{6m}`, where
`m = ⌊log₂ J⌋ + 1`, so that `J⁶ < 2^{6m} ≤ (2J)⁶`, and end below `2^t`, where
`t = ⌊log₂ ⌊n/J²⌋⌋`; the small and the large values of `k_g` cost `O(n³ log(2J))` by (2.1). The
constant of (2.6) is `100 C_I (C + 1)`, where `C_I ≥ 1` is the constant of the point-line bound
and `C` that of (2.1).

Main declarations:
* `card_translations_le`, `card_marked_le_sum`: the comparisons whose motion is a translation
  number at most `n³`; the others with a marked first match number at most
  `∑_g |marked matches of g| k_g`.
* `holder_parts`: Cauchy–Schwarz and Hölder over the parts of one partition.
* `level_bound`: estimate (2.7) for one dyadic range.
* `markedPartsWith_of_bounds`: (2.6) from the point-line bound and (2.1), with the constant
  `100 C_I (C + 1)`.
* `markedParts`: **estimate (2.6)**, the statement `MarkedParts` of `LevelLists.lean`, a theorem.
* `listsOfLevels`: **Section 18.1**, the statement `ListsOfLevels` of `PatternCount.lean`, a
  theorem.
* `orderPatterns_of_characteristics`, `smallDifferenceSets_of_characteristics`,
  `exists_compressed_of_characteristics`: the order patterns of Section 18.2, Proposition 18.1,
  and Proposition 21.1 with Section 21.5, on Propositions 16.1 and 17.1 (with Section 17.5), and
  for the last also on Sanders's theorem and the elimination estimates (19.1) and (19.2).
-/
import ArithmeticRigidity.AssertionB.PointLineBound
import ArithmeticRigidity.AssertionB.GuthKatzBound
import ArithmeticRigidity.AssertionB.LevelLists

open Finset

namespace ArithmeticRigidity.AssertionB

/-! ### Comparisons and their motions -/

section Comparisons

variable {Q : Finset ℂ} {q : (ℂ × ℂ) × (ℂ × ℂ)}

/-- A comparison is a pair of segments `(x, y)`, `(x′, y′)` of `Q` of equal length. -/
theorem mem_comparisons :
    q ∈ comparisons Q ↔ (q.1.1 ∈ Q ∧ q.1.2 ∈ Q ∧ q.1.1 ≠ q.1.2) ∧
      (q.2.1 ∈ Q ∧ q.2.2 ∈ Q ∧ q.2.1 ≠ q.2.2) ∧ dist q.1.1 q.1.2 = dist q.2.1 q.2.2 := by
  simp only [comparisons, mem_filter, mem_product, mem_offDiag, and_assoc]

/-- The motion of a comparison maps its first point to the image of the first point. -/
theorem motionOf_apply_fst (q : (ℂ × ℂ) × (ℂ × ℂ)) :
    (motionOf q).1 * q.1.1 + (motionOf q).2 = q.2.1 := by
  simp only [motionOf]; ring

/-- The motion of a comparison maps its second point to the image of the second point. -/
theorem motionOf_apply_snd (hq : q ∈ comparisons Q) :
    (motionOf q).1 * q.1.2 + (motionOf q).2 = q.2.2 := by
  have hd : q.1.1 - q.1.2 ≠ 0 := sub_ne_zero.2 (mem_comparisons.1 hq).1.2.2
  simp only [motionOf]
  field_simp
  ring

/-- The motion of a comparison is direct and has a multiplier of modulus one. -/
theorem norm_motionOf (hq : q ∈ comparisons Q) : ‖(motionOf q).1‖ = 1 := by
  obtain ⟨⟨-, -, -⟩, ⟨-, -, h2⟩, hd⟩ := mem_comparisons.1 hq
  simp only [motionOf, norm_div, ← dist_eq_norm, hd]
  exact div_self (dist_ne_zero.2 h2)

/-- A comparison gives its motion two matches. -/
theorem two_le_card_matchSet (hq : q ∈ comparisons Q) :
    2 ≤ #(matchSet Q (motionOf q).1 (motionOf q).2) := by
  obtain ⟨⟨h1, h2, h12⟩, ⟨h3, h4, -⟩, -⟩ := mem_comparisons.1 hq
  have hsub : ({q.1.1, q.1.2} : Finset ℂ) ⊆ matchSet Q (motionOf q).1 (motionOf q).2 := by
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · exact mem_filter.2 ⟨h1, by rw [motionOf_apply_fst]; exact h3⟩
    · rw [mem_singleton.1 hw]
      exact mem_filter.2 ⟨h2, by rw [motionOf_apply_snd hq]; exact h4⟩
  exact (card_pair h12).symm.le.trans (card_le_card hsub)

/-- The number of points that a motion maps into `Q` is at most `|Q|`. -/
theorem card_matchSet_le (u t : ℂ) : #(matchSet Q u t) ≤ #Q := card_filter_le _ _

/-- The comparisons whose motion is a translation number at most `|Q|³`. -/
theorem card_translations_le :
    #((comparisons Q).filter fun q => (motionOf q).1 = 1) ≤ #Q ^ 3 := by
  have h : #((comparisons Q).filter fun q => (motionOf q).1 = 1) ≤ #(Q ×ˢ Q ×ˢ Q) := by
    refine card_le_card_of_injOn (fun q => (q.1.1, q.2.1, q.1.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq, -⟩ := mem_filter.1 hq
      obtain ⟨⟨h1, h2, -⟩, ⟨h3, -, -⟩, -⟩ := mem_comparisons.1 hq
      exact mem_product.2 ⟨h1, mem_product.2 ⟨h3, h2⟩⟩
    · intro q hq q' hq' he
      obtain ⟨hq, hu⟩ := mem_filter.1 hq
      obtain ⟨hq', hu'⟩ := mem_filter.1 hq'
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2, e3⟩ := he
      have k := motionOf_apply_snd hq
      have k' := motionOf_apply_snd hq'
      have f := motionOf_apply_fst q
      have f' := motionOf_apply_fst q'
      rw [hu, one_mul] at k f
      rw [hu', one_mul] at k' f'
      have e4 : q.2.2 = q'.2.2 := by rw [← k, ← k']; linear_combination e3 - e1 + e2 - f' + f
      exact Prod.ext (Prod.ext e1 e3) (Prod.ext e2 e4)
  simpa [card_product, pow_succ, mul_assoc] using h

end Comparisons

/-! ### Marked matches, and the count by motions -/

section Marks

variable {ι : Type} (I : Finset ι) (lab : ι → ℂ × ℂ → Option ℤ) (mk : ℂ × ℂ → ι → Finset ℤ)

/-- The marked matches of the motion `g = (u, t)`: the pairs `m = (x, ux + t)` of points of `Q`
that lie, for some partition `i ∈ I`, in a part that `g` marks. -/
noncomputable def markedMatches (Q : Finset ℂ) (g : ℂ × ℂ) : Finset (ℂ × ℂ) :=
  (Q ×ˢ Q).filter fun m => g.1 * m.1 + g.2 = m.2 ∧ ∃ i ∈ I, ∃ j ∈ mk g i, lab i m = some j

/-- The part `j` of partition `i`, as a set of pairs of points of `Q`. -/
noncomputable def partOf (Q : Finset ℂ) (i : ι) (j : ℤ) : Finset (ℂ × ℂ) :=
  (Q ×ˢ Q).filter fun m => lab i m = some j

variable {I lab mk} {Q : Finset ℂ}

/-- A motion has at most as many marked matches as matches. -/
theorem card_markedMatches_le (g : ℂ × ℂ) :
    #(markedMatches I lab mk Q g) ≤ #(matchSet Q g.1 g.2) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro m hm
    obtain ⟨hm, he, -⟩ := mem_filter.1 hm
    obtain ⟨h1, h2⟩ := mem_product.1 hm
    exact mem_filter.2 ⟨h1, by rw [he]; exact h2⟩
  · intro m hm m' hm' he
    have k := (mem_filter.1 hm).2.1
    have k' := (mem_filter.1 hm').2.1
    exact Prod.ext he (by rw [← k, ← k', show m.1 = m'.1 from he])

/-- The marked matches of a motion, counted part by part. -/
theorem card_markedMatches_le_sum (g : ℂ × ℂ) :
    (#(markedMatches I lab mk Q g) : ℝ) ≤
      ∑ i ∈ I, ∑ j ∈ mk g i, (#((partOf lab Q i j).filter fun m => g.1 * m.1 + g.2 = m.2) : ℝ) := by
  have hsub : markedMatches I lab mk Q g ⊆ I.biUnion fun i => (mk g i).biUnion fun j =>
      (partOf lab Q i j).filter fun m => g.1 * m.1 + g.2 = m.2 := by
    intro m hm
    obtain ⟨hm, he, i, hi, j, hj, hl⟩ := mem_filter.1 hm
    exact mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_filter.2 ⟨hm, hl⟩, he⟩⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ i ∈ I, #((mk g i).biUnion fun j =>
      (partOf lab Q i j).filter fun m => g.1 * m.1 + g.2 = m.2) ≤
      ∑ i ∈ I, ∑ j ∈ mk g i, #((partOf lab Q i j).filter fun m => g.1 * m.1 + g.2 = m.2) :=
    sum_le_sum fun i _ => card_biUnion_le
  exact_mod_cast h1.trans h2

/-- The parts of one partition that are listed in `Js` have at most `|Q|²` members together. -/
theorem sum_card_partOf_le (i : ι) (Js : Finset ℤ) :
    ∑ j ∈ Js, #(partOf lab Q i j) ≤ #Q ^ 2 := by
  rw [← card_biUnion]
  · refine (card_le_card ?_).trans (by rw [card_product, sq])
    intro m hm
    obtain ⟨j, -, hm⟩ := mem_biUnion.1 hm
    exact (mem_filter.1 hm).1
  · intro j _ j' _ hjj'
    refine disjoint_left.2 fun m hm hm' => hjj' ?_
    have := (mem_filter.1 hm).2
    rw [(mem_filter.1 hm').2] at this
    exact (Option.some_injective _ this).symm

/-- **Counting by motions**: the comparisons whose motion is not a translation and whose first
match is marked number at most `∑_g |marked matches of g| k_g`, over the motions `g` of the
comparisons that are not translations. -/
theorem card_marked_le_sum :
    (#((comparisons Q).filter fun q => (motionOf q).1 ≠ 1 ∧
        ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i, lab i (q.1.1, q.2.1) = some j) : ℝ) ≤
      ∑ g ∈ ((comparisons Q).filter fun q => (motionOf q).1 ≠ 1).image motionOf,
        (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) := by
  rw [card_eq_sum_card_fiberwise (f := motionOf)
    (t := ((comparisons Q).filter fun q => (motionOf q).1 ≠ 1).image motionOf)]
  · push_cast
    refine sum_le_sum fun g _ => ?_
    rw [← Nat.cast_mul, ← card_product]
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun q => ((q.1.1, q.2.1), q.1.2)) ?_ ?_)
    · intro q hqf
      obtain ⟨hq, rfl⟩ := mem_filter.1 hqf
      have hq0 : q ∈ comparisons Q := (mem_filter.1 hq).1
      have hmk := (mem_filter.1 hq).2.2
      obtain ⟨⟨h1, h2, -⟩, ⟨h3, h4, -⟩, -⟩ := mem_comparisons.1 hq0
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h1, h3⟩, motionOf_apply_fst q, hmk⟩,
        mem_filter.2 ⟨h2, ?_⟩⟩
      rw [motionOf_apply_snd hq0]; exact h4
    · intro q hq q' hq' he
      obtain ⟨hq, hg⟩ := mem_filter.1 hq
      obtain ⟨hq', hg'⟩ := mem_filter.1 hq'
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      have k := motionOf_apply_snd (mem_filter.1 hq).1
      have k' := motionOf_apply_snd (mem_filter.1 hq').1
      rw [hg] at k
      rw [hg'] at k'
      exact Prod.ext (Prod.ext e1 e3) (Prod.ext e2 (by rw [← k, ← k', e3]))
  · intro q hq
    obtain ⟨hq, hu, -⟩ := mem_filter.1 hq
    exact mem_image.2 ⟨q, mem_filter.2 ⟨hq, hu⟩, rfl⟩

end Marks

/-! ### Cauchy–Schwarz and Hölder over the parts of one partition -/

/-- `(w^k)^r = w^m` when `k r = m`, for `w ≥ 0`. -/
theorem pow_rpow_of_mul_eq {w r : ℝ} (hw : 0 ≤ w) {k m : ℕ} (h : (k : ℝ) * r = m) :
    (w ^ k) ^ r = w ^ m := by
  rw [← Real.rpow_natCast w k, ← Real.rpow_mul hw, h, Real.rpow_natCast]

/-- **Hölder over the parts of one partition**: if the motion counts `N_j` add up to at most
`A`, the part sizes `M_j` add up to at most `B` and are at most `Λ`, then the sum over the
parts of the four terms of the point-line bound is at most
`A^{1/2} Λ^{1/4} B^{1/2} + A^{2/3} B^{1/3} c + A + B`. -/
theorem holder_parts {κ : Type*} (Js : Finset κ) (N M : κ → ℝ) (hN : ∀ j ∈ Js, 0 ≤ N j)
    (hM : ∀ j ∈ Js, 0 ≤ M j) {A B Λ c : ℝ} (hA : ∑ j ∈ Js, N j ≤ A) (hB : ∑ j ∈ Js, M j ≤ B)
    (hΛ : ∀ j ∈ Js, M j ≤ Λ) (hΛ0 : 0 ≤ Λ) (hc : 0 ≤ c) :
    ∑ j ∈ Js, (N j ^ (1 / 2 : ℝ) * M j ^ (3 / 4 : ℝ) + N j ^ (2 / 3 : ℝ) * M j ^ (1 / 3 : ℝ) * c
        + N j + M j) ≤
      A ^ (1 / 2 : ℝ) * Λ ^ (1 / 4 : ℝ) * B ^ (1 / 2 : ℝ) +
        A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ) * c + A + B := by
  have hN0 : 0 ≤ ∑ j ∈ Js, N j := sum_nonneg hN
  have hM0 : 0 ≤ ∑ j ∈ Js, M j := sum_nonneg hM
  simp only [sum_add_distrib]
  -- the first term, by Cauchy–Schwarz
  have h1 : ∑ j ∈ Js, N j ^ (1 / 2 : ℝ) * M j ^ (3 / 4 : ℝ) ≤
      A ^ (1 / 2 : ℝ) * Λ ^ (1 / 4 : ℝ) * B ^ (1 / 2 : ℝ) := by
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Js hpq
      (f := fun j => N j ^ (1 / 2 : ℝ)) (g := fun j => M j ^ (3 / 4 : ℝ))
      (fun j hj => Real.rpow_nonneg (hN j hj) _) (fun j hj => Real.rpow_nonneg (hM j hj) _)
    have e1 : ∀ j ∈ Js, (N j ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = N j := fun j hj => by
      rw [← Real.rpow_mul (hN j hj)]; norm_num
    have e2 : ∀ j ∈ Js, (M j ^ (3 / 4 : ℝ)) ^ (2 : ℝ) ≤ Λ ^ (1 / 2 : ℝ) * M j := fun j hj => by
      rw [← Real.rpow_mul (hM j hj), show (3 / 4 : ℝ) * 2 = 1 / 2 + 1 by norm_num,
        Real.rpow_add' (hM j hj) (by norm_num), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hM j hj) (hΛ j hj) (by norm_num))
        (hM j hj)
    rw [sum_congr rfl e1] at hh
    refine hh.trans ?_
    rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, mul_assoc]
    have hS0 : 0 ≤ ∑ j ∈ Js, (M j ^ (3 / 4 : ℝ)) ^ (2 : ℝ) :=
      sum_nonneg fun j hj => Real.rpow_nonneg (Real.rpow_nonneg (hM j hj) _) _
    refine mul_le_mul (Real.rpow_le_rpow hN0 hA (by norm_num)) ?_ (Real.rpow_nonneg hS0 _)
      (Real.rpow_nonneg (hN0.trans hA) _)
    calc (∑ j ∈ Js, (M j ^ (3 / 4 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (Λ ^ (1 / 2 : ℝ) * B) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow hS0 ?_ (by norm_num)
          refine (sum_le_sum e2).trans ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hB (by positivity)
      _ = Λ ^ (1 / 4 : ℝ) * B ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (hM0.trans hB), ← Real.rpow_mul hΛ0]; norm_num
  -- the second term, by Hölder with exponents 3/2 and 3
  have h2 : ∑ j ∈ Js, N j ^ (2 / 3 : ℝ) * M j ^ (1 / 3 : ℝ) * c ≤
      A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ) * c := by
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Js hpq
      (f := fun j => N j ^ (2 / 3 : ℝ)) (g := fun j => M j ^ (1 / 3 : ℝ))
      (fun j hj => Real.rpow_nonneg (hN j hj) _) (fun j hj => Real.rpow_nonneg (hM j hj) _)
    have e1 : ∀ j ∈ Js, (N j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = N j := fun j hj => by
      rw [← Real.rpow_mul (hN j hj)]; norm_num
    have e2 : ∀ j ∈ Js, (M j ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = M j := fun j hj => by
      rw [← Real.rpow_mul (hM j hj)]; norm_num
    rw [sum_congr rfl e1, sum_congr rfl e2] at hh
    refine hh.trans ?_
    rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]
    exact mul_le_mul (Real.rpow_le_rpow hN0 hA (by norm_num))
      (Real.rpow_le_rpow hM0 hB (by norm_num)) (by positivity)
      (Real.rpow_nonneg (hN0.trans hA) _)
  linarith

/-- The arithmetic of one dyadic range: with `A = a n³/x²`, `Λ = λ n²` and `B = n²`, twice `x`
times the bound of `holder_parts` (with `c = n^{1/3}`) is
`2 n³ (a^{1/2} λ^{1/4} + a^{2/3} x^{−1/3} + a/x + x/n)`. -/
theorem level_algebra {a lam n x : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ lam) (hn : 0 < n) (hx : 0 < x) :
    2 * x * ((a * n ^ 3 / x ^ 2) ^ (1 / 2 : ℝ) * (lam * n ^ 2) ^ (1 / 4 : ℝ) *
        (n ^ 2) ^ (1 / 2 : ℝ) + (a * n ^ 3 / x ^ 2) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) *
        n ^ (1 / 3 : ℝ) + a * n ^ 3 / x ^ 2 + n ^ 2) =
      2 * n ^ 3 * (a ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) + a ^ (2 / 3 : ℝ) * x ^ (-(1 / 3) : ℝ) +
        a / x + x / n) := by
  have hn0 := hn.le
  have hx0 := hx.le
  have e1 : (a * n ^ 3 / x ^ 2) ^ (1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) * (n ^ 3) ^ (1 / 2 : ℝ) / x := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ha (by positivity),
      pow_rpow_of_mul_eq hx0 (m := 1) (by norm_num), pow_one]
  have e2 : (lam * n ^ 2) ^ (1 / 4 : ℝ) = lam ^ (1 / 4 : ℝ) * (n ^ 2) ^ (1 / 4 : ℝ) :=
    Real.mul_rpow hl (by positivity)
  have e3 : (n ^ 3) ^ (1 / 2 : ℝ) * (n ^ 2) ^ (1 / 4 : ℝ) * (n ^ 2) ^ (1 / 2 : ℝ) = n ^ 3 := by
    rw [← Real.rpow_natCast n 3, ← Real.rpow_natCast n 2, ← Real.rpow_mul hn0,
      ← Real.rpow_mul hn0, ← Real.rpow_mul hn0, ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
  have e4 : (a * n ^ 3 / x ^ 2) ^ (2 / 3 : ℝ) =
      a ^ (2 / 3 : ℝ) * n ^ 2 / (x * x ^ (1 / 3 : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ha (by positivity),
      pow_rpow_of_mul_eq hn0 (m := 2) (by norm_num), ← Real.rpow_natCast x 2,
      ← Real.rpow_mul hx0, show ((2 : ℕ) : ℝ) * (2 / 3) = 1 + 1 / 3 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  have e5 : (n ^ 2) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) = n := by
    rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn0, ← Real.rpow_add hn]
    norm_num
  have e6 : x ^ (-(1 / 3) : ℝ) = (x ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hx0 _
  have hx3 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [e1, e2, e4, e6]
  calc 2 * x * (a ^ (1 / 2 : ℝ) * (n ^ 3) ^ (1 / 2 : ℝ) / x * (lam ^ (1 / 4 : ℝ) *
        (n ^ 2) ^ (1 / 4 : ℝ)) * (n ^ 2) ^ (1 / 2 : ℝ) + a ^ (2 / 3 : ℝ) * n ^ 2 /
        (x * x ^ (1 / 3 : ℝ)) * (n ^ 2) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + a * n ^ 3 / x ^ 2 +
        n ^ 2)
      = 2 * a ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * ((n ^ 3) ^ (1 / 2 : ℝ) *
          (n ^ 2) ^ (1 / 4 : ℝ) * (n ^ 2) ^ (1 / 2 : ℝ)) + 2 * a ^ (2 / 3 : ℝ) * n ^ 2 *
          ((n ^ 2) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ)) / x ^ (1 / 3 : ℝ) + 2 * a * n ^ 3 / x +
          2 * x * n ^ 2 := by
        field_simp
    _ = _ := by
        rw [e3, e5]
        field_simp

/-! ### Estimate (2.7): one dyadic range of `k_g` -/

section Levels

variable {ι : Type} {I : Finset ι} {lab : ι → ℂ × ℂ → Option ℤ} {mk : ℂ × ℂ → ι → Finset ℤ}
  {Q : Finset ℂ}

/-- **Estimate (2.7) for one dyadic range.** Over motions `g` that are not translations, with
`2^s ≤ k_g < 2^{s+1}`, the marked matches times `k_g` add up to at most
`C_I |I| · 2n³ ((J₂C)^{1/2} λ^{1/4} + (J₂C)^{2/3} 2^{−s/3} + J₂C/2^s + 2^s/n)`, where `C_I` is
the constant of the point-line bound and `C` that of the bound of Guth and Katz. -/
theorem level_bound {CI CG lam : ℝ} {J₂ s : ℕ} (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail Q CG) (hCG : 0 ≤ CG) (hl : 0 ≤ lam)
    (hpart : ∀ i ∈ I, ∀ j : ℤ, (#(partOf lab Q i j) : ℝ) ≤ lam * #Q ^ 2)
    (hmk : ∀ g, ∀ i ∈ I, #(mk g i) ≤ J₂) (hs : 1 ≤ s) (hQ : 0 < #Q) (Gs : Finset (ℂ × ℂ))
    (hG : ∀ g ∈ Gs, ‖g.1‖ = 1 ∧ g.1 ≠ 1 ∧ (2 : ℝ) ^ s ≤ #(matchSet Q g.1 g.2) ∧
      (#(matchSet Q g.1 g.2) : ℝ) < 2 ^ (s + 1)) :
    ∑ g ∈ Gs, (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      CI * #I * (2 * (#Q : ℝ) ^ 3 * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) +
        ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
        (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / #Q)) := by
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = #Q := ⟨_, rfl⟩
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 2 ^ s := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = J₂ * CG := ⟨_, rfl⟩
  rw [← hn_def, ← hx_def, ← ha_def]
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hQ
  have hx : 0 < x := by rw [hx_def]; positivity
  have hx2 : (2 : ℝ) ≤ x := by
    rw [hx_def]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have ha : 0 ≤ a := by rw [ha_def]; positivity
  -- the motion counts
  have hGs : (#Gs : ℝ) ≤ CG * n ^ 3 / x ^ 2 := by
    rw [hn_def]
    exact hGK Gs x hx2 fun g hg => ⟨(hG g hg).1, by rw [hx_def]; exact (hG g hg).2.2.1⟩
  -- each incidence allows fewer than `2x` second matches
  have step1 : ∑ g ∈ Gs, (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      2 * x * ∑ g ∈ Gs, (#(markedMatches I lab mk Q g) : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    have hk := (hG g hg).2.2.2
    rw [pow_succ, ← hx_def] at hk
    rw [mul_comm (2 * x)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  -- the marked matches, part by part
  let F : ℂ × ℂ → ι → ℤ → ℝ := fun g i j =>
    #((partOf lab Q i j).filter fun m => g.1 * m.1 + g.2 = m.2)
  have step2 : ∑ g ∈ Gs, (#(markedMatches I lab mk Q g) : ℝ) ≤
      ∑ i ∈ I, ∑ j ∈ Gs.biUnion (fun g => mk g i),
        ∑ g ∈ Gs.filter (fun g => j ∈ mk g i), F g i j := by
    calc ∑ g ∈ Gs, (#(markedMatches I lab mk Q g) : ℝ)
        ≤ ∑ g ∈ Gs, ∑ i ∈ I, ∑ j ∈ mk g i, F g i j :=
          sum_le_sum fun g _ => card_markedMatches_le_sum g
      _ = ∑ i ∈ I, ∑ g ∈ Gs, ∑ j ∈ mk g i, F g i j := sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => sum_comm' fun g j => ?_
          constructor
          · rintro ⟨hg, hj⟩
            exact ⟨mem_filter.2 ⟨hg, hj⟩, mem_biUnion.2 ⟨g, hg, hj⟩⟩
          · rintro ⟨hg, -⟩
            exact mem_filter.1 hg
  -- one partition: the point-line bound on every part, then Hölder
  have step3 : ∀ i ∈ I, ∑ j ∈ Gs.biUnion (fun g => mk g i),
      ∑ g ∈ Gs.filter (fun g => j ∈ mk g i), F g i j ≤
      CI * ((a * n ^ 3 / x ^ 2) ^ (1 / 2 : ℝ) * (lam * n ^ 2) ^ (1 / 4 : ℝ) *
        (n ^ 2) ^ (1 / 2 : ℝ) + (a * n ^ 3 / x ^ 2) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) *
        n ^ (1 / 3 : ℝ) + a * n ^ 3 / x ^ 2 + n ^ 2) := by
    intro i hi
    let N : ℤ → ℝ := fun j => #(Gs.filter fun g => j ∈ mk g i)
    let M : ℤ → ℝ := fun j => #(partOf lab Q i j)
    have hPLj : ∀ j ∈ Gs.biUnion (fun g => mk g i),
        ∑ g ∈ Gs.filter (fun g => j ∈ mk g i), F g i j ≤
        CI * (N j ^ (1 / 2 : ℝ) * M j ^ (3 / 4 : ℝ) +
          N j ^ (2 / 3 : ℝ) * M j ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + N j + M j) := by
      intro j _
      have h := hPL Q (Gs.filter fun g => j ∈ mk g i) (partOf lab Q i j)
        (fun g hg => ⟨(hG g (mem_filter.1 hg).1).1, (hG g (mem_filter.1 hg).1).2.1⟩)
        (filter_subset _ _)
      rw [← hn_def] at h
      exact h
    refine (sum_le_sum hPLj).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCI
    refine holder_parts _ N M (fun j _ => Nat.cast_nonneg _) (fun j _ => Nat.cast_nonneg _)
      ?_ ?_ (fun j _ => by rw [hn_def]; exact hpart i hi j) (by positivity) (by positivity)
    · -- the motions marking the parts: at most `J₂ |G_s|`
      have hc : ∑ g ∈ Gs, ∑ j ∈ mk g i, (1 : ℝ) =
          ∑ j ∈ Gs.biUnion (fun g => mk g i), ∑ g ∈ Gs.filter (fun g => j ∈ mk g i), (1 : ℝ) := by
        refine sum_comm' fun g j => ?_
        constructor
        · rintro ⟨hg, hj⟩
          exact ⟨mem_filter.2 ⟨hg, hj⟩, mem_biUnion.2 ⟨g, hg, hj⟩⟩
        · rintro ⟨hg, -⟩
          exact mem_filter.1 hg
      simp only [sum_const, nsmul_eq_mul, mul_one] at hc
      change ∑ j ∈ Gs.biUnion (fun g => mk g i), (#(Gs.filter fun g => j ∈ mk g i) : ℝ) ≤ _
      rw [← hc]
      calc ∑ g ∈ Gs, (#(mk g i) : ℝ) ≤ ∑ g ∈ Gs, (J₂ : ℝ) :=
            sum_le_sum fun g _ => by exact_mod_cast hmk g i hi
        _ = #Gs * J₂ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ CG * n ^ 3 / x ^ 2 * J₂ := mul_le_mul_of_nonneg_right hGs (Nat.cast_nonneg _)
        _ = a * n ^ 3 / x ^ 2 := by rw [ha_def]; ring
    · -- the parts of one partition: at most `n²` points together
      have h := sum_card_partOf_le (lab := lab) (Q := Q) i (Gs.biUnion fun g => mk g i)
      change ∑ j ∈ Gs.biUnion (fun g => mk g i), (#(partOf lab Q i j) : ℝ) ≤ n ^ 2
      rw [hn_def]
      exact_mod_cast h
  calc ∑ g ∈ Gs, (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2)
      ≤ 2 * x * ∑ i ∈ I, ∑ j ∈ Gs.biUnion (fun g => mk g i),
          ∑ g ∈ Gs.filter (fun g => j ∈ mk g i), F g i j :=
        step1.trans (mul_le_mul_of_nonneg_left step2 (by positivity))
    _ ≤ 2 * x * ∑ i ∈ I, CI * ((a * n ^ 3 / x ^ 2) ^ (1 / 2 : ℝ) * (lam * n ^ 2) ^ (1 / 4 : ℝ) *
          (n ^ 2) ^ (1 / 2 : ℝ) + (a * n ^ 3 / x ^ 2) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) *
          n ^ (1 / 3 : ℝ) + a * n ^ 3 / x ^ 2 + n ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum step3) (by positivity)
    _ = CI * #I * (2 * x * ((a * n ^ 3 / x ^ 2) ^ (1 / 2 : ℝ) * (lam * n ^ 2) ^ (1 / 4 : ℝ) *
          (n ^ 2) ^ (1 / 2 : ℝ) + (a * n ^ 3 / x ^ 2) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) *
          n ^ (1 / 3 : ℝ) + a * n ^ 3 / x ^ 2 + n ^ 2)) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ = _ := by rw [level_algebra ha hl hn hx]

end Levels

/-! ### The cutoffs `J⁶` and `n/J²`, and the sums over the dyadic ranges -/

section Cutoffs

/-- `J < 2^m ≤ 2J` for `m = ⌊log₂ J⌋ + 1`. -/
theorem cutoff_pow (J : ℕ) (hJ : 1 ≤ J) :
    (J : ℝ) < 2 ^ (Nat.log 2 J + 1) ∧ (2 : ℝ) ^ (Nat.log 2 J + 1) ≤ 2 * J := by
  constructor
  · exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) J
  · have h := Nat.pow_log_le_self 2 (show J ≠ 0 by omega)
    rw [pow_succ, mul_comm]
    have : ((2 ^ Nat.log 2 J : ℕ) : ℝ) ≤ J := by exact_mod_cast h
    push_cast at this
    linarith

/-- The sum of `2^{−s/3}` over `s ≥ 6m` is at most `5/J²` when `J < 2^m`. -/
theorem sum_cube_root_le {m t : ℕ} {J : ℝ} (hJ : 0 < J) (hm : J < 2 ^ m) :
    ∑ s ∈ Ico (6 * m) t, ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) ≤ 5 / J ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hs : ∀ s : ℕ, ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) = r ^ s := fun s => by
    rw [hr, ← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have hr3 : r ^ 3 = 1 / 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hr6 : r ^ 6 = 1 / 4 := by
    rw [show 6 = 3 * 2 by rfl, pow_mul, hr3]; norm_num
  have hr45 : r ≤ 4 / 5 := by
    rcases le_or_gt r (4 / 5) with h | h
    · exact h
    · have : (4 / 5 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      rw [hr3] at this
      norm_num at this
  simp only [hs]
  refine (geom_sum_Ico_le_of_lt_one hr0.le (by linarith)).trans ?_
  rw [pow_mul, hr6, div_le_div_iff₀ (by linarith) (by positivity)]
  have h4 : J ^ 2 < (2 ^ m) ^ 2 := pow_lt_pow_left₀ hm hJ.le (by norm_num)
  have h4' : (1 / 4 : ℝ) ^ m * (2 ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
  have hq : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
  nlinarith

/-- The sum of `2^{−s}` over `s ≥ 6m` is at most `2/J⁶` when `J < 2^m`. -/
theorem sum_inv_pow_le {m t : ℕ} {J : ℝ} (hJ : 0 < J) (hm : J < 2 ^ m) :
    ∑ s ∈ Ico (6 * m) t, (1 : ℝ) / 2 ^ s ≤ 2 / J ^ 6 := by
  have hs : ∀ s : ℕ, (1 : ℝ) / 2 ^ s = (1 / 2) ^ s := fun s => by rw [one_div_pow]
  simp only [hs]
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h6 : J ^ 6 < (2 ^ m) ^ 6 := pow_lt_pow_left₀ hm hJ.le (by norm_num)
  have h6' : (1 / 2 : ℝ) ^ (6 * m) * (2 ^ m) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm m 6, ← mul_pow]; norm_num
  have hq : 0 ≤ (1 / 2 : ℝ) ^ (6 * m) := by positivity
  nlinarith

/-- The upper cutoff: for `t = ⌊log₂ ⌊n/J²⌋⌋`, the sum of `2^s` over `s < t` is at most `n/J²`,
and `n < 2^{t+1} J²`. -/
theorem upper_cutoff (n J s₀ : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ico s₀ (Nat.log 2 (n / J ^ 2)), (2 : ℝ) ^ s ≤ n / J ^ 2 ∧
      (n : ℝ) < 2 ^ (Nat.log 2 (n / J ^ 2) + 1) * J ^ 2 := by
  have hJ2 : 0 < J ^ 2 := by positivity
  constructor
  · rcases Nat.eq_zero_or_pos (n / J ^ 2) with h0 | hpos
    · rw [h0, Nat.log_zero_right, Ico_eq_empty_of_le (Nat.zero_le _), sum_empty]
      positivity
    · calc ∑ s ∈ Ico s₀ (Nat.log 2 (n / J ^ 2)), (2 : ℝ) ^ s
          ≤ ∑ s ∈ range (Nat.log 2 (n / J ^ 2)), (2 : ℝ) ^ s :=
            sum_le_sum_of_subset_of_nonneg (fun s hs => mem_range.2 (mem_Ico.1 hs).2)
              (fun s _ _ => by positivity)
        _ ≤ 2 ^ Nat.log 2 (n / J ^ 2) := by
            rw [geom_sum_eq (by norm_num)]; norm_num
        _ ≤ ((n / J ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
        _ ≤ (n : ℝ) / J ^ 2 := by exact_mod_cast Nat.cast_div_le
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / J ^ 2)
    have h2 := Nat.lt_div_mul_add (a := n) hJ2
    have h3 : n < 2 ^ (Nat.log 2 (n / J ^ 2) + 1) * J ^ 2 := by
      calc n < n / J ^ 2 * J ^ 2 + J ^ 2 := h2
        _ = (n / J ^ 2 + 1) * J ^ 2 := by ring
        _ ≤ 2 ^ (Nat.log 2 (n / J ^ 2)).succ * J ^ 2 := Nat.mul_le_mul_right _ h1
    exact_mod_cast h3

/-- The number of dyadic ranges below `n`: `⌊log₂ ⌊n/J²⌋⌋ ≤ 2 log(2n)`. -/
theorem log_cutoff_le (n J : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 (n / J ^ 2) : ℝ) ≤ 2 * Real.log (2 * n) := by
  have h1 : Nat.log 2 (n / J ^ 2) ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self _ _)
  have h2 := Real.natLog_le_logb n 2
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h3 : Real.logb 2 n ≤ 2 * Real.log n := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : Real.log n ≤ Real.log (2 * n) :=
    Real.log_le_log (by linarith) (by linarith)
  calc (Nat.log 2 (n / J ^ 2) : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
    _ ≤ Real.logb 2 n := by exact_mod_cast h2
    _ ≤ 2 * Real.log n := h3
    _ ≤ 2 * Real.log (2 * n) := by linarith

end Cutoffs

/-! ### The proof of (2.6) -/

section Estimate

/-- The constants at the end of the proof of (2.6). -/
theorem final_arith {CI CG L2 Z W : ℝ} (hCI : 1 ≤ CI) (hCG : 0 ≤ CG) (hL2 : 1 / 2 ≤ L2)
    (hZ : 0 ≤ Z) (hW : W ≤ CG + 1) :
    1 + CG * (4 + 36 * L2) + CG * (4 + 12 * L2) + CI * (2 * (2 * W * Z + (5 * (1 + CG) +
      2 * CG + 1))) ≤ 100 * CI * (CG + 1) * (L2 + Z) := by
  have h1 : 0 ≤ (CI - 1) * CG := mul_nonneg (by linarith) hCG
  have h2 : 0 ≤ (L2 - 1 / 2) * CG := mul_nonneg (by linarith) hCG
  have h3 : 0 ≤ (L2 - 1 / 2) * CI := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (L2 - 1 / 2) * (CI * CG) := mul_nonneg (by linarith) (by nlinarith)
  have h5 : 0 ≤ (CG + 1 - W) * (CI * Z) := mul_nonneg (by linarith) (by nlinarith)
  have h6 : 0 ≤ CI * CG * Z := by positivity
  have h7 : 0 ≤ CI * Z := by positivity
  have h8 : 0 ≤ (CI - 1) * (CG * L2) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- **Estimate (2.6) of Section 2.3 from the point-line bound of Section 2.1 and the bound (2.1)
of Guth and Katz**, with the constant `100 C_I (C + 1)`. -/
theorem markedPartsWith_of_bounds {CI CG : ℝ} (hCI : 1 ≤ CI) (hPL : PointLineBound CI)
    (hCG : 0 ≤ CG) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG) :
    MarkedPartsWith (100 * CI * (CG + 1)) := by
  intro Q ι I lab mk J₂ lam hlam hpart hmk
  rcases Nat.lt_or_ge #Q 1 with hQ | hQ
  · have hQ0 : Q = ∅ := card_eq_zero.1 (by omega)
    subst hQ0
    have : comparisons (∅ : Finset ℂ) = ∅ := by simp [comparisons]
    simp [this]
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = max 1 (max #I J₂) := ⟨_, rfl⟩
  rw [← hJ_def]
  have hJ1 : 1 ≤ J := by rw [hJ_def]; exact le_max_left _ _
  have hIJ : #I ≤ J := by rw [hJ_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hJ2J : J₂ ≤ J := by rw [hJ_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = #Q := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn_def]; exact_mod_cast hQ
  have hn0 : 0 < n := by linarith
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJ0 : (0 : ℝ) < J := by linarith
  -- the comparisons: translations, and the rest counted by motions
  obtain ⟨G, hG_def⟩ : ∃ G : Finset (ℂ × ℂ),
      G = ((comparisons Q).filter fun q => (motionOf q).1 ≠ 1).image motionOf := ⟨_, rfl⟩
  have hsplit : (#((comparisons Q).filter fun q => ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i,
      lab i (q.1.1, q.2.1) = some j) : ℝ) ≤
      n ^ 3 + ∑ g ∈ G, (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) := by
    have hsub : ((comparisons Q).filter fun q => ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i,
        lab i (q.1.1, q.2.1) = some j) ⊆
        (comparisons Q).filter (fun q => (motionOf q).1 = 1) ∪
        (comparisons Q).filter (fun q => (motionOf q).1 ≠ 1 ∧ ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i,
          lab i (q.1.1, q.2.1) = some j) := by
      intro q hq
      obtain ⟨hq, hm⟩ := mem_filter.1 hq
      by_cases hu : (motionOf q).1 = 1
      · exact mem_union_left _ (mem_filter.2 ⟨hq, hu⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hq, hu, hm⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_translations_le (Q := Q)
    have h3 := card_marked_le_sum (Q := Q) (I := I) (lab := lab) (mk := mk)
    rw [← hG_def] at h3
    calc _ ≤ (#((comparisons Q).filter fun q => (motionOf q).1 = 1) : ℝ) +
          #((comparisons Q).filter fun q => (motionOf q).1 ≠ 1 ∧ ∃ i ∈ I,
            ∃ j ∈ mk (motionOf q) i, lab i (q.1.1, q.2.1) = some j) := by exact_mod_cast h1
      _ ≤ _ := add_le_add (by rw [hn_def]; exact_mod_cast h2) h3
  have hGp : ∀ g ∈ G, ‖g.1‖ = 1 ∧ g.1 ≠ 1 ∧ 2 ≤ #(matchSet Q g.1 g.2) ∧
      #(matchSet Q g.1 g.2) ≤ #Q := by
    intro g hg
    rw [hG_def] at hg
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨hq, hu⟩ := mem_filter.1 hq
    exact ⟨norm_motionOf hq, hu, two_le_card_matchSet hq, card_matchSet_le _ _⟩
  -- the cutoffs `J⁶ < 2^{s₀}` and `n/J²`
  obtain ⟨hm1, hm2⟩ := cutoff_pow J hJ1
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.log 2 J + 1 := ⟨_, rfl⟩
  rw [← hm_def] at hm1 hm2
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = Nat.log 2 (#Q / J ^ 2) := ⟨_, rfl⟩
  obtain ⟨hS1, hnt⟩ := upper_cutoff #Q J (6 * m) hJ1
  rw [← ht_def, ← hn_def] at hS1 hnt
  have hL2 : 1 / 2 ≤ Real.log (2 * J) := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log (2 * J) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  -- `F g = |marked matches of g| k_g ≤ k_g²`
  have hF : ∀ g, (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      (#(matchSet Q g.1 g.2) : ℝ) ^ 2 := fun g => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_markedMatches_le g)
      (Nat.cast_nonneg _)
  have htail : ∀ S ⊆ G, ∀ r : ℝ, 2 ≤ r → (∀ g ∈ S, r ≤ (#(matchSet Q g.1 g.2) : ℝ)) →
      (#S : ℝ) ≤ CG * n ^ 3 / r ^ 2 := fun S hS r hr hSr => by
    rw [hn_def]
    exact hGK Q S r hr fun g hg => ⟨(hGp g (hS hg)).1, hSr g hg⟩
  -- the three ranges of `k_g`
  rw [← sum_filter_add_sum_filter_not G (fun g => #(matchSet Q g.1 g.2) < 2 ^ (6 * m)),
    ← sum_filter_add_sum_filter_not (G.filter fun g => ¬ #(matchSet Q g.1 g.2) < 2 ^ (6 * m))
      (fun g => 2 ^ t ≤ #(matchSet Q g.1 g.2))] at hsplit
  -- small counts: `k_g < 2^{s₀}`
  have hbot : ∑ g ∈ G.filter (fun g => #(matchSet Q g.1 g.2) < 2 ^ (6 * m)),
      (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      CG * n ^ 3 * (4 + 36 * Real.log (2 * J)) := by
    refine (sum_le_sum fun g _ => hF g).trans ?_
    have h := sum_sq_le_of_tail (fun g : ℂ × ℂ => (#(matchSet Q g.1 g.2) : ℝ))
      (l := 2) (n := (2 : ℝ) ^ (6 * m)) (M := CG * n ^ 3) (by norm_num) (by positivity)
      (G.filter fun g => #(matchSet Q g.1 g.2) < 2 ^ (6 * m))
      (fun S hS r hr hSr => htail S (hS.trans (filter_subset _ _)) r hr hSr)
      (fun g hg => by
        obtain ⟨hg, hlt⟩ := mem_filter.1 hg
        refine ⟨by exact_mod_cast (hGp g hg).2.2.1, ?_⟩
        exact_mod_cast hlt.le)
      (by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (6 * m) := pow_le_pow_right₀ (by norm_num) (by omega))
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hlog : Real.log ((2 : ℝ) ^ (6 * m) / 2) ≤ 6 * Real.log (2 * J) := by
      have h2pos : (0 : ℝ) < 2 ^ (6 * m) := by positivity
      calc Real.log ((2 : ℝ) ^ (6 * m) / 2) ≤ Real.log ((2 : ℝ) ^ (6 * m)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = 6 * Real.log ((2 : ℝ) ^ m) := by rw [pow_mul', Real.log_pow]; push_cast; ring
        _ ≤ 6 * Real.log (2 * J) := by
            gcongr
    linarith
  -- large counts: `k_g ≥ 2^t`
  have htop : ∑ g ∈ (G.filter fun g => ¬ #(matchSet Q g.1 g.2) < 2 ^ (6 * m)).filter
      (fun g => 2 ^ t ≤ #(matchSet Q g.1 g.2)),
      (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      CG * n ^ 3 * (4 + 12 * Real.log (2 * J)) := by
    refine (sum_le_sum fun g _ => hF g).trans ?_
    set T := (G.filter fun g => ¬ #(matchSet Q g.1 g.2) < 2 ^ (6 * m)).filter
      (fun g => 2 ^ t ≤ #(matchSet Q g.1 g.2)) with hT
    have hTG : T ⊆ G := (filter_subset _ _).trans (filter_subset _ _)
    have hTk : ∀ g ∈ T, (2 : ℝ) ^ t ≤ #(matchSet Q g.1 g.2) := fun g hg => by
      exact_mod_cast (mem_filter.1 hg).2
    rcases T.eq_empty_or_nonempty with hT0 | ⟨g₀, hg₀⟩
    · rw [hT0, sum_empty]
      have : 0 ≤ Real.log (2 * J) := by linarith
      positivity
    have hl2 : (2 : ℝ) ≤ max 2 (2 ^ t) := le_max_left _ _
    have hln : max 2 ((2 : ℝ) ^ t) ≤ n := by
      rw [hn_def]
      refine max_le ?_ ((hTk g₀ hg₀).trans ?_)
      · exact (show (2 : ℝ) ≤ #(matchSet Q g₀.1 g₀.2) by
          exact_mod_cast (hGp g₀ (hTG hg₀)).2.2.1).trans (by
            exact_mod_cast (hGp g₀ (hTG hg₀)).2.2.2)
      · exact_mod_cast (hGp g₀ (hTG hg₀)).2.2.2
    have h := sum_sq_le_of_tail (fun g : ℂ × ℂ => (#(matchSet Q g.1 g.2) : ℝ))
      (l := max 2 ((2 : ℝ) ^ t)) (n := n) (M := CG * n ^ 3) (by positivity) (by positivity) T
      (fun S hS r hr hSr => htail S (hS.trans hTG) r (hl2.trans hr) hSr)
      (fun g hg => ⟨max_le (by exact_mod_cast (hGp g (hTG hg)).2.2.1) (hTk g hg), by
        rw [hn_def]; exact_mod_cast (hGp g (hTG hg)).2.2.2⟩) hln
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpos : 0 < n / max 2 ((2 : ℝ) ^ t) := by positivity
    have hlog : Real.log (n / max 2 ((2 : ℝ) ^ t)) ≤ 2 * Real.log (2 * J) := by
      have hb : n / max 2 ((2 : ℝ) ^ t) ≤ (2 * J) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : n < 2 ^ (t + 1) * J ^ 2 := hnt
        have h2t : (2 : ℝ) ^ t ≤ max 2 (2 ^ t) := le_max_right _ _
        rw [pow_succ] at this
        nlinarith [show (0 : ℝ) ≤ J ^ 2 by positivity]
      calc Real.log (n / max 2 ((2 : ℝ) ^ t)) ≤ Real.log ((2 * J) ^ 2) :=
            Real.log_le_log hpos hb
        _ = 2 * Real.log (2 * J) := by rw [Real.log_pow]; push_cast; ring
    linarith
  -- the middle counts: `2^{s₀} ≤ k_g < 2^t`, dyadic range by dyadic range
  have hmid : ∑ g ∈ (G.filter fun g => ¬ #(matchSet Q g.1 g.2) < 2 ^ (6 * m)).filter
      (fun g => ¬ 2 ^ t ≤ #(matchSet Q g.1 g.2)),
      (#(markedMatches I lab mk Q g) : ℝ) * #(matchSet Q g.1 g.2) ≤
      ∑ s ∈ Ico (6 * m) t, CI * #I * (2 * n ^ 3 * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ) + ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
        (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / n)) := by
    set Mid := (G.filter fun g => ¬ #(matchSet Q g.1 g.2) < 2 ^ (6 * m)).filter
      (fun g => ¬ 2 ^ t ≤ #(matchSet Q g.1 g.2)) with hMid
    have hMG : Mid ⊆ G := (filter_subset _ _).trans (filter_subset _ _)
    have hmaps : ∀ g ∈ Mid, Nat.log 2 #(matchSet Q g.1 g.2) ∈ Ico (6 * m) t := by
      intro g hg
      obtain ⟨hg', hlt⟩ := mem_filter.1 hg
      obtain ⟨-, hge⟩ := mem_filter.1 hg'
      have hk0 : #(matchSet Q g.1 g.2) ≠ 0 := by have := (hGp g (hMG hg)).2.2.1; omega
      exact mem_Ico.2 ⟨Nat.le_log_of_pow_le (by norm_num) (not_lt.1 hge),
        Nat.log_lt_of_lt_pow hk0 (not_le.1 hlt)⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun s hs => ?_
    have hs1 : 1 ≤ s := by have := (mem_Ico.1 hs).1; omega
    rw [hn_def]
    refine level_bound hPL (by linarith) (hGK Q) hCG hlam hpart hmk hs1 (by omega) _ ?_
    intro g hg
    obtain ⟨hgM, hgs⟩ := mem_filter.1 hg
    have hk0 : #(matchSet Q g.1 g.2) ≠ 0 := by have := (hGp g (hMG hgM)).2.2.1; omega
    refine ⟨(hGp g (hMG hgM)).1, (hGp g (hMG hgM)).2.1, ?_, ?_⟩
    · have := Nat.pow_log_le_self 2 hk0
      rw [hgs] at this
      exact_mod_cast this
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) #(matchSet Q g.1 g.2)
      rw [hgs] at this
      exact_mod_cast this
  -- the sums over the dyadic ranges
  have hsum : ∑ s ∈ Ico (6 * m) t, CI * #I * (2 * n ^ 3 * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ) + ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
        (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / n)) ≤
      n ^ 3 * (CI * (2 * (2 * CG ^ (1 / 2 : ℝ) * ((J : ℝ) ^ (3 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) *
        Real.log (2 * n)) + (5 * (1 + CG) + 2 * CG + 1)))) := by
    have ha0 : 0 ≤ (J₂ : ℝ) * CG := by positivity
    have hlogn : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    have hc0 : 0 ≤ ((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) := by positivity
    -- the four sums over the dyadic ranges
    have hX : ∑ s ∈ Ico (6 * m) t, (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) +
        ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
        (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / n) ≤
        2 * Real.log (2 * n) * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ)) +
        ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * (5 / J ^ 2) + (J₂ : ℝ) * CG * (2 / J ^ 6) +
        1 / J ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
      have e1 : ∑ s ∈ Ico (6 * m) t, ((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) ≤
          2 * Real.log (2 * n) * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ)) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hc0
        have := log_cutoff_le #Q J hQ
        rw [← ht_def, ← hn_def] at this
        calc ((t - 6 * m : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
          _ ≤ _ := this
      have e2 : ∑ s ∈ Ico (6 * m) t, ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) *
          ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) ≤ ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * (5 / J ^ 2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_cube_root_le hJ0 hm1) (by positivity)
      have e3 : ∑ s ∈ Ico (6 * m) t, (J₂ : ℝ) * CG / 2 ^ s ≤ (J₂ : ℝ) * CG * (2 / J ^ 6) := by
        simp only [div_eq_mul_one_div ((J₂ : ℝ) * CG)]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_pow_le hJ0 hm1) ha0
      have e4 : ∑ s ∈ Ico (6 * m) t, (2 : ℝ) ^ s / n ≤ 1 / J ^ 2 := by
        rw [← sum_div, div_le_iff₀ hn0]
        calc _ ≤ n / J ^ 2 := hS1
          _ = 1 / J ^ 2 * n := by ring
      linarith
    -- the factor `|I| ≤ J`
    have hIr : (#I : ℝ) ≤ J := by exact_mod_cast hIJ
    have hJ2r : (J₂ : ℝ) ≤ J := by exact_mod_cast hJ2J
    have hI0 : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
    have f1 : (#I : ℝ) * (2 * Real.log (2 * n) * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ))) ≤ 2 * CG ^ (1 / 2 : ℝ) * ((J : ℝ) ^ (3 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ) * Real.log (2 * n)) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hCG]
      have hJ32 : (J : ℝ) ^ (3 / 2 : ℝ) = J * J ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
      have hsq : (J₂ : ℝ) ^ (1 / 2 : ℝ) ≤ J ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hJ2r (by norm_num)
      have hIJ' : (#I : ℝ) * (J₂ : ℝ) ^ (1 / 2 : ℝ) ≤ J ^ (3 / 2 : ℝ) := by
        rw [hJ32]; exact mul_le_mul hIr hsq (by positivity) (by positivity)
      have hp : 0 ≤ CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * Real.log (2 * n) := by positivity
      calc _ = 2 * ((#I : ℝ) * (J₂ : ℝ) ^ (1 / 2 : ℝ)) *
            (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * Real.log (2 * n)) := by ring
        _ ≤ 2 * J ^ (3 / 2 : ℝ) * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * Real.log (2 * n)) :=
            mul_le_mul_of_nonneg_right (by linarith) hp
        _ = _ := by ring
    have f2 : (#I : ℝ) * (((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * (5 / J ^ 2)) ≤ 5 * (1 + CG) := by
      have hA23 : ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) ≤ J * (1 + CG) := by
        have h1 : ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) ≤ 1 + (J₂ : ℝ) * CG := by
          rcases le_or_gt ((J₂ : ℝ) * CG) 1 with h | h
          · have := Real.rpow_le_one ha0 h (by norm_num : (0 : ℝ) ≤ 2 / 3); linarith
          · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (2 / 3 : ℝ) ≤ 1)
            rw [Real.rpow_one] at this; linarith
        have h2 : (J₂ : ℝ) * CG ≤ J * CG := mul_le_mul_of_nonneg_right hJ2r hCG
        nlinarith
      calc (#I : ℝ) * (((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * (5 / J ^ 2))
          = (#I : ℝ) * ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * (5 / J ^ 2) := by ring
        _ ≤ J * (J * (1 + CG)) * (5 / J ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hIr hA23 (by positivity) (by positivity))
              (by positivity)
        _ = 5 * (1 + CG) := by field_simp
    have f3 : (#I : ℝ) * ((J₂ : ℝ) * CG * (2 / J ^ 6)) ≤ 2 * CG := by
      have h2 : (J₂ : ℝ) * CG ≤ J * CG := mul_le_mul_of_nonneg_right hJ2r hCG
      calc (#I : ℝ) * ((J₂ : ℝ) * CG * (2 / J ^ 6))
          = (#I : ℝ) * ((J₂ : ℝ) * CG) * (2 / J ^ 6) := by ring
        _ ≤ J * (J * CG) * (2 / J ^ 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hIr h2 ha0 (by positivity)) (by positivity)
        _ = 2 * CG / J ^ 4 := by field_simp
        _ ≤ 2 * CG := div_le_self (by positivity) (one_le_pow₀ hJr)
    have f4 : (#I : ℝ) * (1 / J ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have hsumI : (#I : ℝ) * (2 * Real.log (2 * n) * (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
        lam ^ (1 / 4 : ℝ)) + ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * (5 / J ^ 2) +
        (J₂ : ℝ) * CG * (2 / J ^ 6) + 1 / J ^ 2) ≤
        2 * CG ^ (1 / 2 : ℝ) * ((J : ℝ) ^ (3 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * Real.log (2 * n)) +
        (5 * (1 + CG) + 2 * CG + 1) := by
      have := mul_le_mul_of_nonneg_left hX hI0
      nlinarith
    rw [← mul_sum, ← mul_sum]
    calc CI * #I * (2 * n ^ 3 * ∑ s ∈ Ico (6 * m) t, (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
          lam ^ (1 / 4 : ℝ) + ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
          (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / n))
        = n ^ 3 * (CI * (2 * ((#I : ℝ) * ∑ s ∈ Ico (6 * m) t, (((J₂ : ℝ) * CG) ^ (1 / 2 : ℝ) *
          lam ^ (1 / 4 : ℝ) + ((J₂ : ℝ) * CG) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 / 3) : ℝ) +
          (J₂ : ℝ) * CG / 2 ^ s + 2 ^ s / n)))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by linarith)) (by positivity)
        have := mul_le_mul_of_nonneg_left hX hI0
        linarith
  have hZ : 0 ≤ (J : ℝ) ^ (3 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * Real.log (2 * n) := by
    have : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    positivity
  have hW : CG ^ (1 / 2 : ℝ) ≤ CG + 1 := by
    rcases le_or_gt CG 1 with h | h
    · have := Real.rpow_le_one hCG h (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
    · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this; linarith
  have hfin := final_arith hCI hCG hL2 hZ hW
  rw [← hn_def]
  calc _ ≤ n ^ 3 + (CG * n ^ 3 * (4 + 36 * Real.log (2 * J)) +
        (CG * n ^ 3 * (4 + 12 * Real.log (2 * J)) +
        n ^ 3 * (CI * (2 * (2 * CG ^ (1 / 2 : ℝ) * ((J : ℝ) ^ (3 / 2 : ℝ) *
          lam ^ (1 / 4 : ℝ) * Real.log (2 * n)) + (5 * (1 + CG) + 2 * CG + 1)))))) :=
        hsplit.trans (add_le_add le_rfl (add_le_add hbot (add_le_add htop
          (hmid.trans hsum))))
    _ = n ^ 3 * (1 + CG * (4 + 36 * Real.log (2 * J)) + CG * (4 + 12 * Real.log (2 * J)) +
          CI * (2 * (2 * CG ^ (1 / 2 : ℝ) * ((J : ℝ) ^ (3 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) *
            Real.log (2 * n)) + (5 * (1 + CG) + 2 * CG + 1)))) := by ring
    _ ≤ n ^ 3 * (100 * CI * (CG + 1) * (Real.log (2 * J) +
          (J : ℝ) ^ (3 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * Real.log (2 * n))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end Estimate

/-! ### Estimate (2.6), and what it gives -/

/-- **Estimate (2.6) of Section 2.3**: the statement `MarkedParts` of `LevelLists.lean`, with
the constant `100 C_I (C + 1)` of `markedPartsWith_of_bounds`. -/
theorem markedParts : MarkedParts := by
  obtain ⟨CI, hCI, hPL⟩ := pointLineBound
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  exact ⟨_, markedPartsWith_of_bounds hCI hPL hCG hGK⟩

/-- **Section 18.1, the lists of levels**: the statement `ListsOfLevels` of `PatternCount.lean`,
a theorem. -/
theorem listsOfLevels : ListsOfLevels := listsOfLevels_of_markedParts markedParts

/-- **The order patterns of Section 18.2** on Propositions 16.1 and 17.1 (with Section 17.5). -/
theorem orderPatterns_of_characteristics (h16 : LargeCharacteristics)
    (h17 : SmallCharacteristics) : OrderPatterns :=
  orderPatterns_of_marked h16 h17 markedParts

/-- **Proposition 18.1** on Propositions 16.1 and 17.1 (with Section 17.5). -/
theorem smallDifferenceSets_of_characteristics (h16 : LargeCharacteristics)
    (h17 : SmallCharacteristics) : SmallDifferenceSets :=
  smallDifferenceSets_of_marked h16 h17 markedParts

/-- **Proposition 21.1 with Section 21.5**, on the theorem of Sanders, Propositions 16.1 and
17.1 with Section 17.5, and the elimination estimates (19.1) and (19.2). -/
theorem exists_compressed_of_characteristics (hSa : Sanders) (h16 : LargeCharacteristics)
    (h17 : SmallCharacteristics) (hS : SmallSolutions) (hE : EliminationEstimate) (C : ℝ)
    {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (Module.finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_marked hSa h16 h17 markedParts hS hE C ha hρ hρa hε

end ArithmeticRigidity.AssertionB

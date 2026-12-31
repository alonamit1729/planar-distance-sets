/-
Section 17.4 of Price's manuscript (Hexagon 2612.03581v1) at `S = L`: Proposition 17.1 from the
outputs of Sections 17.1 to 17.3.

"17.4. Simultaneous upper bounds with missing entries. Remove the exceptional points just found.
Set `C₁ = 6(A + 1)(b₀ + 1)`, `F₁ = C∗ + 4C₁ + 100`, `D = F₁ + C₁ + 100`. Fix `b` as in the
proposition. Maximize (current class mass) · q over all lists of at most `b` good primes, all
single-coordinate choices, and all classes including outlier symbols. While the maximum exceeds
`S^D`, remove a maximizing class. Stop if at least `nS^{−β}` points have been removed in this step.
... Adding singletons and the ends contradicts the rectangle bound. This proves (17.1) and
Proposition 17.1." (Section 17.4)

At `S = L` the rectangle bound of Section 11.1 is Cauchy–Schwarz on distances
(`sq_card_le_D_mul_cmp`), so the segments of the section need not be grouped into rectangles.

* `card_cases_le`: the comparisons of one removed class `C` at one sublist `J`, in the middle
  range of both direct target orders: the in-order motion where the target label of `x′` is light,
  the swapped one where it is heavy; `card_piece_le`: the same with the constants of the section.
* `pieces`, `card_partners_ge`, `card_pieces_ge`: the segments from the removed classes to the
  rest, and their number ("These conditions exclude only `o(n)` partners per first point by (17.2)
  and the child mass bounds").
* `card_cmp_removed_le`: all their comparisons: the two ends, and for each removed class and each
  sublist omitting at most `3b₀` of its places, the two bullets with their single matches.
* `card_le_of_heavy`, `card_sameLabel_le`: at most `S^{Ab}` classes are removed, and the last one
  has at most `2nS^{−η}` points.
* `false_of_removed`: a stop of the removal contradicts the rectangle bound.
* `ClassesStart`: what Sections 17.1 to 17.3 give Section 17.4 (the good places; the normalized
  balls, with outliers and children of at most `2αn` and `αn` points; the retained set, with at
  most `b₀` outliers per point; the sets `V_J` of (17.2)); a statement, not proved here.
* `residueClasses_of_start`: Proposition 17.1 (`ResidueClasses`) from it, on the theorem of Guth
  and Katz; `smallDifferenceSets_of_start` and `exists_compressed_of_start`: Proposition 18.1, and
  Proposition 21.1 with Section 21.5, on it.
-/
import ArithmeticRigidity.AssertionB.JointClasses
import ArithmeticRigidity.AssertionB.GreedyRemoval

open Finset NumberField IsDedekindDomain

namespace ArithmeticRigidity.AssertionB

section Cases

variable {K : IntermediateField ℚ ℂ}

theorem log_two_mul_card_nonneg (P : Finset K) : 0 ≤ Real.log (2 * (#P : ℝ)) := by
  rcases Nat.eq_zero_or_pos #P with h | h
  · rw [h]; simp
  · refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ #P := by exact_mod_cast h
    linarith

theorem matchSet_subset (P : Finset K) (u t : K) : matchSet P u t ⊆ P := filter_subset _ _

/-- The middle range of (2.1): `∑ k_g² ≤ C(4 + 6 log(2n)) n³` over motions with `k_g ≥ K₀ ≥ 2`. -/
theorem sum_sq_middle_le {P : Finset K} {CG K₀ : ℝ} (hCG : 0 ≤ CG)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG) (hK₀ : 2 ≤ K₀) (G : Finset (K × K))
    (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ K₀ ≤ (#(matchSet P g.1 g.2) : ℝ)) :
    ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤
      CG * (4 + 6 * Real.log (2 * #P)) * #P ^ 3 := by
  have hL0 := log_two_mul_card_nonneg P
  rcases G.eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
  · rw [h0, sum_empty]; positivity
  have hkn : ∀ g : K × K, (#(matchSet P g.1 g.2) : ℝ) ≤ #P := fun g => by
    exact_mod_cast card_le_card (matchSet_subset P g.1 g.2)
  have hK₀n : K₀ ≤ #P := (hG g₀ hg₀).2.trans (hkn g₀)
  have h := sum_sq_matchSet_le_range hCG (hGK _) hK₀ hK₀n G
    (fun g hg => ⟨(hG g hg).1, (hG g hg).2, hkn g⟩)
  have hn0 : (0 : ℝ) < #P := by linarith
  have hlog : Real.log (#P / K₀) ≤ Real.log (2 * #P) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ CG * #P ^ 3 * (4 + 6 * Real.log (#P / K₀)) := h
    _ ≤ CG * #P ^ 3 * (4 + 6 * Real.log (2 * #P)) := by gcongr
    _ = _ := by ring

theorem sqrt_case_one {cE C n m lam : ℝ} (hcE : 0 ≤ cE) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hlam : 0 ≤ lam) (h : m ≤ C * lam ^ 4) :
    √(2 * (cE * C * √(C * m) * n)) * √(cE * n ^ 3) ≤ √2 * cE * C * n ^ 2 * lam := by
  have hs : √(C * m) ≤ C * lam ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc C * m ≤ C * (C * lam ^ 4) := by gcongr
      _ = (C * lam ^ 2) ^ 2 := by ring
  rw [← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_le_left (by positivity)]
  calc 2 * (cE * C * √(C * m) * n) * (cE * n ^ 3)
      = 2 * cE ^ 2 * C * n ^ 4 * √(C * m) := by ring
    _ ≤ 2 * cE ^ 2 * C * n ^ 4 * (C * lam ^ 2) := by gcongr
    _ = (√2 * cE * C * n ^ 2 * lam) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem sqrt_case_two {cE C n Y m₁ m₂ ms lam : ℝ} (hcE : 0 ≤ cE) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hY : 0 ≤ Y) (hYn : Y ≤ n) (hlam : 0 ≤ lam) (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (h : m₂ * ms ≤ C * lam ^ 4 * m₁) :
    √(2 * (cE * C * √(C * m₂) * Y)) * √(2 * cE * n ^ 3 * √(ms / m₁)) ≤
      2 * cE * C * n ^ 2 * lam := by
  have hs : √(C * m₂) * √(ms / m₁) ≤ C * lam ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    have h' : m₂ * (ms / m₁) ≤ C * lam ^ 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hm₁]; exact h
    calc C * m₂ * (ms / m₁) = C * (m₂ * (ms / m₁)) := by ring
      _ ≤ C * (C * lam ^ 4) := by gcongr
      _ = (C * lam ^ 2) ^ 2 := by ring
  rw [← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_le_left (by positivity)]
  calc 2 * (cE * C * √(C * m₂) * Y) * (2 * cE * n ^ 3 * √(ms / m₁))
      = 4 * cE ^ 2 * C * Y * n ^ 3 * (√(C * m₂) * √(ms / m₁)) := by ring
    _ ≤ 4 * cE ^ 2 * C * n * n ^ 3 * (C * lam ^ 2) := by gcongr
    _ = (2 * cE * C * n ^ 2 * lam) ^ 2 := by ring

variable [NumberField K] {hK : ConjStable K} {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

/-- **The comparisons of one removed class at one sublist** (Section 17.4, the two bullets with
their single matches). `C` is one joint class over `J`; each comparison `xy, x′y′` of `𝒬` has
`x ∈ C`, `y′ ∈ Y`, all four points non-outliers throughout `J`, `x, y` separated there in both
coordinates, the class of `y` on `P` with at most `ms` points, and both direct motions in the
middle range. If the class of `x′` has at most `m₁` points, use the in-order motion, otherwise
the swapped one; `m₁ ≤ |C| λ⁴` and `m₂ ms ≤ |C| λ⁴ m₁`, where `m₂` bounds the classes on `Y`. -/
theorem card_cases_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) {P Y C : Finset K} (hYP : Y ⊆ P) (hCP : C ⊆ P)
    {J : Finset (HeightOneSpectrum (𝓞 K))} {c : HeightOneSpectrum (𝓞 K) → Fin 2}
    (hC : ∀ z ∈ C, ∀ z' ∈ C, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) →
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z') ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) z z')
    {CG : ℝ} (hCG : 0 ≤ CG) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG)
    {K₀ m₁ m₂ ms lam : ℝ} (hK₀ : 2 ≤ K₀) (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hlam : 0 ≤ lam) (h1 : m₁ ≤ #C * lam ^ 4) (h2 : m₂ * ms ≤ #C * lam ^ 4 * m₁)
    (hYcls : ∀ y ∈ Y, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) →
      (#(jcls hK a z₀ Y J c y) : ℝ) ≤ m₂)
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween P.offDiag P.offDiag ∧ q.1.1 ∈ C ∧ q.2.2 ∈ Y ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.1.1) ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.1.2) ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.1) ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.2) ∧
      (∀ 𝔭 ∈ J, ∀ j, ¬ SameRes hK a 𝔭 j q.1.1 q.1.2) ∧
      (#(jcls hK a z₀ P J c q.1.2) : ℝ) ≤ ms ∧
      K₀ ≤ (#(matchSet P (motK q).1 (motK q).2) : ℝ) ∧
      K₀ ≤ (#(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) : ℝ)) :
    (#𝒬 : ℝ) ≤ (√2 + 2) * (CG * (4 + 6 * Real.log (2 * #P))) * #C * #P ^ 2 * lam +
      (2 + #P / m₁) * (CG * (4 + 6 * Real.log (2 * #P))) * #P ^ 3 / K₀ := by
  classical
  set L := Real.log (2 * (#P : ℝ)) with hL
  set cE := CG * (4 + 6 * L) with hcE_def
  have hL0 : 0 ≤ L := log_two_mul_card_nonneg P
  have hcE : 0 ≤ cE := by positivity
  have hE : ∀ X ⊆ P, (#(cmpBetween X.offDiag X.offDiag) : ℝ) ≤ cE * #X ^ 3 := fun X hX =>
    card_cmp_self_le_log hCG hGK hX
  have hK₀0 : 0 < K₀ := by linarith
  -- the two motions of a comparison
  have hne : ∀ q ∈ 𝒬, q.1.1 ≠ q.1.2 := fun q hq =>
    (mem_offDiag.1 (mem_cmpBetween.1 (h𝒬 q hq).1).1).2.2
  have hmot : ∀ q ∈ 𝒬, ‖((motK q).1 : ℂ)‖ = 1 ∧ UnitOn hK J (motK q).1 := by
    intro q hq
    obtain ⟨hcmp, -, -, hx, hy, hx', hy', hs, -⟩ := h𝒬 q hq
    have hd := (mem_cmpBetween.1 hcmp).2.2
    have hu := norm_motK (hne q hq) hd
    exact ⟨hu, unitOn_of_cmp ha hu (motK_sub (hne q hq)) hx hy hs hx' hy'⟩
  have hmot' : ∀ q ∈ 𝒬, ‖((motK (q.1, q.2.swap)).1 : ℂ)‖ = 1 ∧
      UnitOn hK J (motK (q.1, q.2.swap)).1 := by
    intro q hq
    obtain ⟨hcmp, -, -, hx, hy, hx', hy', hs, -⟩ := h𝒬 q hq
    have hd := (mem_cmpBetween.1 hcmp).2.2
    have hd' : ‖((q.1, q.2.swap).1.1 : ℂ) - (q.1, q.2.swap).1.2‖ =
        ‖((q.1, q.2.swap).2.1 : ℂ) - (q.1, q.2.swap).2.2‖ := by
      simp only [Prod.fst_swap, Prod.snd_swap]; rw [hd, norm_sub_rev]
    have hu := norm_motK (q := (q.1, q.2.swap)) (hne q hq) hd'
    exact ⟨hu, unitOn_of_cmp ha hu (motK_sub (q := (q.1, q.2.swap)) (hne q hq)) hx hy hs hy' hx'⟩
  -- the two cases
  set 𝒬₁ := 𝒬.filter (fun q => (#(jcls hK a z₀ P J c q.2.1) : ℝ) ≤ m₁) with h𝒬₁
  set 𝒬₂ := 𝒬.filter (fun q => ¬ (#(jcls hK a z₀ P J c q.2.1) : ℝ) ≤ m₁) with h𝒬₂
  have hsplit : (#𝒬 : ℝ) = #𝒬₁ + #𝒬₂ := by
    exact_mod_cast (card_filter_add_card_filter_not _).symm
  have hM₁ : ∑ g ∈ 𝒬₁.image motK, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ cE * #P ^ 3 := by
    refine sum_sq_middle_le hCG hGK hK₀ _ fun g hg => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    have hq' := (mem_filter.1 hq).1
    exact ⟨(hmot q hq').1, (h𝒬 q hq').2.2.2.2.2.2.2.2.2.1⟩
  have hc1 : (#𝒬₁ : ℝ) ≤ √2 * cE * #C * #P ^ 2 * lam + cE * #P ^ 3 / K₀ := by
    have hres := card_le_of_split (P := P) (𝒬 := 𝒬₁) motK
      (fun q hq q' _ he h1' => eq_of_motK_eq (hne q (mem_filter.1 hq).1) he h1')
      (fun g => C.filter fun z => (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) ∧ g.1 * z + g.2 ∈ P ∧
        (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 (g.1 * z + g.2)) ∧
        (#(jcls hK a z₀ P J c (g.1 * z + g.2)) : ℝ) ≤ m₁)
      (fun g => matchSet P g.1 g.2)
      (by
        intro q hq
        obtain ⟨hq, hsm⟩ := mem_filter.1 hq
        obtain ⟨hcmp, hxC, -, hx, -, hx', -⟩ := h𝒬 q hq
        have hx'P := (mem_offDiag.1 (mem_cmpBetween.1 hcmp).2.1).1
        refine mem_filter.2 ⟨hxC, hx, ?_, ?_, ?_⟩ <;> rw [motK_apply_fst]
        exacts [hx'P, hx', hsm])
      (fun q hq => (mem_matchSet_of_cmp (h𝒬 q (mem_filter.1 hq).1).1).2)
      (K₀ := K₀) (M := cE * #P ^ 3) (MB := cE * #P ^ 3)
      (EF := cE * #C * √(#C * m₁) * #P) (s₀ := 0) hK₀0 le_rfl
      (fun g _ z hz => mem_filter.2 ⟨hCP (mem_filter.1 hz).1, (mem_filter.1 hz).2.2.1⟩)
      (fun _ _ => subset_rfl)
      (by
        intro g hg
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
        exact (h𝒬 q (mem_filter.1 hq).1).2.2.2.2.2.2.2.2.2.1)
      hM₁ (fun g => (#(matchSet P g.1 g.2) : ℝ)) (fun g _ => by simp) hM₁
      (sum_offDiag_first_le ha subset_rfl hCP hC hcE hE _ fun g hg => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
        exact hmot q (mem_filter.1 hq).1)
    refine hres.trans ?_
    have := sqrt_case_one hcE (by positivity : (0 : ℝ) ≤ #C) (by positivity : (0 : ℝ) ≤ #P)
      hlam h1
    rw [add_zero, one_mul]
    linarith
  have hM₂ : ∑ g ∈ 𝒬₂.image (fun q => motK (q.1, q.2.swap)),
      (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ cE * #P ^ 3 := by
    refine sum_sq_middle_le hCG hGK hK₀ _ fun g hg => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
    have hq' := (mem_filter.1 hq).1
    exact ⟨(hmot' q hq').1, (h𝒬 q hq').2.2.2.2.2.2.2.2.2.2⟩
  have hbig : (#(bigCls hK a z₀ P J c m₁) : ℝ) ≤ #P / m₁ := by
    rw [le_div_iff₀ hm₁]
    have hsum : ∑ T ∈ bigCls hK a z₀ P J c m₁, (#T : ℝ) ≤ #P := by
      exact_mod_cast sum_card_le_of_subset_jclasses (filter_subset _ _)
    calc (#(bigCls hK a z₀ P J c m₁) : ℝ) * m₁ = ∑ T ∈ bigCls hK a z₀ P J c m₁, m₁ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ bigCls hK a z₀ P J c m₁, (#T : ℝ) :=
          sum_le_sum fun T hT => (mem_filter.1 hT).2.le
      _ ≤ #P := hsum
  have hc2 : (#𝒬₂ : ℝ) ≤ 2 * cE * #C * #P ^ 2 * lam + (1 + #P / m₁) * (cE * #P ^ 3) / K₀ := by
    have hres := card_le_of_split (P := P) (𝒬 := 𝒬₂) (fun q => motK (q.1, q.2.swap))
      (by
        intro q hq q' _ he h1'
        have := eq_of_motK_eq (q := (q.1, q.2.swap)) (q' := (q'.1, q'.2.swap))
          (hne q (mem_filter.1 hq).1) he h1'
        simp only [Prod.mk.injEq, Prod.swap_inj] at this
        exact Prod.ext this.1 this.2)
      (fun g => C.filter fun z => (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) ∧ g.1 * z + g.2 ∈ Y ∧
        (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 (g.1 * z + g.2)) ∧
        (#(jcls hK a z₀ Y J c (g.1 * z + g.2)) : ℝ) ≤ m₂)
      (fun g => smallToBig hK a z₀ P J c ms m₁ g.1 g.2)
      (by
        intro q hq
        obtain ⟨hcmp, hxC, hy'Y, hx, -, -, hy', -⟩ := h𝒬 q (mem_filter.1 hq).1
        have e : (motK (q.1, q.2.swap)).1 * q.1.1 + (motK (q.1, q.2.swap)).2 = q.2.2 :=
          motK_apply_fst (q.1, q.2.swap)
        refine mem_filter.2 ⟨hxC, hx, ?_, ?_, ?_⟩ <;> rw [e]
        exacts [hy'Y, hy', hYcls _ hy'Y hy'])
      (by
        intro q hq
        obtain ⟨hq, hbg⟩ := mem_filter.1 hq
        obtain ⟨hcmp, -, -, -, hy, hx', -, -, hyms, -⟩ := h𝒬 q hq
        have e : (motK (q.1, q.2.swap)).1 * q.1.2 + (motK (q.1, q.2.swap)).2 = q.2.1 :=
          motK_apply_snd (q := (q.1, q.2.swap)) (hne q hq)
        have hyP := (mem_offDiag.1 (mem_cmpBetween.1 hcmp).1).2.1
        have hx'P := (mem_offDiag.1 (mem_cmpBetween.1 hcmp).2.1).1
        refine mem_filter.2 ⟨hyP, hy, hyms, ?_, ?_, ?_⟩ <;> rw [e]
        exacts [hx'P, hx', lt_of_not_ge hbg])
      (K₀ := K₀) (M := cE * #P ^ 3) (MB := 2 * cE * #P ^ 3 * √(ms / m₁))
      (EF := cE * #C * √(#C * m₂) * #Y) (s₀ := #(bigCls hK a z₀ P J c m₁)) hK₀0
      (by positivity)
      (fun g _ z hz => mem_filter.2 ⟨hCP (mem_filter.1 hz).1, hYP (mem_filter.1 hz).2.2.1⟩)
      (fun g _ z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.2.2.1⟩)
      (by
        intro g hg
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
        exact (h𝒬 q (mem_filter.1 hq).1).2.2.2.2.2.2.2.2.2.2)
      hM₂ (repeated hK a z₀ P J c ms m₁)
      (by
        intro g hg
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
        exact card_smallToBig_le ha (hmot' q (mem_filter.1 hq).1).2)
      (sum_sq_repeated_le hcE hm₁ hE _ fun g hg => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
        exact hmot' q (mem_filter.1 hq).1)
      (sum_offDiag_first_le ha hYP hCP hC hcE hE _ fun g hg => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
        exact hmot' q (mem_filter.1 hq).1)
    refine hres.trans ?_
    have hYn : (#Y : ℝ) ≤ #P := by exact_mod_cast card_le_card hYP
    have := sqrt_case_two hcE (by positivity : (0 : ℝ) ≤ #C) (by positivity : (0 : ℝ) ≤ #P)
      (by positivity : (0 : ℝ) ≤ #Y) hYn hlam hm₁ hm₂ h2
    have hb : (1 + (#(bigCls hK a z₀ P J c m₁) : ℝ)) * (cE * #P ^ 3) / K₀ ≤
        (1 + #P / m₁) * (cE * #P ^ 3) / K₀ := by
      gcongr
    linarith
  rw [hsplit]
  have hfin : √2 * cE * #C * #P ^ 2 * lam + cE * #P ^ 3 / K₀ +
      (2 * cE * #C * #P ^ 2 * lam + (1 + #P / m₁) * (cE * #P ^ 3) / K₀) =
      (√2 + 2) * cE * #C * #P ^ 2 * lam + (2 + #P / m₁) * cE * #P ^ 3 / K₀ := by ring
  linarith

theorem prod_le_rpow_mul {ι : Type*} {S : Finset ι} {f : ι → ℝ} {L A : ℝ} (hL : 1 ≤ L)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ L ^ A) {k : ℕ} (hA : 0 ≤ A) (hk : #S ≤ k) :
    ∏ i ∈ S, f i ≤ L ^ (A * k) := by
  calc ∏ i ∈ S, f i ≤ ∏ _i ∈ S, L ^ A :=
        prod_le_prod₀ (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2)
    _ = (L ^ A) ^ #S := prod_const _
    _ = L ^ (A * #S) := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ L ^ (A * k) := Real.rpow_le_rpow_of_exponent_le hL (by gcongr)

theorem one_le_prod_of_one_le {ι : Type*} {S : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ S, 1 ≤ f i) :
    1 ≤ ∏ i ∈ S, f i := one_le_prod₀ hf

/-- A removed class is one joint class on every sublist where one of its points is a non-outlier
("Throughout `C_i` their `J`-label is constant and contains no outlier symbols"). -/
theorem oneClass_of_sameLabel {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {C : Finset K}
    {Ji J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : J ⊆ Ji) {ci : HeightOneSpectrum (𝓞 K) → Fin 2}
    {xi : K} (hpred : ∀ z ∈ C, ∀ 𝔭 ∈ Ji, SameLabel hK a z₀ 𝔭 (ci 𝔭) xi z) :
    ∀ z ∈ C, ∀ z' ∈ C, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z) →
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z') ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (ci 𝔭) z z' := by
  intro z hz z' hz' hzJ
  have key : ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 z' ∧ SameRes hK a 𝔭 (ci 𝔭) z z' := by
    intro 𝔭 h𝔭
    have h1 := hpred z hz 𝔭 (hJ h𝔭)
    have h2 := hpred z' hz' 𝔭 (hJ h𝔭)
    unfold SameLabel at h1 h2
    rcases h1 with ⟨-, h1⟩ | ⟨hxi, -, h1⟩
    · exact absurd h1 (hzJ 𝔭 h𝔭)
    rcases h2 with ⟨h2, -⟩ | ⟨-, hz'o, h2⟩
    · exact absurd h2 hxi
    exact ⟨hz'o, sameRes_trans (sameRes_symm h1) h2⟩
  exact ⟨fun 𝔭 h𝔭 => (key 𝔭 h𝔭).1, fun 𝔭 h𝔭 => (key 𝔭 h𝔭).2⟩

/-- **One removed class at one sublist, with the constants of Section 17.4.** `C` was removed
with the list `Ji` (product of primes `q_i`, more than `nL^D / q_i` points); `J ⊆ Ji` omits at
most `3b₀` places; `m₁ = nL^{F₁}/q_J`, `m₂ = |C| q_i/q_J` (by (17.5)) and `m_s = nL^{C∗}/q_J`
(by (17.2)) give `λ = L^{−25}`. -/
theorem card_piece_le {K : IntermediateField ℚ ℂ} [NumberField K]
    [DecidableEq (HeightOneSpectrum (𝓞 K))] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0)
    {P Y C V : Finset K} (hYP : Y ⊆ P) (hCP : C ⊆ P)
    {Ji J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : J ⊆ Ji) {ci : HeightOneSpectrum (𝓞 K) → Fin 2}
    {xi : K} (hpred : ∀ z ∈ C, ∀ 𝔭 ∈ Ji, SameLabel hK a z₀ 𝔭 (ci 𝔭) xi z)
    {A Cs C₁ : ℝ} (hL : 1 ≤ Real.log (2 * #P)) (hA : 0 ≤ A)
    (hp : ∀ 𝔭 ∈ Ji, 1 ≤ (resChar 𝔭.asIdeal : ℝ) ∧
      (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A)
    {b₀ b : ℕ} (hJb : #Ji ≤ b) (hsd : #(Ji \ J) ≤ 3 * b₀) (hC₁ : A * (3 * b₀ : ℕ) ≤ C₁)
    (hrem : #P * Real.log (2 * #P) ^ ((max Cs 0 + 4 * C₁ + 100) + C₁ + 100) <
      (∏ 𝔭 ∈ Ji, (resChar 𝔭.asIdeal : ℝ)) * #C)
    (h175 : ∀ y ∈ Y, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) →
      (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) * #(jcls hK a z₀ Y J ci y) ≤
        (∏ 𝔭 ∈ Ji, (resChar 𝔭.asIdeal : ℝ)) * #C)
    (hVcls : ∀ y ∈ V, (#(jcls hK a z₀ P J ci y) : ℝ) ≤
      #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ))
    {CG : ℝ} (hCG : 0 ≤ CG) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG) {K₀ : ℝ} (hK₀ : 2 ≤ K₀)
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween P.offDiag P.offDiag ∧ q.1.1 ∈ C ∧ q.1.2 ∈ V ∧ q.2.2 ∈ Y ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.1.1) ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.1.2) ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.1) ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.2) ∧
      (∀ 𝔭 ∈ J, ∀ j, ¬ SameRes hK a 𝔭 j q.1.1 q.1.2) ∧
      K₀ ≤ (#(matchSet P (motK q).1 (motK q).2) : ℝ) ∧
      K₀ ≤ (#(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) : ℝ)) :
    (#𝒬 : ℝ) ≤ (√2 + 2) * (CG * (4 + 6 * Real.log (2 * #P))) * #C * #P ^ 2 *
        Real.log (2 * #P) ^ (-25 : ℝ) +
      (2 + Real.log (2 * #P) ^ (A * b)) * (CG * (4 + 6 * Real.log (2 * #P))) * #P ^ 3 / K₀ := by
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  set F₁ := max Cs 0 + 4 * C₁ + 100 with hF₁
  have hL0 : 0 < L := by linarith
  have hC₁0 : 0 ≤ C₁ := le_trans (by positivity) hC₁
  set qJ := ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) with hqJ
  set qi := ∏ 𝔭 ∈ Ji, (resChar 𝔭.asIdeal : ℝ) with hqi
  set qd := ∏ 𝔭 ∈ Ji \ J, (resChar 𝔭.asIdeal : ℝ) with hqd
  have hqJ1 : 1 ≤ qJ := one_le_prod_of_one_le fun 𝔭 h𝔭 => (hp 𝔭 (hJ h𝔭)).1
  have hqJ0 : 0 < qJ := by linarith
  have hsplit : qd * qJ = qi := prod_sdiff hJ
  have hqd : qd ≤ L ^ C₁ := by
    refine (prod_le_rpow_mul hL (fun 𝔭 h𝔭 => ⟨by linarith [(hp 𝔭 (sdiff_subset h𝔭)).1],
      (hp 𝔭 (sdiff_subset h𝔭)).2⟩) hA hsd).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hL hC₁
  have hqd0 : 0 ≤ qd := prod_nonneg fun 𝔭 h𝔭 => by linarith [(hp 𝔭 (sdiff_subset h𝔭)).1]
  have hqJb : qJ ≤ L ^ (A * b) :=
    prod_le_rpow_mul hL (fun 𝔭 h𝔭 => ⟨by linarith [(hp 𝔭 (hJ h𝔭)).1], (hp 𝔭 (hJ h𝔭)).2⟩) hA
      ((card_le_card hJ).trans hJb)
  have hC0 : (0 : ℝ) ≤ #C := by positivity
  set lam := L ^ (-25 : ℝ) with hlam
  have hlam4 : lam ^ 4 = L ^ (-100 : ℝ) := by
    rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  set m₁ := #P * L ^ F₁ / qJ with hm₁
  set m₂ := qi * #C / qJ with hm₂
  set ms := #P * L ^ Cs / qJ with hms
  have hn0 : (0 : ℝ) < #P := by
    by_contra h
    have : (#P : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [hLdef, this, mul_zero, Real.log_zero] at hL
    linarith
  have hm₁0 : 0 < m₁ := by positivity
  -- (h1)
  have h1 : m₁ ≤ #C * lam ^ 4 := by
    rw [hlam4, hm₁, div_le_iff₀ hqJ0]
    have hD : L ^ (F₁ + C₁ + 100) = L ^ F₁ * L ^ C₁ * L ^ (100 : ℝ) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0]
    have h100 : L ^ (-100 : ℝ) * L ^ (100 : ℝ) = 1 := by
      rw [← Real.rpow_add hL0]; norm_num
    have hrem' : #P * L ^ F₁ * L ^ C₁ * L ^ (100 : ℝ) < qd * qJ * #C := by
      have e : #P * L ^ F₁ * L ^ C₁ * L ^ (100 : ℝ) = #P * L ^ (F₁ + C₁ + 100) := by
        rw [hD]; ring
      rw [hsplit, e]; exact hrem
    have hpos : 0 < L ^ C₁ * L ^ (100 : ℝ) := by positivity
    have : #P * L ^ F₁ * (L ^ C₁ * L ^ (100 : ℝ)) ≤ #C * L ^ (-100 : ℝ) * qJ *
        (L ^ C₁ * L ^ (100 : ℝ)) := by
      calc #P * L ^ F₁ * (L ^ C₁ * L ^ (100 : ℝ)) = #P * L ^ F₁ * L ^ C₁ * L ^ (100 : ℝ) := by
            ring
        _ ≤ qd * qJ * #C := hrem'.le
        _ ≤ L ^ C₁ * qJ * #C := by gcongr
        _ = #C * (L ^ (-100 : ℝ) * L ^ (100 : ℝ)) * qJ * L ^ C₁ := by rw [h100]; ring
        _ = #C * L ^ (-100 : ℝ) * qJ * (L ^ C₁ * L ^ (100 : ℝ)) := by ring
    exact le_of_mul_le_mul_right this hpos
  -- (h2)
  have h2 : m₂ * ms ≤ #C * lam ^ 4 * m₁ := by
    rw [hlam4, hm₁, hm₂, hms]
    have hexp : L ^ C₁ * L ^ Cs ≤ L ^ (-100 : ℝ) * L ^ F₁ := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      refine Real.rpow_le_rpow_of_exponent_le hL ?_
      rw [hF₁]
      have := le_max_left Cs 0
      linarith
    have hqi : qi / qJ ≤ L ^ C₁ := by
      rw [div_le_iff₀ hqJ0, ← hsplit]
      nlinarith
    have e1 : qi * #C / qJ * (#P * L ^ Cs / qJ) = (qi / qJ) * L ^ Cs * (#C * #P / qJ) := by
      field_simp
    have e2 : #C * L ^ (-100 : ℝ) * (#P * L ^ F₁ / qJ) =
        L ^ (-100 : ℝ) * L ^ F₁ * (#C * #P / qJ) := by
      field_simp
    rw [e1, e2]
    have hfac : qi / qJ * L ^ Cs ≤ L ^ (-100 : ℝ) * L ^ F₁ :=
      (mul_le_mul_of_nonneg_right hqi (by positivity)).trans hexp
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  have hYcls : ∀ y ∈ Y, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) →
      (#(jcls hK a z₀ Y J ci y) : ℝ) ≤ m₂ := by
    intro y hy hyJ
    rw [hm₂, le_div_iff₀ hqJ0, mul_comm]
    exact h175 y hy hyJ
  have hres := card_cases_le ha hYP hCP (oneClass_of_sameLabel hJ hpred) hCG hGK hK₀ hm₁0
    (by positivity) (by positivity) h1 h2 hYcls 𝒬 (by
      intro q hq
      obtain ⟨hcmp, hxC, hyV, hy'Y, hx, hy, hx', hy', hs, hk1, hk2⟩ := h𝒬 q hq
      exact ⟨hcmp, hxC, hy'Y, hx, hy, hx', hy', hs, hVcls _ hyV, hk1, hk2⟩)
  refine hres.trans ?_
  have hnm : (#P : ℝ) / m₁ ≤ L ^ (A * b) := by
    have hF1 : 1 ≤ L ^ F₁ := Real.one_le_rpow hL (by rw [hF₁]; positivity)
    have e : (#P : ℝ) / m₁ = qJ / L ^ F₁ := by
      rw [hm₁]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc qJ ≤ L ^ (A * b) := hqJb
      _ ≤ L ^ (A * b) * L ^ F₁ := le_mul_of_one_le_right (by positivity) hF1
  have hcE : 0 ≤ CG * (4 + 6 * L) := by positivity
  gcongr

/-- The coordinate chosen at each place of a list: `z̄` on `T`, `z` elsewhere. -/
def cOf {ι : Type*} [DecidableEq ι] (T : Finset ι) (𝔭 : ι) : Fin 2 := if 𝔭 ∈ T then 1 else 0

/-- The segments of Section 17.4: from `x` in a removed class `C_i` to `y ∈ Y ∩ V_{J_i}`,
separated at every place of `J_i` in every coordinate in which `x` is integral. -/
noncomputable def pieces {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
    (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (R : Finset (Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K))
    (Cf : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K → Finset K)
    (Y : Finset K) (Vf : Finset (HeightOneSpectrum (𝓞 K)) → Finset K) : Finset (K × K) :=
  R.biUnion fun i => (Cf i ×ˢ Y).filter fun σ => σ.2 ∈ Vf i.1 ∧ σ.1 ≠ σ.2 ∧
    ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j σ.1 → ¬ SameRes hK a 𝔭 j σ.1 σ.2

/-- **Partners of a first point** ("These conditions exclude only `o(n)` partners per first
point by (17.2) and the child mass bounds"). -/
theorem card_partners_ge {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P Y V : Finset K} (hYP : Y ⊆ P)
    {Ji : Finset (HeightOneSpectrum (𝓞 K))} (hV : ∀ y ∈ V, ∀ 𝔭 ∈ Ji, ¬ Outlier hK a z₀ 𝔭 y)
    {M : ℝ} (x : K) (hM : ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤ M) (hM0 : 0 ≤ M) :
    (#Y : ℝ) - #(P \ V) - 2 * #Ji * M - 1 ≤
      #(Y.filter fun y => y ∈ V ∧ x ≠ y ∧
        ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) := by
  classical
  set bad : HeightOneSpectrum (𝓞 K) → Fin 2 → Finset K := fun 𝔭 j =>
    if NInt hK a z₀ 𝔭 j x then P.filter (fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y)
    else ∅ with hbad
  have hcover : Y ⊆ (Y.filter fun y => y ∈ V ∧ x ≠ y ∧
      ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) ∪ (P \ V) ∪ {x} ∪
      Ji.biUnion (fun 𝔭 => univ.biUnion (bad 𝔭)) := by
    intro y hy
    by_cases hyV : y ∈ V
    · by_cases hxy : x = y
      · simp [hxy]
      by_cases hs : ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.2 ⟨hy, hyV, hxy, hs⟩)))
      push Not at hs
      obtain ⟨𝔭, h𝔭, j, hxj, hsr⟩ := hs
      refine mem_union_right _ (mem_biUnion.2 ⟨𝔭, h𝔭, mem_biUnion.2 ⟨j, mem_univ _, ?_⟩⟩)
      simp only [hbad, hxj, ↓reduceIte]
      exact mem_filter.2 ⟨hYP hy, nInt_of_not_outlier (hV y hyV 𝔭 h𝔭) j, hsr⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_sdiff.2 ⟨hYP hy, hyV⟩)))
  have hbadc : ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, (#(bad 𝔭 j) : ℝ) ≤ M := by
    intro 𝔭 h𝔭 j
    simp only [hbad]
    split_ifs with h
    · exact hM 𝔭 h𝔭 j h
    · simpa using hM0
  have h1 : (#Y : ℝ) ≤ #(Y.filter fun y => y ∈ V ∧ x ≠ y ∧
      ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) + #(P \ V) + 1 +
      ∑ 𝔭 ∈ Ji, ∑ j : Fin 2, (#(bad 𝔭 j) : ℝ) := by
    have := card_le_card hcover
    have h2 := card_union_le ((Y.filter fun y => y ∈ V ∧ x ≠ y ∧
      ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) ∪ (P \ V) ∪ {x})
      (Ji.biUnion (fun 𝔭 => univ.biUnion (bad 𝔭)))
    have h3 := card_union_le ((Y.filter fun y => y ∈ V ∧ x ≠ y ∧
      ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) ∪ (P \ V)) {x}
    have h4 := card_union_le (Y.filter fun y => y ∈ V ∧ x ≠ y ∧
      ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) (P \ V)
    have h5 : #(Ji.biUnion (fun 𝔭 => univ.biUnion (bad 𝔭))) ≤ ∑ 𝔭 ∈ Ji, ∑ j : Fin 2, #(bad 𝔭 j) :=
      card_biUnion_le.trans (sum_le_sum fun 𝔭 _ => card_biUnion_le)
    rw [card_singleton] at h3
    have h6 : #Y ≤ #(Y.filter fun y => y ∈ V ∧ x ≠ y ∧
      ∀ 𝔭 ∈ Ji, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) + #(P \ V) + 1 +
      ∑ 𝔭 ∈ Ji, ∑ j : Fin 2, #(bad 𝔭 j) := by omega
    exact_mod_cast h6
  have h2 : ∑ 𝔭 ∈ Ji, ∑ j : Fin 2, (#(bad 𝔭 j) : ℝ) ≤ 2 * #Ji * M := by
    calc ∑ 𝔭 ∈ Ji, ∑ j : Fin 2, (#(bad 𝔭 j) : ℝ) ≤ ∑ 𝔭 ∈ Ji, ∑ _j : Fin 2, M :=
          sum_le_sum fun 𝔭 h𝔭 => sum_le_sum fun j _ => hbadc 𝔭 h𝔭 j
      _ = 2 * #Ji * M := by simp; ring
  linarith

/-- **The comparisons of the segments of Section 17.4**: the ends of the middle range in either
direct target order, and for each removed class and each sublist omitting at most `3b₀` of its
places, the two bullets with their single matches. -/
theorem card_cmp_removed_le {K : IntermediateField ℚ ℂ} [NumberField K]
    [DecidableEq (HeightOneSpectrum (𝓞 K))] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0)
    {P P₁ Y : Finset K} (hP₁P : P₁ ⊆ P) (hYP₁ : Y ⊆ P₁) {G : Finset (HeightOneSpectrum (𝓞 K))}
    {A Cs C₁ : ℝ} {b b₀ : ℕ} (hL : 1 ≤ Real.log (2 * #P)) (hA : 0 ≤ A)
    (hp : ∀ 𝔭 ∈ G, 1 ≤ (resChar 𝔭.asIdeal : ℝ) ∧
      (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A)
    (hout : ∀ x ∈ P₁, #(G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x) ≤ b₀)
    (hC₁ : A * (3 * b₀ : ℕ) ≤ C₁)
    (R : Finset (Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K))
    (Cf : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K → Finset K)
    (Vf : Finset (HeightOneSpectrum (𝓞 K)) → Finset K)
    (hR : ∀ i ∈ R, i.1 ⊆ G ∧ #i.1 ≤ b) (hCf : ∀ i ∈ R, Cf i ⊆ P₁)
    (hdisj : ∀ i ∈ R, ∀ i' ∈ R, i ≠ i' → Disjoint (Cf i) (Cf i'))
    (hpred : ∀ i ∈ R, ∀ z ∈ Cf i, ∀ 𝔭 ∈ i.1, SameLabel hK a z₀ 𝔭 (cOf i.2.1 𝔭) i.2.2 z)
    (hrem : ∀ i ∈ R, #P * Real.log (2 * #P) ^ ((max Cs 0 + 4 * C₁ + 100) + C₁ + 100) <
      (∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) * #(Cf i))
    (h175 : ∀ i ∈ R, ∀ J ⊆ i.1, ∀ y ∈ Y, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) →
      (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) * #(jcls hK a z₀ Y J (cOf i.2.1) y) ≤
        (∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) * #(Cf i))
    (hV : ∀ i ∈ R, Vf i.1 ⊆ P ∧ (∀ y ∈ Vf i.1, ∀ 𝔭 ∈ i.1, ¬ Outlier hK a z₀ 𝔭 y) ∧
      ∀ y ∈ Vf i.1, ∀ I ⊆ i.1, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        (#(jcls hK a z₀ P I c y) : ℝ) ≤
          #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ))
    {CG : ℝ} (hCG : 0 ≤ CG) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG) {K₀ : ℝ}
    (hK₀ : 2 ≤ K₀) :
    (#(cmpBetween (pieces hK a z₀ R Cf Y Vf) (pieces hK a z₀ R Cf Y Vf)) : ℝ) ≤
      2 * (CG * #P ^ 3 * (4 + 6 * Real.log (K₀ / 2))) +
      2 ^ b * ((√2 + 2) * (CG * (4 + 6 * Real.log (2 * #P))) * #P ^ 3 *
          Real.log (2 * #P) ^ (-25 : ℝ) +
        #R * ((2 + Real.log (2 * #P) ^ (A * b)) * (CG * (4 + 6 * Real.log (2 * #P))) *
          #P ^ 3 / K₀)) := by
  classical
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  set cE := CG * (4 + 6 * L) with hcE
  set E := pieces hK a z₀ R Cf Y Vf with hE
  have hYP : Y ⊆ P := hYP₁.trans hP₁P
  have hmemE : ∀ σ ∈ E, ∃ i ∈ R, σ.1 ∈ Cf i ∧ σ.2 ∈ Y ∧ σ.2 ∈ Vf i.1 ∧ σ.1 ≠ σ.2 ∧
      ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j σ.1 → ¬ SameRes hK a 𝔭 j σ.1 σ.2 := by
    intro σ hσ
    obtain ⟨i, hi, hσ⟩ := mem_biUnion.1 hσ
    obtain ⟨hσ, hV', hne, hs⟩ := mem_filter.1 hσ
    obtain ⟨h1, h2⟩ := mem_product.1 hσ
    exact ⟨i, hi, h1, h2, hV', hne, hs⟩
  have hEsub : E ⊆ P.offDiag := by
    intro σ hσ
    obtain ⟨i, hi, h1, h2, -, hne, -⟩ := hmemE σ hσ
    exact mem_offDiag.2 ⟨hP₁P (hCf i hi h1), hYP h2, hne⟩
  have hcmpP : cmpBetween E E ⊆ cmpBetween P.offDiag P.offDiag := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_cmpBetween.1 hq
    exact mem_cmpBetween.2 ⟨hEsub h1, hEsub h2, h3⟩
  set k₁ : (K × K) × (K × K) → ℝ := fun q => (#(matchSet P (motK q).1 (motK q).2) : ℝ) with hk₁
  set k₂ : (K × K) × (K × K) → ℝ := fun q =>
    (#(matchSet P (motK (q.1, q.2.swap)).1 (motK (q.1, q.2.swap)).2) : ℝ) with hk₂
  set ends₁ := (cmpBetween P.offDiag P.offDiag).filter fun q => k₁ q < K₀ with hends₁
  set ends₂ := (cmpBetween P.offDiag P.offDiag).filter fun q => k₂ q < K₀ with hends₂
  set 𝒥 : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K →
      Finset (Finset (HeightOneSpectrum (𝓞 K))) := fun i =>
    i.1.powerset.filter fun J => #(i.1 \ J) ≤ 3 * b₀ with h𝒥
  set 𝒬 : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K →
      Finset (HeightOneSpectrum (𝓞 K)) → Finset ((K × K) × (K × K)) := fun i J =>
    (cmpBetween E E).filter fun q => q.1.1 ∈ Cf i ∧ q.1.2 ∈ Vf i.1 ∧
      (∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j q.1.1 → ¬ SameRes hK a 𝔭 j q.1.1 q.1.2) ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.1.1) ∧ (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.1) ∧
      (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 q.2.2) ∧ K₀ ≤ k₁ q ∧ K₀ ≤ k₂ q with h𝒬
  -- every comparison is an end or lies in some `𝒬 i J`
  have hcover : cmpBetween E E ⊆ ends₁ ∪ ends₂ ∪ R.biUnion fun i => (𝒥 i).biUnion (𝒬 i) := by
    intro q hq
    by_cases h1 : k₁ q < K₀
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hcmpP hq, h1⟩))
    by_cases h2 : k₂ q < K₀
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hcmpP hq, h2⟩))
    refine mem_union_right _ ?_
    obtain ⟨hq1, hq2, -⟩ := mem_cmpBetween.1 hq
    obtain ⟨i, hi, hx, -, hyV, -, hs⟩ := hmemE q.1 hq1
    obtain ⟨i', hi', hx', hy', -⟩ := hmemE q.2 hq2
    set J := i.1.filter fun 𝔭 => ¬ Outlier hK a z₀ 𝔭 q.1.1 ∧ ¬ Outlier hK a z₀ 𝔭 q.2.1 ∧
      ¬ Outlier hK a z₀ 𝔭 q.2.2 with hJ
    have hJ𝒥 : J ∈ 𝒥 i := by
      refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
      have hsub : i.1 \ J ⊆ (G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 q.1.1) ∪
          (G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 q.2.1) ∪
          (G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 q.2.2) := by
        intro 𝔭 h𝔭
        obtain ⟨h𝔭i, h𝔭J⟩ := mem_sdiff.1 h𝔭
        have hG := (hR i hi).1 h𝔭i
        rw [hJ, mem_filter] at h𝔭J
        simp only [mem_union, mem_filter]
        by_contra hc
        push Not at hc
        exact h𝔭J ⟨h𝔭i, hc.1.1 hG, hc.1.2 hG, hc.2 hG⟩
      have e1 := hout _ (hCf i hi hx)
      have e2 := hout _ (hCf i' hi' hx')
      have e3 := hout _ (hYP₁ hy')
      have := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      omega
    refine mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨J, hJ𝒥, mem_filter.2 ⟨hq, hx, hyV, hs, ?_, ?_, ?_,
      not_lt.1 h1, not_lt.1 h2⟩⟩⟩
    · intro 𝔭 h𝔭; exact ((mem_filter.1 h𝔭).2).1
    · intro 𝔭 h𝔭; exact ((mem_filter.1 h𝔭).2).2.1
    · intro 𝔭 h𝔭; exact ((mem_filter.1 h𝔭).2).2.2
  -- the ends
  have he₁ : (#ends₁ : ℝ) ≤ CG * #P ^ 3 * (4 + 6 * Real.log (K₀ / 2)) :=
    card_cmp_lt_le hCG (hGK _) hK₀
  have he₂ : (#ends₂ : ℝ) ≤ CG * #P ^ 3 * (4 + 6 * Real.log (K₀ / 2)) :=
    card_cmp_swap_lt_le hCG (hGK _) hK₀
  -- one class, one sublist
  have hpiece : ∀ i ∈ R, ∀ J ∈ 𝒥 i, (#(𝒬 i J) : ℝ) ≤
      (√2 + 2) * cE * #(Cf i) * #P ^ 2 * L ^ (-25 : ℝ) + (2 + L ^ (A * b)) * cE * #P ^ 3 / K₀ := by
    intro i hi J hJ
    obtain ⟨hJsub, hJsd⟩ := mem_filter.1 hJ
    have hJi := mem_powerset.1 hJsub
    obtain ⟨hVP, hVout, hVcls⟩ := hV i hi
    exact card_piece_le ha hYP (fun z hz => hP₁P (hCf i hi hz)) hJi (hpred i hi) hL hA
      (fun 𝔭 h𝔭 => hp 𝔭 ((hR i hi).1 h𝔭)) (hR i hi).2 hJsd hC₁ (hrem i hi)
      (h175 i hi J hJi) (fun y hy => hVcls y hy J hJi _) hCG hGK hK₀ (𝒬 i J) (by
        intro q hq
        obtain ⟨hq, hx, hyV, hs, hxJ, hx'J, hy'J, hk1, hk2⟩ := mem_filter.1 hq
        obtain ⟨-, hq2, -⟩ := mem_cmpBetween.1 hq
        obtain ⟨i', -, -, hy'Y, -⟩ := hmemE q.2 hq2
        refine ⟨hcmpP hq, hx, hyV, hy'Y, hxJ, fun 𝔭 h𝔭 => hVout _ hyV 𝔭 (hJi h𝔭), hx'J, hy'J,
          fun 𝔭 h𝔭 j => hs 𝔭 (hJi h𝔭) j (nInt_of_not_outlier (hxJ 𝔭 h𝔭) j), hk1, hk2⟩)
  have hJcard : ∀ i ∈ R, (#(𝒥 i) : ℝ) ≤ 2 ^ b := by
    intro i hi
    have h1 : #(𝒥 i) ≤ 2 ^ #i.1 := (card_filter_le _ _).trans (card_powerset _).le
    have h2 : 2 ^ #i.1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (hR i hi).2
    exact_mod_cast h1.trans h2
  have hsumC : ∑ i ∈ R, (#(Cf i) : ℝ) ≤ #P := by
    have h := card_biUnion (s := R) (t := Cf) hdisj
    have h2 : #(R.biUnion Cf) ≤ #P :=
      card_le_card (biUnion_subset.2 fun i hi => (hCf i hi).trans hP₁P)
    rw [h] at h2
    exact_mod_cast h2
  have hL0 : 0 < L := by linarith
  have hcE0 : 0 ≤ cE := by positivity
  have hsingle : 0 ≤ (2 + L ^ (A * b)) * cE * #P ^ 3 / K₀ := by
    have : 0 < K₀ := by linarith
    positivity
  have hrep0 : ∀ i, 0 ≤ (√2 + 2) * cE * #(Cf i) * #P ^ 2 * L ^ (-25 : ℝ) := fun i => by
    positivity
  have hmid : ∑ i ∈ R, ∑ J ∈ 𝒥 i, (#(𝒬 i J) : ℝ) ≤ 2 ^ b * ((√2 + 2) * cE * #P ^ 3 *
      L ^ (-25 : ℝ) + #R * ((2 + L ^ (A * b)) * cE * #P ^ 3 / K₀)) := by
    calc ∑ i ∈ R, ∑ J ∈ 𝒥 i, (#(𝒬 i J) : ℝ)
        ≤ ∑ i ∈ R, ∑ J ∈ 𝒥 i, ((√2 + 2) * cE * #(Cf i) * #P ^ 2 * L ^ (-25 : ℝ) +
            (2 + L ^ (A * b)) * cE * #P ^ 3 / K₀) :=
          sum_le_sum fun i hi => sum_le_sum fun J hJ => hpiece i hi J hJ
      _ = ∑ i ∈ R, (#(𝒥 i) : ℝ) * ((√2 + 2) * cE * #(Cf i) * #P ^ 2 * L ^ (-25 : ℝ) +
            (2 + L ^ (A * b)) * cE * #P ^ 3 / K₀) := by
          simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ R, (2 : ℝ) ^ b * ((√2 + 2) * cE * #(Cf i) * #P ^ 2 * L ^ (-25 : ℝ) +
            (2 + L ^ (A * b)) * cE * #P ^ 3 / K₀) := by
          refine sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_right (hJcard i hi) (add_nonneg (hrep0 i) hsingle)
      _ = 2 ^ b * ((√2 + 2) * cE * #P ^ 2 * L ^ (-25 : ℝ) * ∑ i ∈ R, (#(Cf i) : ℝ) +
            #R * ((2 + L ^ (A * b)) * cE * #P ^ 3 / K₀)) := by
          rw [← mul_sum, sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
          congr 2
          refine sum_congr rfl fun i _ => ?_
          ring
      _ ≤ 2 ^ b * ((√2 + 2) * cE * #P ^ 2 * L ^ (-25 : ℝ) * #P +
            #R * ((2 + L ^ (A * b)) * cE * #P ^ 3 / K₀)) := by
          gcongr
      _ = _ := by ring
  have hcard : (#(cmpBetween E E) : ℝ) ≤ #ends₁ + #ends₂ +
      ∑ i ∈ R, ∑ J ∈ 𝒥 i, (#(𝒬 i J) : ℝ) := by
    have h1 := card_le_card hcover
    have h2 := card_union_le (ends₁ ∪ ends₂) (R.biUnion fun i => (𝒥 i).biUnion (𝒬 i))
    have h3 := card_union_le ends₁ ends₂
    have h4 : #(R.biUnion fun i => (𝒥 i).biUnion (𝒬 i)) ≤ ∑ i ∈ R, ∑ J ∈ 𝒥 i, #(𝒬 i J) :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
    have h5 : #(cmpBetween E E) ≤ #ends₁ + #ends₂ + ∑ i ∈ R, ∑ J ∈ 𝒥 i, #(𝒬 i J) := by omega
    exact_mod_cast h5
  calc (#(cmpBetween E E) : ℝ) ≤ #ends₁ + #ends₂ + ∑ i ∈ R, ∑ J ∈ 𝒥 i, (#(𝒬 i J) : ℝ) := hcard
    _ ≤ _ := by linarith

/-- A class with a list containing the place `𝔭` lies among the outliers at `𝔭` or in one child
of a ball there ("the removed class has mass at most `2S^{−η}`, since this already holds for each
single-coordinate class including outliers"). -/
theorem card_sameLabel_le {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P S : Finset K} (hSP : S ⊆ P)
    {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x : K}
    (hS : ∀ z ∈ S, SameLabel hK a z₀ 𝔭 c x z) {M : ℝ} (hM0 : 0 ≤ M)
    (hout : (#(P.filter fun y => Outlier hK a z₀ 𝔭 y) : ℝ) ≤ 2 * M)
    (hchild : NInt hK a z₀ 𝔭 c x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 c y ∧ SameRes hK a 𝔭 c x y) : ℝ) ≤ M) :
    (#S : ℝ) ≤ 2 * M := by
  classical
  by_cases hx : Outlier hK a z₀ 𝔭 x
  · have hsub : S ⊆ P.filter fun y => Outlier hK a z₀ 𝔭 y := by
      intro z hz
      refine mem_filter.2 ⟨hSP hz, ?_⟩
      rcases hS z hz with h | h
      · exact h.2
      · exact absurd hx h.1
    exact (Nat.cast_le.2 (card_le_card hsub)).trans hout
  · have hsub : S ⊆ P.filter fun y => NInt hK a z₀ 𝔭 c y ∧ SameRes hK a 𝔭 c x y := by
      intro z hz
      refine mem_filter.2 ⟨hSP hz, ?_⟩
      rcases hS z hz with h | h
      · exact absurd h.1 hx
      · exact ⟨nInt_of_not_outlier h.2.1 c, h.2.2⟩
    have := (Nat.cast_le.2 (card_le_card hsub)).trans (hchild (nInt_of_not_outlier hx c))
    linarith

theorem pieces_subset_offDiag {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P : Finset K}
    {R : Finset (Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K)}
    {Cf : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K → Finset K}
    {Y : Finset K} {Vf : Finset (HeightOneSpectrum (𝓞 K)) → Finset K}
    (hCf : ∀ i ∈ R, Cf i ⊆ P) (hYP : Y ⊆ P) : pieces hK a z₀ R Cf Y Vf ⊆ P.offDiag := by
  intro σ hσ
  obtain ⟨i, hi, hσ⟩ := mem_biUnion.1 hσ
  obtain ⟨hσ, -, hne, -⟩ := mem_filter.1 hσ
  obtain ⟨h1, h2⟩ := mem_product.1 hσ
  exact mem_offDiag.2 ⟨hCf i hi h1, hYP h2, hne⟩

/-- The segments number at least (points removed) × (partners per first point). -/
theorem card_pieces_ge {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K}
    (R : Finset (Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K))
    (Cf : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K → Finset K)
    (Y : Finset K) (Vf : Finset (HeightOneSpectrum (𝓞 K)) → Finset K)
    (hdisj : ∀ i ∈ R, ∀ i' ∈ R, i ≠ i' → Disjoint (Cf i) (Cf i')) {m : ℝ}
    (hm : ∀ i ∈ R, ∀ x ∈ Cf i, m ≤ #(Y.filter fun y => y ∈ Vf i.1 ∧ x ≠ y ∧
        ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y)) :
    (∑ i ∈ R, (#(Cf i) : ℝ)) * m ≤ #(pieces hK a z₀ R Cf Y Vf) := by
  classical
  have hdisj' : ∀ i ∈ R, ∀ i' ∈ R, i ≠ i' →
      Disjoint ((Cf i ×ˢ Y).filter fun σ => σ.2 ∈ Vf i.1 ∧ σ.1 ≠ σ.2 ∧
        ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j σ.1 → ¬ SameRes hK a 𝔭 j σ.1 σ.2)
      ((Cf i' ×ˢ Y).filter fun σ => σ.2 ∈ Vf i'.1 ∧ σ.1 ≠ σ.2 ∧
        ∀ 𝔭 ∈ i'.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j σ.1 → ¬ SameRes hK a 𝔭 j σ.1 σ.2) := by
    intro i hi i' hi' hne
    refine disjoint_left.2 fun σ h1 h2 => ?_
    have a1 := (mem_product.1 (mem_filter.1 h1).1).1
    have a2 := (mem_product.1 (mem_filter.1 h2).1).1
    exact disjoint_left.1 (hdisj i hi i' hi' hne) a1 a2
  unfold pieces
  rw [card_biUnion hdisj', Nat.cast_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hcount : #((Cf i ×ˢ Y).filter fun σ => σ.2 ∈ Vf i.1 ∧ σ.1 ≠ σ.2 ∧
      ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j σ.1 → ¬ SameRes hK a 𝔭 j σ.1 σ.2) =
      ∑ x ∈ Cf i, #(Y.filter fun y => y ∈ Vf i.1 ∧ x ≠ y ∧
        ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  rw [hcount, Nat.cast_sum]
  calc (#(Cf i) : ℝ) * m = ∑ _x ∈ Cf i, m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun x hx => hm i hi x hx

/-- "There are at most `S^{Ab}` classes removed, since each has mass `> S^D/q ≥ S^{−Ab}`." -/
theorem card_le_of_heavy {ι : Type*} {R : Finset ι} {f q : ι → ℝ} {n M : ℝ} (hn : 0 < n)
    (hM : 0 ≤ M) (hq : ∀ i ∈ R, q i ≤ M) (hf0 : ∀ i ∈ R, 0 ≤ f i)
    (hheavy : ∀ i ∈ R, n ≤ q i * f i) (hsum : ∑ i ∈ R, f i ≤ n) : (#R : ℝ) ≤ M := by
  have h1 : (#R : ℝ) * n ≤ M * n := by
    calc (#R : ℝ) * n = ∑ _i ∈ R, n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ R, q i * f i := sum_le_sum hheavy
      _ ≤ ∑ i ∈ R, M * f i :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hq i hi) (hf0 i hi)
      _ = M * ∑ i ∈ R, f i := by rw [mul_sum]
      _ ≤ M * n := mul_le_mul_of_nonneg_left hsum hM
  exact le_of_mul_le_mul_right h1 hn

/-- The bound of `card_cmp_removed_le` at `K₀ = L^{2Ab+3}`, with at most `L^{Ab}` removed classes:
`O_b(n³ (1 + log L))`. -/
theorem cmp_bound_le {n L A CG r : ℝ} {b : ℕ} (hn : 0 ≤ n) (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hCG : 0 ≤ CG) (hr : r ≤ L ^ (A * b)) :
    2 * (CG * n ^ 3 * (4 + 6 * Real.log (L ^ (2 * (A * b) + 3) / 2))) +
      2 ^ b * ((√2 + 2) * (CG * (4 + 6 * L)) * n ^ 3 * L ^ (-25 : ℝ) +
        r * ((2 + L ^ (A * b)) * (CG * (4 + 6 * L)) * n ^ 3 / L ^ (2 * (A * b) + 3))) ≤
    n ^ 3 * (CG * (8 + 2 ^ b * (10 * (√2 + 2) + 30)) +
      12 * CG * (2 * (A * b) + 3) * Real.log L) := by
  have hL0 : 0 < L := by linarith
  have hAb : 0 ≤ A * b := mul_nonneg hA (Nat.cast_nonneg b)
  have hM1 : 1 ≤ L ^ (A * b) := Real.one_le_rpow hL hAb
  have hK : L ^ (2 * (A * b) + 3) = L ^ (A * b) * L ^ (A * b) * L ^ 3 := by
    rw [show 2 * (A * b) + 3 = A * b + A * b + ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_natCast]
  have hK0 : 0 < L ^ (2 * (A * b) + 3) := Real.rpow_pos_of_pos hL0 _
  have hlog : Real.log (L ^ (2 * (A * b) + 3) / 2) ≤ (2 * (A * b) + 3) * Real.log L := by
    rw [← Real.log_rpow hL0]
    exact Real.log_le_log (div_pos hK0 two_pos) (by linarith)
  have h25 : L ^ (-25 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h25' : 0 ≤ L ^ (-25 : ℝ) := Real.rpow_nonneg hL0.le _
  have h24 : L * L ^ (-25 : ℝ) ≤ 1 := by
    have h := Real.rpow_add hL0 1 (-25)
    rw [Real.rpow_one] at h
    rw [← h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hfirst : (4 + 6 * L) * L ^ (-25 : ℝ) ≤ 10 := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL3 : L ≤ L ^ 3 := by nlinarith
  have hc : 0 ≤ CG * n ^ 3 := mul_nonneg hCG (pow_nonneg hn 3)
  have hsecond : r * ((2 + L ^ (A * b)) * (CG * (4 + 6 * L)) * n ^ 3 /
      L ^ (2 * (A * b) + 3)) ≤ 30 * CG * n ^ 3 := by
    rw [hK]
    have hden : 0 < L ^ (A * b) * L ^ (A * b) * L ^ 3 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hL0 3)
    rw [mul_div_assoc', div_le_iff₀ hden]
    have e1 : r * (2 + L ^ (A * b)) ≤ L ^ (A * b) * (3 * L ^ (A * b)) :=
      mul_le_mul hr (by linarith) (by linarith) (by linarith)
    have e2 : 4 + 6 * L ≤ 10 * L ^ 3 := by linarith
    have h1 : r * (2 + L ^ (A * b)) * (4 + 6 * L) ≤ 30 * (L ^ (A * b) * L ^ (A * b) * L ^ 3) := by
      calc r * (2 + L ^ (A * b)) * (4 + 6 * L) ≤
            L ^ (A * b) * (3 * L ^ (A * b)) * (10 * L ^ 3) :=
            mul_le_mul e1 e2 (by linarith) (mul_nonneg (by linarith) (by linarith))
        _ = 30 * (L ^ (A * b) * L ^ (A * b) * L ^ 3) := by ring
    calc r * ((2 + L ^ (A * b)) * (CG * (4 + 6 * L)) * n ^ 3) =
          (r * (2 + L ^ (A * b)) * (4 + 6 * L)) * (CG * n ^ 3) := by ring
      _ ≤ (30 * (L ^ (A * b) * L ^ (A * b) * L ^ 3)) * (CG * n ^ 3) :=
          mul_le_mul_of_nonneg_right h1 hc
      _ = 30 * CG * n ^ 3 * (L ^ (A * b) * L ^ (A * b) * L ^ 3) := by ring
  have hthird : (√2 + 2) * (CG * (4 + 6 * L)) * n ^ 3 * L ^ (-25 : ℝ) ≤
      (√2 + 2) * CG * 10 * n ^ 3 := by
    have hc' : 0 ≤ (√2 + 2) * CG * n ^ 3 :=
      mul_nonneg (mul_nonneg (by positivity) hCG) (pow_nonneg hn 3)
    calc (√2 + 2) * (CG * (4 + 6 * L)) * n ^ 3 * L ^ (-25 : ℝ) =
          ((√2 + 2) * CG * n ^ 3) * ((4 + 6 * L) * L ^ (-25 : ℝ)) := by ring
      _ ≤ ((√2 + 2) * CG * n ^ 3) * 10 := mul_le_mul_of_nonneg_left hfirst hc'
      _ = _ := by ring
  have hlogpart : 2 * (CG * n ^ 3 * (4 + 6 * Real.log (L ^ (2 * (A * b) + 3) / 2))) ≤
      2 * (CG * n ^ 3 * (4 + 6 * ((2 * (A * b) + 3) * Real.log L))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc) (by norm_num)
  have h2b : (0 : ℝ) ≤ 2 ^ b := by positivity
  calc _ ≤ 2 * (CG * n ^ 3 * (4 + 6 * ((2 * (A * b) + 3) * Real.log L))) +
        2 ^ b * ((√2 + 2) * CG * 10 * n ^ 3 + 30 * CG * n ^ 3) :=
        add_le_add hlogpart (mul_le_mul_of_nonneg_left (add_le_add hthird hsecond) h2b)
    _ = _ := by ring

/-- The small terms of the partner count tend to `0`. -/
theorem eventually_small_terms {β η cV : ℝ} (b : ℕ) (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ L : ℝ in Filter.atTop, 2 * L ^ (-β) + 2 * L ^ (-η) +
      cV * (L ^ (-η) + L ^ (-(1 / 2000 : ℝ))) + 2 * b * L ^ (-η) < 1 / 4 := by
  have e1 := tendsto_rpow_neg_atTop hβ
  have e2 := tendsto_rpow_neg_atTop hη
  have e3 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2000)
  have h := (((e1.const_mul 2).add (e2.const_mul 2)).add ((e2.add e3).const_mul cV)).add
    (e2.const_mul (2 * (b : ℝ)))
  simp only [mul_zero, add_zero] at h
  exact (tendsto_order.1 h).2 _ (by norm_num)

/-- The numerical end of Section 17.4: `c₁ + c₂ log L < √L · L^{−2β}` for large `L`, when
`β < 1/100`. -/
theorem eventually_log_lt_rpow {β c₁ c₂ : ℝ} (hβ : β < 1 / 100) (hc₂ : 0 ≤ c₂) :
    ∀ᶠ L : ℝ in Filter.atTop, c₁ + c₂ * Real.log L < √L * L ^ (-(2 * β)) := by
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, |c₁| + 10 * c₂ + 1 ≤ L ^ (19 / 50 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 50)).eventually_ge_atTop _
  filter_upwards [h1, Filter.eventually_ge_atTop 1] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hlog : Real.log L ≤ L ^ (1 / 10 : ℝ) / (1 / 10) := Real.log_le_rpow_div hL0.le (by norm_num)
  have h01 : 1 ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have h3 : 1 ≤ L ^ (1 / 50 - 2 * β) := Real.one_le_rpow hL1 (by linarith)
  have hsplit : √L * L ^ (-(2 * β)) =
      L ^ (19 / 50 : ℝ) * L ^ (1 / 10 : ℝ) * L ^ (1 / 50 - 2 * β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  have hpos : 0 < L ^ (19 / 50 : ℝ) * L ^ (1 / 10 : ℝ) := by positivity
  rw [hsplit]
  calc c₁ + c₂ * Real.log L ≤ |c₁| + c₂ * (L ^ (1 / 10 : ℝ) / (1 / 10)) :=
        add_le_add (le_abs_self c₁) (mul_le_mul_of_nonneg_left hlog hc₂)
    _ = |c₁| + 10 * c₂ * L ^ (1 / 10 : ℝ) := by ring
    _ ≤ (|c₁| + 10 * c₂) * L ^ (1 / 10 : ℝ) := by nlinarith [abs_nonneg c₁]
    _ < L ^ (19 / 50 : ℝ) * L ^ (1 / 10 : ℝ) := by nlinarith
    _ ≤ L ^ (19 / 50 : ℝ) * L ^ (1 / 10 : ℝ) * L ^ (1 / 50 - 2 * β) := by nlinarith

theorem cOf_filter {ι : Type*} [DecidableEq ι] {G : Finset ι} {c : ι → Fin 2} {𝔭 : ι}
    (h𝔭 : 𝔭 ∈ G) : cOf (G.filter fun q => c q = 1) 𝔭 = c 𝔭 := by
  unfold cOf
  split_ifs with h
  · exact ((mem_filter.1 h).2).symm
  · have hc : c 𝔭 ≠ 1 := fun hc => h (mem_filter.2 ⟨h𝔭, hc⟩)
    revert hc
    generalize c 𝔭 = j
    fin_cases j <;> simp

/-- **The contradiction of Section 17.4.** Suppose the greedy removal of heavy classes stops after
removing at least `nL^{−β}` points. The segments from the removed classes to the remainder
number `≫ n² L^{−β}`, by the partner count, and their comparisons are `O_b(n³ log L)`
(`card_cmp_removed_le`, `cmp_bound_le`); the rectangle bound `|E|² ≤ D(P) · #cmp(E, E)` with
`D(P) ≤ Cn/√L` then fails for large `L`. -/
theorem false_of_removed {K : IntermediateField ℚ ℂ} [NumberField K]
    [DecidableEq (HeightOneSpectrum (𝓞 K))] {hK : ConjStable K}
    {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0)
    {P P₁ : Finset K} (hP₁P : P₁ ⊆ P) {G : Finset (HeightOneSpectrum (𝓞 K))}
    {A Cs C₁ η β cV C CG : ℝ} {b b₀ : ℕ}
    (hn : 4 ≤ (#P : ℝ)) (hL2 : 2 ≤ Real.log (2 * #P)) (hA : 0 ≤ A)
    (hp : ∀ 𝔭 ∈ G, 1 ≤ (resChar 𝔭.asIdeal : ℝ) ∧
      (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A)
    (hout : ∀ x ∈ P₁, #(G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x) ≤ b₀)
    (hC₁ : A * (3 * b₀ : ℕ) ≤ C₁)
    (hOut : ∀ 𝔭 ∈ G, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
      2 * #P * Real.log (2 * #P) ^ (-η))
    (hChild : ∀ 𝔭 ∈ G, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
      (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
        #P * Real.log (2 * #P) ^ (-η))
    (hP₁ : (#(P \ P₁) : ℝ) ≤ #P * Real.log (2 * #P) ^ (-β))
    (Vf : Finset (HeightOneSpectrum (𝓞 K)) → Finset K)
    (hV : ∀ J ⊆ G, #J ≤ b → Vf J ⊆ P ∧ (∀ y ∈ Vf J, ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) ∧
      (#(P \ Vf J) : ℝ) ≤ cV * #P * (Real.log (2 * #P) ^ (-η) +
        Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))) ∧
      ∀ y ∈ Vf J, ∀ I ⊆ J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        (#(jcls hK a z₀ P I c y) : ℝ) ≤
          #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ))
    (hFD : FewDistances C (P.image (algebraMap K ℂ)))
    (hCG : 0 ≤ CG) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG)
    (hsmall : 2 * Real.log (2 * #P) ^ (-β) + 2 * Real.log (2 * #P) ^ (-η) +
      cV * (Real.log (2 * #P) ^ (-η) + Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))) +
      2 * b * Real.log (2 * #P) ^ (-η) < 1 / 4)
    (hmain : 4 * max C 0 * (CG * (8 + 2 ^ b * (10 * (√2 + 2) + 30))) +
      4 * max C 0 * (12 * CG * (2 * (A * b) + 3)) * Real.log (Real.log (2 * #P)) <
        √(Real.log (2 * #P)) * Real.log (2 * #P) ^ (-(2 * β)))
    (R : Finset (Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K))
    (Cf : Finset (HeightOneSpectrum (𝓞 K)) × Finset (HeightOneSpectrum (𝓞 K)) × K → Finset K)
    (hRK : R ⊆ (G.powerset.filter fun J => #J ≤ b) ×ˢ G.powerset ×ˢ P₁)
    (hCf : ∀ i ∈ R, Cf i ⊆ P₁)
    (hdisj : ∀ i ∈ R, ∀ i' ∈ R, i ≠ i' → Disjoint (Cf i) (Cf i'))
    (hpred : ∀ i ∈ R, ∀ z ∈ Cf i, ∀ 𝔭 ∈ i.1, SameLabel hK a z₀ 𝔭 (cOf i.2.1 𝔭) i.2.2 z)
    (hrem : ∀ i ∈ R, #P * Real.log (2 * #P) ^ ((max Cs 0 + 4 * C₁ + 100) + C₁ + 100) <
      (∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) * #(Cf i))
    (hN : #P * Real.log (2 * #P) ^ (-β) ≤ ∑ i ∈ R, (#(Cf i) : ℝ))
    (hlast : ∃ i₀ ∈ R, ∑ i ∈ R.erase i₀, (#(Cf i) : ℝ) < #P * Real.log (2 * #P) ^ (-β))
    (hmax : ∀ i ∈ R, ∀ k ∈ (G.powerset.filter fun J => #J ≤ b) ×ˢ G.powerset ×ˢ P₁,
      (∏ 𝔭 ∈ k.1, (resChar 𝔭.asIdeal : ℝ)) *
        #((P₁ \ R.biUnion Cf).filter fun y =>
          ∀ 𝔭 ∈ k.1, SameLabel hK a z₀ 𝔭 (cOf k.2.1 𝔭) k.2.2 y) ≤
      (∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) * #(Cf i)) :
    False := by
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < #P := by linarith
  have hC₁0 : 0 ≤ C₁ := le_trans (by positivity) hC₁
  set De := (max Cs 0 + 4 * C₁ + 100) + C₁ + 100 with hDe
  have hDe0 : 0 ≤ De := by have := le_max_right Cs 0; linarith
  have hLD : 1 ≤ L ^ De := Real.one_le_rpow hL1 hDe0
  have hRmem : ∀ i ∈ R, i.1 ⊆ G ∧ #i.1 ≤ b ∧ i.2.1 ⊆ G ∧ i.2.2 ∈ P₁ := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.1 (hRK hi)
    obtain ⟨h3, h4⟩ := mem_product.1 h2
    obtain ⟨h5, h6⟩ := mem_filter.1 h1
    exact ⟨mem_powerset.1 h5, h6, mem_powerset.1 h3, h4⟩
  set Y := P₁ \ R.biUnion Cf with hY
  have hYP₁ : Y ⊆ P₁ := sdiff_subset
  have hYP : Y ⊆ P := hYP₁.trans hP₁P
  have hCfP : ∀ i ∈ R, Cf i ⊆ P := fun i hi => (hCf i hi).trans hP₁P
  -- (17.5), from the maximization
  have h175 : ∀ i ∈ R, ∀ J ⊆ i.1, ∀ y ∈ Y, (∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) →
      (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) * #(jcls hK a z₀ Y J (cOf i.2.1) y) ≤
        (∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) * #(Cf i) := by
    intro i hi J hJ y hy hyJ
    obtain ⟨hiG, hib, hTG, -⟩ := hRmem i hi
    have hk : (J, i.2.1, y) ∈ (G.powerset.filter fun J => #J ≤ b) ×ˢ G.powerset ×ˢ P₁ :=
      mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 (hJ.trans hiG), (card_le_card hJ).trans hib⟩,
        mem_product.2 ⟨mem_powerset.2 hTG, hYP₁ hy⟩⟩
    refine le_trans ?_ (hmax i hi _ hk)
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
    obtain ⟨hzY, hz⟩ := mem_jcls.1 hz
    exact mem_filter.2 ⟨hzY, fun 𝔭 h𝔭 => Or.inr ⟨hyJ 𝔭 h𝔭, (hz 𝔭 h𝔭).1, (hz 𝔭 h𝔭).2⟩⟩
  have hVi : ∀ i ∈ R, Vf i.1 ⊆ P ∧ (∀ y ∈ Vf i.1, ∀ 𝔭 ∈ i.1, ¬ Outlier hK a z₀ 𝔭 y) ∧
      ∀ y ∈ Vf i.1, ∀ I ⊆ i.1, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        (#(jcls hK a z₀ P I c y) : ℝ) ≤ #P * L ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := by
    intro i hi
    obtain ⟨h1, h2, -, h4⟩ := hV i.1 (hRmem i hi).1 (hRmem i hi).2.1
    exact ⟨h1, h2, h4⟩
  -- the comparisons
  have hAb : 0 ≤ A * b := mul_nonneg hA (Nat.cast_nonneg b)
  have hK₀2 : 2 ≤ L ^ (2 * (A * b) + 3) := by
    have : L ^ (1 : ℝ) ≤ L ^ (2 * (A * b) + 3) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_one] at this
    linarith
  have hcmp := card_cmp_removed_le ha hP₁P hYP₁ hL1 hA hp hout hC₁ R Cf Vf
    (fun i hi => ⟨(hRmem i hi).1, (hRmem i hi).2.1⟩) hCf hdisj hpred hrem h175 hVi hCG hGK hK₀2
  -- the number of removed classes
  have hsumC : ∑ i ∈ R, (#(Cf i) : ℝ) ≤ #P := by
    have h := card_biUnion (s := R) (t := Cf) hdisj
    have h2 : #(R.biUnion Cf) ≤ #P := card_le_card (biUnion_subset.2 hCfP)
    rw [h] at h2
    exact_mod_cast h2
  have hRcard : (#R : ℝ) ≤ L ^ (A * b) := by
    refine card_le_of_heavy (f := fun i => (#(Cf i) : ℝ))
      (q := fun i => ∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) hn0 (Real.rpow_nonneg hL0.le _) ?_
      (fun i _ => Nat.cast_nonneg _) ?_ hsumC
    · intro i hi
      exact prod_le_rpow_mul hL1 (fun 𝔭 h𝔭 => ⟨by linarith [(hp 𝔭 ((hRmem i hi).1 h𝔭)).1],
        (hp 𝔭 ((hRmem i hi).1 h𝔭)).2⟩) hA (hRmem i hi).2.1
    · intro i hi
      have := hrem i hi
      have h2 : (#P : ℝ) ≤ #P * L ^ De := le_mul_of_one_le_right hn0.le hLD
      show (#P : ℝ) ≤ (∏ 𝔭 ∈ i.1, (resChar 𝔭.asIdeal : ℝ)) * #(Cf i)
      linarith
  have hU := cmp_bound_le (n := (#P : ℝ)) (b := b) hn0.le hL1 hA hCG hRcard
  have hX := hcmp.trans hU
  -- the remainder is most of `P`
  obtain ⟨i₀, hi₀, hlast⟩ := hlast
  have hM0 : 0 ≤ (#P : ℝ) * L ^ (-η) := mul_nonneg hn0.le (Real.rpow_nonneg hL0.le _)
  have hCi₀ : (#(Cf i₀) : ℝ) ≤ 2 * (#P * L ^ (-η)) := by
    obtain ⟨hiG, -, -, hxP₁⟩ := hRmem i₀ hi₀
    rcases i₀.1.eq_empty_or_nonempty with h0 | ⟨𝔭, h𝔭⟩
    · exfalso
      have h := hrem i₀ hi₀
      rw [h0, prod_empty, one_mul] at h
      have h2 : (#(Cf i₀) : ℝ) ≤ #P := by exact_mod_cast card_le_card (hCfP i₀ hi₀)
      have h3 : (#P : ℝ) ≤ #P * L ^ De := le_mul_of_one_le_right hn0.le hLD
      linarith
    · refine card_sameLabel_le (hCfP i₀ hi₀) (fun z hz => hpred i₀ hi₀ z hz 𝔭 h𝔭) hM0 ?_ ?_
      · have := hOut 𝔭 (hiG h𝔭)
        linarith
      · exact hChild 𝔭 (hiG h𝔭) _ _ (hP₁P hxP₁)
  have hsumlt : ∑ i ∈ R, (#(Cf i) : ℝ) < #P * L ^ (-β) + 2 * (#P * L ^ (-η)) := by
    rw [← add_sum_erase R (fun i => (#(Cf i) : ℝ)) hi₀]
    linarith
  have hYcard : (#P : ℝ) - #P * L ^ (-β) - (#P * L ^ (-β) + 2 * (#P * L ^ (-η))) ≤ #Y := by
    have h1 : #Y + #(R.biUnion Cf) = #P₁ := card_sdiff_add_card_eq_card (biUnion_subset.2 hCf)
    have h2 : #(P \ P₁) + #P₁ = #P := card_sdiff_add_card_eq_card hP₁P
    have h3 : (#(R.biUnion Cf) : ℝ) = ∑ i ∈ R, (#(Cf i) : ℝ) := by
      rw [card_biUnion hdisj, Nat.cast_sum]
    have h1' : (#Y : ℝ) + #(R.biUnion Cf) = #P₁ := by exact_mod_cast h1
    have h2' : (#(P \ P₁) : ℝ) + #P₁ = #P := by exact_mod_cast h2
    linarith
  -- partners of each first point
  have hpart : ∀ i ∈ R, ∀ x ∈ Cf i, (#P : ℝ) / 2 ≤ #(Y.filter fun y => y ∈ Vf i.1 ∧ x ≠ y ∧
      ∀ 𝔭 ∈ i.1, ∀ j : Fin 2, NInt hK a z₀ 𝔭 j x → ¬ SameRes hK a 𝔭 j x y) := by
    intro i hi x hx
    obtain ⟨hiG, hib, -, -⟩ := hRmem i hi
    obtain ⟨-, hVout, hVcard, -⟩ := hV i.1 hiG hib
    have hxP : x ∈ P := hCfP i hi hx
    have h := card_partners_ge (P := P) (Y := Y) (V := Vf i.1) hYP hVout
      (M := #P * L ^ (-η)) x (fun 𝔭 h𝔭 j hj => hChild 𝔭 (hiG h𝔭) j x hxP hj) hM0
    have hib' : (#i.1 : ℝ) ≤ b := by exact_mod_cast hib
    have h2 : 2 * (#i.1 : ℝ) * (#P * L ^ (-η)) ≤ 2 * b * (#P * L ^ (-η)) := by
      have := mul_le_mul_of_nonneg_right hib' hM0
      linarith
    have hs := mul_le_mul_of_nonneg_left hsmall.le hn0.le
    linarith
  have hE := card_pieces_ge (hK := hK) (a := a) (z₀ := z₀) R Cf Y Vf hdisj hpart
  have hEsub := pieces_subset_offDiag (hK := hK) (a := a) (z₀ := z₀) (Vf := Vf) hCfP hYP
  have hrect := sq_card_le_D_mul_cmp P hEsub
  -- the rectangle bound
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  have hcardimg : #(P.image (algebraMap K ℂ)) = #P := card_image_of_injective _ hinj
  have hs : 0 < √L := Real.sqrt_pos.2 hL0
  have hDist : (D (P.image (algebraMap K ℂ)) : ℝ) ≤ max C 0 * #P / √L := by
    have h := hFD
    unfold FewDistances at h
    rw [hcardimg] at h
    refine h.trans ?_
    have : 0 ≤ (#P : ℝ) / √L := div_nonneg hn0.le hs.le
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  set E := (#(pieces hK a z₀ R Cf Y Vf) : ℝ) with hEdef
  set X := (#(cmpBetween (pieces hK a z₀ R Cf Y Vf) (pieces hK a z₀ R Cf Y Vf)) : ℝ)
    with hXdef
  set W := CG * (8 + 2 ^ b * (10 * (√2 + 2) + 30)) + 12 * CG * (2 * (A * b) + 3) * Real.log L
    with hW
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hpos1 : 0 ≤ (#P : ℝ) * L ^ (-β) * (#P / 2) :=
    mul_nonneg (mul_nonneg hn0.le (Real.rpow_nonneg hL0.le _)) (by linarith)
  have hE1 : (#P : ℝ) * L ^ (-β) * (#P / 2) ≤ E :=
    le_trans (mul_le_mul_of_nonneg_right hN (by linarith)) hE
  have hsq : ((#P : ℝ) * L ^ (-β) * (#P / 2)) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hpos1 hE1 2
  have hDX : (D (P.image (algebraMap K ℂ)) : ℝ) * X ≤ (max C 0 * #P / √L) * (#P ^ 3 * W) :=
    mul_le_mul hDist hX hX0 (div_nonneg (mul_nonneg (le_max_right _ _) hn0.le) hs.le)
  have h3 : ((#P : ℝ) * L ^ (-β) * (#P / 2)) ^ 2 * √L ≤ max C 0 * #P * (#P ^ 3 * W) := by
    have h := (hsq.trans hrect).trans hDX
    calc ((#P : ℝ) * L ^ (-β) * (#P / 2)) ^ 2 * √L ≤
          (max C 0 * #P / √L) * (#P ^ 3 * W) * √L := mul_le_mul_of_nonneg_right h hs.le
      _ = max C 0 * #P * (#P ^ 3 * W) * (√L / √L) := by ring
      _ = max C 0 * #P * (#P ^ 3 * W) := by rw [div_self hs.ne', mul_one]
  have h4 : (√L * (L ^ (-β)) ^ 2) * (#P : ℝ) ^ 4 ≤ (4 * max C 0 * W) * (#P : ℝ) ^ 4 := by
    linarith [h3]
  have h5 : √L * (L ^ (-β)) ^ 2 ≤ 4 * max C 0 * W := le_of_mul_le_mul_right h4 (pow_pos hn0 4)
  have ht2 : (L ^ (-β)) ^ 2 = L ^ (-(2 * β)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  rw [ht2, hW] at h5
  linarith

end Cases

/-- **The output of Sections 17.1 to 17.3** at `S = L`, with both coordinates `z, z̄` at each
place, for the setting of `ResidueClasses`:
* at most `L^{3η}` places of `Λ` are set aside; the others, `G`, are good;
* at each good place each coordinate is normalized (`z ↦ (z − z₀)/a`) to "a smallest ball of mass
  at least `α`. It has mass `> 1 − α` and each child has mass `< α`", with `α = L^{−η}`: the
  outliers at a good place number at most `2αn`, and each first residue class of an integral
  coordinate at most `αn`;
* "outside `O(nS^{−β})` points, each point is an outlier at most `b₀` times" (the first assertion
  of Proposition 17.1, Section 17.3), with the constant absorbed by `β`;
* for each list `J` of at most `b` good places, the set `V_J ⊆ P_J` of (17.2): its points are
  integral in both coordinates throughout `J`, it omits `≪_b n(L^{−η} + L^{−1/2000})` points, and on
  it every joint class over a sublist `I ⊆ J` in any choice of coordinates, measured on `P_I`, has
  at most `n L^{C∗}/q_I` points.
Here `β < 1/100`, as Price's `β = min(η/10, 10^{−5})`. -/
def ClassesStart : Prop :=
  ∀ C ϵ A : ℝ, 0 < ϵ → ϵ < 1 → 1 < A → ∃ (η β Cs : ℝ) (b₀ : ℕ), 0 < η ∧ η < ϵ / 4 ∧ 0 < β ∧
    β < 1 / 100 ∧ ∀ b : ℕ, ∃ (cV : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
      ∀ hK : ConjStable K, FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑Λ →
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal ∧
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        ∃ G ⊆ Λ, (#Λ : ℝ) ≤ #G + Real.log (2 * #P) ^ (3 * η) ∧
          ∃ a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K, (∀ 𝔭 c, a 𝔭 c ≠ 0) ∧
          (∀ 𝔭 ∈ G, (#(P.filter fun x => Outlier hK a z₀ 𝔭 x) : ℝ) ≤
            2 * #P * Real.log (2 * #P) ^ (-η)) ∧
          (∀ 𝔭 ∈ G, ∀ j : Fin 2, ∀ x ∈ P, NInt hK a z₀ 𝔭 j x →
            (#(P.filter fun y => NInt hK a z₀ 𝔭 j y ∧ SameRes hK a 𝔭 j x y) : ℝ) ≤
              #P * Real.log (2 * #P) ^ (-η)) ∧
          (∃ P₁ ⊆ P, (#(P \ P₁) : ℝ) ≤ #P * Real.log (2 * #P) ^ (-β) ∧
            ∀ x ∈ P₁, #(G.filter fun 𝔭 => Outlier hK a z₀ 𝔭 x) ≤ b₀) ∧
          ∀ J ⊆ G, #J ≤ b → ∃ V ⊆ P, (∀ y ∈ V, ∀ 𝔭 ∈ J, ¬ Outlier hK a z₀ 𝔭 y) ∧
            (#(P \ V) : ℝ) ≤ cV * #P * (Real.log (2 * #P) ^ (-η) +
              Real.log (2 * #P) ^ (-(1 / 2000 : ℝ))) ∧
            ∀ y ∈ V, ∀ I ⊆ J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
              (#(jcls hK a z₀ P I c y) : ℝ) ≤
                #P * Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ)

open scoped Classical in
set_option maxHeartbeats 2000000 in
/-- **Proposition 17.1 at `S = L` from Sections 17.1 to 17.3** (Section 17.4), on the
Guth–Katz theorem (`guthKatz`). With `C₁ = 6(A + 1)(b₀ + 1)`, `F₁ = C∗ + 4C₁ + 100`,
`D = F₁ + C₁ + 100`: remove maximizing heavy classes (`greedy_removal`, weights `q`, threshold
`nL^D`, stop size `nL^{−β}`). If the removal ends without a stop, the remainder is `U`. A stop
contradicts the rectangle bound (`false_of_removed`). -/
theorem residueClasses_of_start (h : ClassesStart) : ResidueClasses := by
  intro C ϵ A hϵ hϵ1 hA
  obtain ⟨η, β, Cs, b₀, hη, hηϵ, hβ, hβ1, hb⟩ := h C ϵ A hϵ hϵ1 hA
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hA0 : 0 ≤ A := by linarith
  set C₁ : ℝ := 6 * (A + 1) * (b₀ + 1) with hC₁def
  have hC₁ : A * (3 * b₀ : ℕ) ≤ C₁ := by
    rw [hC₁def]
    push_cast
    nlinarith [mul_nonneg hA0 (Nat.cast_nonneg (α := ℝ) b₀)]
  refine ⟨η, β, (max Cs 0 + 4 * C₁ + 100) + C₁ + 100, b₀, hη, hηϵ, hβ, fun b => ?_⟩
  obtain ⟨cV, n₁, hn₁⟩ := hb b
  have hAb : 0 ≤ A * b := mul_nonneg hA0 (Nat.cast_nonneg b)
  have hc₂ : 0 ≤ 4 * max C 0 * (12 * CG * (2 * (A * b) + 3)) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
      (mul_nonneg (mul_nonneg (by norm_num) hCG) (by linarith))
  have hev := ((eventually_small_terms (cV := cV) b hβ hη).and
    (eventually_log_lt_rpow (c₁ := 4 * max C 0 * (CG * (8 + 2 ^ b * (10 * (√2 + 2) + 30))))
      hβ1 hc₂)).and (Filter.eventually_ge_atTop (2 : ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max n₁ 4) ⌈Real.exp X⌉₊, ?_⟩
  intro K _ P hnP hK hFD Λ hinj hΛ
  have hn₁P : n₁ ≤ #P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnP
  have hn4 : (4 : ℝ) ≤ #P := by
    have : 4 ≤ #P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnP
    exact_mod_cast this
  have hn0 : (0 : ℝ) < #P := by linarith
  have hnX : Real.exp X ≤ #P := by
    have h1 : ⌈Real.exp X⌉₊ ≤ #P := le_trans (le_max_right _ _) hnP
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hXL : X ≤ Real.log (2 * #P) := by
    have h1 : X ≤ Real.log #P := by
      rw [← Real.log_exp X]
      exact Real.log_le_log (Real.exp_pos X) hnX
    have h2 := Real.log_le_log hn0 (by linarith : (#P : ℝ) ≤ 2 * #P)
    linarith
  obtain ⟨⟨hsmall, hmain⟩, hL2⟩ := hX _ hXL
  obtain ⟨G, hGΛ, hΛG, a, z₀, ha, hOut, hChild, ⟨P₁, hP₁P, hP₁, hout⟩, hVJ⟩ :=
    hn₁ K P hn₁P hK hFD Λ hinj hΛ
  choose! Vf hVf using hVJ
  have hL1 : 1 ≤ Real.log (2 * #P) := by linarith
  have hL0 : 0 < Real.log (2 * #P) := by linarith
  have hp : ∀ 𝔭 ∈ G, 1 ≤ (resChar 𝔭.asIdeal : ℝ) ∧
      (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A := by
    intro 𝔭 h𝔭
    obtain ⟨h1, h2, -⟩ := hΛ 𝔭 (hGΛ h𝔭)
    exact ⟨le_trans (Real.one_le_rpow hL1 hϵ.le) h1, h2⟩
  rcases greedy_removal P₁ ((G.powerset.filter fun J => #J ≤ b) ×ˢ G.powerset ×ˢ P₁)
      (fun k y => ∀ 𝔭 ∈ k.1, SameLabel hK a z₀ 𝔭 (cOf k.2.1 𝔭) k.2.2 y)
      (fun k => ∏ 𝔭 ∈ k.1, (resChar 𝔭.asIdeal : ℝ))
      (fun k _ => prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (T := #P * Real.log (2 * #P) ^ ((max Cs 0 + 4 * C₁ + 100) + C₁ + 100))
      (N := #P * Real.log (2 * #P) ^ (-β))
      (mul_nonneg hn0.le (Real.rpow_nonneg hL0.le _)) (mul_pos hn0 (Real.rpow_pos_of_pos hL0 _))
    with ⟨Y, hYP₁, hYcard, hYcls⟩ | ⟨R, Cf, hRK, hCf, hdisj, hpred, hrem, hN, hlast, hmax⟩
  · -- the removal ends without a stop: `U` is the remainder
    refine ⟨G, hGΛ, hΛG, a, z₀, ha, Y, hYP₁.trans hP₁P, ?_, fun x hx => hout x (hYP₁ hx), ?_⟩
    · have hsub : P \ Y ⊆ (P \ P₁) ∪ (P₁ \ Y) := by
        intro x hx
        obtain ⟨hxP, hxY⟩ := mem_sdiff.1 hx
        by_cases hx1 : x ∈ P₁
        · exact mem_union_right _ (mem_sdiff.2 ⟨hx1, hxY⟩)
        · exact mem_union_left _ (mem_sdiff.2 ⟨hxP, hx1⟩)
      have h1 : (#(P \ Y) : ℝ) ≤ #(P \ P₁) + #(P₁ \ Y) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith
    · intro J hJG hJb c x hx
      have hk : (J, G.filter (fun q => c q = 1), x) ∈
          (G.powerset.filter fun J => #J ≤ b) ×ˢ G.powerset ×ˢ P₁ :=
        mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 hJG, hJb⟩,
          mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), hYP₁ hx⟩⟩
      have hq0 : 0 < ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) :=
        prod_pos fun 𝔭 h𝔭 => by linarith [(hp 𝔭 (hJG h𝔭)).1]
      -- compare the two filters through their members only (their decidability instances
      -- are elaborated in different places)
      have key : ∀ S₁ S₂ : Finset K, (∀ y ∈ S₁, y ∈ S₂) →
          (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) * #S₂ ≤
            #P * Real.log (2 * #P) ^ ((max Cs 0 + 4 * C₁ + 100) + C₁ + 100) →
          (#S₁ : ℝ) ≤ #P * Real.log (2 * #P) ^ ((max Cs 0 + 4 * C₁ + 100) + C₁ + 100) /
            ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := by
        intro S₁ S₂ hsub hle
        have h1 : (#S₁ : ℝ) ≤ #S₂ := by exact_mod_cast card_le_card hsub
        rw [le_div_iff₀ hq0]
        nlinarith
      refine key _ _ ?_ (hYcls _ hk)
      intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨hy.1, fun 𝔭 h𝔭 => ?_⟩
      show SameLabel hK a z₀ 𝔭 (cOf (G.filter fun q => c q = 1) 𝔭) x y
      rw [cOf_filter (hJG h𝔭)]
      exact hy.2 𝔭 h𝔭
  · -- a stop contradicts the rectangle bound
    exact (false_of_removed ha hP₁P hn4 hL2 hA0 hp hout hC₁ hOut hChild hP₁ Vf hVf hFD hCG hGK
      hsmall hmain R Cf hRK hCf hdisj hpred hrem hN hlast hmax).elim

/-- Proposition 17.1 in the one-coordinate form that Section 17.5 uses, from Sections 17.1 to
17.3. -/
theorem smallResidueClasses_of_start (h : ClassesStart) : SmallResidueClasses :=
  smallResidueClasses_of_residueClasses (residueClasses_of_start h)

/-- **Proposition 18.1 from Proposition 16.1 and Sections 17.1 to 17.3.** -/
theorem smallDifferenceSets_of_start (h16 : LargeCharacteristics) (h17 : ClassesStart) :
    SmallDifferenceSets :=
  smallDifferenceSets_of_residueClasses h16 (smallResidueClasses_of_start h17)

/-- **Proposition 21.1 with Section 21.5**, on the theorem of Sanders, Proposition 16.1, the
output of Sections 17.1 to 17.3 and the elimination estimates (19.1), (19.2). -/
theorem exists_compressed_of_start (hSa : Sanders) (h16 : LargeCharacteristics)
    (h17 : ClassesStart) (hS : SmallSolutions) (hE : EliminationEstimate) (C : ℝ)
    {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (Module.finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_residueClasses hSa h16 (smallResidueClasses_of_start h17) hS hE C ha hρ
    hρa hε

end ArithmeticRigidity.AssertionB

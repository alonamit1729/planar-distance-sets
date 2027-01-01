/-
Section 11.2 of Price's manuscript (Hexagon 2612.03581v1): comparing masses, estimate (11.2).

"11.2. Comparing masses. Omit rectangles of area `< S^{−C−3}`, losing area at most `S^{−3}`. For
any chosen depths, measure a label's mass on its own original side. Take `v` to be the lower
median of the masses on the first side, over points. Write `D = 1000(C + 10)`. Except on
rectangles of total area `O(S^{−0.015})`, simultaneously for all depths with `v ≥ e^{−H²}`, all
but `O(S^{−0.005})` of each side as a fraction have label masses in `[vS^{−6D}, vS^{6D}]` (11.2).
Indeed choose one system of depths per tested rectangle. Call a segment bad when the larger
endpoint mass is at least `vS^{−3D}` and the smaller less than `S^{−2D}` times the larger. The
bad segments form a disjoint union of at most `2S^{C+3D}e^{H²}` rectangles, grouping by the
larger endpoint label, with the other side the union of all offending labels. In any comparison
of bad segments, match each of the source points to the same first target point, using the two
target orders. The masses at the source depths in one such match have ratio outside
`[S^{−D}, S^D]`, with larger mass at least `vS^{−4D}`. For if the larger source mass is comparable
with the first target mass to within `S^D`, compare this target mass with the smaller source
mass. For fixed rectangle pair and side pair, (5.4)–(5.5) apply. In those estimates the two
sides carrying labels can be arbitrary subsets, since their proofs only use that the total mass
on each side is at most one and that there is a partial bijection here. The repeated incidences
with those ratios cost `O(n³LS^{−D/4})`, and the singletons involving a mass `≥ vS^{−4D}` in the
middle range cost `O(n³e^{H²}S^{4D}/K₀)`. Sum over at most `4S^{2C}` choices and add the ends
globally. By the rectangle bound the bad area is `< S^{−0.02}`. Thus subject to the indicated
loss of rectangles their fraction is at most `S^{−0.005}` in each. Comparing the weak upper and
lower halves of the first side with the second now puts all but `4S^{−0.005}` of the second
within `S^{2D}` of the median. Comparing this part back with the first puts all but
`2S^{−0.005}` of the first within `S^{4D}` of the median. This gives (11.2). Choosing a failing
system on each failing rectangle proves simultaneity. Depth zero on unused coordinates permits
all sublists."

THIS FILE (Claude). Points of a field `K ⊆ ℂ`; populations are counted in points (mass times
`n`). The labels are abstract: for each system `d` of a type `𝒟` (in the application, the depths)
and rectangles `ρ, ρ'`, `lab d ρ'` labels the points of `ρ'` at the system `d` in the affine
system of `ρ'`; the partial bijection is a hypothesis.
* `badSegs A B p q v T`: the bad segments of `A × B` (`T = S^D`); `MedianOf A p v`: `v` is a
  median of the populations `p` on `A`; `MassIn T v a`: `a` is within the factor `T` of `v`.
* `lopsided_or_of_bad`: in a comparison of a bad segment, one of the two matches of the source
  points to the first target point is lopsided at the ratio `T`, with the larger population at
  least `v/T⁴`.
* `median_comparison`: the last paragraph, in one rectangle with at most `ε|A||B|` bad segments,
  `ε ≤ 1/8`: all but `4ε` of the second side within `T²` of the median, all but `4ε` of the
  first within `T⁴`.
* `card_cmp_bad_pair_le`, `card_midCmp_bad_le`: the comparisons of bad segments in the middle
  range of both target orders, by (5.4)–(5.5) (`sum_lopsided_rep_le`) and the singletons
  (`card_singBig_le`), summed over the rectangle pairs.
* `massesComparable`: **(11.2)** at `S = L = log 2n`, for at most `L^C` rectangles, `T = L^D`
  with `D ≥ 8(C + 1)` (the manuscript's `D = 1000(C + 10)` qualifies), and every system with
  median population at least `e^{−L^{1/10}} n` (the manuscript's `e^{−H²}` with `H = L^{1/200}`
  is larger): except on rectangles of total area at most `L^{−3/200}n²`, all but `4L^{−1/200}` of
  each side has populations within the factor `T⁴` of the median (the manuscript's `S^{6D}`).
  The rectangle bound is Cauchy–Schwarz on distances with `D(P) ≤ Cn/√L` (`false_of_segs`).
-/
import ArithmeticRigidity.AssertionB.LopsidedMatches
import ArithmeticRigidity.AssertionB.OutlierCounts
import ArithmeticRigidity.AssertionB.PrescribedLists
import ArithmeticRigidity.AssertionB.HeightConditions
import ArithmeticRigidity.AssertionB.GuthKatzBound

open Finset Filter

namespace ArithmeticRigidity.AssertionB

section Masses

variable {K : IntermediateField ℚ ℂ}

/-- **The bad segments** of the rectangle `A × B` (Section 11.2: "Call a segment bad when the
larger endpoint mass is at least `vS^{−3D}` and the smaller less than `S^{−2D}` times the
larger"), with the populations `p` on `A` and `q` on `B`, the median `v` and `T = S^D`. -/
noncomputable def badSegs (A B : Finset K) (p q : K → ℕ) (v T : ℝ) : Finset (K × K) :=
  (A ×ˢ B).filter fun σ => v ≤ T ^ 3 * max (p σ.1 : ℝ) (q σ.2) ∧
    T ^ 2 * min (p σ.1 : ℝ) (q σ.2) < max (p σ.1 : ℝ) (q σ.2)

/-- `v` is a median of the populations `p` on `A`: at least half of `A` on either side. -/
def MedianOf (A : Finset K) (p : K → ℕ) (v : ℝ) : Prop :=
  (#A : ℝ) ≤ 2 * #(A.filter fun x => v ≤ p x) ∧ (#A : ℝ) ≤ 2 * #(A.filter fun x => (p x : ℝ) ≤ v)

/-- The population `a` is within the factor `T` of `v`. -/
def MassIn (T v : ℝ) (a : ℕ) : Prop := v ≤ T * a ∧ (a : ℝ) ≤ T * v

noncomputable instance (T v : ℝ) (a : ℕ) : Decidable (MassIn T v a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A population within the factor `T` of `v` is within any larger factor. -/
theorem MassIn.mono {T T' v : ℝ} {a : ℕ} (hv : 0 ≤ v) (hTT' : T ≤ T') (h : MassIn T v a) :
    MassIn T' v a :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hTT' (Nat.cast_nonneg a)),
    h.2.trans (mul_le_mul_of_nonneg_right hTT' hv)⟩

/-- **A bad source segment gives a lopsided match** (Section 11.2: "The masses at the source
depths in one such match have ratio outside `[S^{−D}, S^D]`, with larger mass at least `vS^{−4D}`.
For if the larger source mass is comparable with the first target mass to within `S^D`, compare
this target mass with the smaller source mass."): for source populations `a, b` of a bad segment
and the population `c` of the first target point, one of `(a, c)`, `(b, c)` is lopsided at the
ratio `T`, with `v ≤ T⁴ · max`. -/
theorem lopsided_or_of_bad {a b c : ℕ} {v T : ℝ} (hT : 1 ≤ T)
    (hv : v ≤ T ^ 3 * max (a : ℝ) b) (hab : T ^ 2 * min (a : ℝ) b < max (a : ℝ) b) :
    (Lopsided T a c ∧ v ≤ T ^ 4 * max (a : ℝ) c) ∨
      (Lopsided T b c ∧ v ≤ T ^ 4 * max (b : ℝ) c) := by
  have hT0 : 0 < T := by linarith
  have hT3 : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rcases le_total (a : ℝ) b with hab' | hab'
  · rw [max_eq_right hab'] at hv hab
    rw [min_eq_left hab'] at hab
    by_cases hl : Lopsided T b c
    · right
      refine ⟨hl, ?_⟩
      calc v ≤ T ^ 3 * b := hv
        _ ≤ T ^ 4 * b := mul_le_mul_of_nonneg_right hT3 hb
        _ ≤ T ^ 4 * max (b : ℝ) c := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · left
      unfold Lopsided at hl ⊢
      push Not at hl
      obtain ⟨h1, -⟩ := hl
      refine ⟨Or.inr ?_, ?_⟩
      · by_contra hh
        push Not at hh
        nlinarith [mul_le_mul_of_nonneg_left hh hT0.le]
      · calc v ≤ T ^ 3 * b := hv
          _ ≤ T ^ 3 * (T * c) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = T ^ 4 * c := by ring
          _ ≤ T ^ 4 * max (a : ℝ) c :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · rw [max_eq_left hab'] at hv hab
    rw [min_eq_right hab'] at hab
    by_cases hl : Lopsided T a c
    · left
      refine ⟨hl, ?_⟩
      calc v ≤ T ^ 3 * a := hv
        _ ≤ T ^ 4 * a := mul_le_mul_of_nonneg_right hT3 ha
        _ ≤ T ^ 4 * max (a : ℝ) c := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · right
      unfold Lopsided at hl ⊢
      push Not at hl
      obtain ⟨h1, -⟩ := hl
      refine ⟨Or.inr ?_, ?_⟩
      · by_contra hh
        push Not at hh
        nlinarith [mul_le_mul_of_nonneg_left hh hT0.le]
      · calc v ≤ T ^ 3 * a := hv
          _ ≤ T ^ 3 * (T * c) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = T ^ 4 * c := by ring
          _ ≤ T ^ 4 * max (b : ℝ) c :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- A product of subsets of bad segments is at most the number of bad segments. -/
theorem card_mul_le_of_bad {A B S S' : Finset K} {p q : K → ℕ} {v T ε : ℝ}
    (hbad : (#(badSegs A B p q v T) : ℝ) ≤ ε * #A * #B)
    (h : ∀ x ∈ S, ∀ y ∈ S', (x, y) ∈ badSegs A B p q v T) :
    (#S : ℝ) * #S' ≤ ε * #A * #B := by
  have hsub : S ×ˢ S' ⊆ badSegs A B p q v T := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_product.1 hz
    exact h z.1 h1 z.2 h2
  have hc := card_le_card hsub
  rw [card_product] at hc
  calc (#S : ℝ) * #S' = ((#S * #S' : ℕ) : ℝ) := by push_cast; ring
    _ ≤ #(badSegs A B p q v T) := by exact_mod_cast hc
    _ ≤ _ := hbad

/-- **Comparing the halves** (Section 11.2: "Comparing the weak upper and lower halves of the
first side with the second now puts all but `4S^{−0.005}` of the second within `S^{2D}` of the
median. Comparing this part back with the first puts all but `2S^{−0.005}` of the first within
`S^{4D}` of the median."): in a rectangle `A × B` with at most `ε|A||B|` bad segments,
`ε ≤ 1/8`, and `v > 0` a median of the populations on `A`, all but `4ε|B|` points of `B` have
populations within the factor `T²` of `v`, and all but `4ε|A|` points of `A` within `T⁴`. -/
theorem median_comparison {A B : Finset K} {p q : K → ℕ} {v T ε : ℝ} (hT : 1 ≤ T) (hv : 0 < v)
    (hmed : MedianOf A p v) (hA : A.Nonempty) (hB : B.Nonempty) (hε : ε ≤ 1 / 8)
    (hbad : (#(badSegs A B p q v T) : ℝ) ≤ ε * #A * #B) :
    (#(B.filter fun y => ¬ MassIn (T ^ 2) v (q y)) : ℝ) ≤ 4 * ε * #B ∧
      (#(A.filter fun x => ¬ MassIn (T ^ 4) v (p x)) : ℝ) ≤ 4 * ε * #A := by
  classical
  obtain ⟨hup, hlo⟩ := hmed
  have hT0 : 0 < T := by linarith
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have hT4 : 1 ≤ T ^ 4 := one_le_pow₀ hT
  have hT22 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
  have hAp : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBp : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hbad0 : (0 : ℝ) ≤ #(badSegs A B p q v T) := Nat.cast_nonneg _
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    push Not at hneg
    have : ε * #A * #B < 0 := by
      have := mul_pos hAp hBp
      nlinarith
    linarith
  have hmem : ∀ x ∈ A, ∀ y ∈ B, v ≤ T ^ 3 * max (p x : ℝ) (q y) →
      T ^ 2 * min (p x : ℝ) (q y) < max (p x : ℝ) (q y) → (x, y) ∈ badSegs A B p q v T :=
    fun x hx y hy h1 h2 => mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, h1, h2⟩
  -- the high and low parts of `B`
  have hBhi : (#(B.filter fun y => T ^ 2 * v < q y) : ℝ) ≤ 2 * ε * #B := by
    have h := card_mul_le_of_bad hbad (S := A.filter fun x => (p x : ℝ) ≤ v)
      (S' := B.filter fun y => T ^ 2 * v < q y) (fun x hx y hy => by
        obtain ⟨hxA, hxv⟩ := mem_filter.1 hx
        obtain ⟨hyB, hyv⟩ := mem_filter.1 hy
        have hv1 : v ≤ T ^ 2 * v := le_mul_of_one_le_left hv.le hT2
        have hq0 : (0 : ℝ) ≤ q y := Nat.cast_nonneg _
        have hle : (p x : ℝ) ≤ q y := by linarith
        refine hmem x hxA y hyB ?_ ?_
        · rw [max_eq_right hle]
          linarith [le_mul_of_one_le_left hq0 hT3]
        · rw [max_eq_right hle, min_eq_left hle]
          linarith [mul_le_mul_of_nonneg_left hxv (by positivity : (0 : ℝ) ≤ T ^ 2)])
    have h2 : (#A : ℝ) * #(B.filter fun y => T ^ 2 * v < q y) ≤ #A * (2 * ε * #B) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(B.filter fun y => T ^ 2 * v < q y)]
    exact le_of_mul_le_mul_left h2 hAp
  have hBlo : (#(B.filter fun y => T ^ 2 * q y < v) : ℝ) ≤ 2 * ε * #B := by
    have h := card_mul_le_of_bad hbad (S := A.filter fun x => v ≤ p x)
      (S' := B.filter fun y => T ^ 2 * q y < v) (fun x hx y hy => by
        obtain ⟨hxA, hxv⟩ := mem_filter.1 hx
        obtain ⟨hyB, hyv⟩ := mem_filter.1 hy
        have hq0 : (0 : ℝ) ≤ q y := Nat.cast_nonneg _
        have hp0 : (0 : ℝ) ≤ p x := Nat.cast_nonneg _
        have hq1 : (q y : ℝ) ≤ T ^ 2 * q y := le_mul_of_one_le_left hq0 hT2
        have hle : (q y : ℝ) ≤ p x := by linarith
        refine hmem x hxA y hyB ?_ ?_
        · rw [max_eq_left hle]
          linarith [le_mul_of_one_le_left hp0 hT3]
        · rw [max_eq_left hle, min_eq_right hle]
          linarith)
    have h2 : (#A : ℝ) * #(B.filter fun y => T ^ 2 * q y < v) ≤ #A * (2 * ε * #B) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(B.filter fun y => T ^ 2 * q y < v)]
    exact le_of_mul_le_mul_left h2 hAp
  have hBout : (#(B.filter fun y => ¬ MassIn (T ^ 2) v (q y)) : ℝ) ≤ 4 * ε * #B := by
    have hsub : (B.filter fun y => ¬ MassIn (T ^ 2) v (q y)) ⊆
        (B.filter fun y => T ^ 2 * v < q y) ∪ (B.filter fun y => T ^ 2 * q y < v) := by
      intro y hy
      obtain ⟨hyB, hy⟩ := mem_filter.1 hy
      unfold MassIn at hy
      rw [not_and_or, not_le, not_le] at hy
      rcases hy with hy | hy
      · exact mem_union_right _ (mem_filter.2 ⟨hyB, hy⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hyB, hy⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h' : (#(B.filter fun y => ¬ MassIn (T ^ 2) v (q y)) : ℝ) ≤
        #(B.filter fun y => T ^ 2 * v < q y) + #(B.filter fun y => T ^ 2 * q y < v) := by
      exact_mod_cast h
    linarith
  refine ⟨hBout, ?_⟩
  -- the middle part of `B` holds at least half of `B`
  have hmid : (#B : ℝ) ≤ 2 * #(B.filter fun y => MassIn (T ^ 2) v (q y)) := by
    have hsplit := card_filter_add_card_filter_not (s := B)
      (fun y => MassIn (T ^ 2) v (q y))
    have hs' : (#(B.filter fun y => MassIn (T ^ 2) v (q y)) : ℝ) +
        #(B.filter fun y => ¬ MassIn (T ^ 2) v (q y)) = #B := by exact_mod_cast hsplit
    nlinarith
  have hAhi : (#(A.filter fun x => T ^ 4 * v < p x) : ℝ) ≤ 2 * ε * #A := by
    have h := card_mul_le_of_bad hbad (S := A.filter fun x => T ^ 4 * v < p x)
      (S' := B.filter fun y => MassIn (T ^ 2) v (q y)) (fun x hx y hy => by
        obtain ⟨hxA, hxv⟩ := mem_filter.1 hx
        obtain ⟨hyB, hy1, hy2⟩ := mem_filter.1 hy
        have hp0 : (0 : ℝ) ≤ p x := Nat.cast_nonneg _
        have hv4 : v ≤ T ^ 4 * v := le_mul_of_one_le_left hv.le hT4
        have hv24 : T ^ 2 * v ≤ T ^ 4 * v := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hT (by norm_num)) hv.le
        have hle : (q y : ℝ) ≤ p x := by linarith
        refine hmem x hxA y hyB ?_ ?_
        · rw [max_eq_left hle]
          linarith [le_mul_of_one_le_left hp0 hT3]
        · rw [max_eq_left hle, min_eq_right hle]
          have : T ^ 2 * (q y : ℝ) ≤ T ^ 2 * (T ^ 2 * v) :=
            mul_le_mul_of_nonneg_left hy2 (by positivity)
          nlinarith)
    have h2 : (#B : ℝ) * #(A.filter fun x => T ^ 4 * v < p x) ≤ #B * (2 * ε * #A) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(A.filter fun x => T ^ 4 * v < p x)]
    exact le_of_mul_le_mul_left h2 hBp
  have hAlo : (#(A.filter fun x => T ^ 4 * p x < v) : ℝ) ≤ 2 * ε * #A := by
    have h := card_mul_le_of_bad hbad (S := A.filter fun x => T ^ 4 * p x < v)
      (S' := B.filter fun y => MassIn (T ^ 2) v (q y)) (fun x hx y hy => by
        obtain ⟨hxA, hxv⟩ := mem_filter.1 hx
        obtain ⟨hyB, hy1, hy2⟩ := mem_filter.1 hy
        have hp0 : (0 : ℝ) ≤ p x := Nat.cast_nonneg _
        have hq0 : (0 : ℝ) ≤ q y := Nat.cast_nonneg _
        have hT2p : 0 < T ^ 2 := by positivity
        have h22 : T ^ 2 * (T ^ 2 * (p x : ℝ)) < T ^ 2 * q y := by
          rw [← mul_assoc, hT22]; linarith
        have hlt : T ^ 2 * (p x : ℝ) < q y := lt_of_mul_lt_mul_left h22 hT2p.le
        have hle : (p x : ℝ) ≤ q y := by linarith [le_mul_of_one_le_left hp0 hT2]
        refine hmem x hxA y hyB ?_ ?_
        · rw [max_eq_right hle]
          linarith [le_mul_of_one_le_left hq0 (show (1 : ℝ) ≤ T ^ 3 / T ^ 2 from by
            rw [le_div_iff₀ hT2p, one_mul]; exact pow_le_pow_right₀ hT (by norm_num)),
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by norm_num : 2 ≤ 3)) hq0]
        · rw [max_eq_right hle, min_eq_left hle]
          exact hlt)
    have h2 : (#B : ℝ) * #(A.filter fun x => T ^ 4 * p x < v) ≤ #B * (2 * ε * #A) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(A.filter fun x => T ^ 4 * p x < v)]
    exact le_of_mul_le_mul_left h2 hBp
  have hsub : (A.filter fun x => ¬ MassIn (T ^ 4) v (p x)) ⊆
      (A.filter fun x => T ^ 4 * v < p x) ∪ (A.filter fun x => T ^ 4 * p x < v) := by
    intro x hx
    obtain ⟨hxA, hx⟩ := mem_filter.1 hx
    unfold MassIn at hx
    rw [not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact mem_union_right _ (mem_filter.2 ⟨hxA, hx⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hxA, hx⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' : (#(A.filter fun x => ¬ MassIn (T ^ 4) v (p x)) : ℝ) ≤
      #(A.filter fun x => T ^ 4 * v < p x) + #(A.filter fun x => T ^ 4 * p x < v) := by
    exact_mod_cast h
  linarith

/-- The repeated lopsided matches and the singletons of a family of motions in the middle range,
weighted by `k_g`: `(5.4)–(5.5)` and the singletons of Section 5.2. -/
theorem sum_lop_matches_le {P X W : Finset K} {Λ : Type*} [DecidableEq Λ] {ℓ ℓ' : K → Λ}
    {T c Γ K₀ w₀ : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hw₀ : 0 < w₀)
    (hX : X ⊆ P) (hW : W ⊆ P)
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (G : Finset (K × K))
    (hG : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g ∧ LabelBij X W ℓ ℓ' g) :
    ∑ g ∈ G, (#(repLop X W ℓ ℓ' T g ∪ singBig X W ℓ ℓ' w₀ g) : ℝ) * #(matchSet P g.1 g.2) ≤
      √((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀) := by
  have hΓG := hΓ G fun g hg => ⟨(hG g hg).1, (hG g hg).2.1⟩
  have hk : ∀ g ∈ G, K₀ ≤ (#(matchSet P g.1 g.2) : ℝ) := fun g hg => (hG g hg).2.1.1
  have hXP : (#X : ℝ) ≤ #P := by exact_mod_cast card_le_card hX
  have hWP : (#W : ℝ) ≤ #P := by exact_mod_cast card_le_card hW
  have h1 := sum_lopsided_rep_le hT hc (fun Y hY => hcP Y (hY.trans hX))
    (fun Y hY => hcP Y (hY.trans hW)) G (fun g hg => ⟨(hG g hg).1, (hG g hg).2.2⟩)
    (fun g => (#(matchSet P g.1 g.2) : ℝ)) hΓG
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have h1' : √((#X + #W) / √T * (2 * c * #X * #W)) ≤
      √((#P + #P) / √T * (2 * c * #P * #P)) := by
    apply Real.sqrt_le_sqrt
    have hX0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
    have hW0 : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
    have e1 : ((#X : ℝ) + #W) / √T ≤ (#P + #P) / √T :=
      div_le_div_of_nonneg_right (by linarith) hsT.le
    have e2 : 2 * c * #X * #W ≤ 2 * c * #P * #P := by
      have : (#X : ℝ) * #W ≤ #P * #P := mul_le_mul hXP hWP hW0 (Nat.cast_nonneg _)
      nlinarith
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have h2 : ∀ g ∈ G, (#(singBig X W ℓ ℓ' w₀ g) : ℝ) ≤ (#P + #P) / w₀ := fun g hg =>
    (card_singBig_le (hG g hg).2.2 hw₀).trans
      (div_le_div_of_nonneg_right (by linarith) hw₀.le)
  have hsum1 : ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ≤ Γ / K₀ := by
    rw [le_div_iff₀ hK₀, sum_mul]
    calc ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) * K₀
        ≤ ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 := sum_le_sum fun g hg => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hk g hg) (Nat.cast_nonneg _)
      _ ≤ Γ := hΓG
  calc ∑ g ∈ G, (#(repLop X W ℓ ℓ' T g ∪ singBig X W ℓ ℓ' w₀ g) : ℝ) * #(matchSet P g.1 g.2)
      ≤ ∑ g ∈ G, ((#(repLop X W ℓ ℓ' T g) : ℝ) * #(matchSet P g.1 g.2) +
          (#P + #P) / w₀ * #(matchSet P g.1 g.2)) := by
        refine sum_le_sum fun g hg => ?_
        have hu : (#(repLop X W ℓ ℓ' T g ∪ singBig X W ℓ ℓ' w₀ g) : ℝ) ≤
            #(repLop X W ℓ ℓ' T g) + #(singBig X W ℓ ℓ' w₀ g) := by
          exact_mod_cast card_union_le _ _
        have := h2 g hg
        nlinarith [Nat.cast_nonneg (α := ℝ) #(matchSet P g.1 g.2)]
    _ = ∑ g ∈ G, (#(repLop X W ℓ ℓ' T g) : ℝ) * #(matchSet P g.1 g.2) +
          (#P + #P) / w₀ * ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ √((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_left hsum1 (by positivity))

/-- **The comparisons from the bad segments of one rectangle to the segments of another**
(Section 11.2: "For fixed rectangle pair and side pair, (5.4)–(5.5) apply."): in the middle range
of both target orders, with the labels `ℓ` of `ρ` and `ℓ'` of `ρ'` in partial bijection under the
motions of the comparisons, at most `2(√(2n/√T · 2cn²) √Γ + (2n/w₀)(Γ/K₀))`, when
`w₀T⁴ ≤ v`. -/
theorem card_cmp_bad_pair_le {P : Finset K} {ρ ρ' : Finset K × Finset K} {Λ : Type*}
    [DecidableEq Λ] {ℓ ℓ' : K → Λ} {v T c Γ K₀ w₀ : ℝ}
    (hT : 1 ≤ T) (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hw₀ : 0 < w₀)
    (hρ : ρ.1 ⊆ P ∧ ρ.2 ⊆ P ∧ Disjoint ρ.1 ρ.2) (hρ' : ρ'.1 ⊆ P ∧ ρ'.2 ⊆ P)
    (hv : w₀ * T ^ 4 ≤ v)
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (hpb : ∀ q ∈ cmpBetween (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2),
      LabelBij P P ℓ ℓ' (motK q) ∧ LabelBij P P ℓ ℓ' (motK (q.1, q.2.swap)))
    (𝒬 : Finset ((K × K) × (K × K)))
    (h𝒬 : ∀ q ∈ 𝒬, q ∈ cmpBetween (badSegs ρ.1 ρ.2 (labelPop ρ.1 ℓ) (labelPop ρ.2 ℓ) v T)
        (ρ'.1 ×ˢ ρ'.2) ∧ MidRange P K₀ (motK q) ∧ MidRange P K₀ (motK (q.1, q.2.swap))) :
    (#𝒬 : ℝ) ≤
      2 * (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀)) := by
  classical
  obtain ⟨hρ1, hρ2, hρd⟩ := hρ
  obtain ⟨hρ'1, hρ'2⟩ := hρ'
  have hT0 : 0 < T := by linarith
  have hfacts : ∀ q ∈ 𝒬, q.1.1 ∈ ρ.1 ∧ q.1.2 ∈ ρ.2 ∧ q.1.1 ≠ q.1.2 ∧ q.2.1 ∈ ρ'.1 ∧
      q.2.2 ∈ ρ'.2 ∧ q ∈ cmpBetween (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2) ∧
      v ≤ T ^ 3 * max (labelPop ρ.1 ℓ q.1.1 : ℝ) (labelPop ρ.2 ℓ q.1.2) ∧
      T ^ 2 * min (labelPop ρ.1 ℓ q.1.1 : ℝ) (labelPop ρ.2 ℓ q.1.2) <
        max (labelPop ρ.1 ℓ q.1.1 : ℝ) (labelPop ρ.2 ℓ q.1.2) := by
    intro q hq
    obtain ⟨hq1, hq2, hlen⟩ := mem_cmpBetween.1 (h𝒬 q hq).1
    obtain ⟨hq1p, hbad1, hbad2⟩ := mem_filter.1 hq1
    obtain ⟨hx, hy⟩ := mem_product.1 hq1p
    obtain ⟨hx', hy'⟩ := mem_product.1 hq2
    exact ⟨hx, hy, fun h => disjoint_left.1 hρd hx (h ▸ hy), hx', hy',
      mem_cmpBetween.2 ⟨hq1p, hq2, hlen⟩, hbad1, hbad2⟩
  have hbig : ∀ a b : ℕ, v ≤ T ^ 4 * max (a : ℝ) b → w₀ ≤ a ∨ w₀ ≤ b := by
    intro a b h
    have hT4 : 0 < T ^ 4 := by positivity
    have h' : w₀ * T ^ 4 ≤ max (a : ℝ) b * T ^ 4 := by
      rw [mul_comm (max (a : ℝ) b)]; exact hv.trans h
    exact le_max_iff.1 (le_of_mul_le_mul_right h' hT4)
  set Q₁ := 𝒬.filter fun q => Lopsided T (labelPop ρ.1 ℓ q.1.1) (labelPop ρ'.1 ℓ' q.2.1) ∧
    v ≤ T ^ 4 * max (labelPop ρ.1 ℓ q.1.1 : ℝ) (labelPop ρ'.1 ℓ' q.2.1) with hQ₁
  set Q₂ := 𝒬.filter fun q => Lopsided T (labelPop ρ.2 ℓ q.1.2) (labelPop ρ'.1 ℓ' q.2.1) ∧
    v ≤ T ^ 4 * max (labelPop ρ.2 ℓ q.1.2 : ℝ) (labelPop ρ'.1 ℓ' q.2.1) with hQ₂
  have hsplit : 𝒬 ⊆ Q₁ ∪ Q₂ := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, hb1, hb2⟩ := hfacts q hq
    rcases lopsided_or_of_bad (c := labelPop ρ'.1 ℓ' q.2.1) hT hb1 hb2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hq, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hq, h⟩)
  -- the first count: the match of the first point, in the first target order
  have hQ₁card : (#Q₁ : ℝ) ≤
      √((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀) := by
    have h := card_le_sum_motions (𝒬 := Q₁) (fun q hq => (hfacts q (mem_filter.1 hq).1).2.2.1)
      (fun g => repLop ρ.1 ρ'.1 ℓ ℓ' T g ∪ singBig ρ.1 ρ'.1 ℓ ℓ' w₀ g)
      (fun g => matchSet P g.1 g.2) ?_ ?_
    · have h' : (#Q₁ : ℝ) ≤ ∑ g ∈ Q₁.image motK,
          (#(repLop ρ.1 ρ'.1 ℓ ℓ' T g ∪ singBig ρ.1 ρ'.1 ℓ ℓ' w₀ g) : ℝ) *
            #(matchSet P g.1 g.2) := by exact_mod_cast h
      refine h'.trans (sum_lop_matches_le hT0 hc hK₀ hw₀ hρ1 hρ'1 hcP hΓ _ ?_)
      intro g hg
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      obtain ⟨hq𝒬, -⟩ := mem_filter.1 hq
      obtain ⟨-, -, hxy, -, -, hcmp, -, -⟩ := hfacts q hq𝒬
      obtain ⟨-, -, hlen⟩ := mem_cmpBetween.1 hcmp
      exact ⟨norm_motK hxy hlen, (h𝒬 q hq𝒬).2.1, (hpb q hcmp).1.mono hρ1 hρ'1⟩
    · intro q hq
      obtain ⟨hq𝒬, hlop, hvq⟩ := mem_filter.1 hq
      obtain ⟨hx, -, -, hx', -, -, -, -⟩ := hfacts q hq𝒬
      have hgx : (motK q).1 * q.1.1 + (motK q).2 = q.2.1 := motK_apply_fst q
      by_cases h2 : 2 ≤ #(labMatches ρ.1 ρ'.1 ℓ (motK q) (ℓ q.1.1))
      · refine mem_union_left _ (mem_repLop.2 ⟨hx, hgx ▸ hx', h2, ?_⟩)
        rw [hgx]; exact hlop
      · refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hx, hgx ▸ hx'⟩, by omega, ?_⟩)
        rw [hgx]; exact hbig _ _ hvq
    · intro q hq
      obtain ⟨hq𝒬, -⟩ := mem_filter.1 hq
      obtain ⟨-, hy, hxy, -, hy', -, -, -⟩ := hfacts q hq𝒬
      exact mem_filter.2 ⟨hρ2 hy, by rw [motK_apply_snd hxy]; exact hρ'2 hy'⟩
  -- the second count: the match of the second point, in the other target order
  have hQ₂card : (#Q₂ : ℝ) ≤
      √((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀) := by
    have h := card_le_sum_of_motion (𝒬 := Q₂) (fun q => motK (q.1, q.2.swap)) ?_
      (fun g => matchSet P g.1 g.2)
      (fun g => repLop ρ.2 ρ'.1 ℓ ℓ' T g ∪ singBig ρ.2 ρ'.1 ℓ ℓ' w₀ g) ?_ ?_
    · have h' : (#Q₂ : ℝ) ≤ ∑ g ∈ Q₂.image fun q => motK (q.1, q.2.swap),
          (#(repLop ρ.2 ρ'.1 ℓ ℓ' T g ∪ singBig ρ.2 ρ'.1 ℓ ℓ' w₀ g) : ℝ) *
            #(matchSet P g.1 g.2) := by
        have h'' : (#Q₂ : ℝ) ≤ ∑ g ∈ Q₂.image fun q => motK (q.1, q.2.swap),
            (#(matchSet P g.1 g.2) : ℝ) *
              #(repLop ρ.2 ρ'.1 ℓ ℓ' T g ∪ singBig ρ.2 ρ'.1 ℓ ℓ' w₀ g) := by exact_mod_cast h
        refine h''.trans (le_of_eq (sum_congr rfl fun g _ => mul_comm _ _))
      refine h'.trans (sum_lop_matches_le hT0 hc hK₀ hw₀ hρ2 hρ'1 hcP hΓ _ ?_)
      intro g hg
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hg
      obtain ⟨hq𝒬, -⟩ := mem_filter.1 hq
      obtain ⟨-, -, hxy, -, -, hcmp, -, -⟩ := hfacts q hq𝒬
      obtain ⟨-, -, hlen⟩ := mem_cmpBetween.1 hcmp
      have hlen' : ‖((q.1, q.2.swap).1.1 : ℂ) - (q.1, q.2.swap).1.2‖ =
          ‖((q.1, q.2.swap).2.1 : ℂ) - (q.1, q.2.swap).2.2‖ := by
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [hlen, norm_sub_rev]
      exact ⟨norm_motK (q := (q.1, q.2.swap)) hxy hlen', (h𝒬 q hq𝒬).2.2,
        (hpb q hcmp).2.mono hρ2 hρ'1⟩
    · intro q hq q' hq' hg h1
      have hxy := (hfacts q (mem_filter.1 hq).1).2.2.1
      have h := eq_of_motK_eq (q := (q.1, q.2.swap)) (q' := (q'.1, q'.2.swap)) hxy hg h1
      have h2 : q.2 = q'.2 := by
        have := congrArg (fun r => r.2.swap) h
        simpa using this
      exact Prod.ext h1 h2
    · intro q hq
      obtain ⟨hq𝒬, -⟩ := mem_filter.1 hq
      obtain ⟨hx, -, -, -, hy', -, -, -⟩ := hfacts q hq𝒬
      have hg'x : (motK (q.1, q.2.swap)).1 * q.1.1 + (motK (q.1, q.2.swap)).2 = q.2.2 :=
        motK_apply_fst (q.1, q.2.swap)
      exact mem_filter.2 ⟨hρ1 hx, by rw [hg'x]; exact hρ'2 hy'⟩
    · intro q hq
      obtain ⟨hq𝒬, hlop, hvq⟩ := mem_filter.1 hq
      obtain ⟨-, hy, hxy, hx', -, -, -, -⟩ := hfacts q hq𝒬
      have hg'y : (motK (q.1, q.2.swap)).1 * q.1.2 + (motK (q.1, q.2.swap)).2 = q.2.1 :=
        motK_apply_snd (q := (q.1, q.2.swap)) hxy
      by_cases h2 : 2 ≤ #(labMatches ρ.2 ρ'.1 ℓ (motK (q.1, q.2.swap)) (ℓ q.1.2))
      · refine mem_union_left _ (mem_repLop.2 ⟨hy, hg'y ▸ hx', h2, ?_⟩)
        rw [hg'y]; exact hlop
      · refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hy, hg'y ▸ hx'⟩, by omega, ?_⟩)
        rw [hg'y]; exact hbig _ _ hvq
  calc (#𝒬 : ℝ) ≤ #Q₁ + #Q₂ := by
        exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
    _ ≤ _ := by linarith

/-- **The comparisons of the bad segments** (Section 11.2: "Sum over at most `4S^{2C}`
choices"): over the rectangles `ρ` of `Rf`, each with its labels `lab ρ ρ` and its median `v ρ`
(a target rectangle `ρ'` labelled by `lab ρ ρ'`: the labels of the system of `ρ` in the
coordinates of `ρ'`), the comparisons of bad segments in the middle range of both target orders
number at most `|Rf|² · 2(√(2n/√T · 2cn²) √Γ + (2n/w₀)(Γ/K₀))`. -/
theorem card_midCmp_bad_le {P : Finset K} {Λ : Type*} [DecidableEq Λ]
    (Rf : Finset (Finset K × Finset K)) (lab : Finset K × Finset K → Finset K × Finset K → K → Λ)
    (v : Finset K × Finset K → ℝ) {T c Γ K₀ w₀ : ℝ}
    (hT : 1 ≤ T) (hc : 0 ≤ c) (hK₀ : 0 < K₀) (hw₀ : 0 < w₀)
    (hRP : ∀ ρ ∈ Rf, ρ.1 ⊆ P ∧ ρ.2 ⊆ P ∧ Disjoint ρ.1 ρ.2)
    (hv : ∀ ρ ∈ Rf, w₀ * T ^ 4 ≤ v ρ)
    (hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3)
    (hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ)
    (hpb : ∀ ρ ∈ Rf, ∀ ρ' ∈ Rf, ∀ q ∈ cmpBetween (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2),
      LabelBij P P (lab ρ ρ) (lab ρ ρ') (motK q) ∧
        LabelBij P P (lab ρ ρ) (lab ρ ρ') (motK (q.1, q.2.swap))) :
    (#(midCmp P K₀ (Rf.biUnion fun ρ =>
      badSegs ρ.1 ρ.2 (labelPop ρ.1 (lab ρ ρ)) (labelPop ρ.2 (lab ρ ρ)) (v ρ) T)) : ℝ) ≤
      #Rf ^ 2 *
        (2 * (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀))) := by
  classical
  set E := Rf.biUnion fun ρ =>
    badSegs ρ.1 ρ.2 (labelPop ρ.1 (lab ρ ρ)) (labelPop ρ.2 (lab ρ ρ)) (v ρ) T with hE
  set B := 2 * (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀))
    with hB
  have hsub : midCmp P K₀ E ⊆ (Rf ×ˢ Rf).biUnion fun r =>
      (midCmp P K₀ E).filter fun q => q.1 ∈ badSegs r.1.1 r.1.2 (labelPop r.1.1 (lab r.1 r.1))
        (labelPop r.1.2 (lab r.1 r.1)) (v r.1) T ∧ q.2 ∈ r.2.1 ×ˢ r.2.2 := by
    intro q hq
    obtain ⟨hqc, -, -⟩ := mem_midCmp.1 hq
    obtain ⟨hq1, hq2, -⟩ := mem_cmpBetween.1 hqc
    obtain ⟨ρ, hρ, hq1'⟩ := mem_biUnion.1 hq1
    obtain ⟨ρ', hρ', hq2'⟩ := mem_biUnion.1 hq2
    exact mem_biUnion.2 ⟨(ρ, ρ'), mem_product.2 ⟨hρ, hρ'⟩,
      mem_filter.2 ⟨hq, hq1', (mem_filter.1 hq2').1⟩⟩
  have hpair : ∀ r ∈ Rf ×ˢ Rf, (#((midCmp P K₀ E).filter fun q =>
      q.1 ∈ badSegs r.1.1 r.1.2 (labelPop r.1.1 (lab r.1 r.1))
        (labelPop r.1.2 (lab r.1 r.1)) (v r.1) T ∧ q.2 ∈ r.2.1 ×ˢ r.2.2) : ℝ) ≤ B := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_product.1 hr
    refine card_cmp_bad_pair_le (ℓ := lab r.1 r.1) (ℓ' := lab r.1 r.2) hT hc hK₀ hw₀
      (hRP _ hr1) ⟨(hRP _ hr2).1, (hRP _ hr2).2.1⟩ (hv _ hr1) hcP hΓ (hpb _ hr1 _ hr2) _ ?_
    intro q hq
    obtain ⟨hqm, hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨hqc, hm1, hm2⟩ := mem_midCmp.1 hqm
    obtain ⟨-, -, hlen⟩ := mem_cmpBetween.1 hqc
    exact ⟨mem_cmpBetween.2 ⟨hq1, hq2, hlen⟩, hm1, hm2⟩
  calc (#(midCmp P K₀ E) : ℝ)
      ≤ ∑ r ∈ Rf ×ˢ Rf, (#((midCmp P K₀ E).filter fun q =>
          q.1 ∈ badSegs r.1.1 r.1.2 (labelPop r.1.1 (lab r.1 r.1))
            (labelPop r.1.2 (lab r.1 r.1)) (v r.1) T ∧ q.2 ∈ r.2.1 ×ˢ r.2.2) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _r ∈ Rf ×ˢ Rf, B := sum_le_sum hpair
    _ = #Rf ^ 2 * B := by
        rw [sum_const, card_product, nsmul_eq_mul]
        push_cast
        ring

end Masses

/-- `√L · L^{−1/25} = L^{23/50}`. -/
theorem sqrt_mul_rpow_neg_25 {L : ℝ} (hL : 0 < L) :
    √L * L ^ (-(1 / 25 : ℝ)) = L ^ (23 / 50 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]
  norm_num

/-- **The numerics of Section 11.2** at `S = L`, for the constants `C_d` of `D(P) ≤ C_d n/√L`,
`C_G` of Guth and Katz, `C` (at most `L^C` rectangles) and `D ≥ 8(C + 1)` (`T = L^D`):
`K₀ = e^{L^{3/20}}`, the fraction `ε = L^{−1/200} ≤ 1/8`, `K₀² ≤ n`, and the rectangle bound at
the bad area `L^{−1/50}n²` fails. -/
theorem eventually_masses_arith (Cd CG C D : ℝ) (hD : 8 * (C + 1) ≤ D)
    (hCG : 0 ≤ CG) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (-(1 / 200 : ℝ)) ≤ 1 / 8 ∧
      2 * Real.exp (2 * L ^ (3 / 20 : ℝ)) ≤ Real.exp L ∧
      max Cd 0 * (4 * (CG * (4 + 6 * L ^ (3 / 20 : ℝ))) + (L ^ C) ^ 2 *
        (4 * (CG * (4 + 6 * L)) * (L ^ (-(D / 4)) +
          (L ^ D) ^ 4 * Real.exp (L ^ (1 / 10 : ℝ)) / Real.exp (L ^ (3 / 20 : ℝ))))) <
        √L * L ^ (-(1 / 25 : ℝ)) := by
  set M := max Cd 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  set k := M * (40 * CG) with hk
  have hk0 : 0 ≤ k := by positivity
  have h8 : ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 200 : ℝ)) ≤ 1 / 8 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hA : ∀ᶠ L : ℝ in atTop, 4 * L ^ (3 / 20 : ℝ) ≤ L ^ (1 : ℝ) :=
    eventually_rpow_le 4 (by norm_num)
  have hB : ∀ᶠ L : ℝ in atTop, 2 * Real.log 2 ≤ L ^ (1 : ℝ) :=
    eventually_const_le _ (by norm_num)
  have h1 : ∀ᶠ L : ℝ in atTop, 3 * k * L ^ (3 / 20 : ℝ) ≤ L ^ (23 / 50 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  have h2 : ∀ᶠ L : ℝ in atTop, 3 * k ≤ L ^ (23 / 50 : ℝ) :=
    eventually_const_le _ (by norm_num)
  have h3 : ∀ᶠ L : ℝ in atTop, L ^ (2 * C + 1 + 4 * D) *
      Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) < 1 / (3 * k + 1) :=
    eventually_rpow_mul_exp_lt _ (by positivity)
  have h4 : ∀ᶠ L : ℝ in atTop, (3 / 2) * L ^ (1 / 10 : ℝ) ≤ L ^ (3 / 20 : ℝ) :=
    eventually_rpow_le _ (by norm_num)
  filter_upwards [eventually_ge_atTop 1, h8, hA, hB, h1, h2, h3, h4]
    with L hL1 hL8 hLA hLB hL1' hL2 hL3 hL4
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_one] at hLA hLB
  set a := L ^ (3 / 20 : ℝ) with ha
  set x := L ^ (1 / 10 : ℝ) with hx
  have ha1 : 1 ≤ a := Real.one_le_rpow hL1 (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hL0.le _
  refine ⟨hL1, hL8, ?_, ?_⟩
  · have hlog2 : 0 < (2 : ℝ) := by norm_num
    calc 2 * Real.exp (2 * a) = Real.exp (Real.log 2 + 2 * a) := by
          rw [Real.exp_add, Real.exp_log hlog2]
      _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)
  · rw [sqrt_mul_rpow_neg_25 hL0]
    set X := L ^ (23 / 50 : ℝ) with hX
    have hX1 : 1 ≤ X := Real.one_le_rpow hL1 (by norm_num)
    -- the first term
    have t1 : M * (4 * (CG * (4 + 6 * a))) ≤ X / 3 := by
      have : 4 * (CG * (4 + 6 * a)) ≤ 40 * CG * a := by nlinarith
      calc M * (4 * (CG * (4 + 6 * a))) ≤ M * (40 * CG * a) :=
            mul_le_mul_of_nonneg_left this hM0
        _ = k * a := by rw [hk]; ring
        _ ≤ X / 3 := by linarith
    -- the powers of `L`
    have hLC : (L ^ C) ^ 2 = L ^ (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    have h46 : 4 + 6 * L ≤ 10 * L := by linarith
    have hLCp : 0 ≤ L ^ (2 * C) := Real.rpow_nonneg hL0.le _
    -- the second term
    have t2 : M * ((L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) * L ^ (-(D / 4)))) ≤ X / 3 := by
      have e1 : L ^ (2 * C) * L * L ^ (-(D / 4)) = L ^ (2 * C + 1 - D / 4) := by
        rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      have e2 : L ^ (2 * C + 1 - D / 4) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have e3 : (L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) * L ^ (-(D / 4))) ≤ 40 * CG := by
        rw [hLC]
        have hp : 0 ≤ L ^ (-(D / 4)) := Real.rpow_nonneg hL0.le _
        calc L ^ (2 * C) * (4 * (CG * (4 + 6 * L)) * L ^ (-(D / 4)))
            ≤ L ^ (2 * C) * (4 * (CG * (10 * L)) * L ^ (-(D / 4))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp) hLCp
              nlinarith
          _ = 40 * CG * (L ^ (2 * C) * L * L ^ (-(D / 4))) := by ring
          _ ≤ 40 * CG * 1 := by rw [e1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
          _ = 40 * CG := by ring
      calc M * ((L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) * L ^ (-(D / 4))))
          ≤ M * (40 * CG) := mul_le_mul_of_nonneg_left e3 hM0
        _ = k := by rw [hk]
        _ ≤ X / 3 := by linarith
    -- the third term
    have t3 : M * ((L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) *
        ((L ^ D) ^ 4 * Real.exp x / Real.exp a))) < X / 3 := by
      have hLD : (L ^ D) ^ 4 = L ^ (4 * D) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      have hexp : Real.exp x / Real.exp a ≤ Real.exp (-(1 / 3) * a) := by
        rw [← Real.exp_sub]
        exact Real.exp_le_exp.2 (by linarith)
      set y := L ^ (2 * C + 1 + 4 * D) * Real.exp (-(1 / 3) * a) with hy
      have hy0 : 0 ≤ y := by positivity
      have e1 : (L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) * ((L ^ D) ^ 4 * Real.exp x / Real.exp a))
          ≤ 40 * CG * y := by
        rw [hLC, hLD, hy]
        have hp4 : 0 ≤ L ^ (4 * D) := Real.rpow_nonneg hL0.le _
        have hq : 0 ≤ Real.exp x / Real.exp a := by positivity
        have eL : L ^ (2 * C + 1 + 4 * D) = L ^ (2 * C) * L * L ^ (4 * D) := by
          rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
        rw [eL]
        calc L ^ (2 * C) * (4 * (CG * (4 + 6 * L)) * (L ^ (4 * D) * Real.exp x / Real.exp a))
            = L ^ (2 * C) * (4 * (CG * (4 + 6 * L))) * L ^ (4 * D) *
                (Real.exp x / Real.exp a) := by ring
          _ ≤ L ^ (2 * C) * (4 * (CG * (10 * L))) * L ^ (4 * D) *
                Real.exp (-(1 / 3) * a) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by nlinarith) hLCp) hp4) hexp hq (by positivity)
          _ = 40 * CG * (L ^ (2 * C) * L * L ^ (4 * D) * Real.exp (-(1 / 3) * a)) := by ring
      have e2 : k * y < 1 / 3 := by
        have hky : k * y ≤ k * (1 / (3 * k + 1)) := mul_le_mul_of_nonneg_left hL3.le hk0
        have : k * (1 / (3 * k + 1)) < 1 / 3 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      calc M * ((L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) *
            ((L ^ D) ^ 4 * Real.exp x / Real.exp a)))
          ≤ M * (40 * CG * y) := mul_le_mul_of_nonneg_left e1 hM0
        _ = k * y := by rw [hk]; ring
        _ < 1 / 3 := e2
        _ ≤ X / 3 := by linarith
    calc M * (4 * (CG * (4 + 6 * a)) + (L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) *
          (L ^ (-(D / 4)) + (L ^ D) ^ 4 * Real.exp x / Real.exp a)))
        = M * (4 * (CG * (4 + 6 * a))) +
          M * ((L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) * L ^ (-(D / 4)))) +
          M * ((L ^ C) ^ 2 * (4 * (CG * (4 + 6 * L)) *
            ((L ^ D) ^ 4 * Real.exp x / Real.exp a))) := by ring
      _ < X / 3 + X / 3 + X / 3 := by linarith
      _ = X := by ring


/-- **(11.2)** (Section 11.2: "Except on rectangles of total area `O(S^{−0.015})`, simultaneously
for all depths with `v ≥ e^{−H²}`, all but `O(S^{−0.005})` of each side as a fraction have label
masses in `[vS^{−6D}, vS^{6D}]`"), at `S = L = log 2n`, for `n` large: for at most `L^C`
rectangles of `P` with disjoint sides and pairwise disjoint products, labels `lab d ρ` for each
system `d` and rectangle `ρ`, in partial bijection under the motions of the comparisons between
rectangles, and `T = L^D` with `D ≥ 8(C + 1)`, there are rectangles `R_b` of total area at most
`L^{−3/200}n²` such that on every other rectangle, for every system `d` and every median `v` of
the populations on the first side with `v ≥ e^{−L^{1/10}}n`, all but `4L^{−1/200}` of each side
have populations within the factor `T⁴` of `v`. From the theorem of Guth and Katz and the bound
`D(P) ≤ C_d n/√L`. -/
theorem massesComparable.{u, w} (Cd C D : ℝ) (hC : 0 ≤ C) (hD : 8 * (C + 1) ≤ D) :
    ∃ n₀ : ℕ, ∀ (K : IntermediateField ℚ ℂ) (P : Finset K), n₀ ≤ #P →
      FewDistances Cd (P.image (algebraMap K ℂ)) →
      ∀ R : Finset (Finset K × Finset K), (#R : ℝ) ≤ Real.log (2 * #P) ^ C →
      (∀ ρ ∈ R, ρ.1 ⊆ P ∧ ρ.2 ⊆ P ∧ Disjoint ρ.1 ρ.2) →
      (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → Disjoint (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2)) →
      ∀ {𝒟 : Type u} {Λ : Type w} [DecidableEq Λ] (lab : 𝒟 → Finset K × Finset K → K → Λ),
      (∀ d, ∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ q ∈ cmpBetween (ρ.1 ×ˢ ρ.2) (ρ'.1 ×ˢ ρ'.2),
        LabelBij P P (lab d ρ) (lab d ρ') (motK q) ∧
          LabelBij P P (lab d ρ) (lab d ρ') (motK (q.1, q.2.swap))) →
      ∃ Rb ⊆ R, ∑ ρ ∈ Rb, (#ρ.1 * #ρ.2 : ℝ) ≤ Real.log (2 * #P) ^ (-(3 / 200 : ℝ)) * #P ^ 2 ∧
        ∀ ρ ∈ R, ρ ∉ Rb → ∀ (d : 𝒟) (v : ℝ), MedianOf ρ.1 (labelPop ρ.1 (lab d ρ)) v →
          Real.exp (-(Real.log (2 * #P) ^ (1 / 10 : ℝ))) * #P ≤ v →
          (#(ρ.1.filter fun x => ¬ MassIn ((Real.log (2 * #P) ^ D) ^ 4) v
              (labelPop ρ.1 (lab d ρ) x)) : ℝ) ≤
            4 * Real.log (2 * #P) ^ (-(1 / 200 : ℝ)) * #ρ.1 ∧
          (#(ρ.2.filter fun y => ¬ MassIn ((Real.log (2 * #P) ^ D) ^ 4) v
              (labelPop ρ.2 (lab d ρ) y)) : ℝ) ≤
            4 * Real.log (2 * #P) ^ (-(1 / 200 : ℝ)) * #ρ.2 := by
  classical
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hev := eventually_masses_arith Cd CG C D hD hCG
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max n₁ 1, ?_⟩
  intro K P hn hFD R hR hRP hRd 𝒟 Λ _ lab hpb
  obtain ⟨hL1, hε8, hK₀n, hnum⟩ := hn₁ #P (le_of_max_le_left hn)
  have hP1 : 1 ≤ #P := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast hP1
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 ≤ D := by linarith
  set T := L ^ D with hTdef
  have hT : 1 ≤ T := Real.one_le_rpow hL1 hD0
  have hT0 : 0 < T := by linarith
  set ε := L ^ (-(1 / 200 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hL0.le _
  set a := L ^ (3 / 20 : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hL1 (by norm_num)
  set xe := L ^ (1 / 10 : ℝ) with hxe
  set K₀ := Real.exp a with hK₀def
  have hK₀pos : 0 < K₀ := Real.exp_pos a
  have hK₀2 : 2 ≤ K₀ := by
    have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    have h2 : Real.exp 1 ≤ Real.exp a := Real.exp_le_exp.2 ha1
    linarith
  -- the failing rectangles
  refine ⟨R.filter fun ρ => ∃ (d : 𝒟) (v : ℝ), MedianOf ρ.1 (labelPop ρ.1 (lab d ρ)) v ∧
    Real.exp (-xe) * #P ≤ v ∧
    ¬ ((#(ρ.1.filter fun x => ¬ MassIn (T ^ 4) v (labelPop ρ.1 (lab d ρ) x)) : ℝ) ≤
        4 * ε * #ρ.1 ∧
      (#(ρ.2.filter fun y => ¬ MassIn (T ^ 4) v (labelPop ρ.2 (lab d ρ) y)) : ℝ) ≤
        4 * ε * #ρ.2), filter_subset _ _, ?_, ?_⟩
  swap
  · intro ρ hρ hρb d v hmed hv
    by_contra hcon
    exact hρb (mem_filter.2 ⟨hρ, d, v, hmed, hv, hcon⟩)
  set Rb := R.filter fun ρ => ∃ (d : 𝒟) (v : ℝ), MedianOf ρ.1 (labelPop ρ.1 (lab d ρ)) v ∧
    Real.exp (-xe) * #P ≤ v ∧
    ¬ ((#(ρ.1.filter fun x => ¬ MassIn (T ^ 4) v (labelPop ρ.1 (lab d ρ) x)) : ℝ) ≤
        4 * ε * #ρ.1 ∧
      (#(ρ.2.filter fun y => ¬ MassIn (T ^ 4) v (labelPop ρ.2 (lab d ρ) y)) : ℝ) ≤
        4 * ε * #ρ.2) with hRb
  have hRbR : Rb ⊆ R := filter_subset _ _
  by_contra hbig
  push Not at hbig
  rcases Rb.eq_empty_or_nonempty with hemp | ⟨ρ₀, hρ₀⟩
  · rw [hemp, sum_empty] at hbig
    have : 0 ≤ L ^ (-(3 / 200 : ℝ)) * (#P : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨d₀, -⟩ := (mem_filter.1 hρ₀).2
  have : Nonempty 𝒟 := ⟨d₀⟩
  have hch : ∀ ρ ∈ Rb, ∃ (d : 𝒟) (v : ℝ), MedianOf ρ.1 (labelPop ρ.1 (lab d ρ)) v ∧
      Real.exp (-xe) * #P ≤ v ∧
      ¬ ((#(ρ.1.filter fun x => ¬ MassIn (T ^ 4) v (labelPop ρ.1 (lab d ρ) x)) : ℝ) ≤
          4 * ε * #ρ.1 ∧
        (#(ρ.2.filter fun y => ¬ MassIn (T ^ 4) v (labelPop ρ.2 (lab d ρ) y)) : ℝ) ≤
          4 * ε * #ρ.2) := fun ρ hρ => (mem_filter.1 hρ).2
  choose! dsel vsel hsel using hch
  -- the bad segments of the failing rectangles
  set E := Rb.biUnion fun ρ => badSegs ρ.1 ρ.2 (labelPop ρ.1 (lab (dsel ρ) ρ))
    (labelPop ρ.2 (lab (dsel ρ) ρ)) (vsel ρ) T with hEdef
  have hbadge : ∀ ρ ∈ Rb, ε * (#ρ.1 * #ρ.2 : ℝ) ≤ #(badSegs ρ.1 ρ.2
      (labelPop ρ.1 (lab (dsel ρ) ρ)) (labelPop ρ.2 (lab (dsel ρ) ρ)) (vsel ρ) T) := by
    intro ρ hρ
    obtain ⟨hmed, hv, hfail⟩ := hsel ρ hρ
    rcases ρ.1.eq_empty_or_nonempty with h1 | h1
    · rw [h1, card_empty]
      simp
    rcases ρ.2.eq_empty_or_nonempty with h2 | h2
    · rw [h2, card_empty]
      simp
    by_contra hlt
    push Not at hlt
    have hv0 : 0 < vsel ρ := lt_of_lt_of_le (by positivity) hv
    obtain ⟨hB', hA'⟩ := median_comparison hT hv0 hmed h1 h2 hε8
      (by linarith : (#(badSegs ρ.1 ρ.2 (labelPop ρ.1 (lab (dsel ρ) ρ))
        (labelPop ρ.2 (lab (dsel ρ) ρ)) (vsel ρ) T) : ℝ) ≤ ε * #ρ.1 * #ρ.2)
    apply hfail
    refine ⟨hA', ?_⟩
    have hsub : (ρ.2.filter fun y => ¬ MassIn (T ^ 4) (vsel ρ)
        (labelPop ρ.2 (lab (dsel ρ) ρ) y)) ⊆
        ρ.2.filter fun y => ¬ MassIn (T ^ 2) (vsel ρ) (labelPop ρ.2 (lab (dsel ρ) ρ) y) := by
      intro y hy
      obtain ⟨hy, hny⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hy, fun h => hny (h.mono hv0.le (pow_le_pow_right₀ hT (by norm_num)))⟩
    have h3 : (#(ρ.2.filter fun y => ¬ MassIn (T ^ 4) (vsel ρ)
        (labelPop ρ.2 (lab (dsel ρ) ρ) y)) : ℝ) ≤
        #(ρ.2.filter fun y => ¬ MassIn (T ^ 2) (vsel ρ) (labelPop ρ.2 (lab (dsel ρ) ρ) y)) := by
      exact_mod_cast card_le_card hsub
    linarith
  have hE : E ⊆ P.offDiag := by
    intro σ hσ
    obtain ⟨ρ, hρ, hσ⟩ := mem_biUnion.1 hσ
    obtain ⟨hσp, -⟩ := mem_filter.1 hσ
    obtain ⟨h1, h2⟩ := mem_product.1 hσp
    obtain ⟨hρ1, hρ2, hρd⟩ := hRP ρ (hRbR hρ)
    exact mem_offDiag.2 ⟨hρ1 h1, hρ2 h2, fun h => disjoint_left.1 hρd h1 (h ▸ h2)⟩
  have hcardE : (#E : ℝ) = ∑ ρ ∈ Rb, (#(badSegs ρ.1 ρ.2 (labelPop ρ.1 (lab (dsel ρ) ρ))
      (labelPop ρ.2 (lab (dsel ρ) ρ)) (vsel ρ) T) : ℝ) := by
    rw [hEdef, card_biUnion]
    · push_cast
      rfl
    intro ρ hρ ρ' hρ' hne
    have hd := hRd ρ (hRbR (mem_coe.1 hρ)) ρ' (hRbR (mem_coe.1 hρ')) hne
    exact disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right
      (filter_subset _ _) hd)
  -- the bad area
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = L ^ (-(1 / 50 : ℝ)) * #P ^ 2 := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by rw [hνdef]; positivity
  have hEν : ν ≤ #E := by
    have e1 : L ^ (-(1 / 50 : ℝ)) = ε * L ^ (-(3 / 200 : ℝ)) := by
      rw [hεdef, ← Real.rpow_add hL0]
      norm_num
    rw [hcardE, hνdef, e1]
    calc ε * L ^ (-(3 / 200 : ℝ)) * (#P : ℝ) ^ 2 = ε * (L ^ (-(3 / 200 : ℝ)) * #P ^ 2) := by ring
      _ ≤ ε * ∑ ρ ∈ Rb, (#ρ.1 * #ρ.2 : ℝ) := mul_le_mul_of_nonneg_left hbig.le hε0
      _ = ∑ ρ ∈ Rb, ε * (#ρ.1 * #ρ.2 : ℝ) := by rw [mul_sum]
      _ ≤ _ := sum_le_sum hbadge
  -- the comparisons of the bad segments
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = CG * (4 + 6 * L) := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcdef]; positivity
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = c * #P ^ 3 := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀ : ℝ, w₀ = Real.exp (-xe) * #P / T ^ 4 := ⟨_, rfl⟩
  have hw₀ : 0 < w₀ := by rw [hw₀def]; positivity
  have hcP : ∀ Y ⊆ P, (#(cmpBetween Y.offDiag Y.offDiag) : ℝ) ≤ c * #Y ^ 3 := by
    intro Y hY
    rw [hcdef]
    exact card_cmp_self_le_log hCG hGK hY
  have hK₀le : K₀ ≤ #P / K₀ := by
    rw [hLdef, Real.exp_log (by positivity)] at hK₀n
    rw [le_div_iff₀ hK₀pos, hK₀def, ← Real.exp_add]
    have : Real.exp (a + a) = Real.exp (2 * a) := by ring_nf
    rw [this]
    linarith
  have hΓ : ∀ G : Finset (K × K), (∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1 ∧ MidRange P K₀ g) →
      ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ Γ := by
    intro G hG
    have h := sum_sq_matchSet_le_range hCG (hGK _) hK₀2 hK₀le G
      (fun g hg => ⟨(hG g hg).1, (hG g hg).2.1, (hG g hg).2.2⟩)
    refine h.trans ?_
    rw [hΓdef, hcdef]
    have hlog : Real.log (#P / K₀ / K₀) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      have : (#P : ℝ) / K₀ / K₀ ≤ #P := by
        rw [div_div]
        exact div_le_self hn0.le (by nlinarith)
      linarith
    have : CG * (#P : ℝ) ^ 3 * (4 + 6 * Real.log (#P / K₀ / K₀)) ≤
        CG * (#P : ℝ) ^ 3 * (4 + 6 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hv' : ∀ ρ ∈ Rb, w₀ * T ^ 4 ≤ vsel ρ := by
    intro ρ hρ
    rw [hw₀def, div_mul_cancel₀ _ (by positivity)]
    exact (hsel ρ hρ).2.1
  have hmid : (#(midCmp P K₀ E) : ℝ) ≤ #Rb ^ 2 *
      (2 * (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ + (#P + #P) / w₀ * (Γ / K₀))) :=
    card_midCmp_bad_le Rb (fun ρ ρ' => lab (dsel ρ) ρ') vsel hT hc hK₀pos hw₀
      (fun ρ hρ => hRP ρ (hRbR hρ)) hv' hcP hΓ
      (fun ρ hρ ρ' hρ' q hq => hpb (dsel ρ) ρ (hRbR hρ) ρ' (hRbR hρ') q hq)
  -- the arithmetic of the bound
  have hsT : √T = L ^ (D / 2) := by
    rw [hTdef, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hinv : 1 / √T = L ^ (-(D / 2)) := by
    rw [hsT, Real.rpow_neg hL0.le, one_div]
  have hsq2 : √(L ^ (-(D / 2))) = L ^ (-(D / 4)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hB1 : √((#P + #P) / √T * (2 * c * #P * #P)) * √Γ = 2 * c * #P ^ 3 * L ^ (-(D / 4)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : ((#P : ℝ) + #P) / √T * (2 * c * #P * #P) * Γ = (2 * c * #P ^ 3) ^ 2 * (1 / √T) := by
      rw [hΓdef]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hinv, hsq2]
  have hB2 : ((#P : ℝ) + #P) / w₀ * (Γ / K₀) = 2 * c * #P ^ 3 * (T ^ 4 * Real.exp xe / K₀) := by
    have hnne : (#P : ℝ) ≠ 0 := hn0.ne'
    have hTne : T ≠ 0 := hT0.ne'
    have hK₀ne : K₀ ≠ 0 := hK₀pos.ne'
    rw [hw₀def, hΓdef, Real.exp_neg]
    field_simp
    ring
  have hY0 : 0 ≤ (#P : ℝ) ^ 3 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀)) := by
    have : 0 ≤ L ^ (-(D / 4)) := Real.rpow_nonneg hL0.le _
    positivity
  have hRbL : (#Rb : ℝ) ≤ L ^ C :=
    (by exact_mod_cast card_le_card hRbR : (#Rb : ℝ) ≤ #R).trans hR
  have hRb2 : (#Rb : ℝ) ^ 2 ≤ (L ^ C) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRbL 2
  have hM : (#(midCmp P K₀ E) : ℝ) ≤ (#P : ℝ) ^ 3 *
      ((L ^ C) ^ 2 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀))) := by
    have hBeq : 2 * (√((#P + #P) / √T * (2 * c * #P * #P)) * √Γ +
        ((#P : ℝ) + #P) / w₀ * (Γ / K₀)) =
        (#P : ℝ) ^ 3 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀)) := by
      rw [hB1, hB2]
      ring
    calc (#(midCmp P K₀ E) : ℝ)
        ≤ #Rb ^ 2 * ((#P : ℝ) ^ 3 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀))) := by
          rw [← hBeq]; exact hmid
      _ ≤ (L ^ C) ^ 2 * ((#P : ℝ) ^ 3 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀))) :=
          mul_le_mul_of_nonneg_right hRb2 hY0
      _ = _ := by ring
  have hlogK : Real.log K₀ = a := by rw [hK₀def, Real.log_exp]
  have hL25 : (L ^ (-(1 / 50 : ℝ))) ^ 2 = L ^ (-(1 / 25 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hfinal : max Cd 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * Real.log K₀)) +
      (#P : ℝ) ^ 3 * ((L ^ C) ^ 2 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀)))) <
      ν ^ 2 := by
    rw [hlogK]
    have hsL : 0 < √L := Real.sqrt_pos.2 hL0
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * (CG * (4 + 6 * a)) +
        (L ^ C) ^ 2 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀)) := ⟨_, rfl⟩
    have e1 : max Cd 0 * #P / √L * (4 * (CG * #P ^ 3 * (4 + 6 * a)) +
        (#P : ℝ) ^ 3 * ((L ^ C) ^ 2 * (4 * c * (L ^ (-(D / 4)) + T ^ 4 * Real.exp xe / K₀)))) =
        (#P : ℝ) ^ 4 / √L * (max Cd 0 * Z) := by
      rw [hZ]
      ring
    rw [e1]
    have hnum' : max Cd 0 * Z < √L * L ^ (-(1 / 25 : ℝ)) := by
      rw [hZ, hcdef]
      exact hnum
    calc (#P : ℝ) ^ 4 / √L * (max Cd 0 * Z)
        < (#P : ℝ) ^ 4 / √L * (√L * L ^ (-(1 / 25 : ℝ))) :=
          mul_lt_mul_of_pos_left hnum' (by positivity)
      _ = (#P : ℝ) ^ 4 * L ^ (-(1 / 25 : ℝ)) := by
          field_simp
      _ = ν ^ 2 := by
          rw [hνdef, mul_pow, hL25]
          ring
  exact false_of_segs hE hFD hCG (hGK _) hK₀2 hn0 hL0 hν0 hEν hM hfinal

end ArithmeticRigidity.AssertionB

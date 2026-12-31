/-
Section 18.1 of Price's manuscript (Hexagon 2612.03581v1), the lists of levels, from estimate
(2.6) of Section 2.3.

"18.1. Lists of levels. Take any fixed `A > 1`. Use as individual coordinates `z` at every finite
place above `p ≤ L^A`, and `σz` at every embedding into `ℂ`. Their number is at most `L^{A+1}`
for large `L`. For each finite place there is a list of `L^{O_A(1)}` orders, and for each
embedding a list of `L^{O_A(1)}` intervals of length one, such that all but `O_A(n²L^{−1/4}W)`
segments satisfy all lists simultaneously. At the embeddings the test concerns
`log |σ(z − z′)|`." (Section 18.1)

"For a family of comparisons suppose we have `J₁` partitions of subsets of `P²`, each part of size
at most `λn²`. For each motion mark at most `J₂` parts per partition. Count only comparisons whose
first match belongs to a marked part for their motion. The number of these comparisons is
`≪ n³(log(2J) + J^{3/2}λ^{1/4}L)`, `J = max(1, J₁, J₂)`." (Section 2.3, (2.6))

The proof follows the manuscript: an ultrametric at each coordinate (the orders at a place, the
single-linkage distance `d*` at an embedding, with `d* ≤ |σ(x − y)| ≤ n d*`), the retained balls,
the shift of the level in a comparison determined by the motion up to `O(L)` integers, two
partitions per coordinate, Cauchy–Schwarz on lengths and (2.6). The bookkeeping differs: the
chains of retained nodes and their shells are replaced by the threshold levels of the points
(`BallTree.lean`), and the exponents are `T = A + 1`, `T′ = 6A + 24` in place of `A + 20` and
`100(A + 2T + 20)`.

Main declarations:
* `comparisons`, `motionOf`: the comparisons of a finite set, and the direct motion of one.
* `MarkedPartsWith`, `MarkedParts`: estimate (2.6), statements, proved in `MarkedParts.lean`.
* `bad_pairs_count`: for integer ultrametrics at a finite list of coordinates whose level shift in
  a comparison lies in a list of at most `s` integers fixed by the motion, the pairs off the lists
  number at most `|𝒞| n a + 2|E|`, where `|E|² ≤ D(Q) · 2C₀n³(log 2J + J^{3/2}(b/n)^{1/4} L)`.
* `ordLevel`, `isUltra_ordLevel`, `ordLevel_shift`: the orders at a place, an ultrametric whose
  shift in a comparison is the order of the multiplier.
* `linkGraph`, `linkLevel`, `linkLevel_bounds`, `isUltra_linkLevel`, `linkLevel_shift`: the
  single-linkage level at an embedding, `log |σ(x − y)| − log n ≤ level < log |σ(x − y)| + 1`,
  an ultrametric whose shift lies within `log n + 1` of `log |σ(u)|`.
* `listsOfLevels_of_markedParts`: Section 18.1 (`ListsOfLevels` of `PatternCount.lean`) from
  (2.6).
* `orderPatterns_of_marked`, `smallDifferenceSets_of_marked`, `exists_compressed_of_marked`: the
  order patterns of Section 18.2, Proposition 18.1, and Proposition 21.1 with Section 21.5, on
  Propositions 16.1 and 17.1 (with Section 17.5) and (2.6), and for the last also on Sanders's
  theorem and the elimination estimates (19.1), (19.2).
-/
import ArithmeticRigidity.AssertionB.BallTree
import ArithmeticRigidity.AssertionB.PatternCount

open Finset

namespace ArithmeticRigidity.AssertionB

/-! ### Comparisons and estimate (2.6) -/

/-- The comparisons of `Q`: the ordered pairs of segments `((x, y), (x', y'))` of `Q`, `x ≠ y`,
`x' ≠ y'`, of equal length. -/
noncomputable def comparisons (Q : Finset ℂ) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) :=
  (Q.offDiag ×ˢ Q.offDiag).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2

/-- The direct motion `z ↦ u z + t` of a comparison `((x, y), (x', y'))`, as the pair `(u, t)`:
`u = (x' - y') / (x - y)` and `t = x' - u x`. -/
noncomputable def motionOf (q : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℂ :=
  ((q.2.1 - q.2.2) / (q.1.1 - q.1.2), q.2.1 - (q.2.1 - q.2.2) / (q.1.1 - q.1.2) * q.1.1)

/-- **Estimate (2.6) of Section 2.3 with the constant `C₀`.** For a finite set `Q` of the plane,
`J₁ = |I|` partitions of subsets of `Q²` (partition `i` puts the match `m` in its part
`lab i m`, or in none), each part of at most `lam |Q|²` matches, and for each motion at most `J₂`
marked parts per partition (`mk g i`), the comparisons whose first match lies in a marked part for
their motion number at most `C₀ |Q|³ (log 2J + J^{3/2} lam^{1/4} L)`, `J = max(1, J₁, J₂)`,
`L = log 2|Q|`. -/
def MarkedPartsWith (C₀ : ℝ) : Prop :=
  ∀ (Q : Finset ℂ) {ι : Type} (I : Finset ι) (lab : ι → ℂ × ℂ → Option ℤ)
      (mk : ℂ × ℂ → ι → Finset ℤ) (J₂ : ℕ) (lam : ℝ), 0 ≤ lam →
    (∀ i ∈ I, ∀ j : ℤ, (#((Q ×ˢ Q).filter fun m => lab i m = some j) : ℝ) ≤ lam * #Q ^ 2) →
    (∀ g, ∀ i ∈ I, #(mk g i) ≤ J₂) →
    (#((comparisons Q).filter fun q => ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i,
        lab i (q.1.1, q.2.1) = some j) : ℝ) ≤
      C₀ * #Q ^ 3 * (Real.log (2 * ((max 1 (max #I J₂) : ℕ) : ℝ)) +
        ((max 1 (max #I J₂) : ℕ) : ℝ) ^ (3 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) *
          Real.log (2 * #Q))

/-- **Estimate (2.6) of Section 2.3** of the manuscript, with an absolute constant: "For a family
of comparisons suppose we have `J₁` partitions of subsets of `P²`, each part of size at most
`λn²`. For each motion mark at most `J₂` parts per partition. Count only comparisons whose first
match belongs to a marked part for their motion. The number of these comparisons is
`≪ n³(log(2J) + J^{3/2} λ^{1/4} L)`, `J = max(1, J₁, J₂)`." It is proved in `MarkedParts.lean`
(`markedParts`). -/
def MarkedParts : Prop := ∃ C₀ : ℝ, MarkedPartsWith C₀

/-- **Cauchy–Schwarz on lengths**: a set `E` of segments of `Q` has `|E|² ≤ D(Q) · N`, where `N`
is the number of ordered pairs of segments of `E` of equal length. -/
theorem sq_card_le_D_mul (Q : Finset ℂ) {E : Finset (ℂ × ℂ)} (hE : E ⊆ Q.offDiag) :
    (#E : ℝ) ^ 2 ≤
      D Q * #((E ×ˢ E).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2) := by
  set F := (E ×ˢ E).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 with hF
  have hmaps : Set.MapsTo (fun σ : ℂ × ℂ => dist σ.1 σ.2) E (distSet Q) := fun σ hσ =>
    mem_image_of_mem _ (hE hσ)
  have hcard : #E = ∑ d ∈ distSet Q, #(E.filter fun σ => dist σ.1 σ.2 = d) :=
    card_eq_sum_card_fiberwise hmaps
  have hmapsF : Set.MapsTo (fun x : (ℂ × ℂ) × (ℂ × ℂ) => dist x.1.1 x.1.2) F (distSet Q) :=
    fun x hx => hmaps (mem_product.1 (mem_filter.1 hx).1).1
  have hcardF : #F = ∑ d ∈ distSet Q, #(E.filter fun σ => dist σ.1 σ.2 = d) ^ 2 := by
    rw [card_eq_sum_card_fiberwise hmapsF]
    refine sum_congr rfl fun d _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨σ, τ⟩
    simp only [hF, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
  have := sq_sum_le_card_mul_sum_sq (s := distSet Q)
    (f := fun d => (#(E.filter fun σ => dist σ.1 σ.2 = d) : ℝ))
  rw [hcard, hcardF]
  push_cast
  exact this

/-! ### The pairs off the lists -/

/-- A fibre of a set of pairs over its second point has at most `b` elements when its first
points lie in a set of fewer than `b` points. -/
theorem card_fiber_le_of_light {X : Finset (ℂ × ℂ)} {T : Finset ℂ} {b : ℝ} (hb : 0 ≤ b)
    (w' : ℂ) (hT : ∀ m ∈ X, m.2 = w' → m.1 ∈ T ∧ (#T : ℝ) < b) :
    (#(X.filter fun m => m.2 = w') : ℝ) ≤ b := by
  rcases (X.filter fun m => m.2 = w').eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
  · rw [h0, card_empty, Nat.cast_zero]; exact hb
  obtain ⟨hm₀X, hm₀2⟩ := mem_filter.1 hm₀
  have hTb := (hT m₀ hm₀X hm₀2).2
  have hle : #(X.filter fun m => m.2 = w') ≤ #T := by
    refine card_le_card_of_injOn (fun m => m.1) (fun m hm => ?_) ?_
    · obtain ⟨hmX, hm2⟩ := mem_filter.1 (mem_coe.1 hm)
      exact (hT m hmX hm2).1
    · intro m hm m' hm' hmm
      have h1 := (mem_filter.1 (mem_coe.1 hm)).2
      have h2 := (mem_filter.1 (mem_coe.1 hm')).2
      exact Prod.ext hmm (h1.trans h2.symm)
  exact (Nat.cast_le.2 hle).trans hTb.le

/-- A set of pairs of `Q` whose fibres over the second point have at most `b` elements has at most
`b |Q|` elements. -/
theorem card_pairs_le_of_fibers {Q : Finset ℂ} {X : Finset (ℂ × ℂ)} (hX : X ⊆ Q ×ˢ Q) {b : ℝ}
    (hfib : ∀ w' ∈ Q, (#(X.filter fun m => m.2 = w') : ℝ) ≤ b) : (#X : ℝ) ≤ b * #Q := by
  have hmaps : Set.MapsTo (fun m : ℂ × ℂ => m.2) X Q := fun m hm => (mem_product.1 (hX hm)).2
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  calc ∑ w' ∈ Q, (#(X.filter fun m => m.2 = w') : ℝ) ≤ ∑ _w' ∈ Q, b := sum_le_sum hfib
    _ = b * #Q := by rw [sum_const, nsmul_eq_mul, mul_comm]

variable {γ : Type}

/-- **The pairs off the lists of Section 18.1.** Let `Q` be a finite set of the plane with integer
ultrametrics `e c` for the coordinates `c ∈ 𝒞`, such that in every comparison the level at `c` of
the target minus that of the source lies in a set `Sh c g` of at most `s` integers determined by
the motion `g`. Then the pairs `p` of `Q` with `e c p ∉ levList` for some `c` number at most
`|𝒞| |Q| a + 2|E|` for a set `E` of segments with
`|E|² ≤ D(Q) · 2 C₀ |Q|³ (log 2J + J^{3/2} (b/|Q|)^{1/4} L)`. -/
theorem bad_pairs_count {C₀ : ℝ} (hC₀ : MarkedPartsWith C₀) (Q : Finset ℂ) (𝒞 : Finset γ)
    (e : γ → ℂ → ℂ → ℤ) (hu : ∀ c ∈ 𝒞, IsUltra Q (e c)) (Sh : γ → ℂ × ℂ → Finset ℤ) (s : ℕ)
    (hs : ∀ c ∈ 𝒞, ∀ g, #(Sh c g) ≤ s)
    (hshift : ∀ c ∈ 𝒞, ∀ q ∈ comparisons Q,
      e c q.2.1 q.2.2 - e c q.1.1 q.1.2 ∈ Sh c (motionOf q))
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ E : Finset (ℂ × ℂ),
      (#(Q.offDiag.filter fun p => ∃ c ∈ 𝒞, e c p.1 p.2 ∉ levList Q (e c) a b) : ℝ) ≤
        #𝒞 * (#Q * a) + 2 * #E ∧
      (#E : ℝ) ^ 2 ≤ D Q * (2 * (C₀ * #Q ^ 3 *
        (Real.log (2 * ((max 1 (max (2 * #𝒞) ((⌊(#Q : ℝ) / a⌋₊ + 1) * s)) : ℕ) : ℝ)) +
          ((max 1 (max (2 * #𝒞) ((⌊(#Q : ℝ) / a⌋₊ + 1) * s)) : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
            (b / #Q) ^ (1 / 4 : ℝ) * Real.log (2 * #Q)))) := by
  set E := Q.offDiag.filter fun p => (∀ c ∈ 𝒞, a < #(uball Q (e c) p.1 (e c p.1 p.2))) ∧
    ∃ c ∈ 𝒞, e c p.1 p.2 ∉ levList Q (e c) a b ∧ thr Q (e c) a p.1 = e c p.1 p.2 ∧
      (#(thrSet Q (e c) a (e c p.1 p.2)) : ℝ) < b with hEdef
  refine ⟨E, ?_, ?_⟩
  · -- the pairs off the lists are excluded somewhere, or lie in `E` in one of their orders
    have hsub : (Q.offDiag.filter fun p => ∃ c ∈ 𝒞, e c p.1 p.2 ∉ levList Q (e c) a b) ⊆
        (𝒞.biUnion fun c => excl Q (e c) a) ∪ (E ∪ E.image Prod.swap) := by
      intro p hp
      obtain ⟨hpo, c, hc, hcl⟩ := mem_filter.1 hp
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hpo
      by_cases hall : ∀ c' ∈ 𝒞, a < #(uball Q (e c') p.1 (e c' p.1 p.2))
      · refine mem_union_right _ ?_
        rcases light_of_not_mem_levList (hu c hc) hx hy hxy (hall c hc) hcl with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_union_left _ (mem_filter.2 ⟨hpo, hall, c, hc, hcl, h1, h2⟩)
        · have hsy := (hu c hc).symm p.2 hy p.1 hx
          refine mem_union_right _ (mem_image.2 ⟨p.swap, mem_filter.2 ⟨?_, ?_, c, hc, ?_, ?_, ?_⟩,
            Prod.swap_swap p⟩)
          · exact mem_offDiag.2 ⟨hy, hx, Ne.symm hxy⟩
          · intro c' hc'
            simp only [Prod.fst_swap, Prod.snd_swap]
            rw [uball_level_comm (hu c' hc') hx hy]
            exact hall c' hc'
          · simp only [Prod.fst_swap, Prod.snd_swap]
            rw [hsy]; exact hcl
          · simp only [Prod.fst_swap, Prod.snd_swap]
            rw [hsy]; exact h1
          · simp only [Prod.fst_swap, Prod.snd_swap]
            rw [hsy]; exact h2
      · obtain ⟨c', hc', hlt⟩ : ∃ c' ∈ 𝒞, ¬ a < #(uball Q (e c') p.1 (e c' p.1 p.2)) := by
          by_contra hcon
          exact hall fun c' hc' => by
            by_contra h
            exact hcon ⟨c', hc', h⟩
        exact mem_union_left _ (mem_biUnion.2 ⟨c', hc', mem_filter.2 ⟨hpo, hlt⟩⟩)
    have h1 := card_le_card hsub
    have h2 : #((𝒞.biUnion fun c => excl Q (e c) a) ∪ (E ∪ E.image Prod.swap)) ≤
        (∑ c ∈ 𝒞, #(excl Q (e c) a)) + (#E + #E) := by
      refine (card_union_le _ _).trans (add_le_add card_biUnion_le ?_)
      exact (card_union_le _ _).trans (add_le_add le_rfl card_image_le)
    have h3 : (∑ c ∈ 𝒞, (#(excl Q (e c) a) : ℝ)) ≤ #𝒞 * (#Q * a) := by
      calc (∑ c ∈ 𝒞, (#(excl Q (e c) a) : ℝ)) ≤ ∑ _c ∈ 𝒞, ((#Q : ℝ) * a) :=
            sum_le_sum fun c _ => card_excl_le (by linarith)
        _ = #𝒞 * (#Q * a) := by rw [sum_const, nsmul_eq_mul]
    have h4 : (#(Q.offDiag.filter fun p => ∃ c ∈ 𝒞, e c p.1 p.2 ∉ levList Q (e c) a b) : ℝ) ≤
        (∑ c ∈ 𝒞, (#(excl Q (e c) a) : ℝ)) + (#E + #E) := by
      exact_mod_cast h1.trans h2
    linarith
  · have hEsub : E ⊆ Q.offDiag := filter_subset _ _
    have hCS := sq_card_le_D_mul Q hEsub
    set F := (E ×ˢ E).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 with hF
    -- the partitions and their marks
    obtain ⟨lab, hlab⟩ : ∃ lab : γ × Bool → ℂ × ℂ → Option ℤ, ∀ c κ m, lab (c, κ) m =
        if (#(thrSet Q (e c) a (thr Q (e c) a m.1)) : ℝ) < b then
          (if κ then some (thr Q (e c) a m.2 - thr Q (e c) a m.1) else some (thr Q (e c) a m.1))
        else none :=
      ⟨fun i m => if (#(thrSet Q (e i.1) a (thr Q (e i.1) a m.1)) : ℝ) < b then
          (if i.2 then some (thr Q (e i.1) a m.2 - thr Q (e i.1) a m.1)
            else some (thr Q (e i.1) a m.1))
        else none, fun _ _ _ => rfl⟩
    obtain ⟨mk, hmk⟩ : ∃ mk : ℂ × ℂ → γ × Bool → Finset ℤ, ∀ g c κ, mk g (c, κ) =
        if κ then Sh c g else (brLevels Q (e c) a ×ˢ Sh c g).image fun p => p.1 - p.2 :=
      ⟨fun g i => if i.2 then Sh i.1 g else
        (brLevels Q (e i.1) a ×ˢ Sh i.1 g).image fun p => p.1 - p.2, fun _ _ _ => rfl⟩
    set I : Finset (γ × Bool) := 𝒞 ×ˢ univ with hI
    set J₂ := (⌊(#Q : ℝ) / a⌋₊ + 1) * s with hJ₂
    have hIcard : #I = 2 * #𝒞 := by
      rw [hI, card_product, card_univ, Fintype.card_bool, mul_comm]
    have hb0 : 0 ≤ b := hb.le
    have hparts : ∀ i ∈ I, ∀ j : ℤ,
        (#((Q ×ˢ Q).filter fun m => lab i m = some j) : ℝ) ≤ b / #Q * #Q ^ 2 := by
      rintro ⟨c, κ⟩ _ j
      rcases (Q.eq_empty_or_nonempty) with hQ | hQ
      · rw [hQ]; simp
      have hn : (0 : ℝ) < #Q := by exact_mod_cast card_pos.2 hQ
      have hrhs : b / #Q * #Q ^ 2 = b * #Q := by field_simp
      rw [hrhs]
      refine card_pairs_le_of_fibers (filter_subset _ _) fun w' _ => ?_
      cases κ with
      | false =>
        refine card_fiber_le_of_light (T := thrSet Q (e c) a j) hb0 w' fun m hm _ => ?_
        obtain ⟨hmQ, hml⟩ := mem_filter.1 hm
        rw [hlab] at hml
        by_cases hlt : (#(thrSet Q (e c) a (thr Q (e c) a m.1)) : ℝ) < b
        · simp only [hlt, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hml
          refine ⟨mem_filter.2 ⟨(mem_product.1 hmQ).1, hml⟩, ?_⟩
          rw [← hml]; exact hlt
        · simp [hlt] at hml
      | true =>
        refine card_fiber_le_of_light (T := thrSet Q (e c) a (thr Q (e c) a w' - j)) hb0 w'
          fun m hm hm2 => ?_
        obtain ⟨hmQ, hml⟩ := mem_filter.1 hm
        rw [hlab] at hml
        by_cases hlt : (#(thrSet Q (e c) a (thr Q (e c) a m.1)) : ℝ) < b
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hml
          have hτ : thr Q (e c) a m.1 = thr Q (e c) a w' - j := by rw [← hm2]; omega
          refine ⟨mem_filter.2 ⟨(mem_product.1 hmQ).1, hτ⟩, ?_⟩
          rw [← hτ]; exact hlt
        · simp [hlt] at hml
    have hmarks : ∀ g, ∀ i ∈ I, #(mk g i) ≤ J₂ := by
      rintro g ⟨c, κ⟩ hi
      have hc : c ∈ 𝒞 := (mem_product.1 hi).1
      have hsc := hs c hc g
      cases κ with
      | false =>
        rw [hmk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine card_image_le.trans ?_
        rw [card_product]
        have hBL : #(brLevels Q (e c) a) ≤ ⌊(#Q : ℝ) / a⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (by linarith)]
          exact card_brLevels_mul_le (hu c hc) ha
        calc #(brLevels Q (e c) a) * #(Sh c g) ≤ ⌊(#Q : ℝ) / a⌋₊ * s :=
              Nat.mul_le_mul hBL hsc
          _ ≤ J₂ := by rw [hJ₂]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      | true =>
        rw [hmk]
        simp only [↓reduceIte]
        calc #(Sh c g) ≤ s := hsc
          _ ≤ J₂ := by rw [hJ₂]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hA := hC₀ Q I lab mk J₂ (b / #Q) (by positivity) hparts hmarks
    rw [hIcard] at hA
    -- every pair of segments of `E` of equal length is a marked comparison, in one of the two
    -- orders of its target
    set A := (comparisons Q).filter fun q => ∃ i ∈ I, ∃ j ∈ mk (motionOf q) i,
      lab i (q.1.1, q.2.1) = some j with hAdef
    have hFA : F ⊆ A ∪ A.image fun q : (ℂ × ℂ) × (ℂ × ℂ) => (q.1, q.2.swap) := by
      rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ hq
      obtain ⟨hq1, hdist⟩ := mem_filter.1 hq
      obtain ⟨hs1, hs2⟩ := mem_product.1 hq1
      obtain ⟨hso, -, c, hc, hcl, hτ, hlight⟩ := mem_filter.1 hs1
      obtain ⟨hs'o, hall', -⟩ := mem_filter.1 hs2
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hso
      obtain ⟨hx', hy', hxy'⟩ := mem_offDiag.1 hs'o
      simp only at hcl hτ hlight hall' hdist
      have hci : ∀ κ, (c, κ) ∈ I := fun κ => mem_product.2 ⟨hc, mem_univ _⟩
      have hcomp : ((x, y), (x', y')) ∈ comparisons Q :=
        mem_filter.2 ⟨mem_product.2 ⟨hso, hs'o⟩, hdist⟩
      have hsh := hshift c hc _ hcomp
      simp only at hsh
      rcases mem_brLevels_or_thr (hu c hc) hx' hy' hxy' (hall' c hc) with h | h | h <;>
        simp only at h
      · refine mem_union_left _ (mem_filter.2 ⟨hcomp, (c, false), hci false, e c x y, ?_, ?_⟩)
        · rw [hmk]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact mem_image.2 ⟨(e c x' y', e c x' y' - e c x y), mem_product.2 ⟨h, hsh⟩,
            by ring⟩
        · rw [hlab]
          simp only [hτ, hlight, ↓reduceIte, Bool.false_eq_true]
      · refine mem_union_left _ (mem_filter.2 ⟨hcomp, (c, true), hci true,
          e c x' y' - e c x y, ?_, ?_⟩)
        · rw [hmk]; simpa using hsh
        · rw [hlab]
          simp only [hτ, hlight, ↓reduceIte, h]
      · have hsym := (hu c hc).symm x' hx' y' hy'
        have hcomp' : ((x, y), (y', x')) ∈ comparisons Q := by
          refine mem_filter.2 ⟨mem_product.2 ⟨hso, mem_offDiag.2 ⟨hy', hx', Ne.symm hxy'⟩⟩, ?_⟩
          simp only
          rw [hdist, dist_comm]
        have hsh' := hshift c hc _ hcomp'
        simp only at hsh'
        refine mem_union_right _ (mem_image.2 ⟨((x, y), (y', x')),
          mem_filter.2 ⟨hcomp', (c, true), hci true, e c x' y' - e c x y, ?_, ?_⟩, rfl⟩)
        · rw [hmk]
          simp only [↓reduceIte]
          rw [hsym]; exact hsh'
        · rw [hlab]
          simp only [hτ, hlight, ↓reduceIte, h]
    have hFcard : #F ≤ 2 * #A := by
      calc #F ≤ #(A ∪ A.image fun q : (ℂ × ℂ) × (ℂ × ℂ) => (q.1, q.2.swap)) := card_le_card hFA
        _ ≤ #A + #(A.image fun q : (ℂ × ℂ) × (ℂ × ℂ) => (q.1, q.2.swap)) := card_union_le _ _
        _ ≤ #A + #A := add_le_add le_rfl card_image_le
        _ = 2 * #A := by ring
    have hD : (0 : ℝ) ≤ D Q := Nat.cast_nonneg _
    calc (#E : ℝ) ^ 2 ≤ D Q * #F := hCS
      _ ≤ D Q * (2 * #A) := by
          refine mul_le_mul_of_nonneg_left ?_ hD
          exact_mod_cast hFcard
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hD
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hA

/-! ### The coordinates at the finite places -/

section Places

variable {K : IntermediateField ℚ ℂ}

open scoped Classical in
/-- The point of `K` at a complex number of `K` (and `0` at the others). -/
noncomputable def toK (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

@[simp] theorem toK_algebraMap (x : K) : toK (K := K) (algebraMap K ℂ x) = x := by
  have hx : algebraMap K ℂ x ∈ K := x.2
  simp only [toK, hx, ↓reduceDIte]
  rfl

theorem toK_injOn (P : Finset K) :
    Set.InjOn (toK (K := K)) ↑(P.image (algebraMap K ℂ)) := by
  intro w hw w' hw' h
  obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hw')
  rw [toK_algebraMap, toK_algebraMap] at h
  rw [h]

/-- The complex number `u` of a comparison of points of `K` is the image of the quotient of the
differences in `K`. -/
theorem toK_motionOf (P : Finset K) {q : (ℂ × ℂ) × (ℂ × ℂ)}
    (hq : q ∈ comparisons (P.image (algebraMap K ℂ))) :
    toK (K := K) (motionOf q).1 =
      (toK q.2.1 - toK q.2.2) / (toK q.1.1 - toK q.1.2) := by
  obtain ⟨hq1, -⟩ := mem_filter.1 hq
  obtain ⟨h1, h2⟩ := mem_product.1 hq1
  obtain ⟨hx, hy, -⟩ := mem_offDiag.1 h1
  obtain ⟨hx', hy', -⟩ := mem_offDiag.1 h2
  obtain ⟨x, -, hxq⟩ := mem_image.1 hx
  obtain ⟨y, -, hyq⟩ := mem_image.1 hy
  obtain ⟨x', -, hx'q⟩ := mem_image.1 hx'
  obtain ⟨y', -, hy'q⟩ := mem_image.1 hy'
  simp only [motionOf]
  rw [← hxq, ← hyq, ← hx'q, ← hy'q, ← map_sub, ← map_sub, ← map_div₀, toK_algebraMap,
    toK_algebraMap, toK_algebraMap, toK_algebraMap, toK_algebraMap]

open IsDedekindDomain NumberField in
open scoped WithZero in
/-- The level at the place `𝔭` of two complex numbers of `K`: the integer `log v_𝔭(w' - w)`,
the order of the difference up to sign. -/
noncomputable def ordLevel [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (w w' : ℂ) : ℤ :=
  WithZero.log (𝔭.valuation K (toK w' - toK w))

open IsDedekindDomain NumberField

/-- `log` of a valuation is monotone where it is defined. -/
theorem log_le_max_of_le {x y z : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (h : z ≤ max x y) : WithZero.log z ≤ max (WithZero.log x) (WithZero.log y) := by
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy] at h
    exact ((WithZero.log_le_log hz hy).2 h).trans (le_max_right _ _)
  · rw [max_eq_left hxy] at h
    exact ((WithZero.log_le_log hz hx).2 h).trans (le_max_left _ _)

variable [NumberField K]

/-- **The orders at a place form an integer ultrametric.** -/
theorem isUltra_ordLevel (P : Finset K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    IsUltra (P.image (algebraMap K ℂ)) (ordLevel 𝔭) := by
  have hne : ∀ w ∈ P.image (algebraMap K ℂ), ∀ w' ∈ P.image (algebraMap K ℂ), w ≠ w' →
      𝔭.valuation K (toK w' - toK w) ≠ 0 := by
    intro w hw w' hw' hww'
    rw [Valuation.ne_zero_iff, sub_ne_zero]
    exact fun h => hww' (toK_injOn P hw hw' h.symm)
  refine ⟨fun w _ w' _ => ?_, fun w hw w' hw' w'' hw'' h1 h2 h3 => ?_⟩
  · simp only [ordLevel]
    rw [Valuation.map_sub_swap]
  · simp only [ordLevel]
    refine log_le_max_of_le (hne w hw w' hw' h1) (hne w' hw' w'' hw'' h2) (hne w hw w'' hw'' h3) ?_
    have : toK (K := K) w'' - toK w = (toK w' - toK w) + (toK w'' - toK w') := by ring
    rw [this]
    exact Valuation.map_add _ _ _

/-- **The shift at a place**: in a comparison the order at `𝔭` of the target minus that of the
source is the order of the multiplier. -/
theorem ordLevel_shift (P : Finset K) (𝔭 : HeightOneSpectrum (𝓞 K)) {q : (ℂ × ℂ) × (ℂ × ℂ)}
    (hq : q ∈ comparisons (P.image (algebraMap K ℂ))) :
    ordLevel 𝔭 q.2.1 q.2.2 - ordLevel 𝔭 q.1.1 q.1.2 =
      WithZero.log (𝔭.valuation K (toK (K := K) (motionOf q).1)) := by
  rw [toK_motionOf P hq]
  obtain ⟨hq1, -⟩ := mem_filter.1 hq
  obtain ⟨h1, h2⟩ := mem_product.1 hq1
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h1
  obtain ⟨hx', hy', hxy'⟩ := mem_offDiag.1 h2
  have hd : toK (K := K) q.1.1 - toK q.1.2 ≠ 0 := sub_ne_zero.2 fun h => hxy (toK_injOn P hx hy h)
  have hd' : toK (K := K) q.2.1 - toK q.2.2 ≠ 0 :=
    sub_ne_zero.2 fun h => hxy' (toK_injOn P hx' hy' h)
  have hu : (toK (K := K) q.2.1 - toK q.2.2) / (toK q.1.1 - toK q.1.2) ≠ 0 := div_ne_zero hd' hd
  have hsrc : toK (K := K) q.1.2 - toK q.1.1 ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hd
  have heq : toK (K := K) q.2.2 - toK q.2.1 =
      (toK q.2.1 - toK q.2.2) / (toK q.1.1 - toK q.1.2) * (toK q.1.2 - toK q.1.1) := by
    field_simp
    ring
  simp only [ordLevel]
  rw [heq, Valuation.map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hu)
    ((Valuation.ne_zero_iff _).2 hsrc)]
  ring

end Places

/-! ### Single linkage at the embeddings -/

section Linkage

variable {α : Type*} (f : α → ℂ) (Q : Finset α)

/-- The graph on `Q` that joins two points whose images under `f` are at distance at most `r`. -/
def linkGraph (r : ℝ) : SimpleGraph α where
  Adj u v := u ≠ v ∧ u ∈ Q ∧ v ∈ Q ∧ ‖f u - f v‖ ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [norm_sub_rev]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The single-linkage level of two points: the least integer `k` such that a chain of points of
`Q` whose steps have length at most `e^k` under `f` joins them. -/
noncomputable def linkLevel (x y : α) : ℤ :=
  sInf {k : ℤ | (linkGraph f Q (Real.exp k)).Reachable x y}

variable {f Q}

theorem linkGraph_mono {r r' : ℝ} (h : r ≤ r') : linkGraph f Q r ≤ linkGraph f Q r' :=
  fun _ _ ha => ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.trans h⟩

theorem norm_le_of_walk {r : ℝ} {u v : α} (w : (linkGraph f Q r).Walk u v) :
    ‖f u - f v‖ ≤ r * w.length := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add_one]
    calc ‖f a - f c‖ = ‖(f a - f b) + (f b - f c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f a - f b‖ + ‖f b - f c‖ := norm_add_le _ _
      _ ≤ r + r * p.length := add_le_add h.2.2.2 ih
      _ = r * (p.length + 1) := by ring

theorem mem_of_mem_support {r : ℝ} {u v : α} (w : (linkGraph f Q r).Walk u v) :
    u ∈ Q → ∀ x ∈ w.support, x ∈ Q := by
  induction w with
  | nil =>
    intro hu x hx
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rw [hx]
    exact hu
  | @cons a b c h p ih =>
    intro hu x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih h.2.2.1 x hx

/-- Two points joined by a chain in `Q` with steps at most `r` are at distance at most `r|Q|`. -/
theorem norm_le_of_reachable {r : ℝ} (hr : 0 ≤ r) {u v : α} (hu : u ∈ Q)
    (h : (linkGraph f Q r).Reachable u v) : ‖f u - f v‖ ≤ r * #Q := by
  classical
  obtain ⟨w⟩ := h
  have hlen : w.bypass.length + 1 ≤ #Q := by
    rw [← SimpleGraph.Walk.length_support,
      ← List.toFinset_card_of_nodup w.bypass_isPath.support_nodup]
    exact card_le_card fun x hx => mem_of_mem_support w.bypass hu x (List.mem_toFinset.1 hx)
  calc ‖f u - f v‖ ≤ r * w.bypass.length := norm_le_of_walk _
    _ ≤ r * #Q := mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ _).trans hlen) hr

theorem le_exp_ceil_log {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp ⌈Real.log x⌉ := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    exact (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log h).symm
      _ ≤ Real.exp ⌈Real.log x⌉ := Real.exp_le_exp.2 (Int.le_ceil _)

variable {u v : α}

theorem linkLevel_nonempty (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) :
    {k : ℤ | (linkGraph f Q (Real.exp k)).Reachable u v}.Nonempty :=
  ⟨⌈Real.log ‖f u - f v‖⌉,
    SimpleGraph.Adj.reachable ⟨huv, hu, hv, le_exp_ceil_log (norm_nonneg _)⟩⟩

theorem linkLevel_bddBelow (hinj : Set.InjOn f ↑Q) (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) :
    BddBelow {k : ℤ | (linkGraph f Q (Real.exp k)).Reachable u v} := by
  have hpos : 0 < ‖f u - f v‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => huv (hinj hu hv h))
  have hQ : (0 : ℝ) < #Q := by exact_mod_cast card_pos.2 ⟨u, hu⟩
  refine ⟨⌊Real.log ‖f u - f v‖ - Real.log #Q⌋, fun k hk => ?_⟩
  have h1 := norm_le_of_reachable (Real.exp_pos _).le hu hk
  have h2 : Real.log ‖f u - f v‖ ≤ Real.log (Real.exp k * #Q) := Real.log_le_log hpos h1
  rw [Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp] at h2
  have h3 : (⌊Real.log ‖f u - f v‖ - Real.log #Q⌋ : ℝ) ≤ k :=
    (Int.floor_le _).trans (by linarith)
  exact_mod_cast h3

theorem reachable_linkLevel (hinj : Set.InjOn f ↑Q) (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) :
    (linkGraph f Q (Real.exp (linkLevel f Q u v))).Reachable u v :=
  Int.csInf_mem (linkLevel_nonempty hu hv huv) (linkLevel_bddBelow hinj hu hv huv)

theorem linkLevel_le (hinj : Set.InjOn f ↑Q) (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) {k : ℤ}
    (h : (linkGraph f Q (Real.exp k)).Reachable u v) : linkLevel f Q u v ≤ k :=
  csInf_le (linkLevel_bddBelow hinj hu hv huv) h

/-- **The single-linkage level against the distance**:
`log |f u - f v| - log |Q| ≤ level < log |f u - f v| + 1`. -/
theorem linkLevel_bounds (hinj : Set.InjOn f ↑Q) (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) :
    Real.log ‖f u - f v‖ - Real.log #Q ≤ linkLevel f Q u v ∧
      (linkLevel f Q u v : ℝ) < Real.log ‖f u - f v‖ + 1 := by
  have hpos : 0 < ‖f u - f v‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => huv (hinj hu hv h))
  have hQ : (0 : ℝ) < #Q := by exact_mod_cast card_pos.2 ⟨u, hu⟩
  constructor
  · have h1 := norm_le_of_reachable (Real.exp_pos _).le hu (reachable_linkLevel hinj hu hv huv)
    have h2 : Real.log ‖f u - f v‖ ≤ Real.log (Real.exp (linkLevel f Q u v) * #Q) :=
      Real.log_le_log hpos h1
    rw [Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp] at h2
    linarith
  · have h1 : linkLevel f Q u v ≤ ⌈Real.log ‖f u - f v‖⌉ := linkLevel_le hinj hu hv huv
      (SimpleGraph.Adj.reachable ⟨huv, hu, hv, le_exp_ceil_log (norm_nonneg _)⟩)
    have h2 : ((⌈Real.log ‖f u - f v‖⌉ : ℤ) : ℝ) < Real.log ‖f u - f v‖ + 1 :=
      Int.ceil_lt_add_one _
    have h3 : (linkLevel f Q u v : ℝ) ≤ ⌈Real.log ‖f u - f v‖⌉ := by exact_mod_cast h1
    linarith

/-- **The single-linkage levels form an integer ultrametric.** -/
theorem isUltra_linkLevel (hinj : Set.InjOn f ↑Q) : IsUltra Q (linkLevel f Q) := by
  refine ⟨fun x _ y _ => ?_, fun x hx y hy z hz hxy hyz hxz => ?_⟩
  · simp only [linkLevel]
    congr 1
    ext k
    exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  · apply linkLevel_le hinj hx hz hxz
    have h1 := (reachable_linkLevel hinj hx hy hxy).mono (linkGraph_mono (Real.exp_le_exp.2
      (Int.cast_le.2 (le_max_left (linkLevel f Q x y) (linkLevel f Q y z)))))
    have h2 := (reachable_linkLevel hinj hy hz hyz).mono (linkGraph_mono (Real.exp_le_exp.2
      (Int.cast_le.2 (le_max_right (linkLevel f Q x y) (linkLevel f Q y z)))))
    exact h1.trans h2

end Linkage

/-! ### The coordinates at the embeddings -/

section Embeddings

variable {K : IntermediateField ℚ ℂ}

/-- The coordinate at the embedding `σ`: `σ` applied to the point of `K`. -/
noncomputable def embCoord (σ : K →+* ℂ) (w : ℂ) : ℂ := σ (toK w)

theorem embCoord_injOn (P : Finset K) (σ : K →+* ℂ) :
    Set.InjOn (embCoord σ) ↑(P.image (algebraMap K ℂ)) :=
  fun _ hw _ hw' h => toK_injOn P hw hw' (σ.injective h)

/-- **The shift at an embedding**: in a comparison the single-linkage level of the target minus
that of the source lies within `log |Q| + 1` of `log |σ(u)|`. -/
theorem linkLevel_shift (P : Finset K) (σ : K →+* ℂ) {q : (ℂ × ℂ) × (ℂ × ℂ)}
    (hq : q ∈ comparisons (P.image (algebraMap K ℂ))) :
    linkLevel (embCoord σ) (P.image (algebraMap K ℂ)) q.2.1 q.2.2 -
        linkLevel (embCoord σ) (P.image (algebraMap K ℂ)) q.1.1 q.1.2 ∈
      Icc ⌈Real.log ‖σ (toK (motionOf q).1)‖ - Real.log #(P.image (algebraMap K ℂ)) - 1⌉
        ⌊Real.log ‖σ (toK (motionOf q).1)‖ + Real.log #(P.image (algebraMap K ℂ)) + 1⌋ := by
  obtain ⟨hq1, -⟩ := mem_filter.1 hq
  obtain ⟨h1, h2⟩ := mem_product.1 hq1
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 h1
  obtain ⟨hx', hy', hxy'⟩ := mem_offDiag.1 h2
  have hinj := embCoord_injOn P σ
  obtain ⟨l1, u1⟩ := linkLevel_bounds hinj hx hy hxy
  obtain ⟨l2, u2⟩ := linkLevel_bounds hinj hx' hy' hxy'
  have hd : toK (K := K) q.1.1 - toK q.1.2 ≠ 0 := sub_ne_zero.2 fun h => hxy (toK_injOn P hx hy h)
  have hmul : embCoord σ q.2.1 - embCoord σ q.2.2 =
      σ (toK (motionOf q).1) * (embCoord σ q.1.1 - embCoord σ q.1.2) := by
    simp only [embCoord]
    rw [toK_motionOf P hq, ← map_sub, ← map_sub, ← map_mul, div_mul_cancel₀ _ hd]
  have hpos : 0 < ‖embCoord σ q.1.1 - embCoord σ q.1.2‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hxy (hinj hx hy h))
  have hu0 : σ (toK (motionOf q).1) ≠ 0 := fun h => by
    rw [h, zero_mul] at hmul
    exact hxy' (hinj hx' hy' (sub_eq_zero.1 hmul))
  have hlog : Real.log ‖embCoord σ q.2.1 - embCoord σ q.2.2‖ =
      Real.log ‖σ (toK (motionOf q).1)‖ + Real.log ‖embCoord σ q.1.1 - embCoord σ q.1.2‖ := by
    rw [hmul, norm_mul, Real.log_mul (norm_pos_iff.2 hu0).ne' hpos.ne']
  rw [mem_Icc]
  constructor
  · rw [Int.ceil_le]
    push_cast
    linarith
  · rw [Int.le_floor]
    push_cast
    linarith

/-- The floor of `log |σ(y - x)|` lies within `[-1, log |Q|]` of the single-linkage level. -/
theorem floor_log_sub_linkLevel_mem (P : Finset K) (σ : K →+* ℂ) {p : K × K}
    (hp : p ∈ P.offDiag) :
    ⌊Real.log ‖σ (p.2 - p.1)‖⌋ - linkLevel (embCoord σ) (P.image (algebraMap K ℂ))
        (algebraMap K ℂ p.1) (algebraMap K ℂ p.2) ∈
      Icc (-1) ⌊Real.log #(P.image (algebraMap K ℂ))⌋ := by
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hp
  have hx' : algebraMap K ℂ p.1 ∈ P.image (algebraMap K ℂ) := mem_image_of_mem _ hx
  have hy' : algebraMap K ℂ p.2 ∈ P.image (algebraMap K ℂ) := mem_image_of_mem _ hy
  have hxy' : algebraMap K ℂ p.1 ≠ algebraMap K ℂ p.2 :=
    fun h => hxy ((algebraMap K ℂ).injective h)
  obtain ⟨l1, u1⟩ := linkLevel_bounds (embCoord_injOn P σ) hx' hy' hxy'
  have he : ‖embCoord σ (algebraMap K ℂ p.1) - embCoord σ (algebraMap K ℂ p.2)‖ =
      ‖σ (p.2 - p.1)‖ := by
    simp only [embCoord, toK_algebraMap]
    rw [map_sub, norm_sub_rev]
  rw [he] at l1 u1
  have hA : linkLevel (embCoord σ) (P.image (algebraMap K ℂ)) (algebraMap K ℂ p.1)
      (algebraMap K ℂ p.2) - 1 ≤ ⌊Real.log ‖σ (p.2 - p.1)‖⌋ :=
    Int.le_floor.2 (by push_cast; linarith)
  have hB : ⌊Real.log ‖σ (p.2 - p.1)‖⌋ - linkLevel (embCoord σ) (P.image (algebraMap K ℂ))
      (algebraMap K ℂ p.1) (algebraMap K ℂ p.2) ≤ ⌊Real.log #(P.image (algebraMap K ℂ))⌋ :=
    Int.le_floor.2 (by push_cast; linarith [Int.floor_le (Real.log ‖σ (p.2 - p.1)‖)])
  exact mem_Icc.2 ⟨by omega, hB⟩

end Embeddings

/-! ### Section 18.1 from estimate (2.6) -/

/-- At most `m` integers lie between `⌈x⌉` and `⌊y⌋` when `y - x + 1 ≤ m`. -/
theorem card_Icc_ceil_floor_le {x y m : ℝ} (hm : 0 ≤ m) (h : y - x + 1 ≤ m) :
    #(Icc ⌈x⌉ ⌊y⌋) ≤ ⌊m⌋₊ := by
  rw [Int.card_Icc]
  apply Nat.le_floor
  rcases le_or_gt (⌊y⌋ + 1 - ⌈x⌉) 0 with h' | h'
  · rw [Int.toNat_of_nonpos h']
    simpa using hm
  · have h1 : ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) = ⌊y⌋ + 1 - ⌈x⌉ := Int.toNat_of_nonneg h'.le
    have h2 : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℕ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) := by
      exact_mod_cast h1
    rw [h2]
    push_cast
    linarith [Int.floor_le y, Int.le_ceil x]

/-- The conditions on `L = log 2n` used in Section 18.1. -/
theorem eventually_lists_arith (A c δ : ℝ) :
    ∀ᶠ L : ℝ in Filter.atTop, 8 ≤ L ∧ L ^ (A + 1) ≤ Real.exp L / 2 ∧
      600 * L ^ A * Real.log L ^ 2 ≤ L ^ (A + 1) ∧
      600 / δ * L ^ A * Real.log L ^ 2 ≤ L ^ (A + 1) ∧
      32 / δ ^ 2 * c * (A + 5) * Real.log L ≤ L ^ (1 / 2 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (8 : ℝ),
    (isLittleO_rpow_exp_atTop (A + 1)).bound (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_monomial_le 600 2 (by linarith : A < A + 1),
    eventually_monomial_le (600 / δ) 2 (by linarith : A < A + 1),
    eventually_monomial_le (32 / δ ^ 2 * c * (A + 5)) 1 (by norm_num : (0 : ℝ) < 1 / 2)]
    with L h1 h2 h3 h4 h5
  have hL : 0 < L := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  rw [Real.rpow_zero, mul_one, pow_one] at h5
  exact ⟨h1, by linarith, h3, h4, h5⟩

set_option maxHeartbeats 2000000 in
open IsDedekindDomain NumberField in
open scoped WithZero in
/-- **Section 18.1 from estimate (2.6)**: the lists of levels (`ListsOfLevels`) follow from the
named statement `MarkedParts`. -/
theorem listsOfLevels_of_markedParts (hM : MarkedParts) : ListsOfLevels := by
  obtain ⟨C₀, hC₀⟩ := hM
  intro C A δ hA hδ
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (eventually_lists_arith A (max C 0 * max C₀ 0) δ)
  refine ⟨6 * A + 26, ⌈Real.exp X₀⌉₊, ?_⟩
  intro K _ P hn hconj hdeg hfew
  have hnX' : Real.exp X₀ ≤ (#P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < #P := (Real.exp_pos _).trans_le hnX'
  have hn1 : (1 : ℝ) ≤ #P := by
    have : 0 < #P := by exact_mod_cast hn0
    exact_mod_cast this
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (2 * #P) := ⟨_, rfl⟩
  have hLX : X₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith
  obtain ⟨hL8, hLexp, hL600, hL600δ, hLsq⟩ := hX₀ L hLX
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h2n : Real.exp L = 2 * #P := by rw [hL, Real.exp_log (by linarith)]
  rw [← hL] at hdeg
  rw [← hL]
  have hQc : #(P.image (algebraMap K ℂ)) = #P :=
    card_image_of_injective _ (algebraMap K ℂ).injective
  have hlogn : 0 ≤ Real.log #P := Real.log_nonneg hn1
  have hlognL : Real.log #P ≤ L := by
    rw [hL]
    exact Real.log_le_log hn0 (by linarith)
  have hlogL : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans hL8)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  -- the thresholds `a = n L^{-(A+1)}` and `b = n L^{-(6A+24)}`
  have hLA : 1 ≤ L ^ A := Real.one_le_rpow hL1 (by linarith)
  have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hL0 _
  have hLT' : 0 < L ^ (6 * A + 24) := Real.rpow_pos_of_pos hL0 _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = #P / L ^ (A + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = #P / L ^ (6 * A + 24) := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha, le_div_iff₀ hLA1]
    linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hna : (#P : ℝ) / a = L ^ (A + 1) := by rw [ha]; field_simp
  have hnb : (#P : ℝ) / b = L ^ (6 * A + 24) := by rw [hb]; field_simp
  have hbn : b / #P = (L ^ (6 * A + 24))⁻¹ := by rw [hb]; field_simp
  -- the coordinates: the places above `p ≤ L^A` and the embeddings
  obtain ⟨F, hF, hFc⟩ := exists_places_le (K := K) ⌊L ^ A⌋₊
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Finset (HeightOneSpectrum (𝓞 K) ⊕ (K →+* ℂ)),
      𝒞 = F.disjSum univ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : HeightOneSpectrum (𝓞 K) ⊕ (K →+* ℂ) → ℂ → ℂ → ℤ,
      e = Sum.elim (fun 𝔭 => ordLevel 𝔭)
        (fun σ => linkLevel (embCoord σ) (P.image (algebraMap K ℂ))) := ⟨_, rfl⟩
  obtain ⟨Sh, hSh⟩ : ∃ Sh : HeightOneSpectrum (𝓞 K) ⊕ (K →+* ℂ) → ℂ × ℂ → Finset ℤ,
      Sh = Sum.elim (fun 𝔭 g => {WithZero.log (𝔭.valuation K (toK (K := K) g.1))})
        (fun σ g => Icc
          ⌈Real.log ‖σ (toK (K := K) g.1)‖ - Real.log #(P.image (algebraMap K ℂ)) - 1⌉
          ⌊Real.log ‖σ (toK (K := K) g.1)‖ + Real.log #(P.image (algebraMap K ℂ)) + 1⌋) :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊2 * Real.log #P + 3⌋₊ := ⟨_, rfl⟩
  have hu : ∀ c ∈ 𝒞, IsUltra (P.image (algebraMap K ℂ)) (e c) := by
    rintro (𝔭 | σ) -
    · rw [he]
      exact isUltra_ordLevel P 𝔭
    · rw [he]
      exact isUltra_linkLevel (embCoord_injOn P σ)
  have hsh : ∀ c ∈ 𝒞, ∀ g, #(Sh c g) ≤ s := by
    rintro (𝔭 | σ) - g
    · rw [hSh, hs, Sum.elim_inl, card_singleton]
      exact Nat.le_floor (by push_cast; linarith)
    · rw [hSh, hs, Sum.elim_inr, hQc]
      exact card_Icc_ceil_floor_le (by linarith) (le_of_eq (by ring))
  have hshift : ∀ c ∈ 𝒞, ∀ q ∈ comparisons (P.image (algebraMap K ℂ)),
      e c q.2.1 q.2.2 - e c q.1.1 q.1.2 ∈ Sh c (motionOf q) := by
    rintro (𝔭 | σ) - q hq
    · rw [he, hSh]
      exact mem_singleton.2 (ordLevel_shift P 𝔭 hq)
    · rw [he, hSh]
      exact linkLevel_shift P σ hq
  obtain ⟨E, hbad, hE⟩ := bad_pairs_count hC₀ (P.image (algebraMap K ℂ)) 𝒞 e hu Sh s hsh
    hshift ha1 hb0
  rw [hQc] at hbad hE
  -- the number of coordinates
  have h𝒞c : (#𝒞 : ℝ) ≤ 100 * Real.log L ^ 2 * (L ^ A + 2) := by
    have h1 : #𝒞 = #F + Module.finrank ℚ K := by
      rw [h𝒞, card_disjSum, card_univ, NumberField.Embeddings.card]
    have h2 : (⌊L ^ A⌋₊ : ℝ) ≤ L ^ A := Nat.floor_le (Real.rpow_nonneg hL0.le _)
    have h3 : (#F : ℝ) ≤ Module.finrank ℚ K * (⌊L ^ A⌋₊ + 1) := by exact_mod_cast hFc
    rw [h1]
    push_cast
    calc (#F : ℝ) + Module.finrank ℚ K ≤ Module.finrank ℚ K * (⌊L ^ A⌋₊ + 2) := by linarith
      _ ≤ Module.finrank ℚ K * (L ^ A + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ 100 * Real.log L ^ 2 * (L ^ A + 2) :=
          mul_le_mul_of_nonneg_right hdeg (by positivity)
  have h𝒞L : (#𝒞 : ℝ) ≤ 300 * L ^ A * Real.log L ^ 2 := by
    have : (0 : ℝ) ≤ Real.log L ^ 2 := sq_nonneg _
    nlinarith
  -- the number `J` of (2.6)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = max 1 (max (2 * #𝒞) ((⌊(#P : ℝ) / a⌋₊ + 1) * s)) := ⟨_, rfl⟩
  rw [← hJ] at hE
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast le_max_left _ _
  have hLA3 : L ^ (A + 3) = L ^ (A + 1) * L ^ 2 := by
    rw [show A + 3 = (A + 1) + 2 by ring, Real.rpow_add hL0, Real.rpow_two]
  have hJL : (J : ℝ) ≤ L ^ (A + 3) := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hLA1' : 1 ≤ L ^ (A + 1) := Real.one_le_rpow hL1 (by linarith)
    have hs' : (s : ℝ) ≤ 2 * L + 3 := by
      rw [hs]
      exact (Nat.floor_le (by linarith)).trans (by linarith)
    have hfl : (⌊(#P : ℝ) / a⌋₊ : ℝ) ≤ L ^ (A + 1) := by
      rw [hna]
      exact Nat.floor_le hLA1.le
    rw [hJ, hLA3]
    push_cast
    refine max_le (by nlinarith) (max_le ?_ ?_)
    · nlinarith
    · calc ((⌊(#P : ℝ) / a⌋₊ : ℝ) + 1) * s ≤ (L ^ (A + 1) + L ^ (A + 1)) * (2 * L + 3) :=
            mul_le_mul (by linarith) hs' (Nat.cast_nonneg _) (by positivity)
        _ ≤ L ^ (A + 1) * L ^ 2 := by
            have h : 2 * (2 * L + 3) ≤ L ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left h hLA1.le]
  -- the bracket of (2.6) is at most `(A + 5) log L`
  have hX : Real.log (2 * J) + (J : ℝ) ^ (3 / 2 : ℝ) * (b / #P) ^ (1 / 4 : ℝ) *
      Real.log (2 * #P) ≤ (A + 5) * Real.log L := by
    have hlogJ : Real.log (2 * J) ≤ Real.log 2 + (A + 3) * Real.log L := by
      rw [← Real.log_rpow hL0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have hJ32 : (J : ℝ) ^ (3 / 2 : ℝ) ≤ L ^ ((A + 3) * (3 / 2)) := by
      rw [Real.rpow_mul hL0.le]
      exact Real.rpow_le_rpow (by positivity) hJL (by norm_num)
    have hb4 : (b / #P) ^ (1 / 4 : ℝ) = L ^ (-(6 * A + 24) * (1 / 4)) := by
      rw [hbn, Real.rpow_mul hL0.le, Real.rpow_neg hL0.le]
    have hprod : L ^ ((A + 3) * (3 / 2)) * L ^ (-(6 * A + 24) * (1 / 4)) * L =
        L ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add_one hL0.ne']
      congr 1
      ring
    have hle1 : L ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    rw [← hL, hb4]
    have h4 : (J : ℝ) ^ (3 / 2 : ℝ) * L ^ (-(6 * A + 24) * (1 / 4)) * L ≤
        L ^ ((A + 3) * (3 / 2)) * L ^ (-(6 * A + 24) * (1 / 4)) * L :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJ32 (Real.rpow_nonneg hL0.le _)) hL0.le
    rw [hprod] at h4
    nlinarith
  have hXnn : 0 ≤ Real.log (2 * J) + (J : ℝ) ^ (3 / 2 : ℝ) * (b / #P) ^ (1 / 4 : ℝ) *
      Real.log (2 * #P) := by
    have h1 : 0 ≤ Real.log (2 * J) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (2 * #P) := by rw [← hL]; exact hL0.le
    have h3 : 0 ≤ (J : ℝ) ^ (3 / 2 : ℝ) * (b / #P) ^ (1 / 4 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    exact add_nonneg h1 (mul_nonneg h3 h2)
  -- the pairs counted through (2.6): `|E| ≤ δ n² / 4`
  have hD : (D (P.image (algebraMap K ℂ)) : ℝ) ≤ max C 0 * #P / Real.sqrt L := by
    have h := hfew
    unfold FewDistances at h
    rw [hQc, ← hL] at h
    refine h.trans ?_
    gcongr
    exact le_max_left _ _
  have hkey : 2 * (max C 0 * max C₀ 0) * (A + 5) * Real.log L ≤ δ ^ 2 / 16 * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    calc 2 * (max C 0 * max C₀ 0) * (A + 5) * Real.log L =
        δ ^ 2 / 16 * (32 / δ ^ 2 * (max C 0 * max C₀ 0) * (A + 5) * Real.log L) := by
          field_simp
          ring
      _ ≤ δ ^ 2 / 16 * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hLsq (by positivity)
  have hsq0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hE2 : (#E : ℝ) ^ 2 ≤ (δ / 4 * #P ^ 2) ^ 2 := by
    refine hE.trans ?_
    have hC₀X : C₀ * #P ^ 3 * (Real.log (2 * J) + (J : ℝ) ^ (3 / 2 : ℝ) * (b / #P) ^ (1 / 4 : ℝ) *
        Real.log (2 * #P)) ≤ max C₀ 0 * #P ^ 3 * ((A + 5) * Real.log L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hX hXnn
        (by positivity)
    have hd0 : 0 ≤ 2 * (max C₀ 0 * #P ^ 3 * ((A + 5) * Real.log L)) := by
      have h1 : 0 ≤ (A + 5) * Real.log L := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ max C₀ 0 * (#P : ℝ) ^ 3 := by positivity
      exact mul_nonneg two_pos.le (mul_nonneg h2 h1)
    calc (D (P.image (algebraMap K ℂ)) : ℝ) * (2 * (C₀ * #P ^ 3 * (Real.log (2 * J) +
          (J : ℝ) ^ (3 / 2 : ℝ) * (b / #P) ^ (1 / 4 : ℝ) * Real.log (2 * #P)))) ≤
        (D (P.image (algebraMap K ℂ)) : ℝ) *
          (2 * (max C₀ 0 * #P ^ 3 * ((A + 5) * Real.log L))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ max C 0 * #P / Real.sqrt L * (2 * (max C₀ 0 * #P ^ 3 * ((A + 5) * Real.log L))) :=
          mul_le_mul_of_nonneg_right hD hd0
      _ = (2 * (max C 0 * max C₀ 0) * (A + 5) * Real.log L) * #P ^ 4 / Real.sqrt L := by ring
      _ ≤ (δ ^ 2 / 16 * Real.sqrt L) * #P ^ 4 / Real.sqrt L := by gcongr
      _ = (δ / 4 * #P ^ 2) ^ 2 := by field_simp; ring
  have hE4 : (#E : ℝ) ≤ δ / 4 * #P ^ 2 :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 hE2
  -- the pairs excluded at some coordinate: at most `|𝒞| n² L^{-(A+1)} ≤ δ n² / 2`
  have hCa : (#𝒞 : ℝ) * (#P * a) ≤ δ / 2 * #P ^ 2 := by
    have h1 : (#𝒞 : ℝ) ≤ δ / 2 * L ^ (A + 1) := by
      calc (#𝒞 : ℝ) ≤ 300 * L ^ A * Real.log L ^ 2 := h𝒞L
        _ = δ / 2 * (600 / δ * L ^ A * Real.log L ^ 2) := by field_simp; ring
        _ ≤ δ / 2 * L ^ (A + 1) := mul_le_mul_of_nonneg_left hL600δ (by positivity)
    rw [ha]
    calc (#𝒞 : ℝ) * (#P * (#P / L ^ (A + 1))) = #𝒞 / L ^ (A + 1) * #P ^ 2 := by
          field_simp
      _ ≤ δ / 2 * #P ^ 2 :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hLA1).2 h1) (by positivity)
  have hbadδ : (#((P.image (algebraMap K ℂ)).offDiag.filter fun p =>
      ∃ c ∈ 𝒞, e c p.1 p.2 ∉ levList (P.image (algebraMap K ℂ)) (e c) a b) : ℝ) ≤
        δ * #P ^ 2 := by
    linarith
  -- the pairs kept: those on the lists at every coordinate
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (ℂ × ℂ), Bad = (P.image (algebraMap K ℂ)).offDiag.filter
      fun p => ∃ c ∈ 𝒞, e c p.1 p.2 ∉ levList (P.image (algebraMap K ℂ)) (e c) a b := ⟨_, rfl⟩
  rw [← hBad] at hbadδ
  have hkeep : ∀ p ∈ P.offDiag.filter
      (fun p => (algebraMap K ℂ p.1, algebraMap K ℂ p.2) ∉ Bad), ∀ c ∈ 𝒞,
      e c (algebraMap K ℂ p.1) (algebraMap K ℂ p.2) ∈
        levList (P.image (algebraMap K ℂ)) (e c) a b := by
    intro p hp c hc
    obtain ⟨hpo, hpB⟩ := mem_filter.1 hp
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hpo
    by_contra hcon
    apply hpB
    rw [hBad]
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy,
      fun h => hxy ((algebraMap K ℂ).injective h)⟩, c, hc, hcon⟩
  -- the sizes of the lists
  have hLB : L ^ (6 * A + 26) = L ^ (6 * A + 24) * L ^ 2 := by
    rw [show 6 * A + 26 = (6 * A + 24) + 2 by ring, Real.rpow_add hL0, Real.rpow_two]
  have hA1T : L ^ (A + 1) ≤ L ^ (6 * A + 24) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hlev : ∀ c ∈ 𝒞, (#(levList (P.image (algebraMap K ℂ)) (e c) a b) : ℝ) ≤
      L ^ (A + 1) + L ^ (6 * A + 24) := by
    intro c hc
    have h := card_levList_le (hu c hc) ha1 hb0
    rwa [hQc, hna, hnb] at h
  have hsum : L ^ (A + 1) + L ^ (6 * A + 24) ≤ 2 * L ^ (6 * A + 24) := by linarith
  refine ⟨P.offDiag.filter fun p => (algebraMap K ℂ p.1, algebraMap K ℂ p.2) ∉ Bad,
    filter_subset _ _, ?_, ?_, ?_⟩
  · -- the pairs left out
    have hcard : #(P.offDiag \ P.offDiag.filter
        fun p => (algebraMap K ℂ p.1, algebraMap K ℂ p.2) ∉ Bad) ≤ #Bad := by
      refine card_le_card_of_injOn (fun p => (algebraMap K ℂ p.1, algebraMap K ℂ p.2))
        (fun p hp => ?_) ?_
      · obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
        by_contra h
        exact hp2 (mem_filter.2 ⟨hp1, h⟩)
      · intro p _ p' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext ((algebraMap K ℂ).injective h.1) ((algebraMap K ℂ).injective h.2)
    exact (Nat.cast_le.2 hcard).trans hbadδ
  · -- the orders at the places above `p ≤ L^A`
    intro 𝔭 h𝔭
    have h𝔭F : Sum.inl 𝔭 ∈ 𝒞 := by
      rw [h𝒞, inl_mem_disjSum]
      exact (hF 𝔭).2 (Nat.le_floor h𝔭)
    refine ⟨(levList (P.image (algebraMap K ℂ)) (e (Sum.inl 𝔭)) a b).image WithZero.exp,
      ?_, ?_⟩
    · calc (#((levList (P.image (algebraMap K ℂ)) (e (Sum.inl 𝔭)) a b).image
            WithZero.exp) : ℝ) ≤ #(levList (P.image (algebraMap K ℂ)) (e (Sum.inl 𝔭)) a b) := by
            exact_mod_cast card_image_le
        _ ≤ L ^ (A + 1) + L ^ (6 * A + 24) := hlev _ h𝔭F
        _ ≤ L ^ (6 * A + 26) := by
            rw [hLB]
            nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ L ^ 2 by nlinarith) hLT'.le]
    · intro p hp
      refine mem_image.2 ⟨_, hkeep p hp _ h𝔭F, ?_⟩
      obtain ⟨hpo, -⟩ := mem_filter.1 hp
      obtain ⟨-, -, hxy⟩ := mem_offDiag.1 hpo
      have hne : 𝔭.valuation K (p.2 - p.1) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (Ne.symm hxy))
      rw [he]
      simp only [Sum.elim_inl, ordLevel, toK_algebraMap]
      rw [WithZero.exp_log hne]
      rfl
  · -- the levels at the embeddings
    intro σ
    have hσ : Sum.inr σ ∈ 𝒞 := by
      rw [h𝒞, inr_mem_disjSum]
      exact mem_univ _
    refine ⟨((levList (P.image (algebraMap K ℂ)) (e (Sum.inr σ)) a b) ×ˢ
      Icc (-1 : ℤ) ⌊Real.log #P⌋).image (fun z => z.1 + z.2), ?_, ?_⟩
    · have hIcc : (#(Icc (-1 : ℤ) ⌊Real.log #P⌋) : ℝ) ≤ L + 2 := by
        have h1 := card_Icc_ceil_floor_le (x := ((-1 : ℤ) : ℝ)) (y := Real.log #P) (m := L + 2)
          (by linarith) (by push_cast; linarith)
        rw [Int.ceil_intCast] at h1
        exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by linarith))
      have h2 : 2 * (L + 2) ≤ L ^ 2 := by nlinarith
      calc (#(((levList (P.image (algebraMap K ℂ)) (e (Sum.inr σ)) a b) ×ˢ
            Icc (-1 : ℤ) ⌊Real.log #P⌋).image (fun z => z.1 + z.2)) : ℝ) ≤
            #((levList (P.image (algebraMap K ℂ)) (e (Sum.inr σ)) a b) ×ˢ
              Icc (-1 : ℤ) ⌊Real.log #P⌋) := by
            exact_mod_cast card_image_le
        _ = #(levList (P.image (algebraMap K ℂ)) (e (Sum.inr σ)) a b) *
              #(Icc (-1 : ℤ) ⌊Real.log #P⌋) := by
            rw [card_product]
            push_cast
            ring
        _ ≤ (L ^ (A + 1) + L ^ (6 * A + 24)) * (L + 2) :=
            mul_le_mul (hlev _ hσ) hIcc (Nat.cast_nonneg _) (by positivity)
        _ ≤ 2 * L ^ (6 * A + 24) * (L + 2) := mul_le_mul_of_nonneg_right hsum (by linarith)
        _ = L ^ (6 * A + 24) * (2 * (L + 2)) := by ring
        _ ≤ L ^ (6 * A + 24) * L ^ 2 := mul_le_mul_of_nonneg_left h2 hLT'.le
        _ = L ^ (6 * A + 26) := hLB.symm
    · intro p hp
      obtain ⟨hpo, -⟩ := mem_filter.1 hp
      have hfl := floor_log_sub_linkLevel_mem P σ hpo
      rw [hQc] at hfl
      refine mem_image.2 ⟨(e (Sum.inr σ) (algebraMap K ℂ p.1) (algebraMap K ℂ p.2),
        ⌊Real.log ‖σ (p.2 - p.1)‖⌋ - e (Sum.inr σ) (algebraMap K ℂ p.1) (algebraMap K ℂ p.2)),
        mem_product.2 ⟨hkeep p hp _ hσ, ?_⟩, by dsimp only; omega⟩
      rw [he]
      exact hfl

/-- **The order patterns of Section 18.2** on Propositions 16.1 and 17.1 (with Section 17.5) and
estimate (2.6). -/
theorem orderPatterns_of_marked (h16 : LargeCharacteristics) (h17 : SmallCharacteristics)
    (hM : MarkedParts) : OrderPatterns :=
  orderPatterns_of_sections h16 h17 (listsOfLevels_of_markedParts hM)

/-- **Proposition 18.1** on Propositions 16.1 and 17.1 (with Section 17.5) and estimate (2.6). -/
theorem smallDifferenceSets_of_marked (h16 : LargeCharacteristics) (h17 : SmallCharacteristics)
    (hM : MarkedParts) : SmallDifferenceSets :=
  smallDifferenceSets_of_sections h16 h17 (listsOfLevels_of_markedParts hM)

/-- **Proposition 21.1 with Section 21.5**, on the theorem of Sanders, Propositions 16.1 and
17.1 with Section 17.5, estimate (2.6), and the elimination estimates (19.1) and (19.2). -/
theorem exists_compressed_of_marked (hSa : Sanders) (h16 : LargeCharacteristics)
    (h17 : SmallCharacteristics) (hM : MarkedParts) (hS : SmallSolutions)
    (hE : EliminationEstimate) (C : ℝ) {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (Module.finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_sections hSa h16 h17 (listsOfLevels_of_markedParts hM) hS hE C ha hρ hρa
    hε

end ArithmeticRigidity.AssertionB

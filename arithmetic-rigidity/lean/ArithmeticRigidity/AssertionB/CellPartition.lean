/-
Estimate (2.9) of Section 2.4 of Price's manuscript (Hexagon 2612.03581v1), "a partition within
each pair of parent cells", as a theorem of this library.

"We will also need a form of (2.8) for parents of very different sizes. Take disjoint source cells
and disjoint target cells in `P`, of respective masses `α_i`, `β_j` in units of `n`. There are at
most `R` source cells. In each product `(i, j)` partition its potential matches into parts of size
`≤ λn²α_iβ_j`. For a family of motions with `K₀ ≤ k_g ≤ n/K₀`, suppose that the matches we wish
to count
 • give a relation between the source and target cells of maximum degree at most `b` in both
   directions at each motion,
 • meet at most `b` parts in each product at each motion.
If `b` is fixed, `R ≤ K₀^{0.1}` and `L ≤ K₀^{0.01}`, for the number `l_g` of these matches we have
`∑_g l_g² ≪_b n³(L√λ + K₀^{−1/4})`. (2.9)
Translations again cost `O(n³/K₀)`. Cell pairs with fewer than `K₀^{1/2}` counted matches in one
motion contribute at most `bRK₀^{1/2} ≤ bK₀^{−0.4}k_g` matches there. Use (2.1) on their squared
totals. For the others, writing `l_g(i, j)` for these counts, Cauchy–Schwarz bounds the square of
the total at `g` by `b ∑_{i,j} l_g(i, j)²/√(α_iβ_j)`. One part in each such pair contains at least
`l_g(i, j)/b` counted matches. Use the proof of (2.2) on each part of size `M`, now with plane
bound `n min(α_i, β_j)`. ... In a dyadic range of counts at this part starting at
`h ≥ K₀^{1/2}/(2b)`, the sum of squares is `O(M^{3/2} + n min(α_i, β_j)M/h + hM)`. ... Use
`h ≤ n min(1/K₀, β_j) ≤ n√(β_j/K₀)`. Summing over parts and dyadic ranges, and dividing by
`√(α_iβ_j)`, gives `O_b(n³L(√λ α_iβ_j + K₀^{−1/2}√α_i β_j))`. The source cell count suffices to
sum this bound. This proves (2.9)." (Section 2.4)

Setting. The points are a finite set `Q` of complex numbers, `n = |Q|`, `L = log(2n)`; a motion
`g = (u, t)` is `z ↦ uz + t` with `|u| = 1`, and `k_g = |{z ∈ Q : g z ∈ Q}|` (`matchSet`). The
source cells are the fibers of a map `src` on a set `A ⊆ Q`, the target cells those of `tgt` on
`B ⊆ Q`, and the parts of the product of the cells `i` and `j` the fibers of a map `part` on the
pairs; so cells and parts are disjoint by construction. The counted matches of `g` are any set
`E g` of pairs `(x, g x)` with `x ∈ A`, `g x ∈ B`.

The proof follows the manuscript. The plane bound used is the number of targets of a part (the
target version of the skew-line observation, `PartIncidences.lean`); that is the bound the
manuscript needs, since only the number of source cells is bounded. The constant is explicit:
`C₀ = 576C_S² + 1 + 20C_G + 3456C_S³ + 96C_S`, where `C_S ≥ 1` is the constant of the point-line
theorem and `C_G` that of the bound of Guth and Katz; the dependence on `b` is `b⁴`, and `K₀`
must be at least `(2C_S b)²`.

Main declarations:
* `card_cellPairs_le`, `sum_sqrt_cells_le`: at each motion, at most `bR` cell pairs carry counted
  matches, and their weights `√(|A_i||B_j|)` add up to at most `b(|A| + |B|)/2`.
* `sum_sq_translations_le`: the translations cost at most `n³/K₀`.
* `sum_sq_part_le_log`: the squares of the counts at one part (`sum_sq_part_le` with `L`).
* `sum_parts_le`: the same summed over the parts of one product, divided by its weight.
* `sq_big_le`: Cauchy–Schwarz over the cell pairs with many counted matches.
* `sum_sq_counted_le`: **estimate (2.9)** with the constants of the two incidence theorems as
  hypotheses; `cellPartition`: estimate (2.9) with one absolute constant.
-/
import ArithmeticRigidity.AssertionB.PartIncidences
import ArithmeticRigidity.AssertionB.GuthKatzBound

open Finset PriceEntropy

namespace ArithmeticRigidity.AssertionB

section Cells

variable {ι κ γ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- At one motion, the cell pairs with source cell `i` are at most the target cells reached from
`i`. -/
theorem card_cellPairs_filter_fst_le (src : ℂ → ι) (tgt : ℂ → κ) (E : Finset (ℂ × ℂ)) (i : ι) :
    #((E.image fun m => (src m.1, tgt m.2)).filter fun p => p.1 = i) ≤
      #((E.filter fun m => src m.1 = i).image fun m => tgt m.2) := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    obtain ⟨hp, hpi⟩ := mem_filter.1 hp
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    exact mem_image.2 ⟨m, mem_filter.2 ⟨hm, hpi⟩, rfl⟩
  · intro p hp p' hp' he
    exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) he

/-- At one motion, the cell pairs with target cell `j` are at most the source cells reaching
`j`. -/
theorem card_cellPairs_filter_snd_le (src : ℂ → ι) (tgt : ℂ → κ) (E : Finset (ℂ × ℂ)) (j : κ) :
    #((E.image fun m => (src m.1, tgt m.2)).filter fun p => p.2 = j) ≤
      #((E.filter fun m => tgt m.2 = j).image fun m => src m.1) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    obtain ⟨hp, hpj⟩ := mem_filter.1 hp
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    exact mem_image.2 ⟨m, mem_filter.2 ⟨hm, hpj⟩, rfl⟩
  · intro p hp p' hp' he
    exact Prod.ext he ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm)

/-- **The number of cell pairs** at one motion: at most `b` times the number of source cells. -/
theorem card_cellPairs_le (src : ℂ → ι) (tgt : ℂ → κ) {A : Finset ℂ} (E : Finset (ℂ × ℂ))
    (hE : ∀ m ∈ E, m.1 ∈ A) {b : ℕ}
    (hb : ∀ i, #((E.filter fun m => src m.1 = i).image fun m => tgt m.2) ≤ b) :
    #(E.image fun m => (src m.1, tgt m.2)) ≤ b * #(A.image src) := by
  rw [card_eq_sum_card_image Prod.fst]
  have hsub : (E.image fun m => (src m.1, tgt m.2)).image Prod.fst ⊆ A.image src := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    exact mem_image_of_mem _ (hE m hm)
  calc ∑ i ∈ (E.image fun m => (src m.1, tgt m.2)).image Prod.fst,
        #((E.image fun m => (src m.1, tgt m.2)).filter fun p => p.1 = i)
      ≤ ∑ _i ∈ (E.image fun m => (src m.1, tgt m.2)).image Prod.fst, b :=
        sum_le_sum fun i _ => (card_cellPairs_filter_fst_le src tgt E i).trans (hb i)
    _ = #((E.image fun m => (src m.1, tgt m.2)).image Prod.fst) * b := by
        rw [sum_const, smul_eq_mul]
    _ ≤ #(A.image src) * b := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = b * #(A.image src) := mul_comm _ _

/-- The cells of `src` on `A` have `|A|` points in all. -/
theorem sum_card_cells (src : ℂ → ι) (A : Finset ℂ) :
    ∑ i ∈ A.image src, #(A.filter fun x => src x = i) = #A :=
  (card_eq_sum_card_image src A).symm

/-- **The weights of the cell pairs** at one motion: `∑ √(|A_i||B_j|) ≤ b(|A| + |B|)/2`, when the
relation between the cells has degree at most `b` in both directions. -/
theorem sum_sqrt_cells_le (src : ℂ → ι) (tgt : ℂ → κ) {A B : Finset ℂ} (E : Finset (ℂ × ℂ))
    (hE : ∀ m ∈ E, m.1 ∈ A ∧ m.2 ∈ B) {b : ℕ}
    (hsrc : ∀ i, #((E.filter fun m => src m.1 = i).image fun m => tgt m.2) ≤ b)
    (htgt : ∀ j, #((E.filter fun m => tgt m.2 = j).image fun m => src m.1) ≤ b) :
    ∑ p ∈ E.image (fun m => (src m.1, tgt m.2)),
        Real.sqrt ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) ≤
      b * (#A + #B) / 2 := by
  set cp := E.image fun m => (src m.1, tgt m.2) with hcp
  have hterm : ∀ p ∈ cp,
      Real.sqrt ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) ≤
        ((#(A.filter fun x => src x = p.1) : ℝ) + #(B.filter fun y => tgt y = p.2)) / 2 := by
    intro p _
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((#(A.filter fun x => src x = p.1) : ℝ) -
      #(B.filter fun y => tgt y = p.2))]
  have hA : ∑ p ∈ cp, (#(A.filter fun x => src x = p.1) : ℝ) ≤ b * #A := by
    rw [sum_comp (fun i => (#(A.filter fun x => src x = i) : ℝ)) Prod.fst]
    have hsub : cp.image Prod.fst ⊆ A.image src := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
      exact mem_image_of_mem _ (hE m hm).1
    calc ∑ i ∈ cp.image Prod.fst, #(cp.filter fun p => p.1 = i) •
          (#(A.filter fun x => src x = i) : ℝ)
        ≤ ∑ i ∈ cp.image Prod.fst, (b : ℝ) * #(A.filter fun x => src x = i) := by
          refine sum_le_sum fun i _ => ?_
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast (card_cellPairs_filter_fst_le src tgt E i).trans (hsrc i)
      _ ≤ ∑ i ∈ A.image src, (b : ℝ) * #(A.filter fun x => src x = i) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = b * #A := by
          rw [← mul_sum]
          exact_mod_cast congrArg (fun k : ℕ => (b : ℝ) * k) (sum_card_cells src A)
  have hB : ∑ p ∈ cp, (#(B.filter fun y => tgt y = p.2) : ℝ) ≤ b * #B := by
    rw [sum_comp (fun j => (#(B.filter fun y => tgt y = j) : ℝ)) Prod.snd]
    have hsub : cp.image Prod.snd ⊆ B.image tgt := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
      exact mem_image_of_mem _ (hE m hm).2
    calc ∑ j ∈ cp.image Prod.snd, #(cp.filter fun p => p.2 = j) •
          (#(B.filter fun y => tgt y = j) : ℝ)
        ≤ ∑ j ∈ cp.image Prod.snd, (b : ℝ) * #(B.filter fun y => tgt y = j) := by
          refine sum_le_sum fun j _ => ?_
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast (card_cellPairs_filter_snd_le src tgt E j).trans (htgt j)
      _ ≤ ∑ j ∈ B.image tgt, (b : ℝ) * #(B.filter fun y => tgt y = j) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = b * #B := by
          rw [← mul_sum]
          exact_mod_cast congrArg (fun k : ℕ => (b : ℝ) * k) (sum_card_cells tgt B)
  calc _ ≤ ∑ p ∈ cp, ((#(A.filter fun x => src x = p.1) : ℝ) +
          #(B.filter fun y => tgt y = p.2)) / 2 := sum_le_sum hterm
    _ = (∑ p ∈ cp, (#(A.filter fun x => src x = p.1) : ℝ) +
          ∑ p ∈ cp, (#(B.filter fun y => tgt y = p.2) : ℝ)) / 2 := by
        rw [← sum_div, sum_add_distrib]
    _ ≤ (b * #A + b * #B) / 2 := by linarith
    _ = b * (#A + #B) / 2 := by ring

end Cells


/-! ### Matches, translations, and the count at one part -/

section Matches

variable {Q : Finset ℂ}

/-- The matches of the motion `g = (u, t)` in a finite set `π` of pairs: the pairs `(x, y)` of
`π` with `y = ux + t`. -/
noncomputable def partMatches (g : ℂ × ℂ) (π : Finset (ℂ × ℂ)) : Finset (ℂ × ℂ) :=
  π.filter fun a => g.1 * a.1 + g.2 = a.2

theorem mem_partMatches {g : ℂ × ℂ} {π : Finset (ℂ × ℂ)} {a : ℂ × ℂ} :
    a ∈ partMatches g π ↔ a ∈ π ∧ g.1 * a.1 + g.2 = a.2 := mem_filter

/-- A set of matches of `g` among pairs of points of `Q` has at most `k_g` elements. -/
theorem card_le_card_matchSet {E : Finset (ℂ × ℂ)} {g : ℂ × ℂ}
    (hE : ∀ m ∈ E, m.1 ∈ Q ∧ m.2 ∈ Q ∧ g.1 * m.1 + g.2 = m.2) :
    #E ≤ #(matchSet Q g.1 g.2) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro m hm
    obtain ⟨h1, h2, h3⟩ := hE m hm
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [h3]
    exact h2
  · intro m hm m' hm' he
    obtain ⟨-, -, h3⟩ := hE m hm
    obtain ⟨-, -, h3'⟩ := hE m' hm'
    refine Prod.ext he ?_
    rw [← h3, ← h3', he]

/-- The matches of a motion with `u ≠ 0` in a set of pairs have distinct targets. -/
theorem card_partMatches_le_targets (π : Finset (ℂ × ℂ)) {g : ℂ × ℂ} (hg : g.1 ≠ 0) :
    #(partMatches g π) ≤ #(π.image Prod.snd) := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro a ha
    exact mem_image_of_mem _ (mem_filter.1 ha).1
  · intro a ha a' ha' he
    have h := (mem_filter.1 ha).2
    have h' := (mem_filter.1 ha').2
    refine Prod.ext ?_ he
    have e : g.1 * a.1 = g.1 * a'.1 := add_right_cancel (h.trans (he.trans h'.symm))
    exact mul_left_cancel₀ hg e

/-- **The translations** (Section 2.4: "Translations again cost `O(n³/K₀)`"): over translations
with at most `n/K₀` matches, the squares of the numbers of counted matches add up to at most
`n³/K₀`, since the matches of distinct translations are distinct. -/
theorem sum_sq_translations_le {K₀ : ℝ} (hK₀ : 0 < K₀) (G : Finset (ℂ × ℂ))
    (E : ℂ × ℂ → Finset (ℂ × ℂ)) (hG : ∀ g ∈ G, g.1 = 1 ∧ (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀)
    (hE : ∀ g ∈ G, ∀ m ∈ E g, m.1 ∈ Q ∧ m.2 ∈ Q ∧ g.1 * m.1 + g.2 = m.2) :
    ∑ g ∈ G, (#(E g) : ℝ) ^ 2 ≤ #Q ^ 3 / K₀ := by
  have hdisj : (G : Set (ℂ × ℂ)).PairwiseDisjoint E := by
    intro g hg g' hg' hne
    show Disjoint (E g) (E g')
    refine disjoint_left.2 fun m hm hm' => hne ?_
    obtain ⟨-, -, h⟩ := hE g hg m hm
    obtain ⟨-, -, h'⟩ := hE g' hg' m hm'
    have e1 := (hG g hg).1
    have e2 := (hG g' hg').1
    rw [e1, one_mul] at h
    rw [e2, one_mul] at h'
    exact Prod.ext (e1.trans e2.symm) (by linear_combination h - h')
  have hsum : ∑ g ∈ G, (#(E g) : ℝ) ≤ #Q ^ 2 := by
    have : #(G.biUnion E) ≤ #(Q ×ˢ Q) := card_le_card fun m hm => by
      obtain ⟨g, hg, hm⟩ := mem_biUnion.1 hm
      obtain ⟨h1, h2, -⟩ := hE g hg m hm
      exact mem_product.2 ⟨h1, h2⟩
    rw [card_biUnion hdisj, card_product] at this
    rw [sq]
    exact_mod_cast this
  have hterm : ∀ g ∈ G, (#(E g) : ℝ) ^ 2 ≤ #(E g) * (#Q / K₀) := by
    intro g hg
    have h1 : (#(E g) : ℝ) ≤ #Q / K₀ :=
      (Nat.cast_le.2 (card_le_card_matchSet (hE g hg))).trans (hG g hg).2
    rw [sq]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  calc ∑ g ∈ G, (#(E g) : ℝ) ^ 2 ≤ ∑ g ∈ G, (#(E g) : ℝ) * (#Q / K₀) := sum_le_sum hterm
    _ = (∑ g ∈ G, (#(E g) : ℝ)) * (#Q / K₀) := (sum_mul _ _ _).symm
    _ ≤ #Q ^ 2 * (#Q / K₀) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = #Q ^ 3 / K₀ := by ring

/-- **The squares of the counts at one part, with `L`**: the bound of `sum_sq_part_le` for the
rotations of `G` with at least `h₀ ≥ 2C` matches in `π`, when every rotation of `G` has at most
`H ≤ n` of them; the number of dyadic ranges is at most `2 log(2n)`. -/
theorem sum_sq_part_le_log {C : ℝ} (hC : 1 ≤ C) (hSB : SpatialBound C) (π G : Finset (ℂ × ℂ))
    (hG : ∀ g ∈ G, ‖g.1‖ = 1 ∧ g.1 ≠ 1) {h₀ H n : ℝ} (hh₀ : 2 * C ≤ h₀) (hH0 : 0 ≤ H)
    (hHn : H ≤ n) (hn : 1 ≤ n) (hk : ∀ g ∈ G, (#(partMatches g π) : ℝ) ≤ H) :
    ∑ g ∈ G.filter (fun g => h₀ ≤ (#(partMatches g π) : ℝ)), (#(partMatches g π) : ℝ) ^ 2 ≤
      288 * C ^ 2 * (#π : ℝ) ^ (3 / 2 : ℝ) * Real.log (2 * n) +
        1728 * C ^ 3 * #π * #(π.image Prod.snd) / h₀ + 48 * C * #π * H := by
  have hh0 : 0 < h₀ := by linarith
  have hlogn : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  rcases (G.filter (fun g => h₀ ≤ (#(partMatches g π) : ℝ))).eq_empty_or_nonempty with
    hG' | ⟨g₀, hg₀⟩
  · rw [hG', sum_empty]
    positivity
  have hhH : h₀ ≤ H := ((mem_filter.1 hg₀).2).trans (hk g₀ (mem_of_mem_filter g₀ hg₀))
  have h := sum_sq_part_le hC hSB π (G.filter (fun g => h₀ ≤ (#(partMatches g π) : ℝ)))
    (fun g hg => hG g (mem_of_mem_filter g hg)) hh₀ hhH
    (fun g hg => ⟨(mem_filter.1 hg).2, hk g (mem_of_mem_filter g hg)⟩)
  have hlog : Real.logb 2 (H / h₀) + 1 ≤ 2 * Real.log (2 * n) := by
    have hH : 0 < H := hh0.trans_le hhH
    have hHh : H / h₀ ≤ n := (div_le_self hH.le (by linarith)).trans hHn
    have h1 : Real.log (H / h₀) ≤ Real.log n := Real.log_le_log (div_pos hH hh0) hHh
    have h2 : Real.log (2 * n) = Real.log 2 + Real.log n :=
      Real.log_mul two_ne_zero (by linarith)
    have hl2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    rw [Real.logb, div_add_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : 144 * C ^ 2 * (#π : ℝ) ^ (3 / 2 : ℝ) * (Real.logb 2 (H / h₀) + 1) ≤
      144 * C ^ 2 * (#π : ℝ) ^ (3 / 2 : ℝ) * (2 * Real.log (2 * n)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  unfold partMatches at h ⊢
  linarith

/-- **The parts of one product** (Section 2.4: "Summing over parts and dyadic ranges, and
dividing by `√(α_iβ_j)`"). Let the parts `π_c`, `c ∈ Cs`, of a product of cells of sizes `a` and
`β ≤ n` have at most `λaβ` elements each, `aβ` in all, and at most `β` targets each. Then the
bounds of `sum_sq_part_le_log` with `H = √(n/K₀)√β` add up to at most `√(aβ)` times
`288C²L√λ aβ + (1728C³√n/h₀ + 48C√(n/K₀))√a β`. -/
theorem sum_parts_le {γ : Type*} {C : ℝ} (hC : 1 ≤ C) (Cs : Finset γ) (π : γ → Finset (ℂ × ℂ))
    {a β lam n K₀ h₀ L : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hβn : β ≤ n) (hlam : 0 ≤ lam)
    (hh₀ : 0 < h₀) (hL : 0 ≤ L)
    (hsize : ∀ c ∈ Cs, (#(π c) : ℝ) ≤ lam * a * β) (hsum : ∑ c ∈ Cs, (#(π c) : ℝ) = a * β)
    (htgt : ∀ c ∈ Cs, (#((π c).image Prod.snd) : ℝ) ≤ β) :
    ∑ c ∈ Cs, (288 * C ^ 2 * (#(π c) : ℝ) ^ (3 / 2 : ℝ) * L +
        1728 * C ^ 3 * #(π c) * #((π c).image Prod.snd) / h₀ +
        48 * C * #(π c) * (Real.sqrt (n / K₀) * Real.sqrt β)) ≤
      Real.sqrt (a * β) * (288 * C ^ 2 * L * Real.sqrt lam * (a * β) +
        (1728 * C ^ 3 * Real.sqrt n / h₀ + 48 * C * Real.sqrt (n / K₀)) * (Real.sqrt a * β)) := by
  set X := 288 * C ^ 2 * L * (Real.sqrt lam * Real.sqrt a * Real.sqrt β) +
    1728 * C ^ 3 * β / h₀ + 48 * C * (Real.sqrt (n / K₀) * Real.sqrt β) with hX
  have hterm : ∀ c ∈ Cs, 288 * C ^ 2 * (#(π c) : ℝ) ^ (3 / 2 : ℝ) * L +
      1728 * C ^ 3 * #(π c) * #((π c).image Prod.snd) / h₀ +
      48 * C * #(π c) * (Real.sqrt (n / K₀) * Real.sqrt β) ≤ #(π c) * X := by
    intro c hc
    have hM : (0 : ℝ) ≤ #(π c) := Nat.cast_nonneg _
    have e1 : (#(π c) : ℝ) ^ (3 / 2 : ℝ) = #(π c) * Real.sqrt (#(π c)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hM (by norm_num)]
      norm_num
    have e2 : Real.sqrt (#(π c)) ≤ Real.sqrt lam * Real.sqrt a * Real.sqrt β := by
      rw [← Real.sqrt_mul hlam, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hsize c hc)
    have e3 : (#(π c) : ℝ) ^ (3 / 2 : ℝ) ≤
        #(π c) * (Real.sqrt lam * Real.sqrt a * Real.sqrt β) := by
      rw [e1]
      exact mul_le_mul_of_nonneg_left e2 hM
    have e4 : 1728 * C ^ 3 * #(π c) * #((π c).image Prod.snd) / h₀ ≤
        1728 * C ^ 3 * #(π c) * β / h₀ := by
      gcongr
      exact htgt c hc
    have e5 : 288 * C ^ 2 * (#(π c) : ℝ) ^ (3 / 2 : ℝ) * L ≤
        288 * C ^ 2 * (#(π c) * (Real.sqrt lam * Real.sqrt a * Real.sqrt β)) * L := by
      gcongr
    calc _ ≤ 288 * C ^ 2 * (#(π c) * (Real.sqrt lam * Real.sqrt a * Real.sqrt β)) * L +
          1728 * C ^ 3 * #(π c) * β / h₀ +
          48 * C * #(π c) * (Real.sqrt (n / K₀) * Real.sqrt β) := by linarith
      _ = #(π c) * X := by rw [hX]; ring
  have hsn : Real.sqrt β ≤ Real.sqrt n := Real.sqrt_le_sqrt hβn
  have hsβ : β = Real.sqrt β * Real.sqrt β := (Real.mul_self_sqrt hβ).symm
  have hsa : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
  have hab : Real.sqrt (a * β) = Real.sqrt a * Real.sqrt β := Real.sqrt_mul ha β
  calc _ ≤ ∑ c ∈ Cs, (#(π c) : ℝ) * X := sum_le_sum hterm
    _ = a * β * X := by rw [← sum_mul, hsum]
    _ ≤ Real.sqrt (a * β) * (288 * C ^ 2 * L * Real.sqrt lam * (a * β) +
        (1728 * C ^ 3 * Real.sqrt n / h₀ + 48 * C * Real.sqrt (n / K₀)) *
          (Real.sqrt a * β)) := by
      rw [hab, hX]
      have hb0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
      have ha0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
      have hk : 0 ≤ 1728 * C ^ 3 / h₀ := by positivity
      have hββ : β ≤ Real.sqrt β * Real.sqrt n := by
        calc β = Real.sqrt β * Real.sqrt β := hsβ
          _ ≤ Real.sqrt β * Real.sqrt n := mul_le_mul_of_nonneg_left hsn hb0
      have key : a * β * (1728 * C ^ 3 * β / h₀) ≤
          Real.sqrt a * Real.sqrt β * (1728 * C ^ 3 * Real.sqrt n / h₀ * (Real.sqrt a * β)) := by
        have e1 : Real.sqrt a * Real.sqrt β * (1728 * C ^ 3 * Real.sqrt n / h₀ * (Real.sqrt a * β))
            = (1728 * C ^ 3 / h₀) * ((Real.sqrt a * Real.sqrt a) * β) *
              (Real.sqrt β * Real.sqrt n) := by ring
        have e2 : a * β * (1728 * C ^ 3 * β / h₀) = (1728 * C ^ 3 / h₀) * (a * β) * β := by ring
        rw [e1, e2, ← hsa]
        exact mul_le_mul_of_nonneg_left hββ (by positivity)
      have hsa' : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
      have e : a * β * (288 * C ^ 2 * L * (Real.sqrt lam * Real.sqrt a * Real.sqrt β) +
          48 * C * (Real.sqrt (n / K₀) * Real.sqrt β)) =
          Real.sqrt a * Real.sqrt β * (288 * C ^ 2 * L * Real.sqrt lam * (a * β) +
            48 * C * Real.sqrt (n / K₀) * (Real.sqrt a * β)) := by
        linear_combination (-(48 * C * Real.sqrt (n / K₀) * β * Real.sqrt β)) * hsa'
      nlinarith [e, key]

/-- **The sum over the products**: for `X₁, X₂ ≥ 0`, the sum over all pairs of a source cell and
a target cell of `X₁|A_i||B_j| + X₂√|A_i||B_j|` is at most `X₁|A||B| + X₂√(R|A|)|B|`, where `R`
is the number of source cells. -/
theorem sum_products_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (src : ℂ → ι)
    (tgt : ℂ → κ) (A B : Finset ℂ) {X₁ X₂ : ℝ} (hX₂ : 0 ≤ X₂) :
    ∑ p ∈ A.image src ×ˢ B.image tgt,
        (X₁ * ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) +
          X₂ * (Real.sqrt (#(A.filter fun x => src x = p.1)) *
            #(B.filter fun y => tgt y = p.2))) ≤
      X₁ * (#A * #B) + X₂ * (Real.sqrt (#(A.image src) * #A) * #B) := by
  have hA : ∑ i ∈ A.image src, (#(A.filter fun x => src x = i) : ℝ) = #A := by
    exact_mod_cast sum_card_cells src A
  have hB : ∑ j ∈ B.image tgt, (#(B.filter fun y => tgt y = j) : ℝ) = #B := by
    exact_mod_cast sum_card_cells tgt B
  have hsq : ∑ i ∈ A.image src, Real.sqrt (#(A.filter fun x => src x = i)) ≤
      Real.sqrt (#(A.image src) * #A) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := A.image src)
      (f := fun i => Real.sqrt (#(A.filter fun x => src x = i)))
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [← hA]
    exact sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_product, sum_product]
  have e1 : ∑ i ∈ A.image src, ∑ j ∈ B.image tgt,
      (#(A.filter fun x => src x = i) : ℝ) * #(B.filter fun y => tgt y = j) = #A * #B := by
    rw [← hA, ← hB, sum_mul_sum]
  have e2 : ∑ i ∈ A.image src, ∑ j ∈ B.image tgt,
      Real.sqrt (#(A.filter fun x => src x = i)) * #(B.filter fun y => tgt y = j) =
        (∑ i ∈ A.image src, Real.sqrt (#(A.filter fun x => src x = i))) * #B := by
    rw [← hB, sum_mul_sum]
  rw [e1, e2]
  gcongr

end Matches

/-! ### Cauchy–Schwarz over the cell pairs -/

section Big

variable {ι κ γ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- The counted matches in the product of the source cell `p.1` and the target cell `p.2`. -/
noncomputable def cellMatches (src : ℂ → ι) (tgt : ℂ → κ) (E : Finset (ℂ × ℂ)) (p : ι × κ) :
    Finset (ℂ × ℂ) :=
  E.filter fun m => src m.1 = p.1 ∧ tgt m.2 = p.2

/-- The pairs of `A × B` in the product of the source cell `p.1` and the target cell `p.2`. -/
noncomputable def cellProd (A B : Finset ℂ) (src : ℂ → ι) (tgt : ℂ → κ) (p : ι × κ) :
    Finset (ℂ × ℂ) :=
  (A ×ˢ B).filter fun m => src m.1 = p.1 ∧ tgt m.2 = p.2

/-- The weight `√(|A_i||B_j|)` of the pair of cells `p = (i, j)`. -/
noncomputable def cellPairWeight (A B : Finset ℂ) (src : ℂ → ι) (tgt : ℂ → κ) (p : ι × κ) : ℝ :=
  Real.sqrt ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2))

/-- `c²` if the number `c` of matches of `g` in `π` is at least `h₀`, and `0` otherwise. -/
noncomputable def richSq (h₀ : ℝ) (g : ℂ × ℂ) (π : Finset (ℂ × ℂ)) : ℝ :=
  if h₀ ≤ (#(partMatches g π) : ℝ) then (#(partMatches g π) : ℝ) ^ 2 else 0

theorem richSq_nonneg (h₀ : ℝ) (g : ℂ × ℂ) (π : Finset (ℂ × ℂ)) : 0 ≤ richSq h₀ g π := by
  unfold richSq
  split_ifs <;> positivity

/-- The sum of `richSq` over a set of motions is the sum of the squared counts of the motions
with at least `h₀` matches. -/
theorem sum_richSq (h₀ : ℝ) (G : Finset (ℂ × ℂ)) (π : Finset (ℂ × ℂ)) :
    ∑ g ∈ G, richSq h₀ g π = ∑ g ∈ G.filter (fun g => h₀ ≤ (#(partMatches g π) : ℝ)),
      (#(partMatches g π) : ℝ) ^ 2 := by
  rw [sum_filter]
  rfl

/-- The counted matches are the sum of their numbers in the cell pairs. -/
theorem card_eq_sum_cellMatches (src : ℂ → ι) (tgt : ℂ → κ) (E : Finset (ℂ × ℂ)) :
    (#E : ℝ) = ∑ p ∈ E.image (fun m => (src m.1, tgt m.2)), (#(cellMatches src tgt E p) : ℝ) := by
  rw [card_eq_sum_card_image (fun m => (src m.1, tgt m.2)) E]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  congr 2

/-- **The cell pairs with few counted matches** (Section 2.4: "Cell pairs with fewer than
`K₀^{1/2}` counted matches in one motion contribute at most `bRK₀^{1/2}` matches there"). -/
theorem sum_small_le (src : ℂ → ι) (tgt : ℂ → κ) {A : Finset ℂ} (E : Finset (ℂ × ℂ))
    (hE : ∀ m ∈ E, m.1 ∈ A) {b : ℕ}
    (hsrc : ∀ i, #((E.filter fun m => src m.1 = i).image fun m => tgt m.2) ≤ b) {h : ℝ}
    (hh : 0 ≤ h) :
    ∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ h ≤ (#(cellMatches src tgt E p) : ℝ)), (#(cellMatches src tgt E p) : ℝ) ≤
      b * #(A.image src) * h := by
  have hcard : (#((E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => ¬ h ≤ (#(cellMatches src tgt E p) : ℝ))) : ℝ) ≤ b * #(A.image src) := by
    have := (card_filter_le (E.image fun m => (src m.1, tgt m.2))
      (fun p => ¬ h ≤ (#(cellMatches src tgt E p) : ℝ))).trans
      (card_cellPairs_le src tgt E hE hsrc)
    exact_mod_cast this
  calc ∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ h ≤ (#(cellMatches src tgt E p) : ℝ)), (#(cellMatches src tgt E p) : ℝ)
      ≤ ∑ _p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ h ≤ (#(cellMatches src tgt E p) : ℝ)), h :=
        sum_le_sum fun p hp => (not_le.1 (mem_filter.1 hp).2).le
    _ = _ * h := by rw [sum_const, nsmul_eq_mul]
    _ ≤ b * #(A.image src) * h := mul_le_mul_of_nonneg_right hcard hh

/-- **Cauchy–Schwarz over the cell pairs with many counted matches** (Section 2.4: "For the
others, writing `l_g(i, j)` for these counts, Cauchy–Schwarz bounds the square of the total at
`g` by `b ∑_{i,j} l_g(i, j)²/√(α_iβ_j)`. One part in each such pair contains at least
`l_g(i, j)/b` counted matches."). At one motion `g`, the square of the number of counted matches
in the cell pairs with at least `h` of them is at most `bn` times the sum over all pairs of cells
of `b² ∑_c [c_g ≥ h/b] c_g²/√(|A_i||B_j|)`, where `c_g` is the number of matches of `g` in the
part `c` of the product. -/
theorem sq_big_le (src : ℂ → ι) (tgt : ℂ → κ) (part : ℂ × ℂ → γ) {Q A B : Finset ℂ}
    (hA : A ⊆ Q) (hB : B ⊆ Q) {b : ℕ} (hb : 1 ≤ b) (h : ℝ) (g : ℂ × ℂ)
    (E : Finset (ℂ × ℂ)) (hE : ∀ m ∈ E, m.1 ∈ A ∧ m.2 ∈ B ∧ g.1 * m.1 + g.2 = m.2)
    (hsrc : ∀ i, #((E.filter fun m => src m.1 = i).image fun m => tgt m.2) ≤ b)
    (htgt : ∀ j, #((E.filter fun m => tgt m.2 = j).image fun m => src m.1) ≤ b)
    (hpart : ∀ i j, #((E.filter fun m => src m.1 = i ∧ tgt m.2 = j).image part) ≤ b) :
    (∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
        (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)), (#(cellMatches src tgt E p) : ℝ)) ^ 2 ≤
      b * #Q * ∑ p ∈ A.image src ×ˢ B.image tgt,
        b ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hwpos : ∀ p ∈ E.image (fun m => (src m.1, tgt m.2)), 0 < cellPairWeight A B src tgt p := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    obtain ⟨h1, h2, -⟩ := hE m hm
    have a1' : 0 < #(A.filter fun x => src x = src m.1) :=
      card_pos.2 ⟨m.1, mem_filter.2 ⟨h1, rfl⟩⟩
    have a2' : 0 < #(B.filter fun y => tgt y = tgt m.2) :=
      card_pos.2 ⟨m.2, mem_filter.2 ⟨h2, rfl⟩⟩
    have a1 : (0 : ℝ) < #(A.filter fun x => src x = src m.1) := by exact_mod_cast a1'
    have a2 : (0 : ℝ) < #(B.filter fun y => tgt y = tgt m.2) := by exact_mod_cast a2'
    exact Real.sqrt_pos.2 (mul_pos a1 a2)
  have hcpP : E.image (fun m => (src m.1, tgt m.2)) ⊆ A.image src ×ˢ B.image tgt := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    obtain ⟨h1, h2, -⟩ := hE m hm
    exact mem_product.2 ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
  have hY0 : ∀ p, 0 ≤ (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
      richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) :=
    fun p => mul_nonneg (by positivity) (sum_nonneg fun c _ => richSq_nonneg _ _ _)
  -- each pair with many counted matches
  have hxY : ∀ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)),
      (#(cellMatches src tgt E p) : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 *
        (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) := by
    intro p hp
    obtain ⟨hpcp, hph⟩ := mem_filter.1 hp
    have himg_card : #((cellMatches src tgt E p).image part) ≤ b := hpart p.1 p.2
    have hfibne : (cellMatches src tgt E p).Nonempty := by
      obtain ⟨m, hm, hmp⟩ := mem_image.1 hpcp
      refine ⟨m, mem_filter.2 ⟨hm, ?_⟩⟩
      rw [← hmp]
      exact ⟨rfl, rfl⟩
    have hsum : (#(cellMatches src tgt E p) : ℝ) = ∑ c ∈ (cellMatches src tgt E p).image part,
        (#((cellMatches src tgt E p).filter fun m => part m = c) : ℝ) := by
      exact_mod_cast card_eq_sum_card_image part (cellMatches src tgt E p)
    obtain ⟨c, hc, hcle⟩ : ∃ c ∈ (cellMatches src tgt E p).image part,
        (#(cellMatches src tgt E p) : ℝ) ≤
          b * #((cellMatches src tgt E p).filter fun m => part m = c) := by
      refine exists_le_of_sum_le (hfibne.image part) ?_
      calc ∑ _c ∈ (cellMatches src tgt E p).image part, (#(cellMatches src tgt E p) : ℝ)
          = #((cellMatches src tgt E p).image part) * #(cellMatches src tgt E p) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ b * #(cellMatches src tgt E p) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast himg_card) (Nat.cast_nonneg _)
        _ = ∑ c ∈ (cellMatches src tgt E p).image part,
              (b : ℝ) * #((cellMatches src tgt E p).filter fun m => part m = c) := by
            rw [hsum, mul_sum]
    have hsub : (cellMatches src tgt E p).filter (fun m => part m = c) ⊆
        partMatches g ((cellProd A B src tgt p).filter fun m => part m = c) := by
      intro m hm
      obtain ⟨hm1, hmc⟩ := mem_filter.1 hm
      obtain ⟨hmE, hsp⟩ := mem_filter.1 hm1
      obtain ⟨h1, h2, h3⟩ := hE m hmE
      exact mem_partMatches.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, hsp⟩, hmc⟩, h3⟩
    have ht : (#((cellMatches src tgt E p).filter fun m => part m = c) : ℝ) ≤
        #(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) := by
      exact_mod_cast card_le_card hsub
    have hxt : (#(cellMatches src tgt E p) : ℝ) ≤
        b * #(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) :=
      hcle.trans (mul_le_mul_of_nonneg_left ht hb0.le)
    have hth : h / b ≤
        (#(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) : ℝ) := by
      rw [div_le_iff₀ hb0]
      linarith
    have hcC : c ∈ (cellProd A B src tgt p).image part := by
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hc
      obtain ⟨hmE, hsp⟩ := mem_filter.1 hm
      obtain ⟨h1, h2, -⟩ := hE m hmE
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, hsp⟩)
    have hrich : richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c) =
        (#(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) : ℝ) ^ 2 := by
      unfold richSq
      rw [ite_eq_left hth]
    calc (#(cellMatches src tgt E p) : ℝ) ^ 2
        ≤ (b * #(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hxt 2
      _ = (b : ℝ) ^ 2 * richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c) := by
          rw [hrich]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact single_le_sum (f := fun c => richSq (h / b) g
            ((cellProd A B src tgt p).filter fun m => part m = c))
            (fun c _ => richSq_nonneg _ _ _) hcC
  -- the weights
  have hwsum : ∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)), cellPairWeight A B src tgt p ≤ b * #Q := by
    have h1 : ∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
        (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)), cellPairWeight A B src tgt p ≤
        ∑ p ∈ E.image fun m => (src m.1, tgt m.2), cellPairWeight A B src tgt p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => Real.sqrt_nonneg _
    have h2 := sum_sqrt_cells_le src tgt E (fun m hm => ⟨(hE m hm).1, (hE m hm).2.1⟩) hsrc htgt
    have hAQ : (#A : ℝ) ≤ #Q := by exact_mod_cast card_le_card hA
    have hBQ : (#B : ℝ) ≤ #Q := by exact_mod_cast card_le_card hB
    have h3 : (b : ℝ) * (#A + #B) / 2 ≤ b * #Q := by
      have := mul_le_mul_of_nonneg_left (add_le_add hAQ hBQ) hb0.le
      linarith
    exact h1.trans (h2.trans h3)
  rcases ((E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ))).eq_empty_or_nonempty with hbe | hbne
  · rw [hbe, sum_empty]
    have : 0 ≤ ∑ p ∈ A.image src ×ˢ B.image tgt,
        (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p :=
      sum_nonneg fun p _ => div_nonneg (hY0 p) (Real.sqrt_nonneg _)
    rw [zero_pow two_ne_zero]
    positivity
  have hwbig : ∀ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)), 0 < cellPairWeight A B src tgt p :=
    fun p hp => hwpos p (mem_of_mem_filter p hp)
  have hwpos' := sum_pos hwbig hbne
  have titu := sq_sum_div_le_sum_sq_div _ (fun p => (#(cellMatches src tgt E p) : ℝ)) hwbig
  rw [div_le_iff₀ hwpos'] at titu
  have hnum : ∀ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)),
      (#(cellMatches src tgt E p) : ℝ) ^ 2 / cellPairWeight A B src tgt p ≤
        (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p :=
    fun p hp => div_le_div_of_nonneg_right (hxY p hp) (hwbig p hp).le
  have hext := sum_le_sum_of_subset_of_nonneg
    ((filter_subset (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)) _).trans hcpP)
    (f := fun p => (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p)
    (fun p _ _ => div_nonneg (hY0 p) (Real.sqrt_nonneg _))
  have hs0 : 0 ≤ ∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
      (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)),
      (#(cellMatches src tgt E p) : ℝ) ^ 2 / cellPairWeight A B src tgt p :=
    sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (hwbig p hp).le
  calc _ ≤ (∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
          (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)),
          (#(cellMatches src tgt E p) : ℝ) ^ 2 / cellPairWeight A B src tgt p) *
        ∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
          (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)), cellPairWeight A B src tgt p := titu
    _ ≤ (∑ p ∈ (E.image fun m => (src m.1, tgt m.2)).filter
          (fun p => h ≤ (#(cellMatches src tgt E p) : ℝ)),
          (#(cellMatches src tgt E p) : ℝ) ^ 2 / cellPairWeight A B src tgt p) * (b * #Q) :=
        mul_le_mul_of_nonneg_left hwsum hs0
    _ ≤ (∑ p ∈ A.image src ×ˢ B.image tgt,
          (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
            richSq (h / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
            cellPairWeight A B src tgt p) * (b * #Q) :=
        mul_le_mul_of_nonneg_right ((sum_le_sum hnum).trans hext) (by positivity)
    _ = _ := by ring

end Big

/-! ### The assembly -/

section Assembly

/-- The arithmetic at the end of the proof of (2.9): the translations (`T`), the cell pairs with
few counted matches (`S`) and those with many (`B'`) together. -/
theorem cell_final_arith {CS CG b n L lam R K₀ T S B' : ℝ} (hCS : 1 ≤ CS) (hCG : 0 ≤ CG)
    (hb : 1 ≤ b) (hn : 0 ≤ n) (hL : 0 ≤ L) (hR0 : 0 ≤ R)
    (hRK : R ≤ K₀ ^ (1 / 10 : ℝ)) (hK : 1 ≤ K₀) (hT : T ≤ n ^ 3 / K₀)
    (hS : S ≤ b ^ 2 * R ^ 2 / K₀ * (CG * n ^ 3 * (10 * K₀ ^ (1 / 100 : ℝ))))
    (hB : B' ≤ b ^ 3 * n ^ 3 * (288 * CS ^ 2 * L * Real.sqrt lam +
      (1728 * CS ^ 3 * b + 48 * CS) * (Real.sqrt R / Real.sqrt K₀))) :
    T + 2 * S + 2 * B' ≤ (576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 *
      n ^ 3 * (L * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K₀ ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have e1 : 1 / K₀ ≤ κ := by
    rw [hκ, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have e2 : R ^ 2 * K₀ ^ (1 / 100 : ℝ) / K₀ ≤ κ := by
    have hR2 : R ^ 2 ≤ K₀ ^ (1 / 5 : ℝ) := by
      calc R ^ 2 ≤ (K₀ ^ (1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ hR0 hRK 2
        _ = K₀ ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; norm_num
    calc R ^ 2 * K₀ ^ (1 / 100 : ℝ) / K₀ ≤ K₀ ^ (1 / 5 : ℝ) * K₀ ^ (1 / 100 : ℝ) / K₀ := by
          gcongr
      _ = K₀ ^ (-(79 / 100) : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hK0, ← Real.rpow_add hK0]
          norm_num
      _ ≤ κ := by rw [hκ]; exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have e3 : Real.sqrt R / Real.sqrt K₀ ≤ κ := by
    have h1 : Real.sqrt R ≤ K₀ ^ (1 / 20 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc R ^ (1 / 2 : ℝ) ≤ (K₀ ^ (1 / 10 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hR0 hRK (by norm_num)
        _ = K₀ ^ (1 / 20 : ℝ) := by rw [← Real.rpow_mul hK0.le]; norm_num
    have h2 : Real.sqrt K₀ = K₀ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow K₀
    have h3 : 0 < K₀ ^ (1 / 2 : ℝ) := by positivity
    calc Real.sqrt R / Real.sqrt K₀ ≤ K₀ ^ (1 / 20 : ℝ) / K₀ ^ (1 / 2 : ℝ) := by
          rw [h2]
          exact div_le_div_of_nonneg_right h1 h3.le
      _ = K₀ ^ (-(9 / 20) : ℝ) := by rw [← Real.rpow_sub hK0]; norm_num
      _ ≤ κ := by rw [hκ]; exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hN : 0 ≤ n ^ 3 := by positivity
  have hl : 0 ≤ L * Real.sqrt lam := mul_nonneg hL (Real.sqrt_nonneg _)
  have hT' : T ≤ n ^ 3 * κ := by
    calc T ≤ n ^ 3 / K₀ := hT
      _ = n ^ 3 * (1 / K₀) := by ring
      _ ≤ n ^ 3 * κ := mul_le_mul_of_nonneg_left e1 hN
  have hS' : S ≤ 10 * b ^ 2 * CG * n ^ 3 * κ := by
    calc S ≤ _ := hS
      _ = 10 * b ^ 2 * CG * n ^ 3 * (R ^ 2 * K₀ ^ (1 / 100 : ℝ) / K₀) := by ring
      _ ≤ 10 * b ^ 2 * CG * n ^ 3 * κ := mul_le_mul_of_nonneg_left e2 (by positivity)
  have hB' : B' ≤ b ^ 3 * n ^ 3 * (288 * CS ^ 2 * (L * Real.sqrt lam)) +
      b ^ 3 * n ^ 3 * ((1728 * CS ^ 3 * b + 48 * CS) * κ) := by
    calc B' ≤ _ := hB
      _ = b ^ 3 * n ^ 3 * (288 * CS ^ 2 * (L * Real.sqrt lam)) +
          b ^ 3 * n ^ 3 * ((1728 * CS ^ 3 * b + 48 * CS) * (Real.sqrt R / Real.sqrt K₀)) := by
          ring
      _ ≤ _ := by
          gcongr
  have hb4 : 1 ≤ b ^ 4 := one_le_pow₀ hb
  have hb2 : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
  have hb3 : b ^ 3 ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
  have d1 : 0 ≤ (b ^ 4 - 1) * (n ^ 3 * κ) := mul_nonneg (by linarith) (by positivity)
  have d2 : 0 ≤ (b ^ 4 - b ^ 2) * (CG * n ^ 3 * κ) := mul_nonneg (by linarith) (by positivity)
  have d3 : 0 ≤ (b ^ 4 - b ^ 3) * (CS ^ 2 * n ^ 3 * (L * Real.sqrt lam)) :=
    mul_nonneg (by linarith) (by positivity)
  have d4 : 0 ≤ (b ^ 4 - b ^ 3) * (CS * n ^ 3 * κ) := mul_nonneg (by linarith) (by positivity)
  have d5 : 0 ≤ (576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 * n ^ 3 *
      (L * Real.sqrt lam + κ) - (576 * CS ^ 2 * b ^ 4 * n ^ 3 * (L * Real.sqrt lam) +
        (1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 * n ^ 3 * κ) := by
    have : (576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 * n ^ 3 *
        (L * Real.sqrt lam + κ) - (576 * CS ^ 2 * b ^ 4 * n ^ 3 * (L * Real.sqrt lam) +
          (1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 * n ^ 3 * κ) =
        (1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 * n ^ 3 * (L * Real.sqrt lam) +
          576 * CS ^ 2 * b ^ 4 * n ^ 3 * κ := by ring
    rw [this]
    positivity
  nlinarith [d1, d2, d3, d4, d5, hT', hS', hB']

variable {ι κ γ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- The parts of a product of cells: they add up to the product, and have their targets in the
target cell. -/
theorem sum_card_cellParts (A B : Finset ℂ) (src : ℂ → ι) (tgt : ℂ → κ) (part : ℂ × ℂ → γ)
    (p : ι × κ) :
    ∑ c ∈ (cellProd A B src tgt p).image part,
        (#((cellProd A B src tgt p).filter fun m => part m = c) : ℝ) =
      #(A.filter fun x => src x = p.1) * #(B.filter fun y => tgt y = p.2) := by
  have h1 := card_eq_sum_card_image part (cellProd A B src tgt p)
  have h2 : cellProd A B src tgt p =
      (A.filter fun x => src x = p.1) ×ˢ (B.filter fun y => tgt y = p.2) :=
    filter_product (fun x => src x = p.1) (fun y => tgt y = p.2)
  have h3 := congrArg Finset.card h2
  rw [card_product] at h3
  rw [h3] at h1
  exact_mod_cast h1.symm

/-- The pairs of a part have their targets in the target cell. -/
theorem card_image_snd_cellPart_le (A B : Finset ℂ) (src : ℂ → ι) (tgt : ℂ → κ)
    (part : ℂ × ℂ → γ) (p : ι × κ) (c : γ) :
    #(((cellProd A B src tgt p).filter fun m => part m = c).image Prod.snd) ≤
      #(B.filter fun y => tgt y = p.2) := by
  refine card_le_card fun y hy => ?_
  obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
  obtain ⟨hm1, -⟩ := mem_filter.1 hm
  obtain ⟨hmAB, -, hm2⟩ := mem_filter.1 hm1
  exact mem_filter.2 ⟨(mem_product.1 hmAB).2, hm2⟩


/-- **Estimate (2.9) of Section 2.4**, with the constants of the two incidence theorems as
hypotheses: `C_S ≥ 1` that of the point-line theorem (`SpatialBound`), `C_G` that of the bound of
Guth and Katz for `Q` (`RichMotionTail`). Source cells: the fibers of `src` on `A ⊆ Q`, at most
`R ≤ K₀^{1/10}` of them; target cells: the fibers of `tgt` on `B ⊆ Q`; parts: the fibers of
`part` in each product, each with at most `λ|A_i||B_j|` pairs. Motions `g ∈ G`: `|u| = 1` and
`K₀ ≤ k_g ≤ n/K₀`; counted matches: any sets `E g` of pairs `(x, gx)`, `x ∈ A`, `gx ∈ B`, whose
relation between the cells has degree at most `b` both ways and which meet at most `b` parts of
each product. If `L = log(2n) ≤ K₀^{1/100}` and `K₀ ≥ (2C_S b)²`, then
`∑_g |E g|² ≤ C₀ b⁴ n³(L√λ + K₀^{−1/4})`, `C₀ = 576C_S² + 1 + 20C_G + 3456C_S³ + 96C_S`. -/
theorem sum_sq_counted_le {CS CG : ℝ} (hCS : 1 ≤ CS) (hSB : SpatialBound CS) (hCG : 0 ≤ CG)
    {Q A B : Finset ℂ} (hGK : RichMotionTail Q CG) (hA : A ⊆ Q) (hB : B ⊆ Q)
    (src : ℂ → ι) (tgt : ℂ → κ) (part : ℂ × ℂ → γ) {lam R K₀ : ℝ} {b : ℕ} (hb : 1 ≤ b)
    (hlam : 0 ≤ lam) (hR : (#(A.image src) : ℝ) ≤ R) (hRK : R ≤ K₀ ^ (1 / 10 : ℝ))
    (hLK : Real.log (2 * #Q) ≤ K₀ ^ (1 / 100 : ℝ)) (hK : (2 * CS * b) ^ 2 ≤ K₀)
    (hsize : ∀ i j c,
      (#((A ×ˢ B).filter fun m => src m.1 = i ∧ tgt m.2 = j ∧ part m = c) : ℝ) ≤
        lam * #(A.filter fun x => src x = i) * #(B.filter fun y => tgt y = j))
    (G : Finset (ℂ × ℂ)) (E : ℂ × ℂ → Finset (ℂ × ℂ))
    (hG : ∀ g ∈ G, ‖g.1‖ = 1 ∧ K₀ ≤ #(matchSet Q g.1 g.2) ∧
      (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀)
    (hE : ∀ g ∈ G, ∀ m ∈ E g, m.1 ∈ A ∧ m.2 ∈ B ∧ g.1 * m.1 + g.2 = m.2)
    (hsrc : ∀ g ∈ G, ∀ i, #(((E g).filter fun m => src m.1 = i).image fun m => tgt m.2) ≤ b)
    (htgt : ∀ g ∈ G, ∀ j, #(((E g).filter fun m => tgt m.2 = j).image fun m => src m.1) ≤ b)
    (hpart : ∀ g ∈ G, ∀ i j,
      #(((E g).filter fun m => src m.1 = i ∧ tgt m.2 = j).image part) ≤ b) :
    ∑ g ∈ G, (#(E g) : ℝ) ^ 2 ≤
      (576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * b ^ 4 * #Q ^ 3 *
        (Real.log (2 * #Q) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  classical
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hK4 : 4 ≤ K₀ := by
    have : (2 : ℝ) ≤ 2 * CS * b := by nlinarith
    nlinarith
  have hK0 : 0 < K₀ := by linarith
  rcases G.eq_empty_or_nonempty with hG0 | ⟨g₀, hg₀⟩
  · rw [hG0, sum_empty]
    have hlog : 0 ≤ Real.log (2 * (#Q : ℝ)) := by
      rcases Nat.eq_zero_or_pos #Q with hQ | hQ
      · rw [hQ, Nat.cast_zero, mul_zero, Real.log_zero]
      · exact Real.log_nonneg (by have : (1 : ℝ) ≤ #Q := by exact_mod_cast hQ
                                  linarith)
    positivity
  have hKn : K₀ ≤ #Q := by
    obtain ⟨-, hlo, hhi⟩ := hG g₀ hg₀
    have : (#Q : ℝ) / K₀ ≤ #Q := div_le_self (Nat.cast_nonneg _) (by linarith)
    linarith
  have hn1 : (1 : ℝ) ≤ #Q := by linarith
  have hL0 : 0 ≤ Real.log (2 * (#Q : ℝ)) := Real.log_nonneg (by linarith)
  have hR0 : 0 ≤ R := (Nat.cast_nonneg _).trans hR
  have hh0 : 0 < Real.sqrt K₀ := Real.sqrt_pos.2 hK0
  have hhsq : Real.sqrt K₀ * Real.sqrt K₀ = K₀ := Real.mul_self_sqrt hK0.le
  have hh₀ : 2 * CS ≤ Real.sqrt K₀ / b := by
    rw [le_div_iff₀ hb0]
    calc 2 * CS * b = Real.sqrt ((2 * CS * b) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt K₀ := Real.sqrt_le_sqrt hK
  have hh₀0 : 0 < Real.sqrt K₀ / b := by positivity
  -- the translations
  have hTr : ∑ g ∈ G.filter (fun g => g.1 = 1), (#(E g) : ℝ) ^ 2 ≤ (#Q : ℝ) ^ 3 / K₀ :=
    sum_sq_translations_le hK0 _ E
      (fun g hg => ⟨(mem_filter.1 hg).2, (hG g (mem_of_mem_filter g hg)).2.2⟩)
      (fun g hg m hm => by
        obtain ⟨h1, h2, h3⟩ := hE g (mem_of_mem_filter g hg) m hm
        exact ⟨hA h1, hB h2, h3⟩)
  -- the rotations: the cell pairs with few and with many counted matches
  have hsq : ∀ g, (#(E g) : ℝ) ^ 2 ≤
      2 * (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 +
      2 * (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 := by
    intro g
    rw [card_eq_sum_cellMatches src tgt (E g), ← sum_filter_add_sum_filter_not _
      (fun p => Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ))]
    nlinarith [sq_nonneg ((∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) -
      (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)))]
  -- few counted matches
  have hsmall : ∀ g ∈ G.filter (fun g => ¬ g.1 = 1),
      (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 ≤
        b ^ 2 * R ^ 2 / K₀ * (#(matchSet Q g.1 g.2) : ℝ) ^ 2 := by
    intro g hg
    have hgG := mem_of_mem_filter g hg
    have h1 := sum_small_le src tgt (E g) (fun m hm => (hE g hgG m hm).1) (hsrc g hgG) hh0.le
    have hs0 : 0 ≤ ∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hk : K₀ ≤ (#(matchSet Q g.1 g.2) : ℝ) := (hG g hgG).2.1
    have h2 : (b : ℝ) * #(A.image src) * Real.sqrt K₀ ≤
        b * R / Real.sqrt K₀ * #(matchSet Q g.1 g.2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hh0]
      have e : (b : ℝ) * #(A.image src) * Real.sqrt K₀ * Real.sqrt K₀ =
          b * #(A.image src) * K₀ := by
        rw [mul_assoc _ (Real.sqrt K₀), hhsq]
      rw [e]
      have := mul_le_mul hR hk hK0.le hR0
      nlinarith
    calc _ ≤ (b * R / Real.sqrt K₀ * #(matchSet Q g.1 g.2)) ^ 2 :=
          pow_le_pow_left₀ hs0 (h1.trans h2) 2
      _ = b ^ 2 * R ^ 2 / K₀ * (#(matchSet Q g.1 g.2) : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt hK0.le]
          ring
  have hkk : ∑ g ∈ G.filter (fun g => ¬ g.1 = 1), (#(matchSet Q g.1 g.2) : ℝ) ^ 2 ≤
      CG * #Q ^ 3 * (10 * K₀ ^ (1 / 100 : ℝ)) := by
    have hGK' : RichMotionTail (Q.image (RingHom.id ℂ)) CG := by
      have : Q.image (RingHom.id ℂ) = Q := by
        ext z
        simp
      rw [this]
      exact hGK
    have h1 := sum_sq_matchSet_le_of_tail (RingHom.id ℂ) hCG hGK' (by linarith : (2 : ℝ) ≤ K₀)
      hKn (G.filter (fun g => ¬ g.1 = 1))
      (fun g hg => ⟨by simpa using (hG g (mem_of_mem_filter g hg)).1,
        (hG g (mem_of_mem_filter g hg)).2.1⟩)
    have h2 : Real.log (#Q / K₀) ≤ K₀ ^ (1 / 100 : ℝ) := by
      have : Real.log (#Q / K₀) ≤ Real.log (2 * #Q) :=
        Real.log_le_log (by positivity) (by
          have : (#Q : ℝ) / K₀ ≤ #Q := div_le_self (Nat.cast_nonneg _) (by linarith)
          linarith)
      linarith
    have h3 : (1 : ℝ) ≤ K₀ ^ (1 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h4 : 4 + 6 * Real.log (#Q / K₀) ≤ 10 * K₀ ^ (1 / 100 : ℝ) := by linarith
    calc _ ≤ CG * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / K₀)) := h1
      _ ≤ CG * #Q ^ 3 * (10 * K₀ ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hS : ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
      (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => ¬ Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 ≤
      b ^ 2 * R ^ 2 / K₀ * (CG * #Q ^ 3 * (10 * K₀ ^ (1 / 100 : ℝ))) := by
    calc _ ≤ ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
          b ^ 2 * R ^ 2 / K₀ * (#(matchSet Q g.1 g.2) : ℝ) ^ 2 := sum_le_sum hsmall
      _ = b ^ 2 * R ^ 2 / K₀ * ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
          (#(matchSet Q g.1 g.2) : ℝ) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hkk (by positivity)
  -- many counted matches: Cauchy–Schwarz at each rotation
  have hbig : ∀ g ∈ G.filter (fun g => ¬ g.1 = 1),
      (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 ≤
      b * #Q * ∑ p ∈ A.image src ×ˢ B.image tgt,
        b ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p := fun g hg =>
    sq_big_le src tgt part hA hB hb (Real.sqrt K₀) g (E g) (hE g (mem_of_mem_filter g hg))
      (hsrc g (mem_of_mem_filter g hg)) (htgt g (mem_of_mem_filter g hg))
      (hpart g (mem_of_mem_filter g hg))
  -- the count at one part, summed over the rotations
  have hpartsum : ∀ p ∈ A.image src ×ˢ B.image tgt, ∀ c,
      ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
          richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c) ≤
        288 * CS ^ 2 * (#((cellProd A B src tgt p).filter fun m => part m = c) : ℝ) ^
            (3 / 2 : ℝ) * Real.log (2 * #Q) +
          1728 * CS ^ 3 * #((cellProd A B src tgt p).filter fun m => part m = c) *
            #(((cellProd A B src tgt p).filter fun m => part m = c).image Prod.snd) /
            (Real.sqrt K₀ / b) +
          48 * CS * #((cellProd A B src tgt p).filter fun m => part m = c) *
            (Real.sqrt (#Q / K₀) * Real.sqrt #(B.filter fun y => tgt y = p.2)) := by
    intro p _ c
    have hβn : (#(B.filter fun y => tgt y = p.2) : ℝ) ≤ #Q := by
      exact_mod_cast (card_filter_le _ _).trans (card_le_card hB)
    have hH0 : 0 ≤ Real.sqrt (#Q / K₀) * Real.sqrt #(B.filter fun y => tgt y = p.2) := by
      positivity
    have hHn : Real.sqrt (#Q / K₀) * Real.sqrt #(B.filter fun y => tgt y = p.2) ≤ #Q := by
      have h1 : Real.sqrt (#Q / K₀) ≤ Real.sqrt #Q :=
        Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg _) (by linarith))
      have h2 : Real.sqrt #(B.filter fun y => tgt y = p.2) ≤ Real.sqrt #Q := Real.sqrt_le_sqrt hβn
      calc _ ≤ Real.sqrt #Q * Real.sqrt #Q :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = #Q := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hk : ∀ g ∈ G.filter (fun g => ¬ g.1 = 1),
        (#(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) : ℝ) ≤
          Real.sqrt (#Q / K₀) * Real.sqrt #(B.filter fun y => tgt y = p.2) := by
      intro g hg
      have hgG := mem_of_mem_filter g hg
      obtain ⟨hgu, -, hghi⟩ := hG g hgG
      have hg0 : g.1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hgu
        exact zero_ne_one hgu
      have t1 : (#(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) : ℝ) ≤
          #Q / K₀ := by
        have : #(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) ≤
            #(matchSet Q g.1 g.2) := card_le_card_matchSet (fun m hm => by
          obtain ⟨hmπ, hmg⟩ := mem_partMatches.1 hm
          obtain ⟨hm1, -⟩ := mem_filter.1 hmπ
          obtain ⟨hmAB, -⟩ := mem_filter.1 hm1
          obtain ⟨h1, h2⟩ := mem_product.1 hmAB
          exact ⟨hA h1, hB h2, hmg⟩)
        exact (Nat.cast_le.2 this).trans hghi
      have t2 : (#(partMatches g ((cellProd A B src tgt p).filter fun m => part m = c)) : ℝ) ≤
          #(B.filter fun y => tgt y = p.2) := by
        exact_mod_cast (card_partMatches_le_targets _ hg0).trans
          (card_image_snd_cellPart_le A B src tgt part p c)
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul t1 t2 (Nat.cast_nonneg _) (by positivity)
    have hGrot : ∀ g ∈ G.filter (fun g => ¬ g.1 = 1), ‖g.1‖ = 1 ∧ g.1 ≠ 1 :=
      fun g hg => ⟨(hG g (mem_of_mem_filter g hg)).1, (mem_filter.1 hg).2⟩
    have h := sum_sq_part_le_log hCS hSB ((cellProd A B src tgt p).filter fun m => part m = c)
      (G.filter (fun g => ¬ g.1 = 1)) hGrot hh₀ hH0 hHn hn1 hk
    rw [sum_richSq]
    exact h
  -- the parts of one product
  have hprod : ∀ p ∈ A.image src ×ˢ B.image tgt,
      (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
        ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
          richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p ≤
      (b : ℝ) ^ 2 * (288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam *
          ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) +
        (1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) + 48 * CS * Real.sqrt (#Q / K₀)) *
          (Real.sqrt #(A.filter fun x => src x = p.1) * #(B.filter fun y => tgt y = p.2))) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have ha1 : (0 : ℝ) < #(A.filter fun x => src x = p.1) := by
      obtain ⟨x, hx, hxp⟩ := mem_image.1 hp1
      have : 0 < #(A.filter fun x => src x = p.1) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxp⟩⟩
      exact_mod_cast this
    have hβ1 : (0 : ℝ) < #(B.filter fun y => tgt y = p.2) := by
      obtain ⟨y, hy, hyp⟩ := mem_image.1 hp2
      have : 0 < #(B.filter fun y => tgt y = p.2) := card_pos.2 ⟨y, mem_filter.2 ⟨hy, hyp⟩⟩
      exact_mod_cast this
    have hβn : (#(B.filter fun y => tgt y = p.2) : ℝ) ≤ #Q := by
      exact_mod_cast (card_filter_le _ _).trans (card_le_card hB)
    have hw : 0 < cellPairWeight A B src tgt p := Real.sqrt_pos.2 (mul_pos ha1 hβ1)
    have hparts := sum_parts_le hCS ((cellProd A B src tgt p).image part)
      (fun c => (cellProd A B src tgt p).filter fun m => part m = c)
      (a := #(A.filter fun x => src x = p.1)) (β := #(B.filter fun y => tgt y = p.2))
      (lam := lam) (n := #Q) (K₀ := K₀) (h₀ := Real.sqrt K₀ / b) (L := Real.log (2 * #Q))
      ha1.le hβ1.le hβn hlam hh₀0 hL0
      (fun c _ => by
        have := hsize p.1 p.2 c
        rw [cellProd, filter_filter]
        simpa only [and_assoc] using this)
      (sum_card_cellParts A B src tgt part p)
      (fun c _ => by exact_mod_cast card_image_snd_cellPart_le A B src tgt part p c)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hw]
    calc _ ≤ ∑ c ∈ (cellProd A B src tgt p).image part,
          (288 * CS ^ 2 * (#((cellProd A B src tgt p).filter fun m => part m = c) : ℝ) ^
              (3 / 2 : ℝ) * Real.log (2 * #Q) +
            1728 * CS ^ 3 * #((cellProd A B src tgt p).filter fun m => part m = c) *
              #(((cellProd A B src tgt p).filter fun m => part m = c).image Prod.snd) /
              (Real.sqrt K₀ / b) +
            48 * CS * #((cellProd A B src tgt p).filter fun m => part m = c) *
              (Real.sqrt (#Q / K₀) * Real.sqrt #(B.filter fun y => tgt y = p.2))) :=
          sum_le_sum fun c _ => hpartsum p hp c
      _ ≤ _ := hparts
      _ = _ := by
          rw [cellPairWeight]
          ring
  -- summing over the rotations and the products
  have hswap : ∑ g ∈ G.filter (fun g => ¬ g.1 = 1), ∑ p ∈ A.image src ×ˢ B.image tgt,
      (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p =
      ∑ p ∈ A.image src ×ˢ B.image tgt,
        (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
          ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
            richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
          cellPairWeight A B src tgt p := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_div, ← mul_sum, sum_comm]
  have hAQ : (#A : ℝ) ≤ #Q := by exact_mod_cast card_le_card hA
  have hBQ : (#B : ℝ) ≤ #Q := by exact_mod_cast card_le_card hB
  have hX₂ : 0 ≤ 1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) +
      48 * CS * Real.sqrt (#Q / K₀) := by positivity
  have hprods := sum_products_le src tgt A B (X₁ := 288 * CS ^ 2 * Real.log (2 * #Q) *
    Real.sqrt lam) hX₂
  have hsum2 : ∑ p ∈ A.image src ×ˢ B.image tgt,
      (288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam *
          ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) +
        (1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) + 48 * CS * Real.sqrt (#Q / K₀)) *
          (Real.sqrt #(A.filter fun x => src x = p.1) * #(B.filter fun y => tgt y = p.2))) ≤
      288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam * (#Q * #Q) +
        (1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) + 48 * CS * Real.sqrt (#Q / K₀)) *
          (Real.sqrt (R * #Q) * #Q) := by
    refine hprods.trans ?_
    have hX₁ : 0 ≤ 288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam := by positivity
    have e1 : (#A : ℝ) * #B ≤ #Q * #Q := mul_le_mul hAQ hBQ (Nat.cast_nonneg _) (by positivity)
    have e2 : Real.sqrt (#(A.image src) * #A) * #B ≤ Real.sqrt (R * #Q) * #Q :=
      mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul hR hAQ (Nat.cast_nonneg _) hR0)) hBQ
        (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left e1 hX₁
    have := mul_le_mul_of_nonneg_left e2 hX₂
    linarith
  have hfin2 : (1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) +
      48 * CS * Real.sqrt (#Q / K₀)) * (Real.sqrt (R * #Q) * #Q) =
      (1728 * CS ^ 3 * b + 48 * CS) * (Real.sqrt R / Real.sqrt K₀) * #Q ^ 2 := by
    have hsn : Real.sqrt (#Q : ℝ) * Real.sqrt #Q = #Q := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hR0]
    have hK' : Real.sqrt K₀ ≠ 0 := hh0.ne'
    have hb' : (b : ℝ) ≠ 0 := hb0.ne'
    calc _ = (1728 * CS ^ 3 * b + 48 * CS) * (Real.sqrt R / Real.sqrt K₀) *
          (#Q * (Real.sqrt #Q * Real.sqrt #Q)) := by
          field_simp
      _ = _ := by
          rw [hsn]
          ring
  have hB' : ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
      (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
        (fun p => Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
          (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 ≤
      b ^ 3 * #Q ^ 3 * (288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam +
        (1728 * CS ^ 3 * b + 48 * CS) * (Real.sqrt R / Real.sqrt K₀)) := by
    calc _ ≤ ∑ g ∈ G.filter (fun g => ¬ g.1 = 1), (b : ℝ) * #Q *
          ∑ p ∈ A.image src ×ˢ B.image tgt,
            b ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
              richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
              cellPairWeight A B src tgt p := sum_le_sum hbig
      _ = (b : ℝ) * #Q * ∑ p ∈ A.image src ×ˢ B.image tgt,
          (b : ℝ) ^ 2 * (∑ c ∈ (cellProd A B src tgt p).image part,
            ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
              richSq (Real.sqrt K₀ / b) g ((cellProd A B src tgt p).filter fun m => part m = c)) /
            cellPairWeight A B src tgt p := by
          rw [← mul_sum, hswap]
      _ ≤ (b : ℝ) * #Q * ∑ p ∈ A.image src ×ˢ B.image tgt,
          (b : ℝ) ^ 2 * (288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam *
              ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) +
            (1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) + 48 * CS * Real.sqrt (#Q / K₀)) *
              (Real.sqrt #(A.filter fun x => src x = p.1) * #(B.filter fun y => tgt y = p.2))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hprod) (by positivity)
      _ = (b : ℝ) * #Q * b ^ 2 * ∑ p ∈ A.image src ×ˢ B.image tgt,
          (288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam *
              ((#(A.filter fun x => src x = p.1) : ℝ) * #(B.filter fun y => tgt y = p.2)) +
            (1728 * CS ^ 3 * Real.sqrt #Q / (Real.sqrt K₀ / b) + 48 * CS * Real.sqrt (#Q / K₀)) *
              (Real.sqrt #(A.filter fun x => src x = p.1) * #(B.filter fun y => tgt y = p.2))) := by
          rw [← mul_sum]
          ring
      _ ≤ (b : ℝ) * #Q * b ^ 2 * (288 * CS ^ 2 * Real.log (2 * #Q) * Real.sqrt lam * (#Q * #Q) +
          (1728 * CS ^ 3 * b + 48 * CS) * (Real.sqrt R / Real.sqrt K₀) * #Q ^ 2) := by
          rw [← hfin2]
          exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = _ := by ring
  -- all together
  have hsplit := (sum_filter_add_sum_filter_not G (fun g => g.1 = 1)
    (fun g => (#(E g) : ℝ) ^ 2)).symm
  have hrot : ∑ g ∈ G.filter (fun g => ¬ g.1 = 1), (#(E g) : ℝ) ^ 2 ≤
      2 * ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
        (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
          (fun p => Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
            (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 +
      2 * ∑ g ∈ G.filter (fun g => ¬ g.1 = 1),
        (∑ p ∈ ((E g).image fun m => (src m.1, tgt m.2)).filter
          (fun p => ¬ Real.sqrt K₀ ≤ (#(cellMatches src tgt (E g) p) : ℝ)),
            (#(cellMatches src tgt (E g) p) : ℝ)) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun g _ => hsq g
  have hfin := cell_final_arith hCS hCG hb1 (Nat.cast_nonneg #Q) hL0 hR0 hRK (by linarith) hTr hS
    hB'
  rw [hsplit]
  linarith

end Assembly

/-- **Estimate (2.9)** with one absolute constant `C₀`, which also gives the threshold on `K₀`:
if `K₀ ≥ C₀b²`, at most `K₀^{1/10}` source cells are occupied and `L ≤ K₀^{1/100}`, then
`∑_g l_g² ≤ C₀ b⁴ n³ (L√λ + K₀^{−1/4})`. The constant comes from the point-line theorem of the
Lean proof of Assertion A (`exists_spatial_bound`) and the bound of Guth and Katz
(`guthKatz`). -/
theorem cellPartition.{u, v, w} : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {ι : Type u} {κ : Type v} {γ : Type w} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
      {Q A B : Finset ℂ} (_ : A ⊆ Q) (_ : B ⊆ Q) (src : ℂ → ι) (tgt : ℂ → κ)
      (part : ℂ × ℂ → γ) {lam K₀ : ℝ} {b : ℕ} (_ : 1 ≤ b) (_ : 0 ≤ lam)
      (_ : (#(A.image src) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
      (_ : Real.log (2 * #Q) ≤ K₀ ^ (1 / 100 : ℝ)) (_ : C₀ * b ^ 2 ≤ K₀)
      (_ : ∀ i j c,
        (#((A ×ˢ B).filter fun m => src m.1 = i ∧ tgt m.2 = j ∧ part m = c) : ℝ) ≤
          lam * #(A.filter fun x => src x = i) * #(B.filter fun y => tgt y = j))
      (G : Finset (ℂ × ℂ)) (E : ℂ × ℂ → Finset (ℂ × ℂ))
      (_ : ∀ g ∈ G, ‖g.1‖ = 1 ∧ K₀ ≤ #(matchSet Q g.1 g.2) ∧
        (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀)
      (_ : ∀ g ∈ G, ∀ m ∈ E g, m.1 ∈ A ∧ m.2 ∈ B ∧ g.1 * m.1 + g.2 = m.2)
      (_ : ∀ g ∈ G, ∀ i, #(((E g).filter fun m => src m.1 = i).image fun m => tgt m.2) ≤ b)
      (_ : ∀ g ∈ G, ∀ j, #(((E g).filter fun m => tgt m.2 = j).image fun m => src m.1) ≤ b)
      (_ : ∀ g ∈ G, ∀ i j,
        #(((E g).filter fun m => src m.1 = i ∧ tgt m.2 = j).image part) ≤ b),
      ∑ g ∈ G, (#(E g) : ℝ) ^ 2 ≤
        C₀ * b ^ 4 * #Q ^ 3 * (Real.log (2 * #Q) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨CS, hCS, hSB⟩ := exists_spatial_bound
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hC : 576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS ≤
      576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS + 4 * CS ^ 2 := by
    nlinarith [sq_nonneg CS]
  have hC1 : (1 : ℝ) ≤ 576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS + 4 * CS ^ 2 := by
    have : 0 ≤ CS ^ 3 := by positivity
    nlinarith [sq_nonneg CS]
  refine ⟨_, hC1, ?_⟩
  intro ι κ γ _ _ _ Q A B hA hB src tgt part lam K₀ b hb hlam hR hLK hK hsize G E hG hE hsrc
    htgt hpart
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
  have hK' : (2 * CS * b) ^ 2 ≤ K₀ := by
    have e : (2 * CS * b) ^ 2 = 4 * CS ^ 2 * (b : ℝ) ^ 2 := by ring
    rw [e]
    refine le_trans ?_ hK
    have : 4 * CS ^ 2 ≤ 576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS + 4 * CS ^ 2 := by
      have : 0 ≤ CS ^ 3 := by positivity
      nlinarith [sq_nonneg CS]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hK0 : 0 ≤ K₀ := le_trans (by positivity) hK
  have h := sum_sq_counted_le hCS hSB hCG (hGK Q) hA hB src tgt part hb hlam le_rfl hR hLK hK'
    hsize G E hG hE hsrc htgt hpart
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)) ?_)
  have hlog : 0 ≤ Real.log (2 * (#Q : ℝ)) := by
    rcases Nat.eq_zero_or_pos #Q with hQ | hQ
    · rw [hQ, Nat.cast_zero, mul_zero, Real.log_zero]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ #Q := by exact_mod_cast hQ
                                linarith)
  have := Real.rpow_nonneg hK0 (-(1 / 4 : ℝ))
  positivity

end ArithmeticRigidity.AssertionB

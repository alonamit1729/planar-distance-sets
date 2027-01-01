/-
Estimate (11.3) of Section 11.3 of Price's manuscript (Hexagon 2612.03581v1), "a child
estimate", as a theorem of this library.

"We record an application of (2.9). Fix source and target rectangles and prescribed first-residue
multipliers on the coordinates being tested. On one side of the source read parents at any given
depths, with at most `K₀^{0.1}` occupied parents. Suppose within each such parent no joint child
accounts for more than a fraction `λ` of the points there. Allow arbitrary restrictions of this
side made before computing the parent and child fractions. For the specified multipliers the
number `l_g` of matches from this side to a specified target side, in the middle range, satisfies
`∑_g l_g² ≪ n³(L√λ + K₀^{−1/4})`. (11.3)
Indeed read parents on the target at the source depths. Within each pair of parents subtract
representatives, divide each coordinate by the corresponding power of the uniformizer and reduce
to first residues. Partition potential matches by target digit vector minus the prescribed
diagonal times source digit vector. Each part has fraction `≤ λ` by fixing the target point. Each
motion uses one part in a parent pair and has the partial bijection property. This proves (11.3).
With this hypothesis on one side we can count comparisons using Cauchy–Schwarz against `k_g` on
the other, giving `O(n³L(λ^{1/4} + K₀^{−1/8}))`. With the same bound on both sides we get
`O(n³L(√λ + K₀^{−1/4}))`." (Section 11.3)

Setting. As in `CellPartition.lean`: the points are a finite set `Q ⊆ ℂ`, `n = |Q|`,
`L = log(2n)`, a motion `g = (u, t)` is `z ↦ uz + t`. The source side is `A ⊆ Q` with parent
labels `par`, the target side `B ⊆ Q` with the target parents `par'` (read at the source depths),
and `part (x, y)` is the label of the part of the pair `(x, y)` (in the manuscript the target
digit vector minus the prescribed diagonal times the source digit vector, within the pair of
parents). The three facts the manuscript reads off from the digits are the hypotheses:
* `hchild`: for a fixed target point `y` and a part `c`, the points of the parent `i` whose pair
  with `y` lies in the part `c` are at most `λ` of the parent (they form one joint child);
* `hpb`: each motion gives a partial bijection between source and target parents;
* `hone`: each motion uses one part in a parent pair.
The proof is (2.9) with `b = 1` (`cellPartition`).

Main declarations:
* `sideMatches`: the matches `(x, g x)` from `A` into `B`; `card_sideMatches`: their number is
  `l_g = |{x ∈ A : g x ∈ B}|`.
* `card_part_le_of_child`: the parts have size at most `λ|A_i||B_j|`.
* `sum_sq_child_le`: **estimate (11.3)** with the constants of the two incidence theorems as
  hypotheses; `childEstimate`: estimate (11.3) with one absolute constant.
* `sum_mul_le_of_sum_sq_le`: Cauchy–Schwarz for the comparisons between two rectangles.
-/
import ArithmeticRigidity.AssertionB.CellPartition

open Finset PriceEntropy

namespace ArithmeticRigidity.AssertionB

section Child

variable {ι κ γ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- The matches `(x, g x)` of the motion `g` from `A` into `B`. -/
noncomputable def sideMatches (A B : Finset ℂ) (g : ℂ × ℂ) : Finset (ℂ × ℂ) :=
  (A.filter fun x => g.1 * x + g.2 ∈ B).image fun x => (x, g.1 * x + g.2)

theorem mem_sideMatches {A B : Finset ℂ} {g m : ℂ × ℂ} :
    m ∈ sideMatches A B g ↔ m.1 ∈ A ∧ m.2 ∈ B ∧ g.1 * m.1 + g.2 = m.2 := by
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hm
    obtain ⟨hxA, hxB⟩ := mem_filter.1 hx
    exact ⟨hxA, hxB, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine mem_image.2 ⟨m.1, mem_filter.2 ⟨h1, h3 ▸ h2⟩, ?_⟩
    rw [h3]

/-- The number of matches of `g` from `A` into `B` is `l_g = |{x ∈ A : g x ∈ B}|`. -/
theorem card_sideMatches (A B : Finset ℂ) (g : ℂ × ℂ) :
    #(sideMatches A B g) = #(A.filter fun x => g.1 * x + g.2 ∈ B) :=
  card_image_of_injective _ fun _ _ h => (Prod.ext_iff.1 h).1

/-- Fixing the target point: if every joint child holds at most `λ` of its parent, the part `c`
of the product of the parent `i` and the target parent `j` has at most `λ|A_i||B_j|` pairs. -/
theorem card_part_le_of_child {A B : Finset ℂ} (par : ℂ → ι) (par' : ℂ → κ)
    (part : ℂ × ℂ → γ) {lam : ℝ}
    (hchild : ∀ i, ∀ y ∈ B, ∀ c,
      (#(A.filter fun x => par x = i ∧ part (x, y) = c) : ℝ) ≤
        lam * #(A.filter fun x => par x = i)) (i : ι) (j : κ) (c : γ) :
    (#((A ×ˢ B).filter fun m => par m.1 = i ∧ par' m.2 = j ∧ part m = c) : ℝ) ≤
      lam * #(A.filter fun x => par x = i) * #(B.filter fun y => par' y = j) := by
  have e : #((A ×ˢ B).filter fun m => par m.1 = i ∧ par' m.2 = j ∧ part m = c) =
      ∑ y ∈ B.filter (fun y => par' y = j), #(A.filter fun x => par x = i ∧ part (x, y) = c) := by
    rw [card_filter, sum_product_right, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [card_filter]
    split_ifs with hy
    · refine sum_congr rfl fun x _ => ?_
      simp only [hy, true_and]
    · refine sum_eq_zero fun x _ => ?_
      simp only [hy, false_and, and_false, ite_false]
  rw [e, Nat.cast_sum]
  calc _ ≤ ∑ y ∈ B.filter (fun y => par' y = j), lam * (#(A.filter fun x => par x = i) : ℝ) :=
        sum_le_sum fun y hy => hchild i y (mem_filter.1 hy).1 c
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- The partial bijection property: at a motion that respects parents in both directions, the
matches from one parent reach at most one target parent. -/
theorem card_tgt_image_le_one {A B : Finset ℂ} (par : ℂ → ι) (par' : ℂ → κ) {g : ℂ × ℂ}
    (hpb : ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
      (par x = par x' ↔ par' (g.1 * x + g.2) = par' (g.1 * x' + g.2))) (i : ι) :
    #(((sideMatches A B g).filter fun m => par m.1 = i).image fun m => par' m.2) ≤ 1 := by
  refine card_le_one.2 fun a ha a' ha' => ?_
  obtain ⟨m, hm, rfl⟩ := mem_image.1 ha
  obtain ⟨m', hm', rfl⟩ := mem_image.1 ha'
  obtain ⟨hm, hmi⟩ := mem_filter.1 hm
  obtain ⟨hm', hmi'⟩ := mem_filter.1 hm'
  obtain ⟨h1, h2, h3⟩ := mem_sideMatches.1 hm
  obtain ⟨h1', h2', h3'⟩ := mem_sideMatches.1 hm'
  have := (hpb m.1 h1 m'.1 h1' (h3 ▸ h2) (h3' ▸ h2')).1 (hmi.trans hmi'.symm)
  rwa [h3, h3'] at this

/-- The partial bijection property, backwards: the matches into one target parent come from at
most one parent. -/
theorem card_src_image_le_one {A B : Finset ℂ} (par : ℂ → ι) (par' : ℂ → κ) {g : ℂ × ℂ}
    (hpb : ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
      (par x = par x' ↔ par' (g.1 * x + g.2) = par' (g.1 * x' + g.2))) (j : κ) :
    #(((sideMatches A B g).filter fun m => par' m.2 = j).image fun m => par m.1) ≤ 1 := by
  refine card_le_one.2 fun a ha a' ha' => ?_
  obtain ⟨m, hm, rfl⟩ := mem_image.1 ha
  obtain ⟨m', hm', rfl⟩ := mem_image.1 ha'
  obtain ⟨hm, hmj⟩ := mem_filter.1 hm
  obtain ⟨hm', hmj'⟩ := mem_filter.1 hm'
  obtain ⟨h1, h2, h3⟩ := mem_sideMatches.1 hm
  obtain ⟨h1', h2', h3'⟩ := mem_sideMatches.1 hm'
  refine (hpb m.1 h1 m'.1 h1' (h3 ▸ h2) (h3' ▸ h2')).2 ?_
  rw [h3, h3']
  exact hmj.trans hmj'.symm

/-- Each motion uses one part in a parent pair. -/
theorem card_part_image_le_one {A B : Finset ℂ} (par : ℂ → ι) (par' : ℂ → κ)
    (part : ℂ × ℂ → γ) {g : ℂ × ℂ}
    (hone : ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
      par x = par x' → part (x, g.1 * x + g.2) = part (x', g.1 * x' + g.2)) (i : ι) (j : κ) :
    #(((sideMatches A B g).filter fun m => par m.1 = i ∧ par' m.2 = j).image part) ≤ 1 := by
  refine card_le_one.2 fun a ha a' ha' => ?_
  obtain ⟨m, hm, rfl⟩ := mem_image.1 ha
  obtain ⟨m', hm', rfl⟩ := mem_image.1 ha'
  obtain ⟨hm, hmi, -⟩ := mem_filter.1 hm
  obtain ⟨hm', hmi', -⟩ := mem_filter.1 hm'
  obtain ⟨h1, h2, h3⟩ := mem_sideMatches.1 hm
  obtain ⟨h1', h2', h3'⟩ := mem_sideMatches.1 hm'
  have := hone m.1 h1 m'.1 h1' (h3 ▸ h2) (h3' ▸ h2') (hmi.trans hmi'.symm)
  rwa [h3, h3'] at this

/-- **Estimate (11.3)**, with the constants `C_S` of the point-line theorem and `C_G` of the bound
of Guth and Katz as hypotheses: this is (2.9) with `b = 1`. -/
theorem sum_sq_child_le {CS CG : ℝ} (hCS : 1 ≤ CS) (hSB : SpatialBound CS) (hCG : 0 ≤ CG)
    {Q A B : Finset ℂ} (hGK : RichMotionTail Q CG) (hA : A ⊆ Q) (hB : B ⊆ Q)
    (par : ℂ → ι) (par' : ℂ → κ) (part : ℂ × ℂ → γ) {lam K₀ : ℝ} (hlam : 0 ≤ lam)
    (hR : (#(A.image par) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
    (hLK : Real.log (2 * #Q) ≤ K₀ ^ (1 / 100 : ℝ)) (hK : (2 * CS) ^ 2 ≤ K₀)
    (hchild : ∀ i, ∀ y ∈ B, ∀ c,
      (#(A.filter fun x => par x = i ∧ part (x, y) = c) : ℝ) ≤
        lam * #(A.filter fun x => par x = i))
    (G : Finset (ℂ × ℂ))
    (hG : ∀ g ∈ G, ‖g.1‖ = 1 ∧ K₀ ≤ #(matchSet Q g.1 g.2) ∧
      (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀)
    (hpb : ∀ g ∈ G, ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
      (par x = par x' ↔ par' (g.1 * x + g.2) = par' (g.1 * x' + g.2)))
    (hone : ∀ g ∈ G, ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
      par x = par x' → part (x, g.1 * x + g.2) = part (x', g.1 * x' + g.2)) :
    ∑ g ∈ G, (#(A.filter fun x => g.1 * x + g.2 ∈ B) : ℝ) ^ 2 ≤
      (576 * CS ^ 2 + 1 + 20 * CG + 3456 * CS ^ 3 + 96 * CS) * #Q ^ 3 *
        (Real.log (2 * #Q) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  have h := sum_sq_counted_le hCS hSB hCG hGK hA hB par par' part (b := 1) le_rfl hlam le_rfl hR
    hLK (by rw [Nat.cast_one, mul_one]; exact hK) (card_part_le_of_child par par' part hchild) G
    (sideMatches A B) hG (fun g _ m hm => mem_sideMatches.1 hm)
    (fun g hg => card_tgt_image_le_one par par' (hpb g hg))
    (fun g hg => card_src_image_le_one par par' (hpb g hg))
    (fun g hg => card_part_image_le_one par par' part (hone g hg))
  simp only [card_sideMatches, Nat.cast_one, one_pow, mul_one] at h
  exact h

end Child

/-- **Estimate (11.3)** with one absolute constant `C₀` (the constant of `cellPartition`): if
`K₀ ≥ C₀`, at most `K₀^{1/10}` parents are occupied and `L ≤ K₀^{1/100}`, then
`∑_g l_g² ≤ C₀ n³ (L√λ + K₀^{−1/4})`. -/
theorem childEstimate.{u, v, w} : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {ι : Type u} {κ : Type v} {γ : Type w} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
      {Q A B : Finset ℂ} (_ : A ⊆ Q) (_ : B ⊆ Q) (par : ℂ → ι) (par' : ℂ → κ)
      (part : ℂ × ℂ → γ) {lam K₀ : ℝ} (_ : 0 ≤ lam)
      (_ : (#(A.image par) : ℝ) ≤ K₀ ^ (1 / 10 : ℝ))
      (_ : Real.log (2 * #Q) ≤ K₀ ^ (1 / 100 : ℝ)) (_ : C₀ ≤ K₀)
      (_ : ∀ i, ∀ y ∈ B, ∀ c,
        (#(A.filter fun x => par x = i ∧ part (x, y) = c) : ℝ) ≤
          lam * #(A.filter fun x => par x = i))
      (G : Finset (ℂ × ℂ))
      (_ : ∀ g ∈ G, ‖g.1‖ = 1 ∧ K₀ ≤ #(matchSet Q g.1 g.2) ∧
        (#(matchSet Q g.1 g.2) : ℝ) ≤ #Q / K₀)
      (_ : ∀ g ∈ G, ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
        (par x = par x' ↔ par' (g.1 * x + g.2) = par' (g.1 * x' + g.2)))
      (_ : ∀ g ∈ G, ∀ x ∈ A, ∀ x' ∈ A, g.1 * x + g.2 ∈ B → g.1 * x' + g.2 ∈ B →
        par x = par x' → part (x, g.1 * x + g.2) = part (x', g.1 * x' + g.2)),
      ∑ g ∈ G, (#(A.filter fun x => g.1 * x + g.2 ∈ B) : ℝ) ^ 2 ≤
        C₀ * #Q ^ 3 * (Real.log (2 * #Q) * Real.sqrt lam + K₀ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C₀, hC₀, h⟩ := cellPartition.{u, v, w}
  refine ⟨C₀, hC₀, ?_⟩
  intro ι κ γ _ _ _ Q A B hA hB par par' part lam K₀ hlam hR hLK hK hchild G hG hpb hone
  have h1 := h hA hB par par' part (b := 1) le_rfl hlam hR hLK
    (by rw [Nat.cast_one, one_pow, mul_one]; exact hK)
    (card_part_le_of_child par par' part hchild) G (sideMatches A B) hG
    (fun g _ m hm => mem_sideMatches.1 hm)
    (fun g hg => card_tgt_image_le_one par par' (hpb g hg))
    (fun g hg => card_src_image_le_one par par' (hpb g hg))
    (fun g hg => card_part_image_le_one par par' part (hone g hg))
  simp only [card_sideMatches, Nat.cast_one, one_pow, mul_one] at h1
  exact h1

/-- Cauchy–Schwarz for the comparisons between two rectangles: if `∑_g a_g² ≤ X` and
`∑_g b_g² ≤ Y`, then `∑_g a_g b_g ≤ √(XY)`. With (11.3) on one side this counts comparisons as
in the manuscript. -/
theorem sum_mul_le_of_sum_sq_le {α : Type*} (G : Finset α) (a b : α → ℝ) {X Y : ℝ}
    (hX : ∑ g ∈ G, a g ^ 2 ≤ X) (hY : ∑ g ∈ G, b g ^ 2 ≤ Y) :
    ∑ g ∈ G, a g * b g ≤ Real.sqrt (X * Y) := by
  have h0 : 0 ≤ ∑ g ∈ G, a g ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h0' : 0 ≤ ∑ g ∈ G, b g ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  exact (sum_mul_sq_le_sq_mul_sq G a b).trans (mul_le_mul hX hY h0' (h0.trans hX))

end ArithmeticRigidity.AssertionB

/-
Section 11.5 of Price's manuscript (Hexagon 2612.03581v1): projections of the label sets, and the
choice of the reference motion for (11.7), in any abelian group.

"First, on any additive projection `π` of the label group, `|πX|, |πY|` are comparable within
`S^{O_C(1)}`. The maximum population in a projected class on either retained side, as a mass, is
`≤ S^{O_C(1)}/|πX|` (11.6). Indeed subtract from a largest fiber one representative of each
image label of `X`. The results are distinct, giving the bound on fiber sizes using (11.1).
Interchanging sides proves comparability. Every fixed sum and difference of copies of `πX, πY` has
size at most `|πX|S^{O_C(1)}` [...]. For the projection, add to representatives a largest fiber of
`X`, of size at least `|X|/|πX|`, and apply the original bound with one more summand. [...]
For a uniform such comparison take the set `U_g` of target labels used by the first-match
restriction at source depths. These sets have size at least `r_ρ S^{−O_C(1)}`, lie in a fixed set
of size at most `r_ρ S^{O_C(1)}` by the target mass restriction, and lie in the respective affine
images of `X_ρ`. For two independent draws the expected intersection size is at least
`r_ρ S^{−O_C(1)}` by Cauchy–Schwarz. Since each size is at most `r_ρ`, fix one draw `g₀` for
which a fraction `≥ S^{−O_C(1)}` of the comparisons have intersection with `U_{g₀}` of size at
least `r_ρ S^{−O_C(1)}` [...]. Use the triangle estimate in (5.1) between the two affine images
through their intersection, and apply `G_{g₀}^{−1}` after removing the translations. This proves
(11.7)." (Section 11.5)

THIS FILE (Claude) proves these steps for an additive map `π : G → H` of abelian groups and finite
sets, with every power of `S` an explicit constant.
* `card_image_mul_card_fiber_le`: **sums of projections**: adding a fiber of `π` on `D` to one
  representative of each element of `π A` gives `|π A| |D ∩ π⁻¹t| ≤ |A + D|`; with `A = −D′` this
  is the fiber bound of (11.6), `|D ∩ π⁻¹t| |π D′| ≤ |D − D′|` (`card_fiber_mul_card_image_sub_le`).
* `exists_card_le_mul_fiber`: a largest fiber has at least `|D|/|π D|` elements.
* `card_image_mul_card_le`: `|π A| |D| ≤ |π D| |A + D|`, so every fixed sum of projections, and
  `|π Y|` for the other side, is at most `|π X|` times the ratio `|A + X|/|X|` (comparability).
* `card_parents_mul_children_le`: **(12.2)** of Section 12.1: `N` children at parent zero in
  `π₊ B` give `|π₋ π₊ X| N ≤ |π₊ (X + B)|`.
* `card_sub_mul_le_of_common`: **(11.7) through a common part** (the triangle estimate):
  `|A − C| |U| ≤ |A − A| |C − C|` for `U ⊆ A ∩ C`.
* `sum_sum_card_inter`: `∑_{g₀} ∑_g |U_g ∩ U_{g₀}| = ∑_v (#{g : v ∈ U_g})²`.
* `exists_ref_of_sets`: **the choice of `g₀`**: for sets `a ≤ |U_g| ≤ r` in a fixed `V`, some
  `g₀` has `|U_g ∩ U_{g₀}| ≥ a²/(2|V|)` for at least `|M| a²/(2|V| r)` of the `g ∈ M`.
-/
import ArithmeticRigidity.Defs

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Projections

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-- **Sums of projections** (Section 11.5): add a fiber of `π` on `D` to one representative of each
element of `π A`; the results are distinct, so `|π A| |D ∩ π⁻¹t| ≤ |A + D|`. -/
theorem card_image_mul_card_fiber_le (π : G →+ H) (A D : Finset G) (t : H) :
    #(A.image π) * #(D.filter fun d => π d = t) ≤ #(A + D) := by
  have hrep : ∀ u ∈ A.image π, ∃ a ∈ A, π a = u := fun u hu => by
    obtain ⟨a, ha, hau⟩ := mem_image.1 hu
    exact ⟨a, ha, hau⟩
  choose! rep hrepA hrepπ using hrep
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => rep x.1 + x.2) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact add_mem_add (hrepA _ h1) (mem_filter.1 h2).1
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    obtain ⟨hy1, hy2⟩ := mem_product.1 hy
    have hπ : π (rep x.1 + x.2) = π (rep y.1 + y.2) := congrArg π hxy
    rw [map_add, map_add, (mem_filter.1 hx2).2, (mem_filter.1 hy2).2, hrepπ _ hx1,
      hrepπ _ hy1] at hπ
    have h1 : x.1 = y.1 := add_right_cancel hπ
    have hxy' : rep y.1 + x.2 = rep y.1 + y.2 := by
      have := hxy
      simp only at this
      rw [h1] at this
      exact this
    exact Prod.ext h1 (add_left_cancel hxy')

/-- **The fiber bound of (11.6)**: subtracting from a fiber of `π` on `D` one representative of
each element of `π D′` gives `|D ∩ π⁻¹t| |π D′| ≤ |D − D′|`. -/
theorem card_fiber_mul_card_image_sub_le (π : G →+ H) (D D' : Finset G) (t : H) :
    #(D.filter fun d => π d = t) * #(D'.image π) ≤ #(D - D') := by
  have h := card_image_mul_card_fiber_le π (-D') D t
  have himage : (-D').image π = -(D'.image π) := by
    ext u
    simp only [mem_image, mem_neg]
    constructor
    · rintro ⟨a, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨π d, ⟨d, hd, rfl⟩, by rw [map_neg]⟩
    · rintro ⟨v, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨-d, ⟨d, hd, rfl⟩, by rw [map_neg]⟩
  rw [himage, card_neg, neg_add_eq_sub] at h
  rw [mul_comm]
  exact h

omit [DecidableEq G] in
/-- **A largest fiber** of `π` on a nonempty `D` has at least `|D|/|π D|` elements. -/
theorem exists_card_le_mul_fiber (π : G →+ H) {D : Finset G} (hD : D.Nonempty) :
    ∃ t, #D ≤ #(D.image π) * #(D.filter fun d => π d = t) := by
  obtain ⟨t, -, hmax⟩ := exists_max_image (D.image π)
    (fun t => #(D.filter fun d => π d = t)) (hD.image _)
  refine ⟨t, ?_⟩
  rw [card_eq_sum_card_image π D]
  calc ∑ u ∈ D.image π, #(D.filter fun d => π d = u)
      ≤ ∑ _u ∈ D.image π, #(D.filter fun d => π d = t) := sum_le_sum hmax
    _ = #(D.image π) * #(D.filter fun d => π d = t) := by rw [sum_const, smul_eq_mul]

/-- **Comparability of projections** (Section 11.5): add a largest fiber of `π` on `D` to
representatives of `π A`: `|π A| |D| ≤ |π D| |A + D|`. -/
theorem card_image_mul_card_le (π : G →+ H) (A : Finset G) {D : Finset G} (hD : D.Nonempty) :
    #(A.image π) * #D ≤ #(D.image π) * #(A + D) := by
  obtain ⟨t, ht⟩ := exists_card_le_mul_fiber π hD
  calc #(A.image π) * #D
      ≤ #(A.image π) * (#(D.image π) * #(D.filter fun d => π d = t)) :=
        Nat.mul_le_mul_left _ ht
    _ = #(D.image π) * (#(A.image π) * #(D.filter fun d => π d = t)) := by ring
    _ ≤ #(D.image π) * #(A + D) :=
        Nat.mul_le_mul_left _ (card_image_mul_card_fiber_le π A D t)

/-- **(12.2)** (Section 12.1): if `N` children with parent zero occur in `π₊ B`, then
`|π₋ π₊ X| N ≤ |π₊ (X + B)|`: add those children to one representative of each parent of `π₊ X`.
Here `π₊ = πc` is the projection to the child depths and `π₋ = πp` the map from children to
parents. -/
theorem card_parents_mul_children_le {H' : Type*} [AddCommGroup H'] [DecidableEq H']
    (πc : G →+ H) (πp : H →+ H') (X B : Finset G) :
    #((X.image πc).image πp) * #((B.image πc).filter fun c => πp c = 0) ≤
      #((X + B).image πc) := by
  have h := card_image_mul_card_fiber_le πp (X.image πc) (B.image πc) 0
  rwa [← image_add] at h

end Projections

section Triangle

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **(11.7) through a common part** (Section 11.5, the triangle estimate of (5.1)): if `U` lies
in both `A` and `C`, then `|A − C| |U| ≤ |A − A| |C − C|`. -/
theorem card_sub_mul_le_of_common {A C U : Finset G} (hA : U ⊆ A) (hC : U ⊆ C) :
    #(A - C) * #U ≤ #(A - A) * #(C - C) := by
  calc #(A - C) * #U ≤ #(A - U) * #(C - U) := ruzsa_triangle_inequality_sub_sub_sub A U C
    _ ≤ #(A - A) * #(C - C) :=
        Nat.mul_le_mul (card_le_card (sub_subset_sub_left hA))
          (card_le_card (sub_subset_sub_left hC))

end Triangle

section Reference

variable {α β : Type*} [DecidableEq β]

/-- The sum of the intersections of the sets `U_g ⊆ V` over pairs of `M` is the sum of the
squares of the multiplicities: `∑_{g₀} ∑_g |U_g ∩ U_{g₀}| = ∑_{v ∈ V} (#{g : v ∈ U_g})²`. -/
theorem sum_sum_card_inter (M : Finset α) (U : α → Finset β) (V : Finset β)
    (hUV : ∀ g ∈ M, U g ⊆ V) :
    ∑ g₀ ∈ M, ∑ g ∈ M, #(U g ∩ U g₀) = ∑ v ∈ V, #(M.filter fun g => v ∈ U g) ^ 2 := by
  have e1 : ∀ g ∈ M, ∀ g₀ ∈ M, #(U g ∩ U g₀) =
      ∑ v ∈ V, (if v ∈ U g then (1 : ℕ) else 0) * (if v ∈ U g₀ then 1 else 0) := by
    intro g hg g₀ _
    have : U g ∩ U g₀ = V.filter (fun v => v ∈ U g ∧ v ∈ U g₀) := by
      ext v
      simp only [mem_inter, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hUV g hg h1, h1, h2⟩
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
    rw [this, card_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : v ∈ U g <;> by_cases h2 : v ∈ U g₀ <;> simp [h1, h2]
  calc ∑ g₀ ∈ M, ∑ g ∈ M, #(U g ∩ U g₀)
      = ∑ g₀ ∈ M, ∑ g ∈ M, ∑ v ∈ V,
          (if v ∈ U g then (1 : ℕ) else 0) * (if v ∈ U g₀ then 1 else 0) :=
        sum_congr rfl fun g₀ hg₀ => sum_congr rfl fun g hg => e1 g hg g₀ hg₀
    _ = ∑ v ∈ V, ∑ g₀ ∈ M, ∑ g ∈ M,
          (if v ∈ U g then (1 : ℕ) else 0) * (if v ∈ U g₀ then 1 else 0) := by
        refine (sum_congr rfl fun g₀ _ => sum_comm).trans ?_
        exact sum_comm
    _ = ∑ v ∈ V, #(M.filter fun g => v ∈ U g) ^ 2 := by
        refine sum_congr rfl fun v _ => ?_
        rw [sq, card_filter, sum_mul_sum, sum_comm]

/-- **The choice of `g₀`** (Section 11.5): let `U_g ⊆ V` for `g ∈ M`, with `a ≤ |U_g| ≤ r`. By
Cauchy–Schwarz the intersections `|U_g ∩ U_{g₀}|` sum to at least `|M|² a²/|V|` over pairs, so some
`g₀ ∈ M` has `|U_g ∩ U_{g₀}| ≥ a²/(2|V|)` for at least `|M| a²/(2|V| r)` of the `g ∈ M`. -/
theorem exists_ref_of_sets {M : Finset α} (hM : M.Nonempty) (U : α → Finset β) (V : Finset β)
    (hUV : ∀ g ∈ M, U g ⊆ V) (hV : V.Nonempty) {a r : ℝ} (ha : 0 ≤ a)
    (haU : ∀ g ∈ M, a ≤ #(U g)) (hUr : ∀ g ∈ M, (#(U g) : ℝ) ≤ r) :
    ∃ g₀ ∈ M, (#M : ℝ) * a ^ 2 / (2 * #V * r) ≤
      #(M.filter fun g => a ^ 2 / (2 * #V) ≤ #(U g ∩ U g₀)) := by
  have hV0 : (0 : ℝ) < #V := by exact_mod_cast hV.card_pos
  -- the multiplicities
  have hmult : (∑ v ∈ V, (#(M.filter fun g => v ∈ U g) : ℝ)) = ∑ g ∈ M, (#(U g) : ℝ) := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := V) (t := M)
      (r := fun v g => v ∈ U g)
    simp only [bipartiteAbove, bipartiteBelow] at h
    rw [← Nat.cast_sum, ← Nat.cast_sum, h]
    congr 1
    refine sum_congr rfl fun g hg => ?_
    rw [filter_mem_eq_inter, inter_eq_right.2 (hUV g hg)]
  have hsumU : (#M : ℝ) * a ≤ ∑ g ∈ M, (#(U g) : ℝ) := by
    calc (#M : ℝ) * a = ∑ _g ∈ M, a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ M, (#(U g) : ℝ) := sum_le_sum haU
  -- Cauchy–Schwarz
  have hCS : ((#M : ℝ) * a) ^ 2 ≤ #V * ∑ g₀ ∈ M, ∑ g ∈ M, (#(U g ∩ U g₀) : ℝ) := by
    have h1 : (∑ g₀ ∈ M, ∑ g ∈ M, (#(U g ∩ U g₀) : ℝ)) =
        ∑ v ∈ V, (#(M.filter fun g => v ∈ U g) : ℝ) ^ 2 := by
      have := sum_sum_card_inter M U V hUV
      exact_mod_cast this
    rw [h1]
    calc ((#M : ℝ) * a) ^ 2 ≤ (∑ v ∈ V, (#(M.filter fun g => v ∈ U g) : ℝ)) ^ 2 := by
          rw [hmult]
          exact pow_le_pow_left₀ (by positivity) hsumU 2
      _ ≤ #V * ∑ v ∈ V, (#(M.filter fun g => v ∈ U g) : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  -- a good `g₀`
  have hex : ∃ g₀ ∈ M, (#M : ℝ) * a ^ 2 / #V ≤ ∑ g ∈ M, (#(U g ∩ U g₀) : ℝ) := by
    refine exists_le_of_sum_le hM ?_
    rw [sum_const, nsmul_eq_mul]
    calc (#M : ℝ) * ((#M : ℝ) * a ^ 2 / #V) = ((#M : ℝ) * a) ^ 2 / #V := by ring
      _ ≤ ∑ g₀ ∈ M, ∑ g ∈ M, (#(U g ∩ U g₀) : ℝ) := by
          rw [div_le_iff₀ hV0]
          linarith [hCS]
  obtain ⟨g₀, hg₀, hsum⟩ := hex
  refine ⟨g₀, hg₀, ?_⟩
  -- split the sum at the threshold
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = a ^ 2 / (2 * #V) := ⟨_, rfl⟩
  rw [← hθ]
  have hr0 : 0 ≤ r := by
    obtain ⟨g, hg⟩ := hM
    exact ha.trans ((haU g hg).trans (hUr g hg))
  have hsplit : ∑ g ∈ M, (#(U g ∩ U g₀) : ℝ) ≤
      #(M.filter fun g => θ ≤ #(U g ∩ U g₀)) * r + #M * θ := by
    rw [← sum_filter_add_sum_filter_not M (fun g => θ ≤ (#(U g ∩ U g₀) : ℝ))]
    refine add_le_add ?_ ?_
    · calc ∑ g ∈ M.filter (fun g => θ ≤ (#(U g ∩ U g₀) : ℝ)), (#(U g ∩ U g₀) : ℝ)
          ≤ ∑ _g ∈ M.filter (fun g => θ ≤ (#(U g ∩ U g₀) : ℝ)), r := by
            refine sum_le_sum fun g hg => ?_
            have hgM := (mem_filter.1 hg).1
            exact (Nat.cast_le.2 (card_le_card inter_subset_left)).trans (hUr g hgM)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    · calc ∑ g ∈ M.filter (fun g => ¬θ ≤ (#(U g ∩ U g₀) : ℝ)), (#(U g ∩ U g₀) : ℝ)
          ≤ ∑ _g ∈ M.filter (fun g => ¬θ ≤ (#(U g ∩ U g₀) : ℝ)), θ := by
            refine sum_le_sum fun g hg => ?_
            exact (not_le.1 (mem_filter.1 hg).2).le
        _ = #(M.filter fun g => ¬θ ≤ (#(U g ∩ U g₀) : ℝ)) * θ := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ #M * θ := by
            have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hθ0
  rcases hr0.lt_or_eq with hr | hr
  · rw [div_le_iff₀ (by positivity)]
    have key : (#M : ℝ) * a ^ 2 / #V - #M * θ ≤ #(M.filter fun g => θ ≤ #(U g ∩ U g₀)) * r := by
      linarith
    have hθ' : (#M : ℝ) * a ^ 2 / #V - #M * θ = #M * a ^ 2 / (2 * #V) := by
      rw [hθ]
      field_simp
      ring
    rw [hθ'] at key
    calc (#M : ℝ) * a ^ 2 = #M * a ^ 2 / (2 * #V) * (2 * #V) := by field_simp
      _ ≤ #(M.filter fun g => θ ≤ #(U g ∩ U g₀)) * r * (2 * #V) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = _ := by ring
  · rw [← hr, mul_zero, div_zero]
    exact Nat.cast_nonneg _

end Reference

end ArithmeticRigidity.AssertionB

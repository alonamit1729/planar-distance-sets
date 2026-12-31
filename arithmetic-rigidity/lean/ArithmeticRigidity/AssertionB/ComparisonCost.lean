/-
Section 22.6 of Price's manuscript (Hexagon 2612.03581v1), first two paragraphs: the cost of
the comparisons in the exceptional cases of Section 22.5.

"The comparisons of passing segments in the exceptional cases just counted cost
`o(n³ ω R^{−100})`. To keep the factor `ω`, for each motion `g` with middle rotation
satisfying (22.3) partition its domain by `(s_p, ψ([x_p]), s_{gp}, ψ([x_{gp}]))`. There are at
most `e^{R¹¹}` labels, since the projection ignores long parameters. On a product of parts,
the offset pair `s, t` of (22.6) is fixed. In a two-witness case `z` is fixed too. Any two
distinct points in such a product give a comparison of the form (22.6) since both are in the
motion's domain. Thus the counts of §22.5 apply even if the color and passing requirements
are dropped on any of those products with the exceptional conditions.

For products with a part smaller than `n e^{−R³⁰}`, use the last inequality of (22.2),
bounding the count per product by `R^{C₀} ω n² e^{−0.4 R³⁰} (k_g / n)^{1.5}`. Sum over the
label pairs, then over translations by the first moment and over the `≤ e^{O(d² (R² + 1))}`
rotations. This is negligible. On larger products use the second inequality of (22.2),
bounding by `R^{C₀} ω` times the full product. The diagonal included costs at most `n²` per
rotation before that factor by the first moment. For the rest, a pair `u, v` of a rotation
and a source displacement in §22.5 allows at most `n²` independent choices of the first
source and first target points, determining both segments. The bound `n e^{−R^0.18}` from
that section suffices, proving the stated comparison cost."

A comparison is a pair of segments `((p, q), (p', q'))` of points of `P` with
`p' − q' = u (p − q)`. Its motion is `g z = u z + t` with `t = p' − u p`, the domain of `g`
is `matchSet P u t`, and `k_g` is the size of that domain.

* `card_pass_inter_rel_domain_le`: **one domain.** For `D ⊆ P` with at most `N` labels and a
  set `E` of pairs of labels, the passing pairs of `D × D` with labels in `E` number at most
  `N² B ε₂^{s₁} ω n |D| + B ω #{pairs of D × D with labels in E}`. The first term is for the
  products with a part smaller than `ε₂ n`, by the third line of (22.2) and
  `(ab)^s ≤ ε₂^{s₁} (|D| / n)` (`mul_rpow_le_rpow_mul`; the manuscript has the factor
  `(k_g / n)^{1.5}`, the first power is what the first moment needs). The second term is for
  the other products, by the second line of (22.2).
* `excComparisons P pass lab ρ Ex`: the comparisons with ratio `ρ` whose first segment passes
  and whose 4 labels satisfy `Ex`. `card_excComparisons_fiber_le`, `card_rel_matchSet_le`:
  for one motion they correspond to the pairs of points of its domain.
* `card_excComparisons_le`: **one ratio**, by the sum over the translations and the first
  moment `∑_t k_g ≤ n²` (`sum_card_matchSet_le`).
* `sum_card_excComparisons_le`: **the sum over the ratios.** If `X` contains the pair
  `(u, p − q)` of every comparison with `p ≠ q` and labels in `Ex u`, the comparisons number
  at most `#Us · N² B ε₂^{s₁} ω n³ + B ω (#Us · n² + n² · #X)`: small products, diagonal, rest.
* `ptLabel`: the label `(s_p, ψ([x_p]))` of a point with its representation
  `p = s_p + α x_p`. `card_image_ptLabel_le`: at most `#A · ∏_{i short} (4M_i + 1)` labels;
  `sq_card_image_ptLabel_le_exp`: at most `e^{R¹¹}` pairs of labels in the ranges of the
  manuscript, for `R ≥ 4`.
* `ExcComparison`: the comparison is exceptional for the rotation `u`, that is, for its pair
  of offsets `o = (s_p − s_q, s_{p'} − s_{q'})`: `u` is the only rotation that occurs for
  `o`, or `ψ([c o + x_p − x_q]) ≠ 0`, or `dim_E W₀ ≥ 2`. `ExcLabels`, `excLabels_iff`: this is
  a condition on the 4 labels. `exceptional_of_excComparison`: such a comparison with `p ≠ q`
  gives the exceptional pair `(u, p − q)` of `ExceptionalPairs.lean`.
* `sum_card_excComparisons_le_exp`: **the cost in the ranges of the manuscript.** In the
  setting of `card_exceptional_le_exp`, with `2|A| ≤ e^{R^0.01}`, `2n ≥ e^{R¹⁰⁰}` and the bound
  (22.2) with `B = R^{C₀}`, exponent `0.95` and threshold `e^{−R³⁰}`, the exceptional
  comparisons with passing first segment, summed over the rotations of `𝒰`, number at most
  `3 R^{C₀} e^{−R^0.18} ω n³`.
* `sum_card_excComparisons_le_rpow`: **the stated cost**, at most `R^{−100} ω n³`, for
  `R ≥ (100 (C₀ + 101))^100`.

The second segment of a comparison need not pass and no colours are used: a comparison of
retained segments of one colour is one of these comparisons. Not in this file: the relation
`𝓔` of (22.12), the classification of the same-colour comparisons outside `𝓔`, and the use
of the count of pairs to points (`PairsToPoints.lean`), which finish Section 22.6.
-/
import ArithmeticRigidity.AssertionB.ExceptionalPairs
import ArithmeticRigidity.AssertionB.SmallMatches

open Finset Module NumberField
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

/-! ### The passing pairs in the products of the parts of one domain -/

section Products

/-- If `a ≤ ε`, `a, b ≤ δ ≤ 1` and `2s − s₁ ≥ 1`, then `(ab)^s ≤ ε^{s₁} δ`. -/
theorem mul_rpow_le_rpow_mul_of_le {a b δ ε s s₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haδ : a ≤ δ)
    (hbδ : b ≤ δ) (hδ1 : δ ≤ 1) (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s) (hs2 : 1 ≤ 2 * s - s₁)
    (h : a ≤ ε) : (a * b) ^ s ≤ ε ^ s₁ * δ := by
  have hδ0 : 0 ≤ δ := ha.trans haδ
  have hε0 : 0 ≤ ε := ha.trans h
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2 hss
    linarith
  have h1 : a ^ s = a ^ s₁ * a ^ (s - s₁) := by
    rw [← Real.rpow_add' ha (by simpa using hs0)]
    congr 1
    ring
  have h2 : a ^ s₁ ≤ ε ^ s₁ := Real.rpow_le_rpow ha h hs₁
  have h3 : a ^ (s - s₁) ≤ δ ^ (s - s₁) := Real.rpow_le_rpow ha haδ (by linarith)
  have h4 : b ^ s ≤ δ ^ s := Real.rpow_le_rpow hb hbδ (by linarith)
  have h5 : δ ^ (s - s₁) * δ ^ s = δ ^ (2 * s - s₁) := by
    rw [← Real.rpow_add' hδ0 (by
      intro h0
      linarith)]
    congr 1
    ring
  have h6 : δ ^ (2 * s - s₁) ≤ δ := by
    calc δ ^ (2 * s - s₁) ≤ δ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 zero_le_one hs2
      _ = δ := Real.rpow_one δ
  have hn1 : 0 ≤ a ^ s₁ := Real.rpow_nonneg ha _
  have hn2 : 0 ≤ a ^ (s - s₁) := Real.rpow_nonneg ha _
  have hn3 : 0 ≤ b ^ s := Real.rpow_nonneg hb _
  have hn4 : 0 ≤ ε ^ s₁ := Real.rpow_nonneg hε0 _
  have hn5 : 0 ≤ δ ^ (s - s₁) := Real.rpow_nonneg hδ0 _
  calc (a * b) ^ s = a ^ s * b ^ s := Real.mul_rpow ha hb
    _ = a ^ s₁ * a ^ (s - s₁) * b ^ s := by rw [h1]
    _ ≤ ε ^ s₁ * δ ^ (s - s₁) * δ ^ s :=
        mul_le_mul (mul_le_mul h2 h3 hn2 hn4) h4 hn3 (mul_nonneg hn4 hn5)
    _ = ε ^ s₁ * (δ ^ (s - s₁) * δ ^ s) := by ring
    _ ≤ ε ^ s₁ * δ := by
        rw [h5]
        exact mul_le_mul_of_nonneg_left h6 hn4

/-- If `a ≤ ε` or `b ≤ ε`, `a, b ≤ δ ≤ 1` and `2s − s₁ ≥ 1`, then `(ab)^s ≤ ε^{s₁} δ`. In
the manuscript `s = 0.95` and `s₁ = 0.4`. -/
theorem mul_rpow_le_rpow_mul {a b δ ε s s₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haδ : a ≤ δ)
    (hbδ : b ≤ δ) (hδ1 : δ ≤ 1) (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s) (hs2 : 1 ≤ 2 * s - s₁)
    (hsmall : a ≤ ε ∨ b ≤ ε) : (a * b) ^ s ≤ ε ^ s₁ * δ := by
  rcases hsmall with h | h
  · exact mul_rpow_le_rpow_mul_of_le ha hb haδ hbδ hδ1 hs₁ hss hs2 h
  · rw [mul_comm]
    exact mul_rpow_le_rpow_mul_of_le hb ha hbδ haδ hδ1 hs₁ hss hs2 h

variable {α Λ : Type*} [DecidableEq α] [DecidableEq Λ]

/-- **The passing pairs in the products of the parts of one domain.** Let `D ⊆ P` carry at
most `N` labels, and let `E` be a set of pairs of labels. If the second and third lines of
(22.2) hold, with threshold `ε₂` and exponent `s`, then the passing pairs of `D × D` whose
pair of labels lies in `E` number at most

  `N² · B ε₂^{s₁} ω n |D| + B ω · #{(p, q) ∈ D × D with labels in E}`,

for `0 ≤ s₁ ≤ s` with `2s − s₁ ≥ 1`. The first term is for the products with a part of
relative size below `ε₂`, the second for the other products. -/
theorem card_pass_inter_rel_domain_le
    {P D : Finset α} {lam : α → Λ} {E : Finset (Λ × Λ)} {pass : Finset (α × α)}
    {ω B s s₁ ε₂ N : ℝ}
    (hD : D ⊆ P) (hP : 0 < #P) (hω : 0 ≤ ω) (hB : 0 ≤ B)
    (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s) (hs2 : 1 ≤ 2 * s - s₁) (hε₂ : 0 ≤ ε₂) (hN0 : 0 ≤ N)
    (hN : (#(D.image lam) : ℝ) ≤ N)
    (h₂ : ∀ X ⊆ P, ∀ Y ⊆ P, ε₂ ≤ (#X : ℝ) / #P → ε₂ ≤ (#Y : ℝ) / #P →
      (#(pass ∩ (X ×ˢ Y)) : ℝ) ≤
        B * ((#X : ℝ) / #P * ((#Y : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2))
    (h₃ : ∀ X ⊆ P, ∀ Y ⊆ P, (#(pass ∩ (X ×ˢ Y)) : ℝ) ≤
        B * ((#X : ℝ) / #P * ((#Y : ℝ) / #P)) ^ s * (ω * (#P : ℝ) ^ 2)) :
    (#(pass ∩ rel D lam E) : ℝ) ≤
      N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P * #D)) + B * ω * #(rel D lam E) := by
  obtain ⟨E', hE'⟩ : ∃ E' : Finset (Λ × Λ),
      E' = E.filter (fun e => e.1 ∈ D.image lam ∧ e.2 ∈ D.image lam) := ⟨_, rfl⟩
  have hrel : rel D lam E = rel D lam E' := by
    ext ⟨p, q⟩
    simp only [mem_rel, hE', mem_filter, mem_image]
    constructor
    · rintro ⟨⟨hp, hq⟩, he⟩
      exact ⟨⟨hp, hq⟩, he, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
    · rintro ⟨hpq, he, -⟩
      exact ⟨hpq, he⟩
  have hcardE' : (#E' : ℝ) ≤ N ^ 2 := by
    have h1 : #E' ≤ #(D.image lam ×ˢ D.image lam) := by
      refine card_le_card fun e he => ?_
      rw [hE'] at he
      obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      exact mem_product.2 ⟨h1, h2⟩
    rw [card_product] at h1
    calc (#E' : ℝ) ≤ (#(D.image lam) : ℝ) * #(D.image lam) := by exact_mod_cast h1
      _ ≤ N * N := mul_le_mul hN hN (Nat.cast_nonneg _) hN0
      _ = N ^ 2 := by ring
  have hn : (0 : ℝ) < #P := by exact_mod_cast hP
  have hδ1 : (#D : ℝ) / #P ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast card_le_card hD
  have hεs : 0 ≤ ε₂ ^ s₁ := Real.rpow_nonneg hε₂ _
  have hT1 : 0 ≤ B * ε₂ ^ s₁ * (ω * #P * #D) := by positivity
  -- one product of parts
  have hterm : ∀ e ∈ E', (#(pass ∩ (cls D lam e.1 ×ˢ cls D lam e.2)) : ℝ) ≤
      B * ε₂ ^ s₁ * (ω * #P * #D) + B * ω * ((#(cls D lam e.1) : ℝ) * #(cls D lam e.2)) := by
    intro e _
    have hX : cls D lam e.1 ⊆ P := (cls_subset D lam e.1).trans hD
    have hY : cls D lam e.2 ⊆ P := (cls_subset D lam e.2).trans hD
    have ha0 : 0 ≤ (#(cls D lam e.1) : ℝ) / #P := by positivity
    have hb0 : 0 ≤ (#(cls D lam e.2) : ℝ) / #P := by positivity
    have haδ : (#(cls D lam e.1) : ℝ) / #P ≤ (#D : ℝ) / #P :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (cls_subset D lam e.1)) hn.le
    have hbδ : (#(cls D lam e.2) : ℝ) / #P ≤ (#D : ℝ) / #P :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (cls_subset D lam e.2)) hn.le
    have hT2 : 0 ≤ B * ω * ((#(cls D lam e.1) : ℝ) * #(cls D lam e.2)) := by positivity
    have hU0 : 0 ≤ ω * (#P : ℝ) ^ 2 := by positivity
    by_cases hc : ε₂ ≤ (#(cls D lam e.1) : ℝ) / #P ∧ ε₂ ≤ (#(cls D lam e.2) : ℝ) / #P
    · have h := h₂ _ hX _ hY hc.1 hc.2
      have heq : B * ((#(cls D lam e.1) : ℝ) / #P * ((#(cls D lam e.2) : ℝ) / #P))
          * (ω * (#P : ℝ) ^ 2) = B * ω * ((#(cls D lam e.1) : ℝ) * #(cls D lam e.2)) := by
        field_simp
      linarith
    · have h := h₃ _ hX _ hY
      have hsm : (#(cls D lam e.1) : ℝ) / #P ≤ ε₂ ∨ (#(cls D lam e.2) : ℝ) / #P ≤ ε₂ := by
        rcases not_and_or.1 hc with h' | h'
        · exact Or.inl (not_le.1 h').le
        · exact Or.inr (not_le.1 h').le
      have hpow := mul_rpow_le_rpow_mul ha0 hb0 haδ hbδ hδ1 hs₁ hss hs2 hsm
      have hle : B * ((#(cls D lam e.1) : ℝ) / #P * ((#(cls D lam e.2) : ℝ) / #P)) ^ s
          * (ω * (#P : ℝ) ^ 2) ≤ B * (ε₂ ^ s₁ * ((#D : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) hU0
      have heq : B * (ε₂ ^ s₁ * ((#D : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2)
          = B * ε₂ ^ s₁ * (ω * #P * #D) := by
        field_simp
      linarith
  calc (#(pass ∩ rel D lam E) : ℝ)
      = ∑ e ∈ E', (#(pass ∩ (cls D lam e.1 ×ˢ cls D lam e.2)) : ℝ) := by
        rw [hrel, card_inter_rel]
        push_cast
        rfl
    _ ≤ ∑ e ∈ E', (B * ε₂ ^ s₁ * (ω * #P * #D)
          + B * ω * ((#(cls D lam e.1) : ℝ) * #(cls D lam e.2))) := sum_le_sum hterm
    _ = #E' * (B * ε₂ ^ s₁ * (ω * #P * #D)) + B * ω * #(rel D lam E') := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_rel]
        push_cast
        rw [mul_sum]
    _ ≤ N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P * #D)) + B * ω * #(rel D lam E) := by
        rw [← hrel]
        have := mul_le_mul_of_nonneg_right hcardE' hT1
        linarith

end Products

/-! ### The sum over the motions -/

section Motions

variable {K : Type*} [Field K] [DecidableEq K] {Λ : Type*} [DecidableEq Λ]

/-- The comparisons of segments of `P` with displacement ratio `ρ` whose first segment passes
and whose 4 labels satisfy `Ex`. For the comparison `((p, q), (p', q'))` the 4 labels are
written `((lab p, lab p'), (lab q, lab q'))`: the label of a point of the first segment is
paired with the label of its image. -/
def excComparisons (P : Finset K) (pass : Finset (K × K)) (lab : K → Λ) (ρ : K)
    (Ex : (Λ × Λ) × (Λ × Λ) → Prop) [DecidablePred Ex] : Finset ((K × K) × (K × K)) :=
  (ratioPairs P ρ).filter
    (fun c => c.1 ∈ pass ∧ Ex ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))

/-- The comparisons with ratio `ρ` and motion `z ↦ ρ z + t`, with passing first segment and
labels in `Ex`, are at most as many as the passing pairs of points of the domain of that
motion whose labels `(lab p, lab (ρ p + t))`, `(lab q, lab (ρ q + t))` are in `Ex`. -/
theorem card_excComparisons_fiber_le (P : Finset K) (pass : Finset (K × K)) (lab : K → Λ)
    (ρ : K) (Ex : (Λ × Λ) × (Λ × Λ) → Prop) [DecidablePred Ex] (E : Finset ((Λ × Λ) × (Λ × Λ)))
    (hE : ∀ e, Ex e → e.1.1 ∈ P.image lab → e.1.2 ∈ P.image lab → e.2.1 ∈ P.image lab →
      e.2.2 ∈ P.image lab → e ∈ E) (t : K) :
    #((excComparisons P pass lab ρ Ex).filter (fun c => c.2.1 - ρ * c.1.1 = t)) ≤
      #(pass ∩ rel (matchSet P ρ t) (fun p => (lab p, lab (ρ * p + t))) E) := by
  refine Finset.card_le_card_of_injOn (fun c => c.1) ?_ ?_
  · rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc
    have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    have hc'' := Finset.mem_filter.1 hc'.1
    have hrp := Finset.mem_filter.1 hc''.1
    have hmem := Finset.mem_product.1 hrp.1
    have hpq := Finset.mem_product.1 hmem.1
    have hpq' := Finset.mem_product.1 hmem.2
    have hrel : p' - q' = ρ * (p - q) := hrp.2
    have hτ : p' - ρ * p = t := hc'.2
    have e1 : ρ * p + t = p' := by rw [← hτ]; ring
    have e2 : ρ * q + t = q' := by rw [← hτ]; linear_combination hrel
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_rel, matchSet, mem_filter]
    refine ⟨hc''.2.1, ⟨⟨hpq.1, ?_⟩, ⟨hpq.2, ?_⟩⟩, ?_⟩
    · rw [e1]; exact hpq'.1
    · rw [e2]; exact hpq'.2
    · rw [e1, e2]
      exact hE _ hc''.2.2 (mem_image_of_mem lab hpq.1) (mem_image_of_mem lab hpq'.1)
        (mem_image_of_mem lab hpq.2) (mem_image_of_mem lab hpq'.2)
  · rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc ⟨⟨r, s⟩, ⟨r', s'⟩⟩ hd h
    have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    have hd' := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
    have hrel : p' - q' = ρ * (p - q) :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hc'.1).1).2
    have hrel' : r' - s' = ρ * (r - s) :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hd'.1).1).2
    have hτ : p' - ρ * p = t := hc'.2
    have hτ' : r' - ρ * r = t := hd'.2
    simp only [Prod.mk.injEq] at h
    obtain ⟨hpr, hqs⟩ := h
    subst hpr
    subst hqs
    have e1 : p' = r' := by linear_combination hτ - hτ'
    have e2 : q' = s' := by linear_combination hτ - hτ' - hrel + hrel'
    rw [e1, e2]

/-- Conversely, the pairs of points of the domain of the motion `z ↦ ρ z + t` with labels in
`E` are at most as many as the comparisons with ratio `ρ`, that motion and labels in `E`. -/
theorem card_rel_matchSet_le (P : Finset K) (lab : K → Λ) (ρ : K)
    (E : Finset ((Λ × Λ) × (Λ × Λ))) (t : K) :
    #(rel (matchSet P ρ t) (fun p => (lab p, lab (ρ * p + t))) E) ≤
      #(((ratioPairs P ρ).filter
        (fun c => ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)) ∈ E)).filter
          (fun c => c.2.1 - ρ * c.1.1 = t)) := by
  refine Finset.card_le_card_of_injOn (fun pq => (pq, (ρ * pq.1 + t, ρ * pq.2 + t))) ?_ ?_
  · rintro ⟨p, q⟩ hpq
    obtain ⟨⟨hp, hq⟩, hE⟩ := mem_rel.1 (mem_coe.1 hpq)
    simp only [matchSet, mem_filter] at hp hq
    simp only [mem_coe, mem_filter, ratioPairs, mem_product]
    exact ⟨⟨⟨⟨⟨hp.1, hq.1⟩, ⟨hp.2, hq.2⟩⟩, by ring⟩, hE⟩, by ring⟩
  · rintro ⟨p, q⟩ - ⟨p₂, q₂⟩ - h
    exact (Prod.mk.inj h).1

/-- **One ratio.** Let the points of `P` carry labels, with `(number of labels)² ≤ N`, and
let the second and third lines of (22.2) hold. Then the comparisons with ratio `ρ`, passing
first segment and labels in `Ex` number at most

  `N² · B ε₂^{s₁} ω n³ + B ω (n² + #{comparisons with ratio ρ, labels in Ex, p ≠ q})`.

In the last set neither segment has to pass. -/
theorem card_excComparisons_le {P : Finset K} {pass : Finset (K × K)} {lab : K → Λ}
    (ρ : K) (Ex : (Λ × Λ) × (Λ × Λ) → Prop) [DecidablePred Ex] {ω B s s₁ ε₂ N : ℝ}
    (hP : 0 < #P) (hω : 0 ≤ ω) (hB : 0 ≤ B) (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s)
    (hs2 : 1 ≤ 2 * s - s₁) (hε₂ : 0 ≤ ε₂)
    (hN : (#(P.image lab) : ℝ) ^ 2 ≤ N)
    (h₂ : ∀ X ⊆ P, ∀ Y ⊆ P, ε₂ ≤ (#X : ℝ) / #P → ε₂ ≤ (#Y : ℝ) / #P →
      (#(pass ∩ (X ×ˢ Y)) : ℝ) ≤
        B * ((#X : ℝ) / #P * ((#Y : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2))
    (h₃ : ∀ X ⊆ P, ∀ Y ⊆ P, (#(pass ∩ (X ×ˢ Y)) : ℝ) ≤
        B * ((#X : ℝ) / #P * ((#Y : ℝ) / #P)) ^ s * (ω * (#P : ℝ) ^ 2)) :
    (#(excComparisons P pass lab ρ Ex) : ℝ) ≤
      N ^ 2 * (B * ε₂ ^ s₁ * (ω * (#P : ℝ) ^ 3)) +
        B * ω * ((#P : ℝ) ^ 2 + #((ratioPairs P ρ).filter (fun c => c.1.1 ≠ c.1.2 ∧
          Ex ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2))))) := by
  obtain ⟨Ts, hTs⟩ : ∃ Ts : Finset K, Ts = (P ×ˢ P).image (fun x => x.2 - ρ * x.1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset Λ, L = P.image lab := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : Finset ((Λ × Λ) × (Λ × Λ)),
      E = ((L ×ˢ L) ×ˢ (L ×ˢ L)).filter Ex := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset ((K × K) × (K × K)), W = (ratioPairs P ρ).filter
      (fun c => ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)) ∈ E) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := le_trans (sq_nonneg _) hN
  have hEx : ∀ e, e ∈ E → Ex e := fun e he => by
    rw [hEdef] at he
    exact (mem_filter.1 he).2
  have hE : ∀ e, Ex e → e.1.1 ∈ P.image lab → e.1.2 ∈ P.image lab → e.2.1 ∈ P.image lab →
      e.2.2 ∈ P.image lab → e ∈ E := by
    intro e he h1 h2 h3 h4
    rw [hEdef, hL]
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨h1, h2⟩, mem_product.2 ⟨h3, h4⟩⟩, he⟩
  -- the translations of the comparisons lie in `Ts`
  have hmapsR : ∀ c ∈ ratioPairs P ρ, c.2.1 - ρ * c.1.1 ∈ Ts := by
    intro c hc
    have hmem := mem_product.1 (mem_filter.1 hc).1
    rw [hTs]
    exact mem_image.2 ⟨(c.1.1, c.2.1),
      mem_product.2 ⟨(mem_product.1 hmem.1).1, (mem_product.1 hmem.2).1⟩, rfl⟩
  have hmapsC : ((excComparisons P pass lab ρ Ex : Finset ((K × K) × (K × K))) :
      Set ((K × K) × (K × K))).MapsTo (fun c => c.2.1 - ρ * c.1.1) Ts := fun c hc =>
    mem_coe.2 (hmapsR c (mem_filter.1 (mem_coe.1 hc)).1)
  have hmapsW : ((W : Finset ((K × K) × (K × K))) : Set ((K × K) × (K × K))).MapsTo
      (fun c => c.2.1 - ρ * c.1.1) Ts := fun c hc => by
    rw [hW] at hc
    exact mem_coe.2 (hmapsR c (mem_filter.1 (mem_coe.1 hc)).1)
  have h1 : (#(excComparisons P pass lab ρ Ex) : ℝ) = ∑ t ∈ Ts,
      (#((excComparisons P pass lab ρ Ex).filter (fun c => c.2.1 - ρ * c.1.1 = t)) : ℝ) := by
    rw [card_eq_sum_card_fiberwise hmapsC]
    push_cast
    rfl
  have hWsum : ∑ t ∈ Ts, (#(W.filter (fun c => c.2.1 - ρ * c.1.1 = t)) : ℝ) = #W := by
    rw [card_eq_sum_card_fiberwise hmapsW]
    push_cast
    rfl
  -- the labels of the domain of one motion
  have hlab : ∀ t, (#((matchSet P ρ t).image (fun p => (lab p, lab (ρ * p + t)))) : ℝ) ≤ N := by
    intro t
    have hsub : (matchSet P ρ t).image (fun p => (lab p, lab (ρ * p + t)))
        ⊆ P.image lab ×ˢ P.image lab := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      simp only [matchSet, mem_filter] at hp
      exact mem_product.2 ⟨mem_image_of_mem lab hp.1, mem_image_of_mem lab hp.2⟩
    have hc := card_le_card hsub
    rw [card_product] at hc
    calc (#((matchSet P ρ t).image (fun p => (lab p, lab (ρ * p + t)))) : ℝ)
        ≤ (#(P.image lab) : ℝ) * #(P.image lab) := by exact_mod_cast hc
      _ = (#(P.image lab) : ℝ) ^ 2 := by ring
      _ ≤ N := hN
  -- one motion
  have hterm : ∀ t ∈ Ts,
      (#((excComparisons P pass lab ρ Ex).filter (fun c => c.2.1 - ρ * c.1.1 = t)) : ℝ) ≤
        N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P * #(matchSet P ρ t)))
          + B * ω * #(W.filter (fun c => c.2.1 - ρ * c.1.1 = t)) := by
    intro t _
    have hA := card_pass_inter_rel_domain_le (D := matchSet P ρ t)
      (lam := fun p => (lab p, lab (ρ * p + t))) (E := E) (pass := pass)
      (filter_subset _ _) hP hω hB hs₁ hss hs2 hε₂ hN0 (hlab t) h₂ h₃
    have hfib : (#((excComparisons P pass lab ρ Ex).filter
        (fun c => c.2.1 - ρ * c.1.1 = t)) : ℝ)
        ≤ #(pass ∩ rel (matchSet P ρ t) (fun p => (lab p, lab (ρ * p + t))) E) := by
      exact_mod_cast card_excComparisons_fiber_le P pass lab ρ Ex E hE t
    have hrel : (#(rel (matchSet P ρ t) (fun p => (lab p, lab (ρ * p + t))) E) : ℝ)
        ≤ #(W.filter (fun c => c.2.1 - ρ * c.1.1 = t)) := by
      rw [hW]
      exact_mod_cast card_rel_matchSet_le P lab ρ E t
    have := mul_le_mul_of_nonneg_left hrel (mul_nonneg hB hω)
    linarith
  have hsumD : ∑ t ∈ Ts, (#(matchSet P ρ t) : ℝ) ≤ (#P : ℝ) ^ 2 := by
    exact_mod_cast sum_card_matchSet_le P ρ Ts
  -- the comparisons of `W` with `p = q` are determined by `p` and `p'`
  have hdiag : #(W.filter (fun c => c.1.1 = c.1.2)) ≤ #(P ×ˢ P) := by
    refine Finset.card_le_card_of_injOn (fun c => (c.1.1, c.2.1)) ?_ ?_
    · intro c hc
      have hc' := (mem_filter.1 (mem_coe.1 hc)).1
      rw [hW] at hc'
      have hmem := mem_product.1 (mem_filter.1 (mem_filter.1 hc').1).1
      exact mem_coe.2 (mem_product.2 ⟨(mem_product.1 hmem.1).1, (mem_product.1 hmem.2).1⟩)
    · rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc ⟨⟨p₂, q₂⟩, ⟨p₂', q₂'⟩⟩ hd h
      have hc1 := mem_filter.1 (mem_coe.1 hc)
      have hd1 := mem_filter.1 (mem_coe.1 hd)
      have hcW := hc1.1
      have hdW := hd1.1
      rw [hW] at hcW hdW
      have hcr : p' - q' = ρ * (p - q) := (mem_filter.1 (mem_filter.1 hcW).1).2
      have hdr : p₂' - q₂' = ρ * (p₂ - q₂) := (mem_filter.1 (mem_filter.1 hdW).1).2
      have hcq : p = q := hc1.2
      have hdq : p₂ = q₂ := hd1.2
      simp only [Prod.mk.injEq] at h
      obtain ⟨hp, hp'⟩ := h
      subst hcq
      subst hdq
      subst hp
      subst hp'
      have e1 : q' = p' := by linear_combination -hcr
      have e2 : q₂' = p' := by linear_combination -hdr
      rw [e1, e2]
  have hWsplit : (#W : ℝ) ≤ (#P : ℝ) ^ 2 + #((ratioPairs P ρ).filter (fun c => c.1.1 ≠ c.1.2 ∧
      Ex ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := W)
      (fun c => c.1.1 = c.1.2)
    have hoff : #(W.filter (fun c => ¬ c.1.1 = c.1.2)) ≤ #((ratioPairs P ρ).filter
        (fun c => c.1.1 ≠ c.1.2 ∧ Ex ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) := by
      refine card_le_card fun c hc => ?_
      obtain ⟨hcW, hne⟩ := mem_filter.1 hc
      rw [hW] at hcW
      obtain ⟨hr, hcE⟩ := mem_filter.1 hcW
      exact mem_filter.2 ⟨hr, hne, hEx _ hcE⟩
    have hd' : (#(W.filter (fun c => c.1.1 = c.1.2)) : ℝ) ≤ (#P : ℝ) ^ 2 := by
      have := hdiag
      rw [card_product] at this
      calc (#(W.filter (fun c => c.1.1 = c.1.2)) : ℝ) ≤ (#P : ℝ) * #P := by exact_mod_cast this
        _ = (#P : ℝ) ^ 2 := by ring
    have hs' : (#W : ℝ) = #(W.filter (fun c => c.1.1 = c.1.2))
        + #(W.filter (fun c => ¬ c.1.1 = c.1.2)) := by exact_mod_cast hsplit.symm
    have ho' : (#(W.filter (fun c => ¬ c.1.1 = c.1.2)) : ℝ) ≤ #((ratioPairs P ρ).filter
        (fun c => c.1.1 ≠ c.1.2 ∧ Ex ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) := by
      exact_mod_cast hoff
    linarith
  have hεs : 0 ≤ ε₂ ^ s₁ := Real.rpow_nonneg hε₂ _
  have hc1 : 0 ≤ N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P)) := by positivity
  calc (#(excComparisons P pass lab ρ Ex) : ℝ)
      = ∑ t ∈ Ts,
        (#((excComparisons P pass lab ρ Ex).filter (fun c => c.2.1 - ρ * c.1.1 = t)) : ℝ) := h1
    _ ≤ ∑ t ∈ Ts, (N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P * #(matchSet P ρ t)))
          + B * ω * #(W.filter (fun c => c.2.1 - ρ * c.1.1 = t))) := sum_le_sum hterm
    _ = N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P)) * ∑ t ∈ Ts, (#(matchSet P ρ t) : ℝ)
          + B * ω * #W := by
        rw [sum_add_distrib, ← hWsum, mul_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        ring
    _ ≤ N ^ 2 * (B * ε₂ ^ s₁ * (ω * #P)) * (#P : ℝ) ^ 2 + B * ω * ((#P : ℝ) ^ 2
          + #((ratioPairs P ρ).filter (fun c => c.1.1 ≠ c.1.2 ∧
            Ex ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2))))) :=
        add_le_add (mul_le_mul_of_nonneg_left hsumD hc1)
          (mul_le_mul_of_nonneg_left hWsplit (mul_nonneg hB hω))
    _ = _ := by ring

variable {F : Type*}

/-- **The sum over the ratios.** Let the ratios be `r u` for `u` in a finite set `Us`, with
a condition `Ex u` on the labels for each, and let `X` be a set of pairs `(u, v)` that
contains `(u, p − q)` for every comparison `((p, q), (p', q'))` with ratio `r u`, `p ≠ q` and
labels in `Ex u`. Then the comparisons with passing first segment and labels in `Ex u`,
summed over `u ∈ Us`, number at most

  `#Us · N² B ε₂^{s₁} ω n³ + B ω (#Us · n² + n² · #X)`.

This is the count of Section 22.6: the first term is for the products with a part smaller
than `ε₂ n`, the term `#Us · n²` for the diagonal, and `n² · #X` for the rest, where "a
pair `u, v` allows at most `n²` choices of the first source and first target points". -/
theorem sum_card_excComparisons_le {P : Finset K} {pass : Finset (K × K)} {lab : K → Λ}
    (r : F → K) (Ex : F → (Λ × Λ) × (Λ × Λ) → Prop) [∀ u, DecidablePred (Ex u)]
    (Us : Finset F) (X : Finset (F × K)) {ω B s s₁ ε₂ N : ℝ}
    (hP : 0 < #P) (hω : 0 ≤ ω) (hB : 0 ≤ B) (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s)
    (hs2 : 1 ≤ 2 * s - s₁) (hε₂ : 0 ≤ ε₂)
    (hN : (#(P.image lab) : ℝ) ^ 2 ≤ N)
    (h₂ : ∀ X ⊆ P, ∀ Y ⊆ P, ε₂ ≤ (#X : ℝ) / #P → ε₂ ≤ (#Y : ℝ) / #P →
      (#(pass ∩ (X ×ˢ Y)) : ℝ) ≤
        B * ((#X : ℝ) / #P * ((#Y : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2))
    (h₃ : ∀ X ⊆ P, ∀ Y ⊆ P, (#(pass ∩ (X ×ˢ Y)) : ℝ) ≤
        B * ((#X : ℝ) / #P * ((#Y : ℝ) / #P)) ^ s * (ω * (#P : ℝ) ^ 2))
    (hX : ∀ u ∈ Us, ∀ p ∈ P, ∀ q ∈ P, ∀ p' ∈ P, ∀ q' ∈ P, p ≠ q →
      p' - q' = r u * (p - q) → Ex u ((lab p, lab p'), (lab q, lab q')) → (u, p - q) ∈ X) :
    ∑ u ∈ Us, (#(excComparisons P pass lab (r u) (Ex u)) : ℝ) ≤
      #Us * (N ^ 2 * (B * ε₂ ^ s₁ * (ω * (#P : ℝ) ^ 3)))
        + B * ω * (#Us * (#P : ℝ) ^ 2 + (#P : ℝ) ^ 2 * #X) := by
  -- a pair `(u, v)`, the first source and the first target determine the comparison
  have hoff : ∑ u ∈ Us, #((ratioPairs P (r u)).filter (fun c => c.1.1 ≠ c.1.2 ∧
      Ex u ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) ≤ #(X ×ˢ (P ×ˢ P)) := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x => ((x.1, x.2.1.1 - x.2.1.2), (x.2.1.1, x.2.2.1))) ?_ ?_
    · rintro ⟨u, ⟨⟨p, q⟩, ⟨p', q'⟩⟩⟩ hx
      obtain ⟨hu, hc⟩ := Finset.mem_sigma.1 (mem_coe.1 hx)
      obtain ⟨hrp, hne, hE⟩ := mem_filter.1 hc
      obtain ⟨hmem, hrel⟩ := mem_filter.1 hrp
      obtain ⟨hpq, hpq'⟩ := mem_product.1 hmem
      obtain ⟨hp, hq⟩ := mem_product.1 hpq
      obtain ⟨hp', hq'⟩ := mem_product.1 hpq'
      exact mem_coe.2 (mem_product.2
        ⟨hX u hu p hp q hq p' hp' q' hq' hne hrel hE, mem_product.2 ⟨hp, hp'⟩⟩)
    · rintro ⟨u, ⟨⟨p, q⟩, ⟨p', q'⟩⟩⟩ hx ⟨u₂, ⟨⟨p₂, q₂⟩, ⟨p₂', q₂'⟩⟩⟩ hy h
      have hx' := (mem_filter.1 (Finset.mem_sigma.1 (mem_coe.1 hx)).2).1
      have hy' := (mem_filter.1 (Finset.mem_sigma.1 (mem_coe.1 hy)).2).1
      have hrx : p' - q' = r u * (p - q) := (mem_filter.1 hx').2
      have hry : p₂' - q₂' = r u₂ * (p₂ - q₂) := (mem_filter.1 hy').2
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨hu, hv⟩, hp, hp'⟩ := h
      subst hu
      subst hp
      subst hp'
      have hq : q = q₂ := by linear_combination -hv
      subst hq
      have hq' : q' = q₂' := by linear_combination hry - hrx
      rw [hq']
  have hoff' : ∑ u ∈ Us, (#((ratioPairs P (r u)).filter (fun c => c.1.1 ≠ c.1.2 ∧
      Ex u ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) : ℝ) ≤ (#P : ℝ) ^ 2 * #X := by
    rw [card_product, card_product] at hoff
    calc ∑ u ∈ Us, (#((ratioPairs P (r u)).filter (fun c => c.1.1 ≠ c.1.2 ∧
          Ex u ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) : ℝ)
        ≤ (#X : ℝ) * ((#P : ℝ) * #P) := by exact_mod_cast hoff
      _ = (#P : ℝ) ^ 2 * #X := by ring
  calc ∑ u ∈ Us, (#(excComparisons P pass lab (r u) (Ex u)) : ℝ)
      ≤ ∑ u ∈ Us, (N ^ 2 * (B * ε₂ ^ s₁ * (ω * (#P : ℝ) ^ 3)) +
        B * ω * ((#P : ℝ) ^ 2 + #((ratioPairs P (r u)).filter (fun c => c.1.1 ≠ c.1.2 ∧
          Ex u ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))))) :=
        sum_le_sum fun u _ =>
          card_excComparisons_le (r u) (Ex u) hP hω hB hs₁ hss hs2 hε₂ hN h₂ h₃
    _ = #Us * (N ^ 2 * (B * ε₂ ^ s₁ * (ω * (#P : ℝ) ^ 3))) + B * ω * (#Us * (#P : ℝ) ^ 2
        + ∑ u ∈ Us, (#((ratioPairs P (r u)).filter (fun c => c.1.1 ≠ c.1.2 ∧
          Ex u ((lab c.1.1, lab c.2.1), (lab c.1.2, lab c.2.2)))) : ℝ)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_const,
          nsmul_eq_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hoff' (mul_nonneg hB hω)
        linarith

end Motions

/-! ### The labels of the points, and the exceptional comparisons -/

section Labels

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq ι]

/-- `W_* / W₀`, the space in which the projections `ψ([x])` lie. -/
abbrev ProjSpace (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) : Type _ :=
  ((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸ longSpan α (fun i => (M i : ℝ)) H Lg

/-- The label `(s_p, ψ([x_p]))` of a point `p` with the representation `p = s_p + α x_p`. -/
def ptLabel (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) (sOf : K → K)
    (xOf : K → ι → ℤ) (p : K) : K × ProjSpace α M H Lg :=
  (sOf p, projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E (xOf p))))

/-- The comparison `cmp = ((p, q), (p', q'))` is *exceptional* for the rotation `u`: for its
pair of offsets `o = (s_p − s_q, s_{p'} − s_{q'})` and the vector `c o`, either `u` is the
only rotation that occurs in a solution of (22.6) for `o`, or `ψ([c o + x_p − x_q]) ≠ 0`, or
`dim_E W₀ ≥ 2`. -/
def ExcComparison (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) (U : Finset K)
    (𝒰 : Finset E) (c : K × K → ι → E) (sOf : K → K) (xOf : K → ι → ℤ) (u : E)
    (cmp : (K × K) × (K × K)) : Prop :=
  (∀ u' : E, ∀ x' y' : ι → ℤ, MotionSol α M U 𝒰
      (sOf cmp.1.1 - sOf cmp.1.2, sOf cmp.2.1 - sOf cmp.2.2) u' x' y' → u' = u) ∨
    projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
      (c (sOf cmp.1.1 - sOf cmp.1.2, sOf cmp.2.1 - sOf cmp.2.2)
        + intVec E (xOf cmp.1.1 - xOf cmp.1.2))) ≠ 0 ∨
    2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)

/-- The same condition on the 4 labels `e = ((lab p, lab p'), (lab q, lab q'))`: "on a
product of parts, the offset pair `s, t` of (22.6) is fixed. In a two-witness case `z` is
fixed too." -/
def ExcLabels (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) (U : Finset K)
    (𝒰 : Finset E) (c : K × K → ι → E) (u : E)
    (e : ((K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg)) ×
      ((K × ProjSpace α M H Lg) × (K × ProjSpace α M H Lg))) : Prop :=
  (∀ u' : E, ∀ x' y' : ι → ℤ, MotionSol α M U 𝒰
      (e.1.1.1 - e.2.1.1, e.1.2.1 - e.2.2.1) u' x' y' → u' = u) ∨
    projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
      (c (e.1.1.1 - e.2.1.1, e.1.2.1 - e.2.2.1))) + e.1.1.2 - e.2.1.2 ≠ 0 ∨
    2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)

omit [DecidableEq ι] in
theorem intVec_sub (x y : ι → ℤ) : intVec E (x - y) = intVec E x - intVec E y := by
  funext i
  simp [intVec]

/-- The condition on a comparison is the condition on its 4 labels. -/
theorem excLabels_iff (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι) (U : Finset K)
    (𝒰 : Finset E) (c : K × K → ι → E) (sOf : K → K) (xOf : K → ι → ℤ) (u : E)
    (cmp : (K × K) × (K × K)) :
    ExcLabels α M H Lg U 𝒰 c u
        ((ptLabel α M H Lg sOf xOf cmp.1.1, ptLabel α M H Lg sOf xOf cmp.2.1),
          (ptLabel α M H Lg sOf xOf cmp.1.2, ptLabel α M H Lg sOf xOf cmp.2.2)) ↔
      ExcComparison α M H Lg U 𝒰 c sOf xOf u cmp := by
  have hz : projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
      (c (sOf cmp.1.1 - sOf cmp.1.2, sOf cmp.2.1 - sOf cmp.2.2)
        + intVec E (xOf cmp.1.1 - xOf cmp.1.2)))
      = projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
          (c (sOf cmp.1.1 - sOf cmp.1.2, sOf cmp.2.1 - sOf cmp.2.2)))
        + projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E (xOf cmp.1.1)))
        - projLong α (fun i => (M i : ℝ)) H Lg
            (Submodule.Quotient.mk (intVec E (xOf cmp.1.2))) := by
    rw [intVec_sub, ← add_sub_assoc, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
      map_sub, map_add]
  unfold ExcLabels ExcComparison ptLabel
  rw [hz]

/-- An exceptional comparison between points with their representations gives an exceptional
pair `(u, p − q)` of Section 22.5, for the offsets of the comparison. "Any two distinct
points in such a product give a comparison of the form (22.6) since both are in the motion's
domain." -/
theorem exceptional_of_excComparison [DecidableEq K] {α : (ι → E) →ₗ[E] K} {M : ι → ℕ}
    {H : ℝ} {Lg : Set ι} {P A : Finset K} {𝒰 : Finset E} {c : K × K → ι → E} {sOf : K → K}
    {xOf : K → ι → ℤ}
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    {u : E} (hu : u ∈ 𝒰) {p q p' q' : K} (hp : p ∈ P) (hq : q ∈ P) (hp' : p' ∈ P)
    (hq' : q' ∈ P) (hne : p ≠ q) (hrel : p' - q' = algebraMap E K u * (p - q))
    (hexc : ExcComparison α M H Lg (P - P) 𝒰 c sOf xOf u ((p, q), (p', q'))) :
    Exceptional α M H Lg (P - P) 𝒰 (c (sOf p - sOf q, sOf p' - sOf q'))
      (sOf p - sOf q, sOf p' - sOf q') (u, p - q) := by
  obtain ⟨-, hxp, hrp⟩ := hrep p hp
  obtain ⟨-, hxq, hrq⟩ := hrep q hq
  obtain ⟨-, hxp', hrp'⟩ := hrep p' hp'
  obtain ⟨-, hxq', hrq'⟩ := hrep q' hq'
  have hbound : ∀ {a b : K}, (∀ i, |xOf a i| ≤ 2 * M i) → (∀ i, |xOf b i| ≤ 2 * M i) →
      ∀ i, |(xOf a - xOf b) i| ≤ 4 * M i := by
    intro a b ha hb i
    have h1 := abs_sub (xOf a i) (xOf b i)
    have h2 := ha i
    have h3 := hb i
    rw [Pi.sub_apply]
    linarith
  have hv : sOf p - sOf q + α (intVec E (xOf p - xOf q)) = p - q := by
    rw [intVec_sub, map_sub]
    linear_combination hrq - hrp
  have hw : sOf p' - sOf q' + α (intVec E (xOf p' - xOf q')) = p' - q' := by
    rw [intVec_sub, map_sub]
    linear_combination hrq' - hrp'
  refine ⟨xOf p - xOf q, xOf p' - xOf q', ⟨hu, hbound hxp hxq, hbound hxp' hxq', ?_, ?_, ?_, ?_⟩,
    hv, hexc⟩
  · show sOf p' - sOf q' + α (intVec E (xOf p' - xOf q'))
      = u • (sOf p - sOf q + α (intVec E (xOf p - xOf q)))
    rw [hv, hw, hrel, Algebra.smul_def]
  · show sOf p - sOf q + α (intVec E (xOf p - xOf q)) ∈ P - P
    rw [hv]
    exact Finset.sub_mem_sub hp hq
  · show sOf p' - sOf q' + α (intVec E (xOf p' - xOf q')) ∈ P - P
    rw [hw]
    exact Finset.sub_mem_sub hp' hq'
  · show sOf p - sOf q + α (intVec E (xOf p - xOf q)) ≠ 0
    rw [hv]
    exact sub_ne_zero.2 hne

variable [Fintype ι] [DecidableEq K]

open Classical in
/-- "There are at most `e^{R¹¹}` labels, since the projection ignores long parameters": the
labels `(s_p, ψ([x_p]))` of points with `s_p ∈ A` and `|x_{p,i}| ≤ 2M_i` number at most
`#A · ∏_{i short} (4M_i + 1)`. -/
theorem card_image_ptLabel_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) (H : ℝ) (Lg : Set ι)
    (sOf : K → K) (xOf : K → ι → ℤ) (P A : Finset K)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ ∀ i, |xOf p i| ≤ 2 * M i) :
    #(P.image (ptLabel α M H Lg sOf xOf)) ≤ #A * ∏ i, (if i ∈ Lg then 1 else 4 * M i + 1) := by
  obtain ⟨Bx, hBx⟩ : ∃ Bx : Finset (ι → ℤ), Bx = Fintype.piFinset
      (fun i => if i ∈ Lg then ({0} : Finset ℤ) else Finset.Icc (-(2 * M i : ℤ)) (2 * M i)) :=
    ⟨_, rfl⟩
  have hcardB : #Bx = ∏ i, (if i ∈ Lg then 1 else 4 * M i + 1) := by
    rw [hBx, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · rw [Int.card_Icc]
      omega
  have hsub : P.image (ptLabel α M H Lg sOf xOf) ⊆ A ×ˢ Bx.image (fun x =>
      projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E x))) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨hs, hx⟩ := hrep p hp
    refine mem_product.2 ⟨hs, mem_image.2 ⟨fun i => if i ∈ Lg then 0 else xOf p i, ?_, ?_⟩⟩
    · rw [hBx, Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ Lg
      · simp [hi]
      · simp only [hi, ↓reduceIte, Finset.mem_Icc]
        exact abs_le.1 (hx i)
    · show projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk
          (intVec E (fun i => if i ∈ Lg then 0 else xOf p i)))
        = projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E (xOf p)))
      rw [← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub, projLong_eq_zero_iff,
        mk_mem_longSpan_iff]
      refine ⟨0, Submodule.zero_mem _, fun i hi => ?_⟩
      simp [intVec, hi]
  calc #(P.image (ptLabel α M H Lg sOf xOf))
      ≤ #(A ×ˢ Bx.image (fun x =>
          projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E x)))) :=
        card_le_card hsub
    _ = #A * #(Bx.image (fun x =>
          projLong α (fun i => (M i : ℝ)) H Lg (Submodule.Quotient.mk (intVec E x)))) :=
        card_product _ _
    _ ≤ #A * #Bx := Nat.mul_le_mul_left _ card_image_le
    _ = #A * ∏ i, (if i ∈ Lg then 1 else 4 * M i + 1) := by rw [hcardB]

open Classical in
/-- The count of the labels in the ranges of the manuscript: at most `e^{5R⁹}` labels, if
`2|A| ≤ e^{R^0.01}`, `r ≤ R^0.01` and the short widths are at most `e^{R⁸}`. -/
theorem card_image_ptLabel_le_exp (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R : ℝ} (H : ℝ)
    (Lg : Set ι) (hR1 : 1 ≤ R) (hr : (Fintype.card ι : ℝ) ≤ R ^ (0.01 : ℝ))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (sOf : K → K) (xOf : K → ι → ℤ) (P A : Finset K)
    (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)))
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ ∀ i, |xOf p i| ≤ 2 * M i) :
    (#(P.image (ptLabel α M H Lg sOf xOf)) : ℝ) ≤ Real.exp (5 * R ^ 9) := by
  have h1 := card_image_ptLabel_le α M H Lg sOf xOf P A hrep
  have hR001 : R ^ (0.01 : ℝ) ≤ R := by
    calc R ^ (0.01 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  have hR0 : 0 ≤ R := by linarith
  have hR8 : 0 ≤ R ^ 8 := by positivity
  have he8 : 1 ≤ Real.exp (R ^ 8) := Real.one_le_exp hR8
  -- each factor is at most `e^{R⁸ + 3}`
  have hfac : ∀ i ∈ (Finset.univ : Finset ι),
      (((if i ∈ Lg then 1 else 4 * M i + 1 : ℕ) : ℝ)) ≤ Real.exp (R ^ 8 + 3) := by
    intro i _
    have h9 := nine_le_exp_three
    have hexp : Real.exp (R ^ 8 + 3) = Real.exp (R ^ 8) * Real.exp 3 := Real.exp_add _ _
    by_cases hi : i ∈ Lg
    · simp only [hi, ↓reduceIte]
      rw [hexp]
      push_cast
      nlinarith
    · simp only [hi, ↓reduceIte]
      rw [hexp]
      have := hshort i hi
      push_cast
      nlinarith
  have hprod : ((∏ i, (if i ∈ Lg then 1 else 4 * M i + 1) : ℕ) : ℝ)
      ≤ Real.exp (R * (R ^ 8 + 3)) := by
    rw [Nat.cast_prod]
    calc ∏ i, (((if i ∈ Lg then 1 else 4 * M i + 1 : ℕ) : ℝ))
        ≤ ∏ _i : ι, Real.exp (R ^ 8 + 3) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) hfac
      _ = Real.exp (R ^ 8 + 3) ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = Real.exp ((Fintype.card ι : ℝ) * (R ^ 8 + 3)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (R * (R ^ 8 + 3)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hr.trans hR001) (by positivity))
  have hA' : (#A : ℝ) ≤ Real.exp R := by
    have h0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    have h2 : Real.exp (R ^ (0.01 : ℝ)) ≤ Real.exp R := Real.exp_le_exp.2 hR001
    linarith
  have hR9 : R ≤ R ^ 9 := le_self_pow₀ hR1 (by norm_num)
  calc (#(P.image (ptLabel α M H Lg sOf xOf)) : ℝ)
      ≤ (#A : ℝ) * ((∏ i, (if i ∈ Lg then 1 else 4 * M i + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ Real.exp R * Real.exp (R * (R ^ 8 + 3)) :=
        mul_le_mul hA' hprod (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (R + R * (R ^ 8 + 3)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (5 * R ^ 9) := Real.exp_le_exp.2 (by nlinarith)

open Classical in
/-- "There are at most `e^{R¹¹}` labels": the pairs of labels `(lab p, lab p')`, which label
the parts of the domain of a motion, number at most `e^{R¹¹}`, for `R ≥ 4`. -/
theorem sq_card_image_ptLabel_le_exp (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R : ℝ} (H : ℝ)
    (Lg : Set ι) (hR4 : 4 ≤ R) (hr : (Fintype.card ι : ℝ) ≤ R ^ (0.01 : ℝ))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (sOf : K → K) (xOf : K → ι → ℤ) (P A : Finset K)
    (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)))
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ ∀ i, |xOf p i| ≤ 2 * M i) :
    (#(P.image (ptLabel α M H Lg sOf xOf)) : ℝ) ^ 2 ≤ Real.exp (R ^ 11) := by
  have h := card_image_ptLabel_le_exp α M H Lg (by linarith) hr hshort sOf xOf P A hA hrep
  have hR9 : 0 ≤ R ^ 9 := by positivity
  have h11 : R ^ 11 = R ^ 2 * R ^ 9 := by ring
  have h2 : (16 : ℝ) ≤ R ^ 2 := by nlinarith
  calc (#(P.image (ptLabel α M H Lg sOf xOf)) : ℝ) ^ 2
      ≤ Real.exp (5 * R ^ 9) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    _ = Real.exp (5 * R ^ 9 + 5 * R ^ 9) := by rw [sq, ← Real.exp_add]
    _ ≤ Real.exp (R ^ 11) := Real.exp_le_exp.2 (by rw [h11]; nlinarith)

end Labels

/-! ### The cost of the exceptional comparisons in the ranges of the manuscript -/

section CostArithmetic

/-- `7 d² (R² + 1) ≤ R³` if `224 d ≤ x` and `x² ≤ R`. Here `x = R^0.02`. -/
theorem seven_mul_sq_mul_le_cube {R d x : ℝ} (hd0 : 0 ≤ d) (hR : 1 ≤ R) (hx : 224 * d ≤ x)
    (hx2 : x ^ 2 ≤ R) : 7 * d ^ 2 * (R ^ 2 + 1) ≤ R ^ 3 := by
  have h1 : (224 * d) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have hd2 : d ^ 2 ≤ R / 50176 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have h2 : 7 * d ^ 2 * (R ^ 2 + 1) ≤ 7 * (R / 50176) * (2 * R ^ 2) := by
    have h3 : R ^ 2 + 1 ≤ 2 * R ^ 2 := by linarith
    have h4 : 0 ≤ 7 * d ^ 2 := by positivity
    have h5 : (0 : ℝ) ≤ 2 * R ^ 2 := by positivity
    calc 7 * d ^ 2 * (R ^ 2 + 1) ≤ 7 * d ^ 2 * (2 * R ^ 2) := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ 7 * (R / 50176) * (2 * R ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by norm_num)) h5
  have h6 : 7 * (R / 50176) * (2 * R ^ 2) = 14 / 50176 * R ^ 3 := by ring
  linarith

/-- The arithmetic of the comparison cost: with `U` rotations, `U ≤ e^{R³}`, at most
`N ≤ e^{R¹¹}` labels, `ε ≤ e^{−0.4 R³⁰}`, `X ≤ n e^{−R^0.18}` exceptional pairs and
`2n ≥ e^{R¹⁰⁰}`, the three terms of the count add up to at most
`3 B e^{−R^0.18} ω n³`. -/
theorem excComparisons_total_le {R n ω B U X N ε : ℝ} (hR : 2 ≤ R) (hn0 : 0 < n)
    (hω : 0 ≤ ω) (hB : 0 ≤ B) (hU : U ≤ Real.exp (R ^ 3))
    (hX : X ≤ n * Real.exp (-R ^ (0.18 : ℝ))) (hn : Real.exp (R ^ 100) ≤ 2 * n)
    (hN0 : 0 ≤ N) (hN : N ≤ Real.exp (R ^ 11)) (hε0 : 0 ≤ ε)
    (hε : ε ≤ Real.exp (-(0.4 * R ^ 30))) :
    U * (N ^ 2 * (B * ε * (ω * n ^ 3))) + B * ω * (U * n ^ 2 + n ^ 2 * X) ≤
      3 * B * Real.exp (-R ^ (0.18 : ℝ)) * (ω * n ^ 3) := by
  have hR1 : 1 ≤ R := by linarith
  have hR18 : R ^ (0.18 : ℝ) ≤ R := by
    calc R ^ (0.18 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-R ^ (0.18 : ℝ)) := ⟨_, rfl⟩
  rw [← hq] at hX ⊢
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  -- the products with a small part
  have e1 : U * N ^ 2 * ε ≤ q := by
    have hN2 : N ^ 2 ≤ Real.exp (R ^ 11 + R ^ 11) := by
      calc N ^ 2 ≤ Real.exp (R ^ 11) ^ 2 := pow_le_pow_left₀ hN0 hN 2
        _ = Real.exp (R ^ 11 + R ^ 11) := by rw [sq, ← Real.exp_add]
    have h19 : (10 : ℝ) ≤ R ^ 19 :=
      calc (10 : ℝ) ≤ 2 ^ 19 := by norm_num
        _ ≤ R ^ 19 := pow_le_pow_left₀ (by norm_num) hR 19
    have h11 : 0 ≤ R ^ 11 := by positivity
    have h30 : R ^ 30 = R ^ 11 * R ^ 19 := by ring
    have h3 : R ^ 3 ≤ R ^ 11 := pow_le_pow_right₀ hR1 (by norm_num)
    have hR11 : R ≤ R ^ 11 := le_self_pow₀ hR1 (by norm_num)
    have hmul : 10 * R ^ 11 ≤ R ^ 30 := by
      rw [h30]
      nlinarith [mul_le_mul_of_nonneg_left h19 h11]
    calc U * N ^ 2 * ε
        ≤ Real.exp (R ^ 3) * Real.exp (R ^ 11 + R ^ 11) * Real.exp (-(0.4 * R ^ 30)) :=
          mul_le_mul (mul_le_mul hU hN2 (sq_nonneg _) (Real.exp_pos _).le) hε hε0
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (R ^ 3 + (R ^ 11 + R ^ 11) + -(0.4 * R ^ 30)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ q := by
          rw [hq]
          exact Real.exp_le_exp.2 (by linarith)
  -- the diagonal
  have e2 : U ≤ n * q := by
    have h4 : R ^ 4 ≤ R ^ 100 := pow_le_pow_right₀ hR1 (by norm_num)
    have h3 : (8 : ℝ) ≤ R ^ 3 :=
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
    have h43 : R ^ 4 = R * R ^ 3 := by ring
    have hle : R ^ 3 + R + 1 ≤ R ^ 100 := by nlinarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hqe : Real.exp (R ^ 3) * Real.exp R ≤ n := by
      have h5 : 2 * (Real.exp (R ^ 3) * Real.exp R) ≤ 2 * n :=
        calc 2 * (Real.exp (R ^ 3) * Real.exp R)
            ≤ Real.exp 1 * (Real.exp (R ^ 3) * Real.exp R) :=
              mul_le_mul_of_nonneg_right h2e (by positivity)
          _ = Real.exp (1 + (R ^ 3 + R)) := by rw [Real.exp_add, Real.exp_add]
          _ ≤ Real.exp (R ^ 100) := Real.exp_le_exp.2 (by linarith)
          _ ≤ 2 * n := hn
      linarith
    have hqR : Real.exp (-R) ≤ q := by
      rw [hq]
      exact Real.exp_le_exp.2 (by linarith)
    have hone : Real.exp R * Real.exp (-R) = 1 := by rw [← Real.exp_add]; simp
    calc U ≤ Real.exp (R ^ 3) := hU
      _ = Real.exp (R ^ 3) * Real.exp R * Real.exp (-R) := by rw [mul_assoc, hone, mul_one]
      _ ≤ n * q := mul_le_mul hqe hqR (Real.exp_pos _).le hn0.le
  have hBω : 0 ≤ B * (ω * n ^ 3) := by positivity
  have t1 : U * N ^ 2 * ε * (B * (ω * n ^ 3)) ≤ q * (B * (ω * n ^ 3)) :=
    mul_le_mul_of_nonneg_right e1 hBω
  have t2 : B * ω * (U * n ^ 2) ≤ B * ω * (n * q * n ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (by positivity))
      (mul_nonneg hB hω)
  have t3 : B * ω * (n ^ 2 * X) ≤ B * ω * (n ^ 2 * (n * q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (by positivity))
      (mul_nonneg hB hω)
  have hsplit : U * (N ^ 2 * (B * ε * (ω * n ^ 3))) + B * ω * (U * n ^ 2 + n ^ 2 * X)
      = U * N ^ 2 * ε * (B * (ω * n ^ 3)) + B * ω * (U * n ^ 2) + B * ω * (n ^ 2 * X) := by
    ring
  have hfin : 3 * B * q * (ω * n ^ 3)
      = q * (B * (ω * n ^ 3)) + B * ω * (n * q * n ^ 2) + B * ω * (n ^ 2 * (n * q)) := by
    ring
  rw [hsplit, hfin]
  exact add_le_add (add_le_add t1 t2) t3

/-- `3 R^{C₀} e^{−R^0.18} ≤ R^{−100}` for `R ≥ (100 (C₀ + 101))^100`. -/
theorem three_mul_rpow_mul_exp_le {R C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR : (100 * (C₀ + 101)) ^ 100 ≤ R) :
    3 * R ^ C₀ * Real.exp (-R ^ (0.18 : ℝ)) ≤ R ^ (-100 : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = R ^ (0.01 : ℝ) := ⟨_, rfl⟩
  have hb1 : (1 : ℝ) ≤ 100 * (C₀ + 101) := by linarith
  have hR1 : 1 ≤ R := le_trans (one_le_pow₀ hb1) hR
  have hR0 : 0 < R := by linarith
  have ha100 : a ^ 100 = R := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hR0 _
  have haC : 100 * (C₀ + 101) ≤ a :=
    le_of_pow_le_pow_left₀ (by norm_num) ha0.le (hR.trans ha100.ge)
  have ha18 : R ^ (0.18 : ℝ) = a ^ 18 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have hlog : Real.log R ≤ 100 * a := by
    rw [← ha100, Real.log_pow]
    have := Real.log_le_sub_one_of_pos ha0
    push_cast
    linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := le_trans (by norm_num) four_le_exp_two
  have hlog0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have ha1 : 1 ≤ a := by linarith
  have h1 : (C₀ + 100) * Real.log R ≤ (C₀ + 100) * (100 * a) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : a ^ 2 ≤ a ^ 18 := pow_le_pow_right₀ ha1 (by norm_num)
  have h4 : (C₀ + 100) * (100 * a) + 2 ≤ a ^ 2 := by nlinarith
  rw [Real.rpow_def_of_pos hR0 C₀, Real.rpow_def_of_pos hR0 (-100), ha18]
  calc 3 * Real.exp (Real.log R * C₀) * Real.exp (-a ^ 18)
      ≤ Real.exp 2 * Real.exp (Real.log R * C₀) * Real.exp (-a ^ 18) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (2 + Real.log R * C₀ + -a ^ 18) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (Real.log R * -100) := Real.exp_le_exp.2 (by linarith)

end CostArithmetic

section Cost

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The cost of the exceptional comparisons** (Section 22.6, first paragraphs). In the
setting of `card_exceptional_le_exp`, let every point of `P` have a representation
`p = s_p + α x_p` with `s_p ∈ A`, `|x_{p,i}| ≤ 2M_i`, where `2|A| ≤ e^{R^0.01}`; let the
passing pairs satisfy the second and third lines of (22.2), with `B = R^{C₀}`, exponent
`0.95` and threshold `e^{−R³⁰}`; and let `2n ≥ e^{R¹⁰⁰}`, which is `R ≤ L^0.01`. Then the
comparisons of segments of `P` whose ratio is a rotation of `𝒰`, whose first segment passes
and which are exceptional number at most `3 R^{C₀} e^{−R^0.18} ω n³`. The second segment
need not pass, and no colours are used. -/
theorem sum_card_excComparisons_le_exp (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ}
    (Lg : Set ι) (hR1 : 1 ≤ R) (hdK : 224 * (finrank ℚ K : ℝ) ≤ R ^ (0.02 : ℝ))
    (hr : (Fintype.card ι : ℝ) ≤ R ^ (0.01 : ℝ))
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (P : Finset K)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.005 : ℝ)) * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    (hBn : ∏ i, (2 * (M i : ℝ) + 1) ≤ Real.exp (R ^ (0.01 : ℝ)) * #P)
    (τ : E ≃+* E) (T : Finset K) (hT : (#T : ℝ) ≤ Real.exp (R ^ (0.1 : ℝ))) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ R ^ (0.2 : ℝ) ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (A : Finset K) (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)))
    (sOf : K → K) (xOf : K → ι → ℤ)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    (hn : Real.exp (R ^ 100) ≤ 2 * #P)
    {ω C₁ C₀ ε₁ : ℝ} (hω : 0 ≤ ω) (pass : Finset (K × K))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 ε₁ (Real.exp (-R ^ 30))) :
    ∑ u ∈ 𝒰, (#((ratioPairs P (algebraMap E K u)).filter (fun cmp => cmp.1 ∈ pass ∧
        ExcComparison α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u cmp)) : ℝ) ≤
      3 * R ^ C₀ * Real.exp (-R ^ (0.18 : ℝ)) * (ω * (#P : ℝ) ^ 3) := by
  have hd1 : (1 : ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hR0 : 0 < R := by linarith
  have hR002 : R ^ (0.02 : ℝ) ≤ R := by
    calc R ^ (0.02 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  have hR224 : (224 : ℝ) ≤ R := by linarith
  have hn0 : (0 : ℝ) < #P := by
    have := Real.exp_pos (R ^ 100)
    linarith
  have hP : 0 < #P := by exact_mod_cast hn0
  -- the labels
  obtain ⟨lab, hlab⟩ : ∃ lab : K → K × ProjSpace α M H Lg,
      lab = ptLabel α M H Lg sOf xOf := ⟨_, rfl⟩
  have hN : (#(P.image lab) : ℝ) ^ 2 ≤ Real.exp (R ^ 11) := by
    rw [hlab]
    exact sq_card_image_ptLabel_le_exp α M H Lg (by linarith) hr hshort sOf xOf P A hA
      (fun p hp => ⟨(hrep p hp).1, (hrep p hp).2.1⟩)
  -- the pairs of offsets
  obtain ⟨𝒪, h𝒪def⟩ : ∃ 𝒪 : Finset (K × K), 𝒪 = (A - A) ×ˢ (A - A) := ⟨_, rfl⟩
  have h𝒪 : (#𝒪 : ℝ) ≤ Real.exp (4 * R ^ (0.01 : ℝ)) := by
    have hA' : (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)) := by
      have h0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
      linarith
    have h1 : (#(A - A) : ℝ) ≤ (#A : ℝ) * #A := by
      exact_mod_cast (Finset.card_sub_le : #(A - A) ≤ #A * #A)
    have h2 : (0 : ℝ) ≤ #(A - A) := Nat.cast_nonneg _
    calc (#𝒪 : ℝ) = (#(A - A) : ℝ) * #(A - A) := by
          rw [h𝒪def, card_product]
          push_cast
          rfl
      _ ≤ ((#A : ℝ) * #A) * ((#A : ℝ) * #A) := mul_le_mul h1 h1 h2 (by positivity)
      _ = (#A : ℝ) ^ 4 := by ring
      _ ≤ Real.exp (R ^ (0.01 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA' 4
      _ = Real.exp (4 * R ^ (0.01 : ℝ)) := by
          rw [← Real.exp_natCast_mul]
          norm_num
  -- the exceptional pairs of Section 22.5
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (E × K), X = (𝒰 ×ˢ (P - P)).filter (fun p =>
      ∃ o ∈ 𝒪, Exceptional α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰 o) o p) := ⟨_, rfl⟩
  have hXcard : (#X : ℝ) ≤ #P * Real.exp (-R ^ (0.18 : ℝ)) :=
    card_exceptional_le_exp α M Lg hR1 hdK hr hH1 hH2 hshort hlong hi₀ hα P hκ hB hBn τ T hT
      𝒰 h𝒰 𝒪 h𝒪 (liftOf α M (P - P) 𝒰) (fun o _ h => isLift_liftOf h) X
      (fun p hp => by
        rw [hXdef] at hp
        exact (mem_filter.1 hp).2)
  -- the rotations
  have hcard𝒰 : (#𝒰 : ℝ) ≤ Real.exp (R ^ 3) := by
    have hinj : Function.Injective (algebraMap E K) := (algebraMap E K).injective
    have h1 : #𝒰 = #(𝒰.image (algebraMap E K)) := (Finset.card_image_of_injective _ hinj).symm
    have hsub : (↑(𝒰.image (algebraMap E K)) : Set K) ⊆ {u : K | rotHeight K u ≤ R ^ 2} := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hw)
      exact (h𝒰 u hu).2.2.1
    have h2 : #(𝒰.image (algebraMap E K)) ≤ {u : K | rotHeight K u ≤ R ^ 2}.ncard := by
      rw [← Set.ncard_coe_finset (𝒰.image (algebraMap E K))]
      exact Set.ncard_le_ncard hsub (height_finite K (R ^ 2))
    have h3 := ncard_height_le K (q := R ^ 2) (by positivity)
    have hx2 : (R ^ (0.02 : ℝ)) ^ 2 ≤ R := by
      calc (R ^ (0.02 : ℝ)) ^ 2 = R ^ (0.04 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
            norm_num
        _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = R := Real.rpow_one R
    have h4 := seven_mul_sq_mul_le_cube (by linarith : (0 : ℝ) ≤ finrank ℚ K) hR1 hdK hx2
    calc (#𝒰 : ℝ) = (#(𝒰.image (algebraMap E K)) : ℝ) := by rw [h1]
      _ ≤ ({u : K | rotHeight K u ≤ R ^ 2}.ncard : ℝ) := by exact_mod_cast h2
      _ ≤ Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ 2 + 1)) := h3
      _ ≤ Real.exp (R ^ 3) := Real.exp_le_exp.2 h4
  -- the comparisons, in terms of the labels
  have hset : ∀ u, (ratioPairs P (algebraMap E K u)).filter (fun cmp => cmp.1 ∈ pass ∧
      ExcComparison α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u cmp)
      = excComparisons P pass lab (algebraMap E K u)
        (ExcLabels α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) u) := by
    intro u
    unfold excComparisons
    refine Finset.filter_congr fun cmp _ => ?_
    rw [hlab, excLabels_iff]
  have hmain := sum_card_excComparisons_le (P := P) (pass := pass) (lab := lab)
    (algebraMap E K) (fun u => ExcLabels α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) u) 𝒰 X
    (ω := ω) (B := R ^ C₀) (s := 0.95) (s₁ := 0.4) (ε₂ := Real.exp (-R ^ 30))
    (N := Real.exp (R ^ 11)) hP hω (Real.rpow_nonneg hR0.le _) (by norm_num) (by norm_num)
    (by norm_num) (Real.exp_pos _).le hN (fun X hX Y hY => (hpass X hX Y hY).2.1)
    (fun X hX Y hY => (hpass X hX Y hY).2.2) (by
      intro u hu p hp q hq p' hp' q' hq' hne hrel hE
      rw [hlab] at hE
      have hexc := (excLabels_iff α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u
        ((p, q), (p', q'))).1 hE
      have hE' := exceptional_of_excComparison hrep hu hp hq hp' hq' hne hrel hexc
      rw [hXdef]
      refine mem_filter.2 ⟨mem_product.2 ⟨hu, Finset.sub_mem_sub hp hq⟩,
        (sOf p - sOf q, sOf p' - sOf q'), ?_, hE'⟩
      rw [h𝒪def]
      exact mem_product.2 ⟨Finset.sub_mem_sub (hrep p hp).1 (hrep q hq).1,
        Finset.sub_mem_sub (hrep p' hp').1 (hrep q' hq').1⟩)
  have hε : Real.exp (-R ^ 30) ^ (0.4 : ℝ) ≤ Real.exp (-(0.4 * R ^ 30)) := by
    rw [← Real.exp_mul]
    exact Real.exp_le_exp.2 (by linarith)
  calc ∑ u ∈ 𝒰, (#((ratioPairs P (algebraMap E K u)).filter (fun cmp => cmp.1 ∈ pass ∧
        ExcComparison α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u cmp)) : ℝ)
      = ∑ u ∈ 𝒰, (#(excComparisons P pass lab (algebraMap E K u)
          (ExcLabels α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) u)) : ℝ) :=
        Finset.sum_congr rfl fun u _ => by rw [hset u]
    _ ≤ _ := hmain
    _ ≤ 3 * R ^ C₀ * Real.exp (-R ^ (0.18 : ℝ)) * (ω * (#P : ℝ) ^ 3) :=
        excComparisons_total_le (by linarith) hn0 hω (Real.rpow_nonneg hR0.le _)
          hcard𝒰 hXcard hn (Real.exp_pos _).le le_rfl
          (Real.rpow_nonneg (Real.exp_pos _).le _) hε

open Classical in
/-- **The stated comparison cost.** "The comparisons of passing segments in the exceptional
cases just counted cost `o(n³ ω R^{−100})`": for `R ≥ (100 (C₀ + 101))^100` the bound of
`sum_card_excComparisons_le_exp` is at most `R^{−100} ω n³`. -/
theorem sum_card_excComparisons_le_rpow (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H : ℝ}
    (Lg : Set ι) (hR1 : 1 ≤ R) (hdK : 224 * (finrank ℚ K : ℝ) ≤ R ^ (0.02 : ℝ))
    (hr : (Fintype.card ι : ℝ) ≤ R ^ (0.01 : ℝ))
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i) {i₀ : ι} (hi₀ : i₀ ∈ Lg)
    (hα : α (Pi.single i₀ 1) ≠ 0) (P : Finset K)
    (hκ : (#(P - P) : ℝ) ≤ Real.exp (R ^ (0.005 : ℝ)) * #P)
    (hB : ∀ x : ι → ℤ, (∀ i, |x i| ≤ M i) → α (intVec E x) ∈ (P - P) + (P - P))
    (hBn : ∏ i, (2 * (M i : ℝ) + 1) ≤ Real.exp (R ^ (0.01 : ℝ)) * #P)
    (τ : E ≃+* E) (T : Finset K) (hT : (#T : ℝ) ≤ Real.exp (R ^ (0.1 : ℝ))) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ R ^ (0.2 : ℝ) ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (A : Finset K) (hA : 2 * (#A : ℝ) ≤ Real.exp (R ^ (0.01 : ℝ)))
    (sOf : K → K) (xOf : K → ι → ℤ)
    (hrep : ∀ p ∈ P, sOf p ∈ A ∧ (∀ i, |xOf p i| ≤ 2 * M i) ∧
      p = sOf p + α (intVec E (xOf p)))
    (hn : Real.exp (R ^ 100) ≤ 2 * #P)
    {ω C₁ C₀ ε₁ : ℝ} (hω : 0 ≤ ω) (hC₀ : 0 ≤ C₀) (hRC : (100 * (C₀ + 101)) ^ 100 ≤ R)
    (pass : Finset (K × K))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 ε₁ (Real.exp (-R ^ 30))) :
    ∑ u ∈ 𝒰, (#((ratioPairs P (algebraMap E K u)).filter (fun cmp => cmp.1 ∈ pass ∧
        ExcComparison α M H Lg (P - P) 𝒰 (liftOf α M (P - P) 𝒰) sOf xOf u cmp)) : ℝ) ≤
      R ^ (-100 : ℝ) * (ω * (#P : ℝ) ^ 3) :=
  (sum_card_excComparisons_le_exp α M Lg hR1 hdK hr hH1 hH2 hshort hlong hi₀ hα P hκ hB hBn τ
    T hT 𝒰 h𝒰 A hA sOf xOf hrep hn hω pass hpass).trans
    (mul_le_mul_of_nonneg_right (three_mul_rpow_mul_exp_le hC₀ hRC) (by positivity))

end Cost

end ArithmeticRigidity.AssertionB

/-
Assertion B of Price's manuscript: the cut of Section 25.6 and the count of colours.

Manuscript: T. Price, Hexagon 2612.03581v1, Section 25.6. Report:
`arithmetic-rigidity/assertion-b/assertion-b.pdf` in this repository, Sections 5.2 and 5.4
(Proposition 2, "moving the cut").

In the small-discriminant case of Section 25 the proof keeps the passing segments with at
most `10 η W` hits, where `W = log L`. Two things depend on the level of this cut, and on
nothing else in the proof does the number `10` occur:

* how many segments are kept. By (25.6) the passing segments have at most
  `ω n² (η W + o(W))` hits in all, so by Markov's inequality the cut at `A η W` removes at
  most `(1/A + o(1)) ω n²` of them (`card_filter_lt_le`, `card_kept_ge`);
* how many colours the kept segments have. A colour is a length together with an
  allocation of the hits; the set of hit primes is fixed by the length and each hit has two
  allocations, so there are at most `D(P) 2^{A η W}` colours (`card_colours_le`).
  Proposition 22.1 needs at most `D(P) R^0.04` colours, `R = L^a`, and

    `2^{A η W} ≤ R^0.04  ⟺  A η log 2 ≤ 0.04 a`

  (`two_rpow_le_rpow_iff`, `two_pow_le_rpow`).

With `η = a / 10^5`, as in the manuscript, the condition holds for every `A ≤ 5770` and
fails for `A = 5771` (`colour_condition_5770`, `colour_condition_5771`). With
`η = a / (10^5 A)` it holds for every `A` (`colour_condition_retuned`).

`pairs_to_points_after_cut` puts the cut together with the count of `PairsToPoints.lean`:
the proportion of points is `(1 - 1/A - errors) / C₁`, with every error term explicit.

Everything here is a finite count or an inequality between real numbers. The estimates that
are taken as hypotheses, (25.6) among them, are not formalized.
-/
import ArithmeticRigidity.AssertionB.PairsToPoints

open Finset

namespace ArithmeticRigidity.AssertionB

/-! ### The cut -/

/-- **Markov's inequality for a finite sum.** If the nonnegative numbers `J t`, `t ∈ T`, have
sum `H`, at most `H / a` of them exceed `a`. -/
theorem card_filter_lt_le {β : Type*} (T : Finset β) (J : β → ℝ) (hJ : ∀ t ∈ T, 0 ≤ J t)
    {a : ℝ} (ha : 0 < a) :
    ((T.filter (fun t => a < J t)).card : ℝ) ≤ (∑ t ∈ T, J t) / a := by
  rw [le_div_iff₀ ha]
  calc ((T.filter (fun t => a < J t)).card : ℝ) * a
      = ∑ _t ∈ T.filter (fun t => a < J t), a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T.filter (fun t => a < J t), J t :=
        sum_le_sum fun t ht => (mem_filter.1 ht).2.le
    _ ≤ ∑ t ∈ T, J t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t ht _ => hJ t ht)

/-- **The cut of Section 25.6 at any level.** `T` is a set of at least `(1 - e₀) U` passing
segments, where `U` stands for `ω n²`; `J t` is the number of hits of the segment `t`; and
the segments of `T` have at most `(η W + h) U` hits in all, which is (25.6) of the
manuscript with its term `o(W)` written as `h`. Keep the segments with at most `A η W`
hits. Then at least

  `(1 - 1/A - e₀ - h / (A η W)) U`

segments are kept. The manuscript has `A = 10`. -/
theorem card_kept_ge {β : Type*} (T : Finset β) (J : β → ℝ) (hJ : ∀ t ∈ T, 0 ≤ J t)
    {A η W U e₀ h : ℝ} (hA : 0 < A) (hη : 0 < η) (hW : 0 < W)
    (hT : (1 - e₀) * U ≤ T.card)
    (hH : ∑ t ∈ T, J t ≤ (η * W + h) * U) :
    (1 - 1 / A - e₀ - h / (A * η * W)) * U
      ≤ (T.filter (fun t => J t ≤ A * η * W)).card := by
  have ha : 0 < A * η * W := by positivity
  have hM := card_filter_lt_le T J hJ ha
  have hsplit : ((T.filter (fun t => J t ≤ A * η * W)).card : ℝ)
      + (T.filter (fun t => ¬ J t ≤ A * η * W)).card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) (fun t => J t ≤ A * η * W)
  have heq : T.filter (fun t => ¬ J t ≤ A * η * W) = T.filter (fun t => A * η * W < J t) :=
    filter_congr fun t _ => not_le
  have hrem : ((T.filter (fun t => ¬ J t ≤ A * η * W)).card : ℝ)
      ≤ (η * W + h) * U / (A * η * W) := by
    rw [heq]
    exact hM.trans (div_le_div_of_nonneg_right hH ha.le)
  have hval : (η * W + h) * U / (A * η * W) = (1 / A + h / (A * η * W)) * U := by
    field_simp
  rw [hval] at hrem
  linarith

/-! ### The colours -/

/-- **The count of colours of Section 25.6.** Each segment `t` has a length `len t`. The
length determines the set `hits (len t)` of rational primes over which the segment has a
hit, and an allocation of the hits is a choice, for each of these primes, of one of two
prime ideals; it is recorded here as the subset `alloc t` of the hit primes at which the
first ideal is chosen. A colour is the pair of the length and the allocation. If every
segment has at most `J` hits, the segments have at most `D · 2^J` colours, where `D` is the
number of their lengths. -/
theorem card_colours_le {β ι ℓ : Type*} [DecidableEq ℓ] [DecidableEq ι] (T : Finset β)
    (len : β → ℓ) (hits : ℓ → Finset ι) (alloc : β → Finset ι) (J : ℕ)
    (hJ : ∀ t ∈ T, (hits (len t)).card ≤ J)
    (halloc : ∀ t ∈ T, alloc t ⊆ hits (len t)) :
    (T.image (fun t => (len t, alloc t))).card ≤ (T.image len).card * 2 ^ J := by
  have hsub : T.image (fun t => (len t, alloc t)) ⊆
      (T.image len).biUnion (fun l => (hits l).powerset.image (fun A => (l, A))) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    exact mem_biUnion.2 ⟨len t, mem_image_of_mem len ht,
      mem_image.2 ⟨alloc t, mem_powerset.2 (halloc t ht), rfl⟩⟩
  calc (T.image (fun t => (len t, alloc t))).card
      ≤ ((T.image len).biUnion
          (fun l => (hits l).powerset.image (fun A => (l, A)))).card := card_le_card hsub
    _ ≤ ∑ l ∈ T.image len, ((hits l).powerset.image (fun A => (l, A))).card :=
        card_biUnion_le
    _ ≤ ∑ _l ∈ T.image len, 2 ^ J := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hl
        calc ((hits (len t)).powerset.image (fun A => (len t, A))).card
            ≤ (hits (len t)).powerset.card := card_image_le
          _ = 2 ^ (hits (len t)).card := card_powerset _
          _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (hJ t ht)
    _ = (T.image len).card * 2 ^ J := by rw [sum_const, smul_eq_mul]

/-- The condition on the level of the cut. For `L > 1`, with `W = log L` and `R = L^a`,

  `2^{A η W} ≤ R^0.04  ⟺  A η log 2 ≤ 0.04 a`. -/
theorem two_rpow_le_rpow_iff {A η a L : ℝ} (hL : 1 < L) :
    (2 : ℝ) ^ (A * η * Real.log L) ≤ (L ^ a) ^ (0.04 : ℝ)
      ↔ A * η * Real.log 2 ≤ 0.04 * a := by
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.rpow_mul hL0.le,
    Real.rpow_def_of_pos hL0, Real.exp_le_exp]
  constructor
  · intro h
    have h' : Real.log L * (A * η * Real.log 2) ≤ Real.log L * (0.04 * a) := by linarith
    exact le_of_mul_le_mul_left h' hlogL
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hlogL.le
    linarith

/-- If a segment has `J ≤ A η W` hits and `A η log 2 ≤ 0.04 a`, then `2^J ≤ R^0.04`, where
`W = log L` and `R = L^a`. -/
theorem two_pow_le_rpow {J : ℕ} {A η a L : ℝ} (hL : 1 ≤ L)
    (hJ : (J : ℝ) ≤ A * η * Real.log L) (hA : A * η * Real.log 2 ≤ 0.04 * a) :
    (2 : ℝ) ^ J ≤ (L ^ a) ^ (0.04 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e1 : (2 : ℝ) ^ J = Real.exp (Real.log 2 * J) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have e2 : (L ^ a) ^ (0.04 : ℝ) = Real.exp (Real.log L * (a * 0.04)) := by
    rw [← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]
  rw [e1, e2]
  apply Real.exp_le_exp.2
  have h1 := mul_le_mul_of_nonneg_left hJ hlog2
  have h2 := mul_le_mul_of_nonneg_left hA hlogL
  linarith

/-- **The colours of the kept segments.** With the notation of `card_colours_le`, if every
segment of `T` has at most `A η W` hits, `W = log L`, and `A η log 2 ≤ 0.04 a`, then the
segments have at most `D R^0.04` colours, where `D` is the number of their lengths and
`R = L^a`. This is the bound on the number of colours that Proposition 22.1 requires. -/
theorem card_colours_le_rpow {β ι ℓ : Type*} [DecidableEq ℓ] [DecidableEq ι] (T : Finset β)
    (len : β → ℓ) (hits : ℓ → Finset ι) (alloc : β → Finset ι) {A η a L : ℝ} (hL : 1 ≤ L)
    (hJ : ∀ t ∈ T, ((hits (len t)).card : ℝ) ≤ A * η * Real.log L)
    (halloc : ∀ t ∈ T, alloc t ⊆ hits (len t))
    (hA : A * η * Real.log 2 ≤ 0.04 * a) :
    ((T.image (fun t => (len t, alloc t))).card : ℝ)
      ≤ (T.image len).card * (L ^ a) ^ (0.04 : ℝ) := by
  -- the colours of one length
  have hsub : T.image (fun t => (len t, alloc t)) ⊆
      (T.image len).biUnion (fun l => (hits l).powerset.image (fun B => (l, B))) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    exact mem_biUnion.2 ⟨len t, mem_image_of_mem len ht,
      mem_image.2 ⟨alloc t, mem_powerset.2 (halloc t ht), rfl⟩⟩
  have hone : ∀ l ∈ T.image len,
      (((hits l).powerset.image (fun B => (l, B))).card : ℝ) ≤ (L ^ a) ^ (0.04 : ℝ) := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hl
    have h1 : ((hits (len t)).powerset.image (fun B => (len t, B))).card
        ≤ 2 ^ (hits (len t)).card := by
      calc ((hits (len t)).powerset.image (fun B => (len t, B))).card
          ≤ (hits (len t)).powerset.card := card_image_le
        _ = 2 ^ (hits (len t)).card := card_powerset _
    calc (((hits (len t)).powerset.image (fun B => (len t, B))).card : ℝ)
        ≤ (2 : ℝ) ^ (hits (len t)).card := by exact_mod_cast h1
      _ ≤ (L ^ a) ^ (0.04 : ℝ) := two_pow_le_rpow hL (hJ t ht) hA
  calc ((T.image (fun t => (len t, alloc t))).card : ℝ)
      ≤ (((T.image len).biUnion
          (fun l => (hits l).powerset.image (fun B => (l, B)))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ l ∈ T.image len, (((hits l).powerset.image (fun B => (l, B))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _l ∈ T.image len, (L ^ a) ^ (0.04 : ℝ) := sum_le_sum hone
    _ = (T.image len).card * (L ^ a) ^ (0.04 : ℝ) := by rw [sum_const, nsmul_eq_mul]

/-! ### The level of the cut -/

/-- With `η = a / 10^5`, as in the manuscript, the condition on the cut holds at every level
`A ≤ 5770`. The manuscript takes `A = 10`. -/
theorem colour_condition_5770 {A a : ℝ} (ha : 0 ≤ a) (hA0 : 0 ≤ A) (hA : A ≤ 5770) :
    A * (a / 10 ^ 5) * Real.log 2 ≤ 0.04 * a := by
  have h2 := Real.log_two_lt_d9
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : A * Real.log 2 ≤ 4000 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h1 ha
  linarith

/-- With `η = a / 10^5` and `a > 0` the condition fails at the level `A = 5771`. -/
theorem colour_condition_5771 {a : ℝ} (ha : 0 < a) :
    ¬ (5771 * (a / 10 ^ 5) * Real.log 2 ≤ 0.04 * a) := by
  intro h
  have h2 := Real.log_two_gt_d9
  nlinarith

/-- With `η = a / (10^5 A)` the condition on the cut holds at every level `A > 0`. For
`A ≥ 1` this `η` is at most `a / 10^5`, the value of the manuscript. -/
theorem colour_condition_retuned {A a : ℝ} (ha : 0 ≤ a) (hA : 0 < A) :
    A * (a / (10 ^ 5 * A)) * Real.log 2 ≤ 0.04 * a := by
  have h2 := Real.log_two_lt_d9
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e : A * (a / (10 ^ 5 * A)) = a / 10 ^ 5 := by
    field_simp
  rw [e]
  nlinarith

/-! ### The proportion of points after the cut -/

section Proportion

variable {α Λ γ : Type*} [DecidableEq α] [DecidableEq Λ] [DecidableEq γ]

/-- **The proportion of points in the small-discriminant case, with the cut at any level.**
Take the hypotheses of `pairs_to_points_explicit`, with the retained pairs obtained by the
cut: `T` is a set of at least `(1 - e₀) ω n²` passing pairs with at most `(η W + h) ω n²`
hits in all, and the retained pairs are those with at most `A η W` hits. Then some point `q`
of `P` has

  `(1 - 1/A - e₀ - h / (A η W) - √(c₂ C* R^(-0.15)) - e^{-R} - 2 e^{-R^0.01}) n`
  `   ≤ C₁ · #{p ∈ P : (p, q) in the relation}`.

In the manuscript `e₀`, `h / W`, the three terms in `R` and `C₁ - 1` all tend to `0`, so the
proportion of points is `1 - 1/A - o(1)`: it is `9/10 - o(1)` at `A = 10`. -/
theorem pairs_to_points_after_cut
    {P : Finset α} {lab : α → Λ} {E : Finset (Λ × Λ)} {pass T : Finset (α × α)}
    {col : α × α → γ} {J : α × α → ℝ}
    {ω C₁ c C₀ D L R Cs c₂ A η W e₀ h : ℝ}
    (hP : 0 < P.card) (hω : 0 < ω) (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hL : 0 < L) (hCs : 0 ≤ Cs) (hc₂ : 0 ≤ c₂)
    (hR₁ : 2 * (c + C₀ + 2) ≤ R) (hR₂ : c + 100 * C₀ + 1 ≤ R ^ (0.01 : ℝ))
    (hN : ((P.image lab).card : ℝ) ≤ Real.exp (R ^ 11))
    (hΔ₁ : ∀ l, ((E.filter (fun e => e.1 = l)).card : ℝ) ≤ Real.exp (c * R ^ (0.01 : ℝ)))
    (hΔ₂ : ∀ m, ((E.filter (fun e => e.2 = m)).card : ℝ) ≤ Real.exp (c * R ^ (0.01 : ℝ)))
    (h₁ : ∀ e ∈ E, Real.exp (-R ^ (0.32 : ℝ)) ≤ dens P lab e.1 →
      Real.exp (-R ^ (0.32 : ℝ)) ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        C₁ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₂ : ∀ e ∈ E, Real.exp (-R ^ 30) ≤ dens P lab e.1 →
      Real.exp (-R ^ 30) ≤ dens P lab e.2 →
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        R ^ C₀ * (dens P lab e.1 * dens P lab e.2) * (ω * (P.card : ℝ) ^ 2))
    (h₃ : ∀ e ∈ E,
      ((pass ∩ (cls P lab e.1 ×ˢ cls P lab e.2)).card : ℝ) ≤
        R ^ C₀ * (dens P lab e.1 * dens P lab e.2) ^ (0.95 : ℝ) * (ω * (P.card : ℝ) ^ 2))
    -- the cut
    (hTpass : T ⊆ pass) (hJ : ∀ t ∈ T, 0 ≤ J t)
    (hA : 0 < A) (hη : 0 < η) (hW : 0 < W)
    (hT : (1 - e₀) * (ω * (P.card : ℝ) ^ 2) ≤ T.card)
    (hH : ∑ t ∈ T, J t ≤ (η * W + h) * (ω * (P.card : ℝ) ^ 2))
    -- the retained pairs: their colours and their comparisons outside the relation
    (hcol : (((T.filter (fun t => J t ≤ A * η * W)).image col).card : ℝ)
      ≤ D * R ^ (0.04 : ℝ))
    (hD : D ≤ Cs * P.card / Real.sqrt L)
    (hQ : ((monoPairs (T.filter (fun t => J t ≤ A * η * W) \ rel P lab E) col).card : ℝ)
      ≤ c₂ * (ω * (P.card : ℝ) ^ 3 * R ^ (0.21 : ℝ)))
    (hωL : R ^ (0.4 : ℝ) ≤ ω * Real.sqrt L) :
    ∃ q ∈ P, (1 - 1 / A - e₀ - h / (A * η * W) - Real.sqrt (c₂ * Cs * R ^ (-0.15 : ℝ))
        - Real.exp (-R) - 2 * Real.exp (-R ^ (0.01 : ℝ))) * P.card
      ≤ C₁ * (P.filter (fun p => (lab p, lab q) ∈ E)).card :=
  pairs_to_points_explicit hP hω hC₁ hc hC₀ hL hCs hc₂ hR₁ hR₂ hN hΔ₁ hΔ₂ h₁ h₂ h₃
    ((filter_subset _ _).trans hTpass) (card_kept_ge T J hJ hA hη hW hT hH) hcol hD hQ hωL

end Proportion

end ArithmeticRigidity.AssertionB

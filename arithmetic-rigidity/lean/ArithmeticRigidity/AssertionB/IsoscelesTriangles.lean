/-
The theorem of Murphy, Petridis, Pham, Rudnev and Stevens on isosceles triangles, as a named
hypothesis, and the count of comparisons of equal nonzero quadratic distance that test 3 of
Section 15.2 of Price's manuscript (Hexagon 2612.03581v1) takes from it.

B. Murphy, G. Petridis, T. Pham, M. Rudnev and S. Stevens, "On the pinned distances problem in
positive characteristic", J. Lond. Math. Soc. (2) 105 (2022), 469–499, arXiv:2003.00510v2,
Theorem 4: "Let `p` be a prime and `A ⊆ 𝔽_p²`. If `|A| ≤ p^{4/3}`, then ... Moreover, the bound
`T*(A) ≪ |A|^{7/3}` holds for `A ⊆ F²` whenever `|A| < char(F)^{4/3}`." There
`d(x, y) = (x₁ − y₁)² + (x₂ − y₂)²` and
`T*(A) = |{(a, b, c) ∈ A³ : d(a, b) = d(a, c) and (b − c)·(b − c) ≠ 0}|`. (Their Theorem 11 states
the same bound for every field `F` of characteristic `p`, with `|A| ≤ p^{4/3}` when `p > 0`.)

Section 15.2, test 3: "In fact the reciprocal slopes preserve the quadratic form `XY` on
differences, after interchanging inputs if needed. In the union of `D`, interchanged if
appropriate, and `E`, the number of comparisons of equal nonzero quadratic distance is
`O(r^{10/3})`. To see this, work in the algebraic closure, changing `XY` to a sum of two squares
by an invertible linear change. The set has size `< p^{4/3}` for large `A`. At each apex, two
distinct endpoints at the same nonzero quadratic distance have nonisotropic difference, since in
product coordinates agreement in one entry would force agreement in the other. Hence Murphy,
Petridis, Pham, Rudnev and Stevens [8, Theorem 4, last assertion] bounds the sum of squares of
nonzero distance counts per apex, summed over apexes, by `O(r^{7/3} + r²)`. Apply Cauchy–Schwarz
over apexes to get the asserted comparison count. Each map counted uses at least `½r²S^{−16000}`
ordered pairs of nonzero distance. ... An ordered pair of nonzero distance and its image specify
the reduced map."

THIS FILE (Claude):
* `sqDist`, `isoTriangles`, `MPPRSBound`, `MurphyEtAl`: the theorem, a named hypothesis, for
  every field of characteristic `p` and `|A| < p^{4/3}` (in characteristic 0 only `A = ∅`).
* `prodDist` (the form `XY` on differences), `prodTriangles`, `prodTriangles_le`: the same bound
  in product coordinates over every field in which `2 ≠ 0`, through the algebraic closure and the
  linear change `(X, Y) ↦ ((X + Y)/2, (X − Y)/(2i))`, `i² = −1` (`sqDist_toSquares`).
* `card_pairs_eq_sum_sq` (pairs with equal values as the sum of the squares of the fibres),
  `prodComparisons_le_card_mul_apex` (Cauchy–Schwarz over apexes), `prodDist_ne_zero_of` and
  `apexPairs_le` (two distinct endpoints at the same nonzero distance have a nonzero difference):
  `prodComparisons_le` and **the comparison count** `prodComparisons_le_of_mpprs`,
  `≤ (C + 1)|S|^{10/3}`.
* `diagMap`, `prodDist_diagMap`: a diagonal affine map with reciprocal slopes preserves the form;
  `card_mul_le_prodComparisons`: an ordered pair of nonzero distance and its image determine the
  map, so maps with at least `m` such pairs each number at most `prodComparisons/m`.
* `sq_card_le_goodPairs`: in a set whose coordinate values repeat at most `M` times, the ordered
  pairs of nonzero distance number at least `|T|² − 2M|T|`.
-/
import ArithmeticRigidity.Defs

open Finset

namespace ArithmeticRigidity.AssertionB

section Triangles

variable {F : Type*} [Field F]

/-- The distance of Murphy, Petridis, Pham, Rudnev and Stevens, `(x₁ − y₁)² + (x₂ − y₂)²`. -/
def sqDist (x y : F × F) : F := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- `T*(A)`: the triples `(a, b, c)` of points of `A` with `d(a, b) = d(a, c)` and `b − c`
non-isotropic, `d(b, c) ≠ 0`. -/
def isoTriangles [DecidableEq F] (A : Finset (F × F)) : ℕ :=
  #((A ×ˢ (A ×ˢ A)).filter fun t => sqDist t.1 t.2.1 = sqDist t.1 t.2.2 ∧ sqDist t.2.1 t.2.2 ≠ 0)

/-- The form `XY` on differences: `(x₁ − y₁)(x₂ − y₂)`. -/
def prodDist (x y : F × F) : F := (x.1 - y.1) * (x.2 - y.2)

/-- The triples `(a, b, c)` of points of `A` with `prodDist a b = prodDist a c` and
`prodDist b c ≠ 0`. -/
def prodTriangles [DecidableEq F] (A : Finset (F × F)) : ℕ :=
  #((A ×ˢ (A ×ˢ A)).filter fun t =>
    prodDist t.1 t.2.1 = prodDist t.1 t.2.2 ∧ prodDist t.2.1 t.2.2 ≠ 0)

end Triangles

/-- **The theorem of Murphy, Petridis, Pham, Rudnev and Stevens** with the constant `C` (Theorem 4,
last assertion, of arXiv:2003.00510): over every field `F` of characteristic `p`, a finite set
`A ⊆ F²` with `|A| < p^{4/3}` has `T*(A) ≤ C|A|^{7/3}`. In characteristic 0 the condition holds
only for `A = ∅`. -/
def MPPRSBound (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (A : Finset (F × F)),
    (#A : ℝ) < (ringChar F : ℝ) ^ (4 / 3 : ℝ) → (isoTriangles A : ℝ) ≤ C * (#A : ℝ) ^ (7 / 3 : ℝ)

/-- **The theorem of Murphy, Petridis, Pham, Rudnev and Stevens** (their Theorem 4, last
assertion): `T*(A) ≪ |A|^{7/3}` with an absolute constant. A named hypothesis; it is not proved in
this library. -/
def MurphyEtAl : Prop := ∃ C : ℝ, MPPRSBound C

/-- A larger constant. -/
theorem MPPRSBound.mono {C C' : ℝ} (h : MPPRSBound C) (hC : C ≤ C') : MPPRSBound C' := by
  intro F _ _ A hA
  exact (h F A hA).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- The constant may be taken nonnegative. -/
theorem MurphyEtAl.exists_nonneg (h : MurphyEtAl) : ∃ C : ℝ, 0 ≤ C ∧ MPPRSBound C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, hC.mono (le_max_left _ _)⟩

section Squares

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The linear change from `XY` to a sum of two squares over a field with `i² = −1`:
`(X, Y) ↦ ((X + Y)/2, (X − Y)/(2i))`. -/
noncomputable def toSquares (i : F) (x : k × k) : F × F :=
  (algebraMap k F (x.1 + x.2) / 2, algebraMap k F (x.1 - x.2) / (2 * i))

theorem div_two_mul_sq {i : F} (hi : i ^ 2 = -1) (w : F) : (w / (2 * i)) ^ 2 = -(w / 2) ^ 2 := by
  rw [div_pow, div_pow, mul_pow, hi, mul_neg, mul_one, div_neg]

/-- **The linear change takes the form `XY` to the sum of two squares.** -/
theorem sqDist_toSquares {i : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (x y : k × k) :
    sqDist (toSquares i x) (toSquares i y) = algebraMap k F (prodDist x y) := by
  unfold sqDist toSquares prodDist
  have e1 : algebraMap k F (x.1 + x.2) / 2 - algebraMap k F (y.1 + y.2) / 2 =
      (algebraMap k F (x.1 - y.1) + algebraMap k F (x.2 - y.2)) / 2 := by
    simp only [map_add, map_sub]
    ring
  have e2 : algebraMap k F (x.1 - x.2) / (2 * i) - algebraMap k F (y.1 - y.2) / (2 * i) =
      (algebraMap k F (x.1 - y.1) - algebraMap k F (x.2 - y.2)) / (2 * i) := by
    simp only [map_sub]
    ring
  simp only
  rw [e1, e2, div_two_mul_sq hi, map_mul]
  field_simp
  ring

/-- The linear change is injective when `2 ≠ 0`. -/
theorem toSquares_injective {i : F} (hi : i ^ 2 = -1) (h2 : (2 : k) ≠ 0) :
    Function.Injective (toSquares (k := k) i) := by
  have h2F : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap k F)).2 h2
    rwa [map_ofNat] at h
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hinj := (algebraMap k F).injective
  intro x y h
  simp only [toSquares, Prod.mk.injEq] at h
  obtain ⟨h1, h3⟩ := h
  have e1 : x.1 + x.2 = y.1 + y.2 := hinj ((div_left_inj₀ h2F).1 h1)
  have e2 : x.1 - x.2 = y.1 - y.2 := hinj ((div_left_inj₀ (mul_ne_zero h2F hi0)).1 h3)
  have e3 : (2 : k) * x.1 = 2 * y.1 := by linear_combination e1 + e2
  have e4 : x.1 = y.1 := mul_left_cancel₀ h2 e3
  exact Prod.ext e4 (by linear_combination e1 - e4)

end Squares

/-- **The bound of Murphy, Petridis, Pham, Rudnev and Stevens in product coordinates**, over a field
with `2 ≠ 0`: through the algebraic closure and the linear change `toSquares` (Section 15.2: "work
in the algebraic closure, changing `XY` to a sum of two squares by an invertible linear change"). -/
theorem prodTriangles_le {C : ℝ} (hM : MPPRSBound C) {k : Type} [Field k] [DecidableEq k]
    (h2 : (2 : k) ≠ 0) (S : Finset (k × k)) (hS : (#S : ℝ) < (ringChar k : ℝ) ^ (4 / 3 : ℝ)) :
    (prodTriangles S : ℝ) ≤ C * (#S : ℝ) ^ (7 / 3 : ℝ) := by
  classical
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure k) two_pos
  have hinj : Function.Injective (algebraMap k (AlgebraicClosure k)) :=
    (algebraMap k (AlgebraicClosure k)).injective
  have hch : ringChar (AlgebraicClosure k) = ringChar k := by
    have := charP_of_injective_algebraMap hinj (ringChar k)
    exact ringChar.eq (AlgebraicClosure k) (ringChar k)
  have hφ := toSquares_injective hi h2
  have h2F : (2 : AlgebraicClosure k) ≠ 0 := by
    have h := (map_ne_zero (algebraMap k (AlgebraicClosure k))).2 h2
    rwa [map_ofNat] at h
  have hcard : #(S.image (toSquares i)) = #S := card_image_of_injective _ hφ
  have hle : prodTriangles S ≤ isoTriangles (S.image (toSquares i)) := by
    unfold prodTriangles isoTriangles
    refine card_le_card_of_injOn
      (fun t => (toSquares i t.1, (toSquares i t.2.1, toSquares i t.2.2))) ?_ ?_
    · intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      obtain ⟨ha, hbc⟩ := mem_product.1 ht1
      obtain ⟨hb, hc⟩ := mem_product.1 hbc
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ ha,
        mem_product.2 ⟨mem_image_of_mem _ hb, mem_image_of_mem _ hc⟩⟩, ?_⟩
      simp only [sqDist_toSquares hi h2F]
      refine ⟨by rw [ht2.1], ?_⟩
      exact (map_ne_zero _).2 ht2.2
    · intro t _ t' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hφ h.1) (Prod.ext (hφ h.2.1) (hφ h.2.2))
  have hb := hM (AlgebraicClosure k) (S.image (toSquares i)) (by rw [hcard, hch]; exact hS)
  rw [hcard] at hb
  calc (prodTriangles S : ℝ) ≤ isoTriangles (S.image (toSquares i)) := by exact_mod_cast hle
    _ ≤ C * (#S : ℝ) ^ (7 / 3 : ℝ) := hb

section Comparisons

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Pairs with equal values** (and a property of the value), counted by the squares of the
fibres over a set `T` of values holding all of them. -/
theorem card_pairs_eq_sum_sq {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (f : α → β) (p : β → Prop) [DecidablePred p] (T : Finset β)
    (hT : ∀ x ∈ s, p (f x) → f x ∈ T) (hp : ∀ t ∈ T, p t) :
    #((s ×ˢ s).filter fun m => f m.1 = f m.2 ∧ p (f m.1)) =
      ∑ t ∈ T, #(s.filter fun x => f x = t) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun m => f m.1) (t := T)]
  · refine sum_congr rfl fun t ht => ?_
    rw [sq, ← card_product]
    congr 1
    ext m
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, -⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      refine ⟨⟨⟨h1, h2⟩, h4.trans h5.symm, ?_⟩, h4⟩
      rw [h4]
      exact hp t ht
  · intro m hm
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    exact hT _ (mem_product.1 hm1).1 hm2.2

/-- The comparisons of equal nonzero product distance in `S`: the ordered pairs of ordered pairs
of points of `S` with `prodDist a b = prodDist c d ≠ 0`. -/
def prodComparisons (S : Finset (F × F)) : ℕ :=
  #(((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun m =>
    prodDist m.1.1 m.1.2 = prodDist m.2.1 m.2.2 ∧ prodDist m.1.1 m.1.2 ≠ 0)

/-- The ordered pairs of endpoints at the same nonzero product distance from the apex `x`. -/
def apexPairs (S : Finset (F × F)) (x : F × F) : ℕ :=
  #((S ×ˢ S).filter fun m => prodDist x m.1 = prodDist x m.2 ∧ prodDist x m.1 ≠ 0)

/-- The pairs of `S` at product distance `t`, by their first point. -/
theorem card_filter_prodDist_eq (S : Finset (F × F)) (t : F) :
    #((S ×ˢ S).filter fun m => prodDist m.1 m.2 = t) =
      ∑ x ∈ S, #(S.filter fun y => prodDist x y = t) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- **Cauchy–Schwarz over apexes**: the comparisons are at most `|S|` times the sum over apexes of
the pairs of endpoints at the same nonzero distance. -/
theorem prodComparisons_le_card_mul_apex (S : Finset (F × F)) :
    prodComparisons S ≤ #S * ∑ x ∈ S, apexPairs S x := by
  set T := ((S ×ˢ S).image fun m => prodDist m.1 m.2).filter fun t => t ≠ 0 with hT
  have hc : prodComparisons S = ∑ t ∈ T, #((S ×ˢ S).filter fun m => prodDist m.1 m.2 = t) ^ 2 := by
    have h := card_pairs_eq_sum_sq (S ×ˢ S) (fun m => prodDist m.1 m.2) (fun t => t ≠ 0) T
      (fun m hm h0 => mem_filter.2 ⟨mem_image_of_mem _ hm, h0⟩) (fun t ht => (mem_filter.1 ht).2)
    exact h
  have ha : ∀ x ∈ S, apexPairs S x = ∑ t ∈ T, #(S.filter fun y => prodDist x y = t) ^ 2 := by
    intro x hx
    have h := card_pairs_eq_sum_sq S (prodDist x) (fun t => t ≠ 0) T
      (fun y hy h0 => mem_filter.2 ⟨mem_image.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩, rfl⟩, h0⟩)
      (fun t ht => (mem_filter.1 ht).2)
    exact h
  rw [hc]
  calc ∑ t ∈ T, #((S ×ˢ S).filter fun m => prodDist m.1 m.2 = t) ^ 2
      = ∑ t ∈ T, (∑ x ∈ S, #(S.filter fun y => prodDist x y = t)) ^ 2 :=
        sum_congr rfl fun t _ => by rw [card_filter_prodDist_eq]
    _ ≤ ∑ t ∈ T, #S * ∑ x ∈ S, #(S.filter fun y => prodDist x y = t) ^ 2 :=
        sum_le_sum fun t _ => sq_sum_le_card_mul_sum_sq
    _ = #S * ∑ x ∈ S, ∑ t ∈ T, #(S.filter fun y => prodDist x y = t) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ = #S * ∑ x ∈ S, apexPairs S x := by
        rw [sum_congr rfl fun x hx => (ha x hx).symm]

omit [DecidableEq F] in
/-- **At an apex, two distinct endpoints at the same nonzero product distance have a nonzero
difference**: in product coordinates agreement in one entry forces agreement in the other. -/
theorem prodDist_ne_zero_of {x y z : F × F} (h : prodDist x y = prodDist x z)
    (h0 : prodDist x y ≠ 0) (hyz : y ≠ z) : prodDist y z ≠ 0 := by
  unfold prodDist at h h0 ⊢
  have h1 : x.1 - y.1 ≠ 0 := left_ne_zero_of_mul h0
  have h2 : x.2 - y.2 ≠ 0 := right_ne_zero_of_mul h0
  intro hz
  rcases mul_eq_zero.1 hz with e | e
  · have e1 : y.1 = z.1 := sub_eq_zero.1 e
    rw [← e1] at h
    have e2 : x.2 - y.2 = x.2 - z.2 := mul_left_cancel₀ h1 h
    exact hyz (Prod.ext e1 (by linear_combination -e2))
  · have e1 : y.2 = z.2 := sub_eq_zero.1 e
    rw [← e1] at h
    have e2 : x.1 - y.1 = x.1 - z.1 := mul_right_cancel₀ h2 h
    exact hyz (Prod.ext (by linear_combination -e2) e1)

/-- The pairs at one apex: at most the isosceles triples with that apex and the `|S|` pairs with
equal endpoints. -/
theorem apexPairs_le (S : Finset (F × F)) (x : F × F) :
    apexPairs S x ≤ #((S ×ˢ S).filter fun m =>
      prodDist x m.1 = prodDist x m.2 ∧ prodDist m.1 m.2 ≠ 0) + #S := by
  have hsub : ((S ×ˢ S).filter fun m => prodDist x m.1 = prodDist x m.2 ∧ prodDist x m.1 ≠ 0) ⊆
      ((S ×ˢ S).filter fun m => prodDist x m.1 = prodDist x m.2 ∧ prodDist m.1 m.2 ≠ 0) ∪
        (S ×ˢ S).filter fun m => m.1 = m.2 := by
    intro m hm
    obtain ⟨hm1, hm2, hm3⟩ := mem_filter.1 hm
    by_cases he : m.1 = m.2
    · exact mem_union_right _ (mem_filter.2 ⟨hm1, he⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hm1, hm2, prodDist_ne_zero_of hm2 hm3 he⟩)
  have hdiag : #((S ×ˢ S).filter fun m => m.1 = m.2) ≤ #S := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro m hm
      exact (mem_product.1 (mem_filter.1 hm).1).1
    · intro m hm m' hm' h
      have e := (mem_filter.1 hm).2
      have e' := (mem_filter.1 hm').2
      exact Prod.ext h (e.symm.trans (h.trans e'))
  unfold apexPairs
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl hdiag))

/-- The isosceles triples of `S` in product coordinates, by apex. -/
theorem prodTriangles_eq_sum (S : Finset (F × F)) :
    prodTriangles S = ∑ x ∈ S, #((S ×ˢ S).filter fun m =>
      prodDist x m.1 = prodDist x m.2 ∧ prodDist m.1 m.2 ≠ 0) := by
  unfold prodTriangles
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- **The comparisons** are at most `|S|(T + |S|²)`, `T` the isosceles triples of `S` in product
coordinates. -/
theorem prodComparisons_le (S : Finset (F × F)) :
    prodComparisons S ≤ #S * (prodTriangles S + #S * #S) := by
  refine (prodComparisons_le_card_mul_apex S).trans (Nat.mul_le_mul_left _ ?_)
  calc ∑ x ∈ S, apexPairs S x
      ≤ ∑ x ∈ S, (#((S ×ˢ S).filter fun m =>
          prodDist x m.1 = prodDist x m.2 ∧ prodDist m.1 m.2 ≠ 0) + #S) :=
        sum_le_sum fun x _ => apexPairs_le S x
    _ = prodTriangles S + #S * #S := by
        rw [sum_add_distrib, prodTriangles_eq_sum, sum_const, smul_eq_mul]

end Comparisons

/-- **The comparison count of test 3** (Section 15.2): from the theorem of Murphy, Petridis, Pham,
Rudnev and Stevens with a constant `C ≥ 0`, a set `S ⊆ k²` of size `< p^{4/3}`, `p` the
characteristic, `2 ≠ 0`, has at most `(C + 1)|S|^{10/3}` comparisons of equal nonzero product
distance. -/
theorem prodComparisons_le_of_mpprs {C : ℝ} (hC : 0 ≤ C) (hM : MPPRSBound C) {k : Type} [Field k]
    [DecidableEq k] (h2 : (2 : k) ≠ 0) (S : Finset (k × k))
    (hS : (#S : ℝ) < (ringChar k : ℝ) ^ (4 / 3 : ℝ)) :
    (prodComparisons S : ℝ) ≤ (C + 1) * (#S : ℝ) ^ (10 / 3 : ℝ) := by
  have h1 : (prodComparisons S : ℝ) ≤ #S * (prodTriangles S + #S * #S) := by
    exact_mod_cast prodComparisons_le S
  have h3 := prodTriangles_le hM h2 S hS
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · have hS0 : S = ∅ := card_eq_zero.1 h0
    have hc : prodComparisons S = 0 := by
      rw [hS0]
      rfl
    rw [hc, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hx : (1 : ℝ) ≤ #S := by exact_mod_cast hpos
    have hx0 : (0 : ℝ) < #S := by linarith
    have e1 : (#S : ℝ) * (#S : ℝ) ^ (7 / 3 : ℝ) = (#S : ℝ) ^ (10 / 3 : ℝ) := by
      rw [show (10 / 3 : ℝ) = 1 + 7 / 3 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    have e2 : (#S : ℝ) * (#S * #S) ≤ (#S : ℝ) ^ (10 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx (show (3 : ℝ) ≤ 10 / 3 by norm_num)
      calc (#S : ℝ) * (#S * #S) = (#S : ℝ) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ ≤ (#S : ℝ) ^ (10 / 3 : ℝ) := h
    calc (prodComparisons S : ℝ) ≤ #S * (prodTriangles S + #S * #S) := h1
      _ = #S * prodTriangles S + #S * (#S * #S) := by ring
      _ ≤ #S * (C * (#S : ℝ) ^ (7 / 3 : ℝ)) + (#S : ℝ) ^ (10 / 3 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hx0.le) e2
      _ = (C + 1) * (#S : ℝ) ^ (10 / 3 : ℝ) := by
          rw [show (#S : ℝ) * (C * (#S : ℝ) ^ (7 / 3 : ℝ)) = C * ((#S : ℝ) * (#S : ℝ) ^ (7 / 3 : ℝ))
            by ring, e1]
          ring

section Maps

variable {F : Type*} [Field F] [DecidableEq F]

/-- The diagonal affine map `(x₁, x₂) ↦ (μ₁x₁ + τ₁, μ₂x₂ + τ₂)` of `ρ = ((μ₁, τ₁), (μ₂, τ₂))`. -/
def diagMap (ρ : (F × F) × (F × F)) (x : F × F) : F × F :=
  (ρ.1.1 * x.1 + ρ.1.2, ρ.2.1 * x.2 + ρ.2.2)

omit [DecidableEq F] in
/-- **Reciprocal slopes preserve the form `XY` on differences.** -/
theorem prodDist_diagMap {ρ : (F × F) × (F × F)} (hρ : ρ.1.1 * ρ.2.1 = 1) (x y : F × F) :
    prodDist (diagMap ρ x) (diagMap ρ y) = prodDist x y := by
  unfold prodDist diagMap
  linear_combination (x.1 - y.1) * (x.2 - y.2) * hρ

/-- A diagonal map with nonzero slopes is injective, so it sends a subset of `D` into `E` in at
most `|E|` points. -/
theorem card_filter_diagMap_le {ρ : (F × F) × (F × F)} (hρ : ρ.1.1 * ρ.2.1 = 1)
    (D E : Finset (F × F)) : #(D.filter fun x => diagMap ρ x ∈ E) ≤ #E := by
  have h1 : ρ.1.1 ≠ 0 := left_ne_zero_of_mul_eq_one hρ
  have h2 : ρ.2.1 ≠ 0 := right_ne_zero_of_mul_eq_one hρ
  refine card_le_card_of_injOn (diagMap ρ) ?_ ?_
  · intro x hx
    exact (mem_filter.1 hx).2
  · intro x _ y _ h
    simp only [diagMap, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ h1 (add_right_cancel h.1))
      (mul_left_cancel₀ h2 (add_right_cancel h.2))

/-- The ordered pairs of points of `D` that `ρ` sends into `E` and that are at nonzero product
distance. -/
def goodPairs (D E : Finset (F × F)) (ρ : (F × F) × (F × F)) : Finset ((F × F) × (F × F)) :=
  ((D.filter fun x => diagMap ρ x ∈ E) ×ˢ (D.filter fun x => diagMap ρ x ∈ E)).filter
    fun m => prodDist m.1 m.2 ≠ 0

omit [DecidableEq F] in
/-- Two values of an affine map at distinct points determine it. -/
theorem eq_of_affine_two {μ τ μ' τ' x y : F} (hxy : x ≠ y) (h1 : μ * x + τ = μ' * x + τ')
    (h2 : μ * y + τ = μ' * y + τ') : μ = μ' ∧ τ = τ' := by
  have h : (μ - μ') * (x - y) = 0 := by linear_combination h1 - h2
  have hμ : μ = μ' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hxy))
  refine ⟨hμ, ?_⟩
  rw [hμ] at h1
  exact add_left_cancel h1

/-- **An ordered pair of nonzero distance and its image determine the map**: diagonal maps with
reciprocal slopes, each with at least `m` good pairs from `D` into `E`, number at most
`prodComparisons (D ∪ E)/m`. -/
theorem card_mul_le_prodComparisons {D E : Finset (F × F)} {R : Finset ((F × F) × (F × F))}
    (hR : ∀ ρ ∈ R, ρ.1.1 * ρ.2.1 = 1) {m : ℝ} (hm : ∀ ρ ∈ R, m ≤ #(goodPairs D E ρ)) :
    (#R : ℝ) * m ≤ prodComparisons (D ∪ E) := by
  have h1 : (#R : ℝ) * m ≤ ∑ ρ ∈ R, (#(goodPairs D E ρ) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hm
  have h2 : ∑ ρ ∈ R, #(goodPairs D E ρ) ≤ prodComparisons (D ∪ E) := by
    rw [← card_sigma]
    unfold prodComparisons
    refine card_le_card_of_injOn
      (fun x => ((x.2.1, x.2.2), (diagMap x.1 x.2.1, diagMap x.1 x.2.2))) ?_ ?_
    · intro x hx
      obtain ⟨hρ, hx2⟩ := mem_sigma.1 hx
      obtain ⟨hx3, hx4⟩ := mem_filter.1 hx2
      obtain ⟨hv, hw⟩ := mem_product.1 hx3
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨mem_union_left _ hv1,
        mem_union_left _ hw1⟩, mem_product.2 ⟨mem_union_right _ hv2, mem_union_right _ hw2⟩⟩, ?_⟩
      exact ⟨(prodDist_diagMap (hR _ hρ) _ _).symm, hx4⟩
    · rintro ⟨ρ, v, w⟩ hx ⟨ρ', v', w'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h3, h4⟩ := h
      have hne : prodDist v w ≠ 0 := (mem_filter.1 (mem_sigma.1 hx).2).2
      have hv1 : v.1 ≠ w.1 := fun e => hne (by unfold prodDist; rw [e, sub_self, zero_mul])
      have hv2 : v.2 ≠ w.2 := fun e => hne (by unfold prodDist; rw [e, sub_self, mul_zero])
      simp only [diagMap, Prod.mk.injEq] at h3 h4
      obtain ⟨a1, b1⟩ := eq_of_affine_two hv1 h3.1 h4.1
      obtain ⟨a2, b2⟩ := eq_of_affine_two hv2 h3.2 h4.2
      have hρ : ρ = ρ' := Prod.ext (Prod.ext a1 b1) (Prod.ext a2 b2)
      subst hρ
      rfl
  calc (#R : ℝ) * m ≤ ∑ ρ ∈ R, (#(goodPairs D E ρ) : ℝ) := h1
    _ ≤ prodComparisons (D ∪ E) := by exact_mod_cast h2

/-- **The pairs of nonzero distance**: in a set `T` whose coordinate values repeat at most `M`
times each, the ordered pairs of nonzero product distance number at least `|T|² − 2M|T|`. -/
theorem sq_card_le_goodPairs {T : Finset (F × F)} {M : ℝ}
    (h1 : ∀ x : F, (#(T.filter fun v => v.1 = x) : ℝ) ≤ M)
    (h2 : ∀ y : F, (#(T.filter fun v => v.2 = y) : ℝ) ≤ M) :
    (#T : ℝ) ^ 2 ≤ #((T ×ˢ T).filter fun m => prodDist m.1 m.2 ≠ 0) + 2 * M * #T := by
  have hsub : T ×ˢ T ⊆ ((T ×ˢ T).filter fun m => prodDist m.1 m.2 ≠ 0) ∪
      (((T ×ˢ T).filter fun m => m.1.1 = m.2.1) ∪ (T ×ˢ T).filter fun m => m.1.2 = m.2.2) := by
    intro m hm
    by_cases h : prodDist m.1 m.2 = 0
    · unfold prodDist at h
      rcases mul_eq_zero.1 h with e | e
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hm, sub_eq_zero.1 e⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hm, sub_eq_zero.1 e⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨hm, h⟩)
  have hfib : ∀ (f : F × F → F), (∀ x : F, (#(T.filter fun v => f v = x) : ℝ) ≤ M) →
      (#((T ×ˢ T).filter fun m => f m.1 = f m.2) : ℝ) ≤ M * #T := by
    intro f hf
    have hc := card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := (T ×ˢ T).filter fun m => f m.1 = f m.2) (t := T)
      (fun m hm => (mem_product.1 (mem_filter.1 hm).1).1)
    have hle : ∀ v ∈ T, (#(((T ×ˢ T).filter fun m => f m.1 = f m.2).filter
        fun m => m.1 = v) : ℝ) ≤ M := by
      intro v _
      refine le_trans ?_ (hf (f v))
      refine Nat.cast_le.2 (card_le_card_of_injOn Prod.snd ?_ ?_)
      · intro m hm
        obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
        obtain ⟨hm3, hm4⟩ := mem_filter.1 hm1
        refine mem_filter.2 ⟨(mem_product.1 hm3).2, ?_⟩
        rw [← hm4, hm2]
      · intro m hm m' hm' h
        exact Prod.ext ((mem_filter.1 hm).2.trans (mem_filter.1 hm').2.symm) h
    calc (#((T ×ˢ T).filter fun m => f m.1 = f m.2) : ℝ)
        = ∑ v ∈ T, (#(((T ×ˢ T).filter fun m => f m.1 = f m.2).filter
            fun m => m.1 = v) : ℝ) := by
          rw [hc]
          push_cast
          rfl
      _ ≤ ∑ v ∈ T, M := sum_le_sum hle
      _ = M * #T := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hA := hfib (fun v => v.1) h1
  have hB := hfib (fun v => v.2) h2
  have hc : (#T : ℝ) ^ 2 ≤ #((T ×ˢ T).filter fun m => prodDist m.1 m.2 ≠ 0) +
      (#((T ×ˢ T).filter fun m => m.1.1 = m.2.1) + #((T ×ˢ T).filter fun m => m.1.2 = m.2.2)) := by
    have h := (card_le_card hsub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl (card_union_le _ _)))
    rw [card_product] at h
    rw [sq]
    exact_mod_cast h
  calc (#T : ℝ) ^ 2 ≤ #((T ×ˢ T).filter fun m => prodDist m.1 m.2 ≠ 0) +
      (#((T ×ˢ T).filter fun m => m.1.1 = m.2.1) + #((T ×ˢ T).filter fun m => m.1.2 = m.2.2)) := hc
    _ ≤ #((T ×ˢ T).filter fun m => prodDist m.1 m.2 ≠ 0) + (M * #T + M * #T) :=
        add_le_add le_rfl (add_le_add hA hB)
    _ = #((T ×ˢ T).filter fun m => prodDist m.1 m.2 ≠ 0) + 2 * M * #T := by ring

end Maps

end ArithmeticRigidity.AssertionB

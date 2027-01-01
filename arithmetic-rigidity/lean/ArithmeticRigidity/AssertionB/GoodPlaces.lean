/-
Section 17.1 of Price's manuscript (Hexagon 2612.03581v1), first half, part 2: the good places,
from the joint test (12.1).

"Choose `0 < η < ϵ/4` so small that `2ηb₂ < 1/2000`, and write `α = S^{−η}`. If a coordinate at
a prime has a ball with mass in `[α, 1 − α]`, take its members against its complement. We may
retain at least a quarter of each side to meet the second-coordinate condition just used. Indeed
take a smallest ball in the second coordinate containing at least a quarter of the first side. If
at least a quarter of the second side is outside, keep these and the inside of the first side.
Otherwise if at least a quarter of the first side is outside, use these and the inside of the
second. In the remaining case more than three quarters of both sides are inside, each child having
less than a quarter of the first side. Accumulate children until at least a quarter of the first
side is reached, still less than half. The complementary children also have at least a quarter.
Give the group with more second-side points to that side and the other group to the first.
Each such prime thus supplies a rectangle of area `≥ α²/16`. If there are `M ≥ S^{3η}` such
primes, the mean number of their rectangles containing a uniform point pair is at least
`Mα²/16 → ∞`. Count `b₂`-subsets of these memberships and use convexity of the linearly
interpolated binomial coefficient. Some `b₂` distinct rectangles then have common area
`≫_{b₂} α^{2b₂}`. Their intersection is a rectangle contradicting the preceding proof. This proves
the exception bound. For each good prime take in each coordinate a smallest ball of mass at least
`α`. It has mass `> 1 − α` and each child has mass `< α`. Normalize these balls to the valuation
ring. In particular the outliers at any good prime have mass `≤ 2α`." (Section 17.1)

Here `S = L = log(2n)` and a mass is a number of points divided by `n = |P|`. The balls of `P` in
the coordinate `c` at `𝔭` are the sets `ballC` of the points `w` with `v(σ_c w − σ_c x) ≤
v(σ_c y − σ_c x)`, for `x, y ∈ P`; the threshold is `m = ⌈αn⌉`, and a coordinate is good
(`GoodAt`) when no ball has at least `m` points inside and `m` outside. At a bad coordinate the
quarter argument gives a rectangle of area `≥ α²n²/16` (`exists_rect_of_bad`) which is a ball
rectangle of `BallRectangles.lean` at that place. Instead of the convexity of the interpolated
binomial coefficient we choose the `b₂` rectangles one at a time among the pairs that lie in many
of them (`exists_common_greedy`); this gives the common area `(α²/32)(α²/64)^{b₂}n²`
(`exists_common_rect`). The proof of the exception bound is `card_badPlaces_le`, the
normalization at a good coordinate is `exists_norm_of_good`, and `goodPlaces_of_jointTest`
assembles them.

* `ballC`, `GoodAt`: the balls and the good coordinates.
* `ordC_le_max`, `ordC_cross`: the ultrametric inequality.
* `exists_min_ball`: a smallest ball holding a given share of a set; its children hold less.
* `exists_children_half`, `exists_quarter`: the quarter argument.
* `exists_rect_of_bad`: the rectangle at a bad coordinate.
* `exists_common_greedy`, `exists_common_rect`: `b₂` rectangles with a large common part.
* `exists_norm_of_good`: the normalization at a good coordinate.
* `card_badPlaces_le`: **the exception bound**, at most `L^{3η}` bad places.
* `goodPlaces_eventually`: the numerics in `L`.
* `goodPlaces_of_jointTest`: **`GoodPlaces` from the joint test (12.1)**; with it
  `goodStart_of_jointTest` and `smallDifferenceSets_of_jointTest`.
-/
import ArithmeticRigidity.AssertionB.BallRectangles

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Balls

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)

/-- The ball of `P` around `x` through `y` in the coordinate `c` at `𝔭`: the points `w` with
`v(σ_c w − σ_c x) ≤ v(σ_c y − σ_c x)`. -/
noncomputable def ballC (P : Finset K) (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y : K) :
    Finset K :=
  P.filter fun w => ordC hK 𝔭 c w x ≤ ordC hK 𝔭 c y x

/-- The coordinate `c` at `𝔭` is **good** at the threshold `m` when no ball of `P` has at least
`m` points inside and at least `m` points outside. -/
def GoodAt (P : Finset K) (m : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, m ≤ #(ballC hK P 𝔭 c x y) → #P < #(ballC hK P 𝔭 c x y) + m

variable {hK}

theorem ordC_self (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x : K) : ordC hK 𝔭 c x x = 0 := by
  simp [ordC]

theorem eq_of_ordC_eq_zero {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y : K}
    (h : ordC hK 𝔭 c x y = 0) : x = y := by
  unfold ordC at h
  rw [Valuation.zero_iff, sub_eq_zero] at h
  exact (coordHom hK c).injective h

/-- The ultrametric inequality. -/
theorem ordC_le_max (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) (x y w : K) :
    ordC hK 𝔭 c x w ≤ max (ordC hK 𝔭 c x y) (ordC hK 𝔭 c y w) := by
  unfold ordC
  have h : coordHom hK c x - coordHom hK c w =
      (coordHom hK c x - coordHom hK c y) + (coordHom hK c y - coordHom hK c w) := by ring
  rw [h]
  exact Valuation.map_add _ _ _

theorem ordC_lt_of_lt {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y w : K} {r : ℤᵐ⁰}
    (h₁ : ordC hK 𝔭 c x y < r) (h₂ : ordC hK 𝔭 c y w < r) : ordC hK 𝔭 c x w < r :=
  lt_of_le_of_lt (ordC_le_max 𝔭 c x y w) (max_lt h₁ h₂)

theorem ordC_le_of_le {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y w : K} {r : ℤᵐ⁰}
    (h₁ : ordC hK 𝔭 c x y ≤ r) (h₂ : ordC hK 𝔭 c y w ≤ r) : ordC hK 𝔭 c x w ≤ r :=
  le_trans (ordC_le_max 𝔭 c x y w) (max_le h₁ h₂)

/-- A point inside a ball around `u` and a point outside it: the order of their difference is the
order of the outside point from `u`. -/
theorem ordC_cross {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {x y u : K} {r : ℤᵐ⁰}
    (hx : ordC hK 𝔭 c x u ≤ r) (hy : ¬ ordC hK 𝔭 c y u ≤ r) :
    ordC hK 𝔭 c x y = ordC hK 𝔭 c y u := by
  have hlt : ordC hK 𝔭 c x u < ordC hK 𝔭 c y u := lt_of_le_of_lt hx (not_le.1 hy)
  rw [ordC_comm 𝔭 c x y]
  unfold ordC at hlt ⊢
  have h : coordHom hK c y - coordHom hK c x =
      (coordHom hK c y - coordHom hK c u) - (coordHom hK c x - coordHom hK c u) := by ring
  rw [h]
  exact Valuation.map_sub_eq_of_lt_left _ hlt

/-- **A smallest heavy ball**: among the balls of `X` (around a point of `X`, through a point of
`X`) whose number of points `k` has `t ≤ sk`, one of least radius `r`; around every point of `X`
the points at order `< r` number `k` with `sk < t`. -/
theorem exists_min_ball (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) {X : Finset K} {s t : ℕ}
    (ht : 1 ≤ t) (htX : t ≤ s * #X) :
    ∃ u ∈ X, ∃ y ∈ X, t ≤ s * #(X.filter fun v => ordC hK 𝔭 c v u ≤ ordC hK 𝔭 c y u) ∧
      ∀ w ∈ X, s * #(X.filter fun v => ordC hK 𝔭 c v w < ordC hK 𝔭 c y u) < t := by
  have hX : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, mul_zero] at htX
      omega
    · exact h
  obtain ⟨Cand, hCand⟩ : ∃ Cand : Finset (K × K), Cand = (X ×ˢ X).filter fun p =>
      t ≤ s * #(X.filter fun v => ordC hK 𝔭 c v p.1 ≤ ordC hK 𝔭 c p.2 p.1) := ⟨_, rfl⟩
  have hne : Cand.Nonempty := by
    obtain ⟨u, hu⟩ := hX
    obtain ⟨y, hy, hymax⟩ := exists_max_image X (fun v => ordC hK 𝔭 c v u) ⟨u, hu⟩
    refine ⟨(u, y), ?_⟩
    rw [hCand]
    refine mem_filter.2 ⟨mem_product.2 ⟨hu, hy⟩, ?_⟩
    show t ≤ s * #(X.filter fun v => ordC hK 𝔭 c v u ≤ ordC hK 𝔭 c y u)
    rw [filter_true_of_mem fun v hv => hymax v hv]
    exact htX
  obtain ⟨p, hp, hpmin⟩ := exists_min_image Cand (fun p => ordC hK 𝔭 c p.2 p.1) hne
  rw [hCand, mem_filter, mem_product] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  refine ⟨p.1, hp1, p.2, hp2, hp3, fun w hw => ?_⟩
  by_contra hcon
  replace hcon := not_lt.1 hcon
  obtain ⟨Sw, hSw⟩ : ∃ Sw : Finset K,
      Sw = X.filter fun v => ordC hK 𝔭 c v w < ordC hK 𝔭 c p.2 p.1 := ⟨_, rfl⟩
  rw [← hSw] at hcon
  have hSne : Sw.Nonempty := by
    rcases Sw.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, mul_zero] at hcon
      omega
    · exact h
  obtain ⟨y', hy', hy'max⟩ := exists_max_image Sw (fun v => ordC hK 𝔭 c v w) hSne
  have hy'' : y' ∈ X ∧ ordC hK 𝔭 c y' w < ordC hK 𝔭 c p.2 p.1 := by
    rw [hSw] at hy'
    exact mem_filter.1 hy'
  have hmem : (w, y') ∈ Cand := by
    rw [hCand]
    refine mem_filter.2 ⟨mem_product.2 ⟨hw, hy''.1⟩, ?_⟩
    show t ≤ s * #(X.filter fun v => ordC hK 𝔭 c v w ≤ ordC hK 𝔭 c y' w)
    refine le_trans hcon (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro v hv
    have hv' := hv
    rw [hSw] at hv'
    exact mem_filter.2 ⟨(mem_filter.1 hv').1, hy'max v hv⟩
  have h1 : ordC hK 𝔭 c p.2 p.1 ≤ ordC hK 𝔭 c y' w := hpmin (w, y') hmem
  exact lt_irrefl _ (lt_of_le_of_lt h1 hy''.2)

/-- **Accumulating children** (Section 17.1): if every child (the points of `X` at order `< r`
from a point of `X`) has less than a quarter of `X`, and the children of the points of `W ⊆ X`
together have at least a quarter, then for some `W′ ⊆ W` the children of the points of `W′` have
at least a quarter of `X` and less than half. -/
theorem exists_children_half (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) {X : Finset K}
    (hX : 0 < #X) {r : ℤᵐ⁰}
    (hchild : ∀ w ∈ X, 4 * #(X.filter fun v => ordC hK 𝔭 c v w < r) < #X) (W : Finset K) :
    W ⊆ X → #X ≤ 4 * #(X.filter fun v => ∃ w ∈ W, ordC hK 𝔭 c v w < r) →
      ∃ W' ⊆ W, #X ≤ 4 * #(X.filter fun v => ∃ w ∈ W', ordC hK 𝔭 c v w < r) ∧
        4 * #(X.filter fun v => ∃ w ∈ W', ordC hK 𝔭 c v w < r) < 2 * #X := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    intro _ h
    have h0 : (X.filter fun v => ∃ w ∈ (∅ : Finset K), ordC hK 𝔭 c v w < r) = ∅ :=
      filter_false_of_mem fun v _ ⟨w, hw, _⟩ => notMem_empty w hw
    rw [h0, card_empty, mul_zero] at h
    omega
  | insert a s ha ih =>
    intro hsub h
    have hs : s ⊆ X := (subset_insert a s).trans hsub
    have haX : a ∈ X := hsub (mem_insert_self a s)
    by_cases hq : #X ≤ 4 * #(X.filter fun v => ∃ w ∈ s, ordC hK 𝔭 c v w < r)
    · obtain ⟨W', hW', h1, h2⟩ := ih hs hq
      exact ⟨W', hW'.trans (subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, subset_refl _, h, ?_⟩
      have hle : #(X.filter fun v => ∃ w ∈ insert a s, ordC hK 𝔭 c v w < r) ≤
          #(X.filter fun v => ∃ w ∈ s, ordC hK 𝔭 c v w < r) +
            #(X.filter fun v => ordC hK 𝔭 c v a < r) := by
        refine le_trans (card_le_card ?_) (card_union_le _ _)
        intro v hv
        obtain ⟨hvX, w, hw, hvw⟩ := mem_filter.1 hv
        rcases mem_insert.1 hw with rfl | hws
        · exact mem_union_right _ (mem_filter.2 ⟨hvX, hvw⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hvX, w, hws, hvw⟩)
      have := hchild a haX
      omega

/-- The cross order between two parts of a closed ball of radius `r` cut along children is `r`. -/
theorem ordC_eq_of_children {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {W : Finset K}
    {x y u : K} {r : ℤᵐ⁰} (hx : ordC hK 𝔭 c x u ≤ r) (hy : ordC hK 𝔭 c y u ≤ r)
    (hxW : ∃ w ∈ W, ordC hK 𝔭 c x w < r) (hyW : ¬ ∃ w ∈ W, ordC hK 𝔭 c y w < r) :
    ordC hK 𝔭 c x y = r := by
  refine le_antisymm (ordC_le_of_le hx (by rw [ordC_comm]; exact hy)) (not_lt.1 fun hlt => ?_)
  obtain ⟨w, hw, hxw⟩ := hxW
  exact hyW ⟨w, hw, ordC_lt_of_lt (by rw [ordC_comm]; exact hlt) hxw⟩

/-- **The quarter argument** (Section 17.1): for `|X| ≥ 2` and any `Y`, a rectangle `X′ × Y′`
with `X′ ⊆ X`, `Y′ ⊆ Y` holding at least a quarter of each, on which in the coordinate `c` at `𝔭`
the order of a cross-difference depends on one of its two points alone. It starts from a smallest
ball holding at least a quarter of `X`. -/
theorem exists_quarter (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2) {X : Finset K} (Y : Finset K)
    (hX : 2 ≤ #X) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #X ≤ 4 * #X' ∧ #Y ≤ 4 * #Y' ∧
      (RowFun hK 𝔭 c X' Y' ∨ ColFun hK 𝔭 c X' Y') := by
  classical
  obtain ⟨u, hu, y, hy, hquarter, hchild⟩ :=
    exists_min_ball (hK := hK) 𝔭 c (X := X) (s := 4) (t := #X) (by omega) (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℤᵐ⁰, r = ordC hK 𝔭 c y u := ⟨_, rfl⟩
  rw [← hr] at hquarter hchild
  obtain ⟨Xin, hXin⟩ : ∃ S : Finset K, S = X.filter fun v => ordC hK 𝔭 c v u ≤ r := ⟨_, rfl⟩
  obtain ⟨Xout, hXout⟩ : ∃ S : Finset K, S = X.filter fun v => ¬ ordC hK 𝔭 c v u ≤ r :=
    ⟨_, rfl⟩
  obtain ⟨Yin, hYin⟩ : ∃ S : Finset K, S = Y.filter fun v => ordC hK 𝔭 c v u ≤ r := ⟨_, rfl⟩
  obtain ⟨Yout, hYout⟩ : ∃ S : Finset K, S = Y.filter fun v => ¬ ordC hK 𝔭 c v u ≤ r :=
    ⟨_, rfl⟩
  rw [← hXin] at hquarter
  have hXsum : #Xin + #Xout = #X := by
    rw [hXin, hXout]
    exact card_filter_add_card_filter_not _
  have hYsum : #Yin + #Yout = #Y := by
    rw [hYin, hYout]
    exact card_filter_add_card_filter_not _
  have mXin : ∀ v, v ∈ Xin ↔ v ∈ X ∧ ordC hK 𝔭 c v u ≤ r := fun v => by rw [hXin, mem_filter]
  have mXout : ∀ v, v ∈ Xout ↔ v ∈ X ∧ ¬ ordC hK 𝔭 c v u ≤ r := fun v => by
    rw [hXout, mem_filter]
  have mYin : ∀ v, v ∈ Yin ↔ v ∈ Y ∧ ordC hK 𝔭 c v u ≤ r := fun v => by rw [hYin, mem_filter]
  have mYout : ∀ v, v ∈ Yout ↔ v ∈ Y ∧ ¬ ordC hK 𝔭 c v u ≤ r := fun v => by
    rw [hYout, mem_filter]
  have sXin : Xin ⊆ X := fun v hv => ((mXin v).1 hv).1
  have sXout : Xout ⊆ X := fun v hv => ((mXout v).1 hv).1
  have sYin : Yin ⊆ Y := fun v hv => ((mYin v).1 hv).1
  have sYout : Yout ⊆ Y := fun v hv => ((mYout v).1 hv).1
  -- a quarter of the second side outside the ball
  by_cases h1 : #Y ≤ 4 * #Yout
  · refine ⟨Xin, sXin, Yout, sYout, hquarter, h1, Or.inr ?_⟩
    intro x hx x' hx' v hv
    rw [ordC_cross ((mXin x).1 hx).2 ((mYout v).1 hv).2,
      ordC_cross ((mXin x').1 hx').2 ((mYout v).1 hv).2]
  -- a quarter of the first side outside the ball
  by_cases h2 : #X ≤ 4 * #Xout
  · refine ⟨Xout, sXout, Yin, sYin, h2, by omega, Or.inl ?_⟩
    intro x hx v hv v' hv'
    rw [ordC_comm 𝔭 c x v, ordC_cross ((mYin v).1 hv).2 ((mXout x).1 hx).2,
      ordC_comm 𝔭 c x v', ordC_cross ((mYin v').1 hv').2 ((mXout x).1 hx).2]
  -- more than three quarters of both sides inside: split the ball along children
  have hr0 : r ≠ 0 := by
    intro hr0
    have hsub : Xin ⊆ {u} := by
      intro v hv
      have hv' : ordC hK 𝔭 c v u ≤ 0 := hr0 ▸ ((mXin v).1 hv).2
      rw [mem_singleton]
      exact eq_of_ordC_eq_zero (le_antisymm hv' zero_le)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hbig : #X ≤ 4 * #(X.filter fun v => ∃ w ∈ Xin, ordC hK 𝔭 c v w < r) := by
    refine le_trans hquarter (Nat.mul_le_mul_left _ (card_le_card fun v hv => ?_))
    refine mem_filter.2 ⟨sXin hv, v, hv, ?_⟩
    rw [ordC_self]
    exact WithZero.pos_iff_ne_zero.2 hr0
  obtain ⟨W, hWXin, hlo, hhi⟩ := exists_children_half 𝔭 c (by omega) hchild Xin sXin hbig
  have hUin : ∀ v, (∃ w ∈ W, ordC hK 𝔭 c v w < r) → ordC hK 𝔭 c v u ≤ r := by
    rintro v ⟨w, hw, hvw⟩
    exact ordC_le_of_le hvw.le ((mXin w).1 (hWXin hw)).2
  obtain ⟨X₁, hX₁⟩ : ∃ S : Finset K, S = X.filter fun v => ∃ w ∈ W, ordC hK 𝔭 c v w < r :=
    ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ S : Finset K, S = Xin.filter fun v => ¬ ∃ w ∈ W, ordC hK 𝔭 c v w < r :=
    ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ S : Finset K, S = Yin.filter fun v => ∃ w ∈ W, ordC hK 𝔭 c v w < r :=
    ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ S : Finset K, S = Yin.filter fun v => ¬ ∃ w ∈ W, ordC hK 𝔭 c v w < r :=
    ⟨_, rfl⟩
  rw [← hX₁] at hlo hhi
  have hX₂c : #X ≤ 4 * #X₂ := by
    have e1 : #(Xin.filter fun v => ∃ w ∈ W, ordC hK 𝔭 c v w < r) + #X₂ = #Xin := by
      rw [hX₂]
      exact card_filter_add_card_filter_not _
    have e2 : #(Xin.filter fun v => ∃ w ∈ W, ordC hK 𝔭 c v w < r) ≤ #X₁ := by
      rw [hX₁]
      exact card_le_card fun v hv => mem_filter.2 ⟨sXin (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩
    omega
  have hYs : #Y₁ + #Y₂ = #Yin := by
    rw [hY₁, hY₂]
    exact card_filter_add_card_filter_not _
  have sX₁ : X₁ ⊆ X := by
    rw [hX₁]
    exact filter_subset _ _
  have sX₂ : X₂ ⊆ X := by
    rw [hX₂]
    exact (filter_subset _ _).trans sXin
  have sY₁ : Y₁ ⊆ Y := by
    rw [hY₁]
    exact (filter_subset _ _).trans sYin
  have sY₂ : Y₂ ⊆ Y := by
    rw [hY₂]
    exact (filter_subset _ _).trans sYin
  by_cases h3 : #Y ≤ 4 * #Y₂
  · refine ⟨X₁, sX₁, Y₂, sY₂, hlo, h3, Or.inl ?_⟩
    have hcr : ∀ x ∈ X₁, ∀ v ∈ Y₂, ordC hK 𝔭 c x v = r := by
      intro x hx v hv
      rw [hX₁, mem_filter] at hx
      rw [hY₂, mem_filter] at hv
      exact ordC_eq_of_children (hUin x hx.2) ((mYin v).1 hv.1).2 hx.2 hv.2
    intro x hx v hv v' hv'
    rw [hcr x hx v hv, hcr x hx v' hv']
  · refine ⟨X₂, sX₂, Y₁, sY₁, hX₂c, by omega, Or.inl ?_⟩
    have hcr : ∀ x ∈ X₂, ∀ v ∈ Y₁, ordC hK 𝔭 c x v = r := by
      intro x hx v hv
      rw [hX₂, mem_filter] at hx
      rw [hY₁, mem_filter] at hv
      rw [ordC_comm]
      exact ordC_eq_of_children ((mYin v).1 hv.1).2 ((mXin x).1 hx.1).2 hv.2 hx.2
    intro x hx v hv v' hv'
    rw [hcr x hx v hv, hcr x hx v' hv']

/-- **The rectangle at a bad coordinate** (Section 17.1): if a ball of `P` in the coordinate `c`
at `𝔭` has at least `m ≥ 2` points inside and at least `m` outside, then `P` contains a ball
rectangle `X × Y` at `𝔭` with designated coordinate `c` and `m² ≤ 16|X||Y|`: the inside against
the outside, with a quarter of each side kept for the other coordinate. -/
theorem exists_rect_of_bad {P : Finset K} {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {m : ℕ}
    (hm : 2 ≤ m) {x y : K} (hlo : m ≤ #(ballC hK P 𝔭 c x y))
    (hhi : #(ballC hK P 𝔭 c x y) + m ≤ #P) :
    ∃ X ⊆ P, ∃ Y ⊆ P, BallRect hK {𝔭} (fun _ => c) X Y ∧ m ^ 2 ≤ 16 * (#X * #Y) := by
  classical
  obtain ⟨Y₀, hY₀⟩ : ∃ S : Finset K,
      S = P.filter fun w => ¬ ordC hK 𝔭 c w x ≤ ordC hK 𝔭 c y x := ⟨_, rfl⟩
  have hsum : #(ballC hK P 𝔭 c x y) + #Y₀ = #P := by
    rw [hY₀]
    exact card_filter_add_card_filter_not _
  have hXin : ∀ w ∈ ballC hK P 𝔭 c x y, ordC hK 𝔭 c w x ≤ ordC hK 𝔭 c y x :=
    fun w hw => (mem_filter.1 hw).2
  have hYout : ∀ w ∈ Y₀, ¬ ordC hK 𝔭 c w x ≤ ordC hK 𝔭 c y x := fun w hw => by
    rw [hY₀] at hw
    exact (mem_filter.1 hw).2
  have hX₀P : ballC hK P 𝔭 c x y ⊆ P := filter_subset _ _
  have hY₀P : Y₀ ⊆ P := by
    rw [hY₀]
    exact filter_subset _ _
  obtain ⟨X, hXX₀, Y, hYY₀, hXq, hYq, hfun⟩ :=
    exists_quarter (hK := hK) 𝔭 (1 - c) Y₀ (by omega : 2 ≤ #(ballC hK P 𝔭 c x y))
  have key : ∀ c c' : Fin 2, c' ≠ c → c' = 1 - c := by decide
  refine ⟨X, hXX₀.trans hX₀P, Y, hYY₀.trans hY₀P, ?_, ?_⟩
  · intro 𝔭' h𝔭'
    rw [mem_singleton] at h𝔭'
    rw [h𝔭']
    refine ⟨?_, fun c' => ?_⟩
    · show Tight hK 𝔭 c X Y
      intro w hw w' hw' v hv
      have h1 : ordC hK 𝔭 c w w' ≤ ordC hK 𝔭 c y x :=
        ordC_le_of_le (hXin w (hXX₀ hw)) (by rw [ordC_comm]; exact hXin w' (hXX₀ hw'))
      rw [ordC_cross (hXin w (hXX₀ hw)) (hYout v (hYY₀ hv))]
      exact lt_of_le_of_lt h1 (not_le.1 (hYout v (hYY₀ hv)))
    · by_cases hc : c' = c
      · rw [hc]
        right
        intro w hw w' hw' v hv
        rw [ordC_cross (hXin w (hXX₀ hw)) (hYout v (hYY₀ hv)),
          ordC_cross (hXin w' (hXX₀ hw')) (hYout v (hYY₀ hv))]
      · rw [key c c' hc]
        exact hfun
  · calc m ^ 2 = m * m := sq m
      _ ≤ #(ballC hK P 𝔭 c x y) * #Y₀ := Nat.mul_le_mul hlo (by omega)
      _ ≤ (4 * #X) * (4 * #Y) := Nat.mul_le_mul hXq hYq
      _ = 16 * (#X * #Y) := by ring

/-- **The normalization at a good coordinate** (Section 17.1): if the coordinate `c` at `𝔭` is
good at the threshold `m ≥ 2`, the smallest ball with at least `m` points has more than `|P| − m`;
normalized to it (`a = σ_c y − σ_c u`, `z = σ_c u`), fewer than `m` points are not integral and
every first residue class has fewer than `m` points. -/
theorem exists_norm_of_good {P : Finset K} {𝔭 : HeightOneSpectrum (𝓞 K)} {c : Fin 2} {m : ℕ}
    (hm : 2 ≤ m) (hmP : m ≤ #P) (hgood : GoodAt hK P m 𝔭 c) :
    ∃ az : K × K, az.1 ≠ 0 ∧
      #(P.filter fun x => ¬ 𝔭.valuation K (coordHom hK c x - az.2) ≤ 𝔭.valuation K az.1) < m ∧
      ∀ x ∈ P, #(P.filter fun y =>
        𝔭.valuation K (coordHom hK c y - coordHom hK c x) < 𝔭.valuation K az.1) < m := by
  obtain ⟨u, hu, y, hy, hball, hchild⟩ :=
    exists_min_ball (hK := hK) 𝔭 c (X := P) (s := 1) (t := m) (by omega) (by omega)
  rw [one_mul] at hball
  simp only [one_mul] at hchild
  have hbig : #P < #(P.filter fun v => ordC hK 𝔭 c v u ≤ ordC hK 𝔭 c y u) + m :=
    hgood u hu y hy hball
  have hyu : y ≠ u := by
    intro h
    rw [h] at hball
    have hsub : (P.filter fun v => ordC hK 𝔭 c v u ≤ ordC hK 𝔭 c u u) ⊆ {u} := by
      intro v hv
      have hv' := (mem_filter.1 hv).2
      rw [ordC_self] at hv'
      rw [mem_singleton]
      exact eq_of_ordC_eq_zero (le_antisymm hv' zero_le)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  refine ⟨(coordHom hK c y - coordHom hK c u, coordHom hK c u),
    sub_ne_zero.2 fun e => hyu ((coordHom hK c).injective e), ?_, fun x hx => hchild x hx⟩
  show #(P.filter fun x => ¬ ordC hK 𝔭 c x u ≤ ordC hK 𝔭 c y u) < m
  have hsum := card_filter_add_card_filter_not (s := P)
    (fun x => ordC hK 𝔭 c x u ≤ ordC hK 𝔭 c y u)
  omega

end Balls

section Averaging

/-- **Rectangles one at a time** (Section 17.1, in place of the convexity of the interpolated
binomial coefficient): if each point of `Ω₀` lies in at least `D` of the sets `S i`, `i ∈ I`, and
`b ≤ D`, `b ≤ |I|`, then for each `k ≤ b` some `k` of the sets have at least
`|Ω₀|((D − b)/|I|)^k` common points in `Ω₀`. Each step adds a set containing the largest part of
the current common points, among the sets not yet chosen. -/
theorem exists_common_greedy {ι α : Type*} [DecidableEq ι] [DecidableEq α] (I : Finset ι)
    (S : ι → Finset α) (Ω₀ : Finset α) {D b : ℕ}
    (hD : ∀ ω ∈ Ω₀, D ≤ #(I.filter fun i => ω ∈ S i)) (hbD : b ≤ D) (hbI : b ≤ #I) :
    ∀ k ≤ b, ∃ T ⊆ I, #T = k ∧ ∃ S' ⊆ Ω₀, (∀ ω ∈ S', ∀ i ∈ T, ω ∈ S i) ∧
      #Ω₀ * (D - b) ^ k ≤ #S' * #I ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, empty_subset _, card_empty, Ω₀, subset_refl _,
      fun _ _ i hi => absurd hi (notMem_empty i), ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨T, hTI, hTk, S', hS'Ω, hS'T, hS'c⟩ := ih (by omega)
    have hR : #(I \ T) = #I - k := by rw [card_sdiff_of_subset hTI, hTk]
    have hRne : (I \ T).Nonempty := by
      rw [← card_pos, hR]
      omega
    -- each common point lies in at least `D − b` of the sets not yet chosen
    have hdeg : ∀ ω ∈ S', D - b ≤ #((I \ T).filter fun i => ω ∈ S i) := by
      intro ω hω
      have h1 := hD ω (hS'Ω hω)
      have h2 : #(I.filter fun i => ω ∈ S i) ≤ #((I \ T).filter fun i => ω ∈ S i) + #T := by
        refine le_trans (card_le_card ?_) (card_union_le _ _)
        intro i hi
        obtain ⟨hiI, hiω⟩ := mem_filter.1 hi
        by_cases hiT : i ∈ T
        · exact mem_union_right _ hiT
        · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hiI, hiT⟩, hiω⟩)
      omega
    have hdc : ∑ i ∈ I \ T, #(S'.filter fun ω => ω ∈ S i) =
        ∑ ω ∈ S', #((I \ T).filter fun i => ω ∈ S i) := by
      simp only [card_filter]
      exact sum_comm
    have hS'sum : #S' * (D - b) ≤ ∑ ω ∈ S', #((I \ T).filter fun i => ω ∈ S i) := by
      have := card_nsmul_le_sum S' (fun ω => #((I \ T).filter fun i => ω ∈ S i)) (D - b) hdeg
      rwa [smul_eq_mul] at this
    have hsum : ∑ _i ∈ I \ T, #S' * (D - b) ≤
        ∑ i ∈ I \ T, #(S'.filter fun ω => ω ∈ S i) * #(I \ T) := by
      rw [sum_const, smul_eq_mul, ← sum_mul, hdc, mul_comm (#(I \ T))]
      exact Nat.mul_le_mul_right _ hS'sum
    obtain ⟨i, hiR, hi⟩ := exists_le_of_sum_le hRne hsum
    refine ⟨insert i T, insert_subset (mem_sdiff.1 hiR).1 hTI, ?_,
      S'.filter fun ω => ω ∈ S i, (filter_subset _ _).trans hS'Ω, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.1 hiR).2, hTk]
    · intro ω hω j hj
      rcases mem_insert.1 hj with rfl | hjT
      · exact (mem_filter.1 hω).2
      · exact hS'T ω (mem_filter.1 hω).1 j hjT
    · have hRI : #(I \ T) ≤ #I := card_le_card sdiff_subset
      calc #Ω₀ * (D - b) ^ (k + 1) = #Ω₀ * (D - b) ^ k * (D - b) := by
            rw [pow_succ, mul_assoc]
        _ ≤ #S' * #I ^ k * (D - b) := Nat.mul_le_mul_right _ hS'c
        _ = #I ^ k * (#S' * (D - b)) := by ring
        _ ≤ #I ^ k * (#(S'.filter fun ω => ω ∈ S i) * #(I \ T)) := Nat.mul_le_mul_left _ hi
        _ ≤ #I ^ k * (#(S'.filter fun ω => ω ∈ S i) * #I) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRI)
        _ = #(S'.filter fun ω => ω ∈ S i) * #I ^ (k + 1) := by ring

/-- **`b` rectangles with a large common part** (Section 17.1): if the sets `S i ⊆ Ω`, `i ∈ I`,
each have at least `δ|Ω|` points, `0 < δ ≤ 1` and `b + 1 ≤ δ|I|/4`, then some `b` of them have at
least `(δ/2)(δ/4)^b |Ω|` common points. At least `δ|Ω|/2` points lie in `⌊δ|I|/2⌋` of the sets,
by counting, and `exists_common_greedy` chooses the `b` sets. -/
theorem exists_common_rect {ι α : Type*} [DecidableEq ι] [DecidableEq α] (I : Finset ι)
    (S : ι → Finset α) (Ω : Finset α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : ∀ i ∈ I, S i ⊆ Ω) (hSδ : ∀ i ∈ I, δ * #Ω ≤ #(S i)) (b : ℕ)
    (hb : (b : ℝ) + 1 ≤ δ * #I / 4) :
    ∃ T ⊆ I, #T = b ∧ δ / 2 * (δ / 4) ^ b * #Ω ≤ #(Ω.filter fun ω => ∀ i ∈ T, ω ∈ S i) := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hM : (0 : ℝ) < #I := by
    by_contra h
    have h0 : (#I : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero, zero_div] at hb
    linarith
  have hδM : δ * #I ≤ #I := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊δ * #I / 2⌋₊ := ⟨_, rfl⟩
  have hD1 : δ * #I / 2 < D + 1 := by
    rw [hD]
    exact Nat.lt_floor_add_one _
  have hD2 : (D : ℝ) ≤ δ * #I / 2 := by
    rw [hD]
    exact Nat.floor_le (by positivity)
  have hbD : b ≤ D := by
    rw [hD]
    exact Nat.le_floor (by linarith)
  have hbI : b ≤ #I := by
    have : (b : ℝ) ≤ #I := by linarith
    exact_mod_cast this
  -- the points lying in at least `D` of the sets
  obtain ⟨Ω₀, hΩ₀⟩ : ∃ Ω₀ : Finset α, Ω₀ = Ω.filter fun ω => D ≤ #(I.filter fun i => ω ∈ S i) :=
    ⟨_, rfl⟩
  have hΩ₀D : ∀ ω ∈ Ω₀, D ≤ #(I.filter fun i => ω ∈ S i) := fun ω hω => by
    rw [hΩ₀] at hω
    exact (mem_filter.1 hω).2
  have hΩ₀Ω : Ω₀ ⊆ Ω := by
    rw [hΩ₀]
    exact filter_subset _ _
  -- counting: at least `δ|Ω|/2` such points
  have hcount : ∑ ω ∈ Ω, #(I.filter fun i => ω ∈ S i) = ∑ i ∈ I, #(S i) := by
    have h1 : ∑ ω ∈ Ω, #(I.filter fun i => ω ∈ S i) = ∑ i ∈ I, #(Ω.filter fun ω => ω ∈ S i) := by
      simp only [card_filter]
      exact sum_comm
    rw [h1]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    ext ω
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS i hi h, h⟩⟩
  have hup : ∑ ω ∈ Ω, #(I.filter fun i => ω ∈ S i) ≤ #Ω₀ * #I + #Ω * D := by
    rw [← sum_filter_add_sum_filter_not Ω (fun ω => D ≤ #(I.filter fun i => ω ∈ S i))]
    refine add_le_add ?_ ?_
    · rw [← hΩ₀]
      have := sum_le_card_nsmul Ω₀ (fun ω => #(I.filter fun i => ω ∈ S i)) #I
        fun ω _ => card_filter_le _ _
      rwa [smul_eq_mul] at this
    · have := sum_le_card_nsmul (Ω.filter fun ω => ¬ D ≤ #(I.filter fun i => ω ∈ S i))
        (fun ω => #(I.filter fun i => ω ∈ S i)) D fun ω hω => (not_le.1 (mem_filter.1 hω).2).le
      rw [smul_eq_mul] at this
      exact this.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  have hlow : (#I : ℝ) * (δ * #Ω) ≤ ∑ i ∈ I, (#(S i) : ℝ) := by
    have := card_nsmul_le_sum I (fun i => (#(S i) : ℝ)) (δ * #Ω) hSδ
    rwa [nsmul_eq_mul] at this
  have hupR : ∑ i ∈ I, (#(S i) : ℝ) ≤ #Ω₀ * #I + #Ω * D := by
    rw [← Nat.cast_sum, ← hcount]
    exact_mod_cast hup
  have hΩ₀c : δ * #Ω / 2 ≤ #Ω₀ := by
    have hΩ0 : (0 : ℝ) ≤ #Ω := Nat.cast_nonneg _
    have h1 : (#Ω : ℝ) * D ≤ #Ω * (δ * #I / 2) := mul_le_mul_of_nonneg_left hD2 hΩ0
    have h2 : δ * #Ω / 2 * #I ≤ #Ω₀ * #I := by nlinarith
    exact le_of_mul_le_mul_right h2 hM
  -- choosing the sets one at a time
  obtain ⟨T, hTI, hTb, S', hS'Ω₀, hS'T, hS'c⟩ :=
    exists_common_greedy I S Ω₀ hΩ₀D hbD hbI b le_rfl
  refine ⟨T, hTI, hTb, ?_⟩
  have hsub : S' ⊆ Ω.filter fun ω => ∀ i ∈ T, ω ∈ S i := fun ω hω =>
    mem_filter.2 ⟨hΩ₀Ω (hS'Ω₀ hω), hS'T ω hω⟩
  have hS'le : (#S' : ℝ) ≤ #(Ω.filter fun ω => ∀ i ∈ T, ω ∈ S i) := by
    exact_mod_cast card_le_card hsub
  have hcR : (#Ω₀ : ℝ) * ((D : ℝ) - b) ^ b ≤ #S' * #I ^ b := by
    have h := hS'c
    have h' : ((#Ω₀ * (D - b) ^ b : ℕ) : ℝ) ≤ ((#S' * #I ^ b : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hbD] at h'
    exact h'
  have hDb : δ / 4 * #I ≤ (D : ℝ) - b := by linarith
  have hpow : (δ / 4 * #I) ^ b ≤ ((D : ℝ) - b) ^ b :=
    pow_le_pow_left₀ (by positivity) hDb b
  have hMb : (0 : ℝ) < (#I : ℝ) ^ b := pow_pos hM b
  have hmain : δ / 2 * (δ / 4) ^ b * #Ω * (#I : ℝ) ^ b ≤ #S' * (#I : ℝ) ^ b := by
    calc δ / 2 * (δ / 4) ^ b * #Ω * (#I : ℝ) ^ b = δ * #Ω / 2 * (δ / 4 * #I) ^ b := by ring
      _ ≤ #Ω₀ * ((D : ℝ) - b) ^ b :=
          mul_le_mul hΩ₀c hpow (by positivity) (Nat.cast_nonneg _)
      _ ≤ #S' * #I ^ b := hcR
  exact (le_of_mul_le_mul_right hmain hMb).trans hS'le

end Averaging

section Numerics

/-- **The numerics of the good places**: for `η > 0` and `2η(b + 1) ≤ 1/4000`, for large `L`:
`L ≥ 1`, `e^L L^{−η} ≥ 4`, `L^η ≥ 64(b + 1)` and `L^{−1/2000} ≤ (δ/2)(δ/4)^b` with
`δ = α²/16`, `α = L^{−η}`. -/
theorem goodPlaces_eventually {η : ℝ} (hη : 0 < η) (b : ℕ) (hηb : 2 * η * (b + 1) ≤ 1 / 4000) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 4 ≤ Real.exp L * L ^ (-η) ∧ 64 * ((b : ℝ) + 1) ≤ L ^ η ∧
      L ^ (-(1 / 2000 : ℝ)) ≤ (L ^ (-η)) ^ 2 / 16 / 2 * ((L ^ (-η)) ^ 2 / 16 / 4) ^ b := by
  have h1 := (tendsto_exp_div_rpow_atTop η).eventually_ge_atTop 4
  have h2 := (tendsto_rpow_atTop hη).eventually_ge_atTop (64 * ((b : ℝ) + 1))
  have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4000)).eventually_ge_atTop
    (32 * (64 : ℝ) ^ b)
  filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hL3 hL4
  have hL0 : 0 < L := by linarith
  refine ⟨hL4, ?_, hL2, ?_⟩
  · rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    exact hL1
  have hpow : L ^ (-(1 / 4000 : ℝ)) ≤ (L ^ (-η)) ^ (2 * (b + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL4
    push_cast
    linarith
  have hsplit : L ^ (-(1 / 2000 : ℝ)) = L ^ (-(1 / 4000 : ℝ)) * L ^ (-(1 / 4000 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hsmall : L ^ (-(1 / 4000 : ℝ)) * (32 * 64 ^ b) ≤ 1 := by
    rw [Real.rpow_neg hL0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hL0 _), mul_one]
    exact hL3
  have htarget : (L ^ (-η)) ^ 2 / 16 / 2 * ((L ^ (-η)) ^ 2 / 16 / 4) ^ b =
      (L ^ (-η)) ^ (2 * (b + 1)) / (32 * 64 ^ b) := by
    rw [show (L ^ (-η)) ^ 2 / 16 / 4 = (L ^ (-η)) ^ 2 / 64 by ring, div_pow, ← pow_mul,
      show 2 * (b + 1) = 2 + 2 * b by ring, pow_add]
    ring
  rw [htarget, hsplit, le_div_iff₀ (by positivity)]
  have hr0 : 0 ≤ L ^ (-(1 / 4000 : ℝ)) := Real.rpow_nonneg hL0.le _
  calc L ^ (-(1 / 4000 : ℝ)) * L ^ (-(1 / 4000 : ℝ)) * (32 * 64 ^ b) =
        L ^ (-(1 / 4000 : ℝ)) * (L ^ (-(1 / 4000 : ℝ)) * (32 * 64 ^ b)) := by ring
    _ ≤ L ^ (-(1 / 4000 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsmall hr0
    _ = L ^ (-(1 / 4000 : ℝ)) := mul_one _
    _ ≤ (L ^ (-η)) ^ (2 * (b + 1)) := hpow

end Numerics

section Assembly

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}

/-- **The exception bound** (Section 17.1): at most `L^{3η}` places of `Λ` have a bad coordinate at
the threshold `m ≥ αn`, `α = L^{−η}`, when every list of `b` places of `Λ` passes the joint test
(12.1) at `C = 40` with the constant `C₀`, `ϵb ≥ C₀ + 45`, the residue characteristics are at
least `L^ϵ`, and the numerics of `ballRect_eventually` and `goodPlaces_eventually` hold at
`L = log(2|P|)`. Otherwise each bad place gives a rectangle of area `≥ α²n²/16`
(`exists_rect_of_bad`), some `b` of them have a common part of area `≥ L^{−1/2000}n²`
(`exists_common_rect`), and that part is a ball rectangle at these `b` places, which is impossible
(`false_of_ballRect`). -/
theorem card_badPlaces_le {P : Finset K} {C CI CG C₀ ϵ η : ℝ} (hPL : PointLineBound CI)
    (hCI : 0 ≤ CI) (hFD : FewDistances C (P.image (algebraMap K ℂ)))
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hn : (1 : ℝ) ≤ #P)
    (hL2 : 2 ≤ Real.log (2 * #P))
    (hnum : max C 0 * (16 * CG + 1) * Real.log (2 * #P) ^ (-(1 / 2 : ℝ)) +
      max C 0 * (24 * CG) * Real.log (2 * #P) ^ (-(7 / 20 : ℝ)) <
        Real.log (2 * #P) ^ (-(1 / 5 : ℝ)))
    (hMc : midBnd 1 (Real.log (2 * #P)) CI CG (Real.exp (Real.log (2 * #P) ^ (3 / 20 : ℝ)))
      (Real.log (2 * #P) ^ (-20 : ℝ)) ≤ 1)
    (harea' : Real.log (2 * #P) ^ (-(1 / 500 : ℝ)) + 2 * Real.log (2 * #P) ^ (-(1 / 10 : ℝ)) <
      Real.log (2 * #P) ^ (-(1 / 2000 : ℝ)))
    (hη : 0 < η) {b : ℕ} (hb1 : 1 ≤ b) (hb : C₀ + 45 ≤ ϵ * b)
    (hηL : 64 * ((b : ℝ) + 1) ≤ Real.log (2 * #P) ^ η)
    (hfin : Real.log (2 * #P) ^ (-(1 / 2000 : ℝ)) ≤
      (Real.log (2 * #P) ^ (-η)) ^ 2 / 16 / 2 * ((Real.log (2 * #P) ^ (-η)) ^ 2 / 16 / 4) ^ b)
    {Λ : Finset (HeightOneSpectrum (𝓞 K))}
    (hp : ∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal)
    (htest : ∀ T ⊆ Λ, #T = b → TestAt hK P T 40 C₀)
    {m : ℕ} (hm2 : 2 ≤ m) (hmα : Real.log (2 * #P) ^ (-η) * #P ≤ m)
    {Bad : Finset (HeightOneSpectrum (𝓞 K))} (hBadΛ : Bad ⊆ Λ)
    (hbad : ∀ 𝔭 ∈ Bad, ¬ ∀ c, GoodAt hK P m 𝔭 c) :
    (#Bad : ℝ) ≤ Real.log (2 * #P) ^ (3 * η) := by
  classical
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hn0 : (0 : ℝ) < #P := by linarith
  by_contra hcon
  replace hcon := not_le.1 hcon
  -- a rectangle at each bad place
  have hrect : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ∃ q : Fin 2 × Finset K × Finset K,
      𝔭 ∈ Bad → q.2.1 ⊆ P ∧ q.2.2 ⊆ P ∧ BallRect hK {𝔭} (fun _ => q.1) q.2.1 q.2.2 ∧
        m ^ 2 ≤ 16 * (#q.2.1 * #q.2.2) := by
    intro 𝔭
    by_cases h𝔭 : 𝔭 ∈ Bad
    · obtain ⟨c, hc⟩ := not_forall.1 (hbad 𝔭 h𝔭)
      obtain ⟨x, _, y, _, hlo, hhi⟩ : ∃ x ∈ P, ∃ y ∈ P, m ≤ #(ballC hK P 𝔭 c x y) ∧
          #(ballC hK P 𝔭 c x y) + m ≤ #P := by
        by_contra hno
        apply hc
        intro x hx y hy hlo
        by_contra hhi
        exact hno ⟨x, hx, y, hy, hlo, not_lt.1 hhi⟩
      obtain ⟨X, hXP, Y, hYP, hXY, harea⟩ := exists_rect_of_bad hm2 hlo hhi
      exact ⟨(c, X, Y), fun _ => ⟨hXP, hYP, hXY, harea⟩⟩
    · exact ⟨(0, ∅, ∅), fun h => absurd h h𝔭⟩
  choose q hq using hrect
  -- some `b` of them have a large common part
  have hα0 : 0 < L ^ (-η) := Real.rpow_pos_of_pos hL0 _
  have hα1 : L ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (L ^ (-η)) ^ 2 / 16 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    have : (L ^ (-η)) ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
    linarith
  have hS : ∀ 𝔭 ∈ Bad, (q 𝔭).2.1 ×ˢ (q 𝔭).2.2 ⊆ P ×ˢ P := fun 𝔭 h𝔭 =>
    product_subset_product (hq 𝔭 h𝔭).1 (hq 𝔭 h𝔭).2.1
  have hSδ : ∀ 𝔭 ∈ Bad, δ * #(P ×ˢ P) ≤ #((q 𝔭).2.1 ×ˢ (q 𝔭).2.2) := by
    intro 𝔭 h𝔭
    have h16 : ((m : ℝ)) ^ 2 ≤ 16 * (#(q 𝔭).2.1 * #(q 𝔭).2.2) := by
      exact_mod_cast (hq 𝔭 h𝔭).2.2.2
    have hsq : (L ^ (-η) * #P) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmα 2
    rw [card_product, card_product, hδ]
    push_cast
    nlinarith
  have hbδ : (b : ℝ) + 1 ≤ δ * #Bad / 4 := by
    have e : (L ^ (-η)) ^ 2 * L ^ (3 * η) = L ^ η := by
      rw [sq, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1
      ring
    have h1 : δ * L ^ (3 * η) / 4 ≤ δ * #Bad / 4 := by
      have := mul_le_mul_of_nonneg_left hcon.le hδ0.le
      linarith
    have h2 : δ * L ^ (3 * η) / 4 = L ^ η / 64 := by
      rw [hδ, div_mul_eq_mul_div, e]
      ring
    linarith
  obtain ⟨T, hTBad, hTb, hcommon⟩ := exists_common_rect Bad
    (fun 𝔭 => (q 𝔭).2.1 ×ˢ (q 𝔭).2.2) (P ×ˢ P) hδ0 hδ1 hS hSδ b hbδ
  -- the common part is a rectangle
  obtain ⟨A, hA⟩ : ∃ A : Finset K, A = P.filter fun x => ∀ 𝔭 ∈ T, x ∈ (q 𝔭).2.1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset K, B = P.filter fun y => ∀ 𝔭 ∈ T, y ∈ (q 𝔭).2.2 := ⟨_, rfl⟩
  have hAP : A ⊆ P := by
    rw [hA]
    exact filter_subset _ _
  have hBP : B ⊆ P := by
    rw [hB]
    exact filter_subset _ _
  have hAq : ∀ 𝔭 ∈ T, A ⊆ (q 𝔭).2.1 := fun 𝔭 h𝔭 x hx => by
    rw [hA] at hx
    exact (mem_filter.1 hx).2 𝔭 h𝔭
  have hBq : ∀ 𝔭 ∈ T, B ⊆ (q 𝔭).2.2 := fun 𝔭 h𝔭 y hy => by
    rw [hB] at hy
    exact (mem_filter.1 hy).2 𝔭 h𝔭
  have hsubAB : ((P ×ˢ P).filter fun ω => ∀ 𝔭 ∈ T, ω ∈ (q 𝔭).2.1 ×ˢ (q 𝔭).2.2) ⊆ A ×ˢ B := by
    intro ω hω
    obtain ⟨hωP, hωT⟩ := mem_filter.1 hω
    obtain ⟨hx, hy⟩ := mem_product.1 hωP
    rw [mem_product, hA, hB, mem_filter, mem_filter]
    exact ⟨⟨hx, fun 𝔭 h𝔭 => (mem_product.1 (hωT 𝔭 h𝔭)).1⟩,
      ⟨hy, fun 𝔭 h𝔭 => (mem_product.1 (hωT 𝔭 h𝔭)).2⟩⟩
  have harea : L ^ (-(1 / 2000 : ℝ)) * #P ^ 2 ≤ #A * #B := by
    have h1 : (#((P ×ˢ P).filter fun ω => ∀ 𝔭 ∈ T, ω ∈ (q 𝔭).2.1 ×ˢ (q 𝔭).2.2) : ℝ) ≤
        #A * #B := by
      rw [← Nat.cast_mul, ← card_product]
      exact_mod_cast card_le_card hsubAB
    have h2 : L ^ (-(1 / 2000 : ℝ)) * #P ^ 2 ≤ δ / 2 * (δ / 4) ^ b * #(P ×ˢ P) := by
      rw [card_product, Nat.cast_mul, ← sq, hδ]
      exact mul_le_mul_of_nonneg_right hfin (by positivity)
    exact h2.trans (hcommon.trans h1)
  have hrectAB : BallRect hK T (fun 𝔭 => (q 𝔭).1) A B := by
    intro 𝔭 h𝔭
    exact ((hq 𝔭 (hTBad h𝔭)).2.2.1.mono (hAq 𝔭 h𝔭) (hBq 𝔭 h𝔭)) 𝔭 (mem_singleton_self 𝔭)
  have hTne : T.Nonempty := by
    rw [← card_pos, hTb]
    omega
  obtain ⟨𝔭₀, h𝔭₀⟩ := hTne
  have hAB : Disjoint A B := disjoint_of_tight (hrectAB 𝔭₀ h𝔭₀).1
  have hbT : C₀ + 45 ≤ ϵ * #T := by
    rw [hTb]
    exact hb
  exact false_of_ballRect hPL hCI hFD hGK hCG hn hL2 hnum hMc harea' hbT
    (fun 𝔭 h𝔭 => hp 𝔭 (hBadΛ (hTBad h𝔭))) (htest T (hTBad.trans hBadΛ) hTb) hAP hBP hAB
    hrectAB harea

end Assembly

/-- **The good places** (`GoodPlaces`, the first half of Section 17.1) **from the joint test
(12.1)**. With `C₀ = C₀(40)` the constant of (12.1) at `C = 40`, `b = max(1, ⌈(C₀ + 45)/ϵ⌉)` and
`η = min(ϵ/8, 1/(8000(b + 1)))` (so `2ηb < 1/2000`, as in Price), the threshold is `m = ⌈αn⌉`,
`α = L^{−η}`. The places of `Λ` with both coordinates good are kept (`G`); the others number at
most `L^{3η}` (`card_badPlaces_le`). At a good coordinate the normalization of
`exists_norm_of_good` leaves fewer than `αn` points not integral and fewer than `αn` points in each
first residue class, so at most `2αn` outliers at each good place. -/
theorem goodPlaces_of_jointTest (hJT : JointTest) : GoodPlaces := by
  intro C ϵ A hϵ _ _
  obtain ⟨C₀, hC₀⟩ := hJT.testAt C (C := 40) (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = max 1 ⌈(C₀ + 45) / ϵ⌉₊ := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]
    exact le_max_left _ _
  have hbϵ : C₀ + 45 ≤ ϵ * b := by
    have h1 : (C₀ + 45) / ϵ ≤ b := by
      rw [hb]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hϵ] at h1
    linarith
  have hb0 : (0 : ℝ) < b + 1 := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ϵ / 8) (1 / (8000 * ((b : ℝ) + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by linarith) (by positivity)
  have hηϵ : η < ϵ / 4 := by
    rw [hη]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηb : 2 * η * (b + 1) ≤ 1 / 4000 := by
    have h1 : η ≤ 1 / (8000 * ((b : ℝ) + 1)) := by
      rw [hη]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨η, hη0, hηϵ, ?_⟩
  obtain ⟨n₁, hn₁⟩ := hC₀ A b
  obtain ⟨CI, hCI1, hPL⟩ := pointLineBound
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hev := (ballRect_eventually C (CI := CI) (CG := CG) (by linarith) hCG).and
    (goodPlaces_eventually hη0 b hηb)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨max n₁ (max 1 ⌈Real.exp X⌉₊), ?_⟩
  intro K _ P hnP hK hFD Λ hinj hΛ
  have hn₁P : n₁ ≤ #P := le_trans (le_max_left _ _) hnP
  have hn1 : (1 : ℝ) ≤ #P := by
    have : 1 ≤ #P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnP
    exact_mod_cast this
  have hn0 : (0 : ℝ) < #P := by linarith
  have hnX : Real.exp X ≤ #P := by
    have h1 : ⌈Real.exp X⌉₊ ≤ #P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnP
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hXL : X ≤ Real.log (2 * #P) := by
    have h1 : X ≤ Real.log #P := by
      rw [← Real.log_exp X]
      exact Real.log_le_log (Real.exp_pos X) hnX
    have h2 := Real.log_le_log hn0 (by linarith : (#P : ℝ) ≤ 2 * #P)
    linarith
  obtain ⟨⟨hL2, hnum, hMc, harea'⟩, hL1, hexp, hηL, hfin⟩ := hX _ hXL
  have htest : ∀ T ⊆ Λ, #T = b → TestAt hK P T 40 C₀ := fun T hT hTb =>
    hn₁ K P hn₁P hK hFD T hTb.le (hinj.mono hT) fun 𝔭 h𝔭 => (hΛ 𝔭 (hT h𝔭)).2
  set L := Real.log (2 * (#P : ℝ)) with hLdef
  have hL0 : 0 < L := by linarith
  -- the threshold `m = ⌈αn⌉`
  have hα0 : 0 < L ^ (-η) := Real.rpow_pos_of_pos hL0 _
  have hα1 : L ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hαn : 2 ≤ L ^ (-η) * #P := by
    have he : Real.exp L = 2 * #P := Real.exp_log (by linarith)
    rw [he] at hexp
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈L ^ (-η) * #P⌉₊ := ⟨_, rfl⟩
  have hmα : L ^ (-η) * #P ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm2 : 2 ≤ m := by
    have h1 : 1 < m := by
      rw [hm]
      exact Nat.lt_ceil.2 (by push_cast; linarith)
    omega
  have hmP : m ≤ #P := by
    rw [hm]
    exact Nat.ceil_le.2 (by nlinarith)
  have hlt : ∀ k : ℕ, k < m → (k : ℝ) < L ^ (-η) * #P := fun k hk => by
    rw [hm] at hk
    exact Nat.lt_ceil.1 hk
  classical
  -- the normalizations
  have hnorm : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (c : Fin 2), ∃ az : K × K, az.1 ≠ 0 ∧
      (GoodAt hK P m 𝔭 c →
        #(P.filter fun x => ¬ 𝔭.valuation K (coordHom hK c x - az.2) ≤ 𝔭.valuation K az.1) < m ∧
        ∀ x ∈ P, #(P.filter fun y =>
          𝔭.valuation K (coordHom hK c y - coordHom hK c x) < 𝔭.valuation K az.1) < m) := by
    intro 𝔭 c
    by_cases hg : GoodAt hK P m 𝔭 c
    · obtain ⟨az, haz, h1, h2⟩ := exists_norm_of_good hm2 hmP hg
      exact ⟨az, haz, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(1, 0), one_ne_zero, fun h => absurd h hg⟩
  choose f hf using hnorm
  -- the good places
  obtain ⟨G, hG⟩ : ∃ G : Finset (HeightOneSpectrum (𝓞 K)),
      G = Λ.filter fun 𝔭 => ∀ c, GoodAt hK P m 𝔭 c := ⟨_, rfl⟩
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (HeightOneSpectrum (𝓞 K)),
      Bad = Λ.filter fun 𝔭 => ¬ ∀ c, GoodAt hK P m 𝔭 c := ⟨_, rfl⟩
  have hGΛ : G ⊆ Λ := by
    rw [hG]
    exact filter_subset _ _
  have hGgood : ∀ 𝔭 ∈ G, ∀ c, GoodAt hK P m 𝔭 c := fun 𝔭 h𝔭 => by
    rw [hG] at h𝔭
    exact (mem_filter.1 h𝔭).2
  have hBadΛ : Bad ⊆ Λ := by
    rw [hBad]
    exact filter_subset _ _
  have hbad : ∀ 𝔭 ∈ Bad, ¬ ∀ c, GoodAt hK P m 𝔭 c := fun 𝔭 h𝔭 => by
    rw [hBad] at h𝔭
    exact (mem_filter.1 h𝔭).2
  have hΛGB : #Λ ≤ #G + #Bad := by
    refine le_trans (card_le_card fun 𝔭 h𝔭 => ?_) (card_union_le _ _)
    by_cases hg : ∀ c, GoodAt hK P m 𝔭 c
    · rw [hG]
      exact mem_union_left _ (mem_filter.2 ⟨h𝔭, hg⟩)
    · rw [hBad]
      exact mem_union_right _ (mem_filter.2 ⟨h𝔭, hg⟩)
  have hcount := card_badPlaces_le (hK := hK) hPL (by linarith) hFD (hGK _) hCG hn1 hL2 hnum hMc
    harea' hη0 hb1 hbϵ hηL hfin (fun 𝔭 h𝔭 => (hΛ 𝔭 h𝔭).1) htest hm2 hmα hBadΛ hbad
  refine ⟨G, hGΛ, ?_, fun 𝔭 c => (f 𝔭 c).1, fun 𝔭 c => (f 𝔭 c).2, fun 𝔭 c => (hf 𝔭 c).1, ?_,
    ?_⟩
  · have : (#Λ : ℝ) ≤ #G + #Bad := by exact_mod_cast hΛGB
    linarith
  · -- at most `2αn` outliers at a good place
    intro 𝔭 h𝔭
    have h0 := ((hf 𝔭 0).2 (hGgood 𝔭 h𝔭 0)).1
    have h1 := ((hf 𝔭 1).2 (hGgood 𝔭 h𝔭 1)).1
    have hsub : (P.filter fun x => Outlier hK (fun 𝔭 c => (f 𝔭 c).1) (fun 𝔭 c => (f 𝔭 c).2) 𝔭 x)
        ⊆ (P.filter fun x => ¬ 𝔭.valuation K (coordHom hK 0 x - (f 𝔭 0).2) ≤
            𝔭.valuation K (f 𝔭 0).1) ∪
          (P.filter fun x => ¬ 𝔭.valuation K (coordHom hK 1 x - (f 𝔭 1).2) ≤
            𝔭.valuation K (f 𝔭 1).1) := by
      intro x hx
      obtain ⟨hxP, hxo⟩ := mem_filter.1 hx
      by_cases h0x : 𝔭.valuation K (coordHom hK 0 x - (f 𝔭 0).2) ≤ 𝔭.valuation K (f 𝔭 0).1
      · refine mem_union_right _ (mem_filter.2 ⟨hxP, fun h1x => hxo ⟨h0x, h1x⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hxP, h0x⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have h0' := hlt _ h0
    have h1' := hlt _ h1
    have hc' : (#(P.filter fun x =>
        Outlier hK (fun 𝔭 c => (f 𝔭 c).1) (fun 𝔭 c => (f 𝔭 c).2) 𝔭 x) : ℝ) ≤
        #(P.filter fun x => ¬ 𝔭.valuation K (coordHom hK 0 x - (f 𝔭 0).2) ≤
            𝔭.valuation K (f 𝔭 0).1) +
          #(P.filter fun x => ¬ 𝔭.valuation K (coordHom hK 1 x - (f 𝔭 1).2) ≤
            𝔭.valuation K (f 𝔭 1).1) := by exact_mod_cast hc
    linarith
  · -- each first residue class of an integral coordinate has at most `αn` points
    intro 𝔭 h𝔭 j x hx _
    have hj := ((hf 𝔭 j).2 (hGgood 𝔭 h𝔭 j)).2 x hx
    have hsub : (P.filter fun y => NInt hK (fun 𝔭 c => (f 𝔭 c).1) (fun 𝔭 c => (f 𝔭 c).2) 𝔭 j y ∧
        SameRes hK (fun 𝔭 c => (f 𝔭 c).1) 𝔭 j x y) ⊆
        P.filter fun y =>
          𝔭.valuation K (coordHom hK j y - coordHom hK j x) < 𝔭.valuation K (f 𝔭 j).1 :=
      fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.2⟩
    have hc : (#(P.filter fun y =>
        NInt hK (fun 𝔭 c => (f 𝔭 c).1) (fun 𝔭 c => (f 𝔭 c).2) 𝔭 j y ∧
          SameRes hK (fun 𝔭 c => (f 𝔭 c).1) 𝔭 j x y) : ℝ) ≤
        #(P.filter fun y =>
          𝔭.valuation K (coordHom hK j y - coordHom hK j x) < 𝔭.valuation K (f 𝔭 j).1) := by
      exact_mod_cast card_le_card hsub
    have := hlt _ hj
    linarith

/-- **`GoodStart` from the joint test (12.1) alone** (Section 17.1). -/
theorem goodStart_of_jointTest (hJT : JointTest) : GoodStart :=
  goodStart_of_goodPlaces hJT (goodPlaces_of_jointTest hJT)

/-- **Proposition 17.1 at `S = L` from the joint test (12.1).** -/
theorem residueClasses_of_jointTest (hJT : JointTest) : ResidueClasses :=
  residueClasses_of_goodPlaces hJT (goodPlaces_of_jointTest hJT)

/-- **Proposition 18.1 from Proposition 16.1 and the joint test (12.1).** -/
theorem smallDifferenceSets_of_jointTest (h16 : LargeCharacteristics) (hJT : JointTest) :
    SmallDifferenceSets :=
  smallDifferenceSets_of_goodPlaces h16 hJT (goodPlaces_of_jointTest hJT)

end ArithmeticRigidity.AssertionB

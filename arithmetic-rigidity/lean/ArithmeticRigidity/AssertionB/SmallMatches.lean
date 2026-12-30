/-
Motions with few point matches: the first omission of Section 22.2 of Price's manuscript
(Hexagon 2612.03581v1).

"For a direct motion `g(z) = uz + t` use `k_g` on `P`. For `h(u) ≤ R²` we may omit
`k_g < n e^{-R⁴}` at cost `o(ω n³ R^{-100})` comparisons of passing segments. Indeed (22.2)
on the domain gives `R^{C₀} ω n² (k_g/n)^{1.9}` passing source pairs. Use `∑_t k_g = n²` for
each rotation and the height count."

Here `k_g` is the number of points of `P` that `g` maps into `P` (`matchSet`). A comparison
of two segments of `P` with displacement ratio `u` determines the motion `g` with linear
part `u` that maps the first segment to the second, and both endpoints of the first segment
are point matches of `g`.

* `card_smallComparisons_le` (any field): the comparisons with ratio `u` whose first
  segment passes and whose motion has fewer than `k₀` point matches number at most
  `B (k₀/n)^{2s-1} ω n³`, if the passing pairs inside `X × X` number at most
  `B (|X|/n)^{2s} ω n²` for every `X ⊆ P`. This is the third line of (22.2) with
  `B = R^{C₀}` and `s = 0.95`.
* `sum_card_smallComparisons_le` (number field of degree `d`): summed over ratios of height
  at most `q`, at most `exp(7 d² (q + 1)) · B (k₀/n)^{2s-1} ω n³`, by the count of
  `HeightCount.lean`.
* `omission_small_matches`: with the parameters of the manuscript (`q = R²`,
  `k₀ = n e^{-R⁴}`, `d ≤ R^0.1`) and `R ≥ max(20, C₀)`, at most `ω n³ e^{-R³}`.

The section ends with the range of small height: "For `h(u) ≤ R^0.2` the same reasoning
allows omission of `k_g < n e^{-R^0.21}`. On the rest of this small-height range, use the
first line of (22.2) and sum `k_g²` by (2.1) over `O(R^0.21)` dyadic ranges. Thus these
rotations together cost `O(ω n³ R^0.21)`."

* `sum_card_largeComparisons_le` (any field): the comparisons through motions with at
  least `l` point matches number at most `C₁ ω M`, if `M` bounds the sum of `k_g²` over
  these motions. The bound on that sum is a hypothesis here. The manuscript takes it from
  the incidence theorem of Guth and Katz, in the form (2.1).
* `small_height_cost`: both parts together, at most `(1 + C₁ c (R^0.21 + 1)) ω n³`
  comparisons with ratio of height at most `R^0.2`, where `c` is the constant of (2.1).

`RichMotions.lean` derives the bound on the sum of `k_g²` from the theorem of Guth and Katz
in its usual form, and restates `small_height_cost` on that hypothesis.
-/
import ArithmeticRigidity.AssertionB.HeightCount
import ArithmeticRigidity.AssertionB.PairsToPoints

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- The points of `P` that the motion `z ↦ u z + t` maps into `P`. -/
def matchSet (P : Finset K) (u t : K) : Finset K := P.filter (fun z => u * z + t ∈ P)

/-- For a fixed linear part `u`, the numbers of point matches of the motions `z ↦ u z + t`
add up to at most `|P|²`. -/
theorem sum_card_matchSet_le (P : Finset K) (u : K) (Ts : Finset K) :
    ∑ t ∈ Ts, #(matchSet P u t) ≤ #P ^ 2 := by
  rw [← Finset.card_sigma]
  have hmaps : Set.MapsTo (fun x : (_ : K) × K => (x.2, u * x.2 + x.1))
      (Ts.sigma (fun t => matchSet P u t) : Set ((_ : K) × K)) (P ×ˢ P : Finset (K × K)) := by
    rintro ⟨t, z⟩ hx
    have hx' := (Finset.mem_sigma.1 (Finset.mem_coe.1 hx)).2
    simp only [matchSet, mem_filter] at hx'
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨hx'.1, hx'.2⟩
  have hinj : Set.InjOn (fun x : (_ : K) × K => (x.2, u * x.2 + x.1))
      (Ts.sigma (fun t => matchSet P u t) : Set ((_ : K) × K)) := by
    rintro ⟨t, z⟩ - ⟨t', z'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hz, ht⟩ := h
    subst hz
    have : t = t' := by linear_combination ht
    subst this
    rfl
  calc #(Ts.sigma (fun t => matchSet P u t)) ≤ #(P ×ˢ P) := card_le_card_of_injOn _ hmaps hinj
    _ = #P ^ 2 := by rw [card_product]; ring

/-- The comparisons with ratio `u` and motion `z ↦ u z + t` whose first segment passes are
at most as many as the passing pairs inside the set of point matches of that motion: the
first segment determines the comparison, and its endpoints are point matches. -/
theorem card_fiber_le (P : Finset K) (pass : Finset (K × K)) (u t : K) :
    #((ratioPairs P u).filter (fun c => c.1 ∈ pass ∧ c.2.1 - u * c.1.1 = t)) ≤
      #(pass ∩ (matchSet P u t ×ˢ matchSet P u t)) := by
  refine Finset.card_le_card_of_injOn (fun c => c.1) ?_ ?_
  · rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc
    have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    have hrp := Finset.mem_filter.1 hc'.1
    have hmem := Finset.mem_product.1 hrp.1
    have hpq := Finset.mem_product.1 hmem.1
    have hpq' := Finset.mem_product.1 hmem.2
    have hrel : p' - q' = u * (p - q) := hrp.2
    have hτ : p' - u * p = t := hc'.2.2
    simp only [coe_inter, coe_product, Set.mem_inter_iff, mem_coe, Set.mem_prod, matchSet,
      mem_filter]
    refine ⟨hc'.2.1, ⟨hpq.1, ?_⟩, ⟨hpq.2, ?_⟩⟩
    · have : u * p + t = p' := by rw [← hτ]; ring
      rw [this]; exact hpq'.1
    · have : u * q + t = q' := by rw [← hτ]; linear_combination hrel
      rw [this]; exact hpq'.2
  · rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hc ⟨⟨r, s⟩, ⟨r', s'⟩⟩ hd h
    have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    have hd' := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
    have hrel : p' - q' = u * (p - q) := (Finset.mem_filter.1 hc'.1).2
    have hrel' : r' - s' = u * (r - s) := (Finset.mem_filter.1 hd'.1).2
    have hτ : p' - u * p = t := hc'.2.2
    have hτ' : r' - u * r = t := hd'.2.2
    simp only [Prod.mk.injEq] at h
    obtain ⟨hpr, hqs⟩ := h
    subst hpr
    subst hqs
    have e1 : p' = r' := by linear_combination hτ - hτ'
    have e2 : q' = s' := by linear_combination hτ - hτ' - hrel + hrel'
    rw [e1, e2]

/-- The comparisons of segments of `P` with displacement ratio `u` whose first segment
passes and whose motion has fewer than `k₀` point matches. The motion of the comparison
`((p, q), (p', q'))` is `z ↦ u z + (p' - u p)`. -/
noncomputable def smallComparisons (P : Finset K) (pass : Finset (K × K)) (u : K)
    (k₀ : ℝ) :
    Finset ((K × K) × (K × K)) :=
  (ratioPairs P u).filter
    (fun c => c.1 ∈ pass ∧ (#(matchSet P u (c.2.1 - u * c.1.1)) : ℝ) < k₀)

omit [DecidableEq K] in
theorem mul_rpow_le_of_le {a a₀ s : ℝ} (ha : 0 ≤ a) (h : a ≤ a₀) (hs : 1 / 2 ≤ s) :
    (a * a) ^ s ≤ a * a₀ ^ (2 * s - 1) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hs0 : s ≠ 0 := by linarith
    simp [Real.zero_rpow hs0]
  · have h1 : (a * a) ^ s = a * a ^ (2 * s - 1) := by
      calc (a * a) ^ s = a ^ s * a ^ s := Real.mul_rpow ha ha
        _ = a ^ (s + s) := (Real.rpow_add hpos s s).symm
        _ = a ^ (1 + (2 * s - 1)) := by congr 1; ring
        _ = a ^ (1 : ℝ) * a ^ (2 * s - 1) := Real.rpow_add hpos 1 (2 * s - 1)
        _ = a * a ^ (2 * s - 1) := by rw [Real.rpow_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h (by linarith)) ha

/-- **Motions with few point matches give few comparisons of passing segments.** -/
theorem card_smallComparisons_le {P : Finset K} {pass : Finset (K × K)} {u : K}
    {B ω s k₀ : ℝ} (hB : 0 ≤ B) (hω : 0 ≤ ω) (hs : 1 / 2 ≤ s) (hk₀ : 0 ≤ k₀)
    (hdiag : ∀ X ⊆ P, (#(pass ∩ (X ×ˢ X)) : ℝ) ≤
      B * ((#X : ℝ) / #P * ((#X : ℝ) / #P)) ^ s * (ω * (#P : ℝ) ^ 2)) :
    (#(smallComparisons P pass u k₀) : ℝ) ≤
      B * (k₀ / #P) ^ (2 * s - 1) * (ω * (#P : ℝ) ^ 3) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [smallComparisons, ratioPairs]
  set n : ℝ := (#P : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast card_pos.2 hP
  set S := smallComparisons P pass u k₀ with hS
  let τ : (K × K) × (K × K) → K := fun c => c.2.1 - u * c.1.1
  set Ts := S.image τ with hTs
  have hfib : #S = ∑ t ∈ Ts, #(S.filter (fun c => τ c = t)) :=
    Finset.card_eq_sum_card_fiberwise (fun c hc => Finset.mem_image_of_mem τ hc)
  have hpow0 : 0 ≤ (k₀ / n) ^ (2 * s - 1) := Real.rpow_nonneg (div_nonneg hk₀ hn0.le) _
  have hfiber : ∀ t ∈ Ts, (#(S.filter (fun c => τ c = t)) : ℝ) ≤
      B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 2) * ((#(matchSet P u t) : ℝ) / n) := by
    intro t ht
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.1 ht
    have hk : (#(matchSet P u (τ c₀)) : ℝ) < k₀ := (Finset.mem_filter.1 hc₀).2.2
    set X := matchSet P u (τ c₀) with hX
    have hXP : X ⊆ P := Finset.filter_subset _ _
    have hinj : #(S.filter (fun c => τ c = τ c₀)) ≤ #(pass ∩ (X ×ˢ X)) := by
      refine (Finset.card_le_card ?_).trans (card_fiber_le P pass u (τ c₀))
      intro c hc
      have hc' := Finset.mem_filter.1 hc
      have hcS := Finset.mem_filter.1 hc'.1
      exact Finset.mem_filter.2 ⟨hcS.1, hcS.2.1, hc'.2⟩
    have ha0 : 0 ≤ (#X : ℝ) / n := by positivity
    have hale : (#X : ℝ) / n ≤ k₀ / n := div_le_div_of_nonneg_right hk.le hn0.le
    have hrp := mul_rpow_le_of_le ha0 hale hs
    have hωn : 0 ≤ ω * n ^ 2 := by positivity
    calc (#(S.filter (fun c => τ c = τ c₀)) : ℝ) ≤ (#(pass ∩ (X ×ˢ X)) : ℝ) := by
          exact_mod_cast hinj
      _ ≤ B * ((#X : ℝ) / n * ((#X : ℝ) / n)) ^ s * (ω * n ^ 2) := hdiag X hXP
      _ ≤ B * ((#X : ℝ) / n * (k₀ / n) ^ (2 * s - 1)) * (ω * n ^ 2) := by gcongr
      _ = B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 2) * ((#X : ℝ) / n) := by ring
  have hsum : (∑ t ∈ Ts, (#(matchSet P u t) : ℝ)) ≤ n ^ 2 := by
    have h := sum_card_matchSet_le P u Ts
    have h' : ((∑ t ∈ Ts, #(matchSet P u t) : ℕ) : ℝ) ≤ ((#P ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hcoef : 0 ≤ B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 2) := by positivity
  calc (#S : ℝ) = ∑ t ∈ Ts, (#(S.filter (fun c => τ c = t)) : ℝ) := by
        rw [hfib]; push_cast; rfl
    _ ≤ ∑ t ∈ Ts, B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 2) *
          ((#(matchSet P u t) : ℝ) / n) := Finset.sum_le_sum hfiber
    _ = B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 2) * ((∑ t ∈ Ts, (#(matchSet P u t) : ℝ)) / n) := by
        rw [← Finset.mul_sum, Finset.sum_div]
    _ ≤ B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 2) * (n ^ 2 / n) := by gcongr
    _ = B * (k₀ / n) ^ (2 * s - 1) * (ω * n ^ 3) := by
        field_simp

/-- The comparisons of segments of `P` with displacement ratio `u` whose first segment
passes and whose motion has at least `l` point matches. -/
noncomputable def largeComparisons (P : Finset K) (pass : Finset (K × K)) (u : K)
    (l : ℝ) : Finset ((K × K) × (K × K)) :=
  (ratioPairs P u).filter
    (fun c => c.1 ∈ pass ∧ l ≤ (#(matchSet P u (c.2.1 - u * c.1.1)) : ℝ))

/-- **Motions with many point matches.** If the passing pairs inside `X × X` number at
most `C₁ (|X|/n)² ω n²` whenever `|X| ≥ ε₁ n` (the first line of (22.2)), and the squares
of the numbers of point matches of the motions with linear part in `Us` and at least
`l ≥ ε₁ n` point matches add up to at most `M` (in the manuscript, by the incidence bound
of Guth and Katz), then the comparisons through these motions whose first segment passes
number at most `C₁ ω M`. -/
theorem sum_card_largeComparisons_le {P : Finset K} {pass : Finset (K × K)} {Us : Finset K}
    {C₁ ω ε₁ l M : ℝ} (hC₁ : 0 ≤ C₁) (hω : 0 ≤ ω) (hl : ε₁ * #P ≤ l)
    (hdiag : ∀ X ⊆ P, ε₁ ≤ (#X : ℝ) / #P → (#(pass ∩ (X ×ˢ X)) : ℝ) ≤
      C₁ * ((#X : ℝ) / #P * ((#X : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2))
    (hrich : ∀ G : Finset (K × K),
      (∀ g ∈ G, g.1 ∈ Us ∧ l ≤ (#(matchSet P g.1 g.2) : ℝ)) →
        ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤ M) :
    ∑ u ∈ Us, (#(largeComparisons P pass u l) : ℝ) ≤ C₁ * ω * M := by
  have hM0 : 0 ≤ M := by simpa using hrich ∅ (by simp)
  rcases P.eq_empty_or_nonempty with rfl | hP
  · have h0 : ∀ u ∈ Us, (#(largeComparisons (∅ : Finset K) pass u l) : ℝ) = 0 := by
      intro u _; simp [largeComparisons, ratioPairs]
    rw [Finset.sum_eq_zero h0]; positivity
  set n : ℝ := (#P : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast card_pos.2 hP
  let τ : K → (K × K) × (K × K) → K := fun u c => c.2.1 - u * c.1.1
  let Ts : K → Finset K := fun u => (largeComparisons P pass u l).image (τ u)
  have hper : ∀ u ∈ Us, (#(largeComparisons P pass u l) : ℝ) ≤
      ∑ t ∈ Ts u, C₁ * ω * (#(matchSet P u t) : ℝ) ^ 2 := by
    intro u _
    set S := largeComparisons P pass u l with hS
    have hfib : #S = ∑ t ∈ Ts u, #(S.filter (fun c => τ u c = t)) :=
      Finset.card_eq_sum_card_fiberwise (fun c hc => Finset.mem_image_of_mem (τ u) hc)
    have hfiber : ∀ t ∈ Ts u, (#(S.filter (fun c => τ u c = t)) : ℝ) ≤
        C₁ * ω * (#(matchSet P u t) : ℝ) ^ 2 := by
      intro t ht
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.1 ht
      have hk : l ≤ (#(matchSet P u (τ u c₀)) : ℝ) := (Finset.mem_filter.1 hc₀).2.2
      set X := matchSet P u (τ u c₀) with hX
      have hXP : X ⊆ P := Finset.filter_subset _ _
      have hinj : #(S.filter (fun c => τ u c = τ u c₀)) ≤ #(pass ∩ (X ×ˢ X)) := by
        refine (Finset.card_le_card ?_).trans (card_fiber_le P pass u (τ u c₀))
        intro c hc
        have hc' := Finset.mem_filter.1 hc
        have hcS := Finset.mem_filter.1 hc'.1
        exact Finset.mem_filter.2 ⟨hcS.1, hcS.2.1, hc'.2⟩
      have hε : ε₁ ≤ (#X : ℝ) / n := by
        rw [le_div_iff₀ hn0]; linarith
      calc (#(S.filter (fun c => τ u c = τ u c₀)) : ℝ) ≤ (#(pass ∩ (X ×ˢ X)) : ℝ) := by
            exact_mod_cast hinj
        _ ≤ C₁ * ((#X : ℝ) / n * ((#X : ℝ) / n)) * (ω * n ^ 2) := hdiag X hXP hε
        _ = C₁ * ω * (#X : ℝ) ^ 2 := by field_simp
    calc (#S : ℝ) = ∑ t ∈ Ts u, (#(S.filter (fun c => τ u c = t)) : ℝ) := by
          rw [hfib]; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum hfiber
  let G : Finset (K × K) := (Us.sigma Ts).image (fun x => (x.1, x.2))
  have hG : ∀ g ∈ G, g.1 ∈ Us ∧ l ≤ (#(matchSet P g.1 g.2) : ℝ) := by
    intro g hg
    obtain ⟨⟨u, t⟩, hx, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨hu, ht⟩ := Finset.mem_sigma.1 hx
    have hu' : u ∈ Us := hu
    have ht' : t ∈ (largeComparisons P pass u l).image (τ u) := ht
    obtain ⟨c₀, hc₀, hc₀t⟩ := Finset.mem_image.1 ht'
    have hk : l ≤ (#(matchSet P u (τ u c₀)) : ℝ) := (Finset.mem_filter.1 hc₀).2.2
    rw [hc₀t] at hk
    exact ⟨hu', hk⟩
  have hsumG : ∑ u ∈ Us, ∑ t ∈ Ts u, C₁ * ω * (#(matchSet P u t) : ℝ) ^ 2 =
      C₁ * ω * ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_image]
    · rw [Finset.sum_sigma]
    · rintro ⟨u, t⟩ - ⟨u', t'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  calc ∑ u ∈ Us, (#(largeComparisons P pass u l) : ℝ)
      ≤ ∑ u ∈ Us, ∑ t ∈ Ts u, C₁ * ω * (#(matchSet P u t) : ℝ) ^ 2 :=
        Finset.sum_le_sum hper
    _ = C₁ * ω * ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 := hsumG
    _ ≤ C₁ * ω * M := mul_le_mul_of_nonneg_left (hrich G hG) (mul_nonneg hC₁ hω)

/-- Every comparison whose first segment passes has a motion with fewer than `l` point
matches or with at least `l`. -/
theorem card_passComparisons_le (P : Finset K) (pass : Finset (K × K)) (u : K) (l : ℝ) :
    #((ratioPairs P u).filter (fun c => c.1 ∈ pass)) ≤
      #(smallComparisons P pass u l) + #(largeComparisons P pass u l) := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
  rcases lt_or_ge (#(matchSet P u (c.2.1 - u * c.1.1)) : ℝ) l with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc1, hc2, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc1, hc2, h⟩)

end Field

section NumberField

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- The same, summed over a set of ratios of height at most `q`: the number of ratios is
at most `exp(7 d² (q + 1))`. -/
theorem sum_card_smallComparisons_le {P : Finset K} {pass : Finset (K × K)}
    {B ω s k₀ q : ℝ} (hB : 0 ≤ B) (hω : 0 ≤ ω) (hs : 1 / 2 ≤ s) (hk₀ : 0 ≤ k₀) (hq : 0 ≤ q)
    (hdiag : ∀ X ⊆ P, (#(pass ∩ (X ×ˢ X)) : ℝ) ≤
      B * ((#X : ℝ) / #P * ((#X : ℝ) / #P)) ^ s * (ω * (#P : ℝ) ^ 2))
    {Us : Finset K} (hUs : ∀ u ∈ Us, rotHeight K u ≤ q) :
    ∑ u ∈ Us, (#(smallComparisons P pass u k₀) : ℝ) ≤
      Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (q + 1)) *
        (B * (k₀ / #P) ^ (2 * s - 1) * (ω * (#P : ℝ) ^ 3)) := by
  have hcard : (#Us : ℝ) ≤ Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (q + 1)) := by
    have hsub : (↑Us : Set K) ⊆ {u : K | rotHeight K u ≤ q} := fun u hu => hUs u hu
    have h1 : #Us ≤ {u : K | rotHeight K u ≤ q}.ncard := by
      rw [← Set.ncard_coe_finset Us]
      exact Set.ncard_le_ncard hsub (height_finite K q)
    have h2 : (#Us : ℝ) ≤ ({u : K | rotHeight K u ≤ q}.ncard : ℝ) := by exact_mod_cast h1
    exact h2.trans (ncard_height_le K hq)
  have hterm0 : 0 ≤ B * (k₀ / #P) ^ (2 * s - 1) * (ω * (#P : ℝ) ^ 3) := by
    have : 0 ≤ (k₀ / (#P : ℝ)) ^ (2 * s - 1) :=
      Real.rpow_nonneg (div_nonneg hk₀ (by positivity)) _
    positivity
  calc ∑ u ∈ Us, (#(smallComparisons P pass u k₀) : ℝ)
      ≤ ∑ _u ∈ Us, B * (k₀ / #P) ^ (2 * s - 1) * (ω * (#P : ℝ) ^ 3) :=
        Finset.sum_le_sum fun u _ => card_smallComparisons_le hB hω hs hk₀ hdiag
    _ = #Us * (B * (k₀ / #P) ^ (2 * s - 1) * (ω * (#P : ℝ) ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hterm0

/-- **The first omission of Section 22.2.** Let the passing pairs satisfy (22.2)
(`PassBound`, of which the third line is used, with `B = R^C₀` and exponent `0.95`), let
the degree of `K` be at most `R^0.1`, and let `R ≥ max(20, C₀)`. Then the comparisons whose
ratio has height at most `R²`, whose first segment passes, and whose motion has fewer than
`n e^{-R⁴}` point matches number at most `ω n³ e^{-R³}`. -/
theorem omission_small_matches {P : Finset K} {pass : Finset (K × K)}
    {ω C₁ C₀ ε₁ ε₂ R : ℝ} (hR : max 20 C₀ ≤ R) (hC₀ : 0 ≤ C₀) (hω : 0 ≤ ω)
    (hd : (finrank ℚ K : ℝ) ≤ R ^ (0.1 : ℝ))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 ε₁ ε₂)
    {Us : Finset K} (hUs : ∀ u ∈ Us, rotHeight K u ≤ R ^ 2) :
    ∑ u ∈ Us, (#(smallComparisons P pass u (#P * Real.exp (-R ^ 4))) : ℝ) ≤
      ω * (#P : ℝ) ^ 3 * Real.exp (-R ^ 3) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [smallComparisons, ratioPairs]
  have hR20 : (20 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hRC : C₀ ≤ R := le_trans (le_max_right _ _) hR
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  have hdiag : ∀ X ⊆ P, (#(pass ∩ (X ×ˢ X)) : ℝ) ≤
      R ^ C₀ * ((#X : ℝ) / #P * ((#X : ℝ) / #P)) ^ (0.95 : ℝ) * (ω * (#P : ℝ) ^ 2) :=
    fun X hX => (hpass X hX X hX).2.2
  have hmain := sum_card_smallComparisons_le (K := K) (k₀ := #P * Real.exp (-R ^ 4))
    (q := R ^ 2) (Real.rpow_nonneg hR0.le C₀) hω (by norm_num : (1 : ℝ) / 2 ≤ 0.95)
    (by positivity) (by positivity) hdiag hUs
  have hk : ((#P : ℝ) * Real.exp (-R ^ 4) / #P) ^ (2 * (0.95 : ℝ) - 1) =
      Real.exp (-R ^ 4 * 0.9) := by
    rw [mul_div_cancel_left₀ _ hn0.ne', Real.exp_mul]
    norm_num
  rw [hk] at hmain
  have hRC₀ : R ^ C₀ ≤ Real.exp (R * C₀) := by
    rw [Real.rpow_def_of_pos hR0]
    apply Real.exp_le_exp.2
    have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hlog hC₀
  have hd2 : (finrank ℚ K : ℝ) ^ 2 ≤ R := by
    have hd0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
    calc (finrank ℚ K : ℝ) ^ 2 ≤ (R ^ (0.1 : ℝ)) ^ 2 := by gcongr
      _ = R ^ (0.2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = R := Real.rpow_one R
  have hexp1 : Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ 2 + 1)) ≤ Real.exp (14 * R ^ 3) := by
    apply Real.exp_le_exp.2
    have h1 : R ^ 2 + 1 ≤ 2 * R ^ 2 := by nlinarith
    have hd20 : 0 ≤ (finrank ℚ K : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul hd2 h1 (by positivity) hR0.le]
  have hn3 : 0 ≤ ω * (#P : ℝ) ^ 3 := by positivity
  have h_a : R * C₀ ≤ R ^ 2 := by nlinarith
  have h_b : R ^ 2 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
  have h_c : 20 * R ^ 3 ≤ R ^ 4 := by
    have : R ^ 4 = R * R ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hR20 (by positivity)
  calc ∑ u ∈ Us, (#(smallComparisons P pass u (#P * Real.exp (-R ^ 4))) : ℝ)
      ≤ Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ 2 + 1)) *
          (R ^ C₀ * Real.exp (-R ^ 4 * 0.9) * (ω * (#P : ℝ) ^ 3)) := hmain
    _ ≤ Real.exp (14 * R ^ 3) *
          (Real.exp (R * C₀) * Real.exp (-R ^ 4 * 0.9) * (ω * (#P : ℝ) ^ 3)) := by gcongr
    _ = ω * (#P : ℝ) ^ 3 * Real.exp (14 * R ^ 3 + R * C₀ + -R ^ 4 * 0.9) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ ω * (#P : ℝ) ^ 3 * Real.exp (-R ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hn3
        apply Real.exp_le_exp.2
        linarith [pow_nonneg hR0.le 3]

/-- **The range of small height in Section 22.2.** "For `h(u) ≤ R^0.2` the same reasoning
allows omission of `k_g < n e^{-R^0.21}`. On the rest of this small-height range, use the
first line of (22.2) and sum `k_g²` by (2.1) [...]. Thus these rotations together cost
`O(ω n³ R^0.21)`."

Hypotheses: the bound (22.2) (`PassBound`, with first threshold `e^{-R^0.32}`, `B = R^C₀`
and exponent `0.95`); the heights of the ratios in `Us` are at most `R^0.2`; the incidence
bound `hrich` for the motions with linear part in `Us` and at least `n e^{-R^0.21}` point
matches, which the manuscript takes from Guth and Katz in the form (2.1), with `c` its
constant; and `hsmall`, which holds for all large `R` when the degree is `R^{o(1)}`.
Conclusion: the comparisons with ratio in `Us` whose first segment passes number at most
`(1 + C₁ c (R^0.21 + 1)) ω n³`. -/
theorem small_height_cost {P : Finset K} {pass : Finset (K × K)} {Us : Finset K}
    {ω C₁ C₀ ε₂ R c : ℝ} (hR : 1 ≤ R) (hC₁ : 0 ≤ C₁) (hω : 0 ≤ ω)
    (hsmall : 7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1) + C₀ * Real.log R ≤
      0.9 * R ^ (0.21 : ℝ))
    (hpass : PassBound P pass ω C₁ (R ^ C₀) 0.95 (Real.exp (-R ^ (0.32 : ℝ))) ε₂)
    (hUs : ∀ u ∈ Us, rotHeight K u ≤ R ^ (0.2 : ℝ))
    (hrich : ∀ G : Finset (K × K),
      (∀ g ∈ G, g.1 ∈ Us ∧
        #P * Real.exp (-R ^ (0.21 : ℝ)) ≤ (#(matchSet P g.1 g.2) : ℝ)) →
        ∑ g ∈ G, (#(matchSet P g.1 g.2) : ℝ) ^ 2 ≤
          c * (#P : ℝ) ^ 3 * (R ^ (0.21 : ℝ) + 1)) :
    ∑ u ∈ Us, (#((ratioPairs P u).filter (fun c => c.1 ∈ pass)) : ℝ) ≤
      (1 + C₁ * c * (R ^ (0.21 : ℝ) + 1)) * (ω * (#P : ℝ) ^ 3) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [ratioPairs]
  have hR0 : 0 < R := by linarith
  have hn0 : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 hP
  set l : ℝ := #P * Real.exp (-R ^ (0.21 : ℝ)) with hl
  -- the motions with few point matches
  have hdiag3 : ∀ X ⊆ P, (#(pass ∩ (X ×ˢ X)) : ℝ) ≤
      R ^ C₀ * ((#X : ℝ) / #P * ((#X : ℝ) / #P)) ^ (0.95 : ℝ) * (ω * (#P : ℝ) ^ 2) :=
    fun X hX => (hpass X hX X hX).2.2
  have hq0 : (0 : ℝ) ≤ R ^ (0.2 : ℝ) := Real.rpow_nonneg hR0.le _
  have hsm := sum_card_smallComparisons_le (K := K) (k₀ := l) (q := R ^ (0.2 : ℝ))
    (Real.rpow_nonneg hR0.le C₀) hω (by norm_num : (1 : ℝ) / 2 ≤ 0.95)
    (by positivity) hq0 hdiag3 hUs
  have hk : (l / #P) ^ (2 * (0.95 : ℝ) - 1) = Real.exp (-R ^ (0.21 : ℝ) * 0.9) := by
    rw [hl, mul_div_cancel_left₀ _ hn0.ne', Real.exp_mul]
    norm_num
  rw [hk] at hsm
  have hn3 : 0 ≤ ω * (#P : ℝ) ^ 3 := by positivity
  have hsm' : ∑ u ∈ Us, (#(smallComparisons P pass u l) : ℝ) ≤ ω * (#P : ℝ) ^ 3 := by
    refine hsm.trans ?_
    have hexp : Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1)) *
        (R ^ C₀ * Real.exp (-R ^ (0.21 : ℝ) * 0.9)) ≤ 1 := by
      have hRC₀ : R ^ C₀ = Real.exp (Real.log R * C₀) := Real.rpow_def_of_pos hR0 C₀
      rw [hRC₀, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    calc Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1)) *
          (R ^ C₀ * Real.exp (-R ^ (0.21 : ℝ) * 0.9) * (ω * (#P : ℝ) ^ 3))
        = (Real.exp (7 * (finrank ℚ K : ℝ) ^ 2 * (R ^ (0.2 : ℝ) + 1)) *
          (R ^ C₀ * Real.exp (-R ^ (0.21 : ℝ) * 0.9))) * (ω * (#P : ℝ) ^ 3) := by ring
      _ ≤ 1 * (ω * (#P : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hexp hn3
      _ = ω * (#P : ℝ) ^ 3 := one_mul _
  -- the motions with many point matches
  have hdiag1 : ∀ X ⊆ P, Real.exp (-R ^ (0.32 : ℝ)) ≤ (#X : ℝ) / #P →
      (#(pass ∩ (X ×ˢ X)) : ℝ) ≤
        C₁ * ((#X : ℝ) / #P * ((#X : ℝ) / #P)) * (ω * (#P : ℝ) ^ 2) :=
    fun X hX h => (hpass X hX X hX).1 h h
  have hεl : Real.exp (-R ^ (0.32 : ℝ)) * #P ≤ l := by
    rw [hl, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    apply Real.exp_le_exp.2
    have : R ^ (0.21 : ℝ) ≤ R ^ (0.32 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    linarith
  have hlg := sum_card_largeComparisons_le (P := P) (pass := pass) (Us := Us) hC₁ hω hεl
    hdiag1 hrich
  -- together
  have hsplit : ∀ u ∈ Us, (#((ratioPairs P u).filter (fun c => c.1 ∈ pass)) : ℝ) ≤
      (#(smallComparisons P pass u l) : ℝ) + (#(largeComparisons P pass u l) : ℝ) := by
    intro u _
    exact_mod_cast card_passComparisons_le P pass u l
  calc ∑ u ∈ Us, (#((ratioPairs P u).filter (fun c => c.1 ∈ pass)) : ℝ)
      ≤ ∑ u ∈ Us, ((#(smallComparisons P pass u l) : ℝ) +
          (#(largeComparisons P pass u l) : ℝ)) := Finset.sum_le_sum hsplit
    _ = ∑ u ∈ Us, (#(smallComparisons P pass u l) : ℝ) +
          ∑ u ∈ Us, (#(largeComparisons P pass u l) : ℝ) := Finset.sum_add_distrib
    _ ≤ ω * (#P : ℝ) ^ 3 + C₁ * ω * (c * (#P : ℝ) ^ 3 * (R ^ (0.21 : ℝ) + 1)) :=
        add_le_add hsm' hlg
    _ = (1 + C₁ * c * (R ^ (0.21 : ℝ) + 1)) * (ω * (#P : ℝ) ^ 3) := by ring

end NumberField

end ArithmeticRigidity.AssertionB

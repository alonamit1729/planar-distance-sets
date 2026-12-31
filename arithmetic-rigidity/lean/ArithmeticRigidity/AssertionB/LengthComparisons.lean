/-
Section 21.3 of Price's manuscript (Hexagon 2612.03581v1), the last step of the count of bad
segments: comparisons of segments of equal length through few multipliers.

"This follows from the first equality of (21.5), since `ev(C)` is fixed for `s, t, C`. The two
choices of `v₀` correspond to the direct and reversing isometries.
   For any fixed multiplier and orientation, point multiplicities sum to `n²` over translations.
Those below `n exp(−L^{3τ})` thus contribute `o(n³)` comparisons over (21.6). All motions above
that threshold in both orientations together cost `O(n³(1 + L^{3τ}))` by (2.1) and §9.1. If `B₀`
bad segments remain, Cauchy–Schwarz on lengths yields
                          `B₀² ≪ D(P) n³ (1 + L^{3τ}) = o(n⁴).`"

Here the multipliers form any finite set `Λ`, and the threshold is any `T` with `2 ≤ T ≤ n`. A
reversing motion `z ↦ u z̄ + t` of `P` is a direct motion from `P̄` to `P`, so the bound (2.1) of
Guth and Katz for the set `P ∪ P̄` of at most `2n` points covers both orientations
(`RichMotionTail`, a theorem by `GuthKatzBound.lean`). With `T = n exp(−L^{3τ})` the bound of
`sq_card_le_of_compared` is `D(P) n³ (2 |Λ| exp(−L^{3τ}) + 16 C (4 + 6 log 2 + 6 L^{3τ}))`.

* `revMatchSet`, `Compared`: the points matched by a reversing motion; two segments compared by
  a multiplier, directly or reversing.
* `card_direct_le`, `card_reverse_le`: the comparisons with a given multiplier and orientation
  number at most `∑_t m_t²` over the translations `t`, `m_t` the number of point matches.
* `sum_card_revMatchSet_le`, `sum_sq_le_poor_add_rich`: the multiplicities add up to at most
  `n²`, so the motions with fewer than `T` matches contribute at most `T n²`.
* `card_matchSet_le_union`, `card_revMatchSet_le_union`: motions of both kinds of `P` are motions
  of `P ∪ P̄`.
* `sq_card_le_of_compared`: **the last step of Section 21.3**,
  `|S|² ≤ D(P) (2 |Λ| T n² + 16 C n³ (4 + 6 log(2n/T)))`.
-/
import ArithmeticRigidity.AssertionB.RichMotions
import ArithmeticRigidity.Defs

open Finset ComplexConjugate

namespace ArithmeticRigidity.AssertionB

open ArithmeticRigidity

/-- The points `z` of `P` that the reversing motion `z ↦ u z̄ + t` maps into `P`. -/
noncomputable def revMatchSet (P : Finset ℂ) (u t : ℂ) : Finset ℂ :=
  P.filter fun z => u * conj z + t ∈ P

/-- Two segments `σ = (p, q)` and `τ = (p′, q′)` are compared by the multiplier `u`, directly or
reversing: `q′ − p′ = u (q − p)` or `q′ − p′ = u (q − p)‾`. -/
def Compared (u : ℂ) (σ τ : ℂ × ℂ) : Prop :=
  τ.2 - τ.1 = u * (σ.2 - σ.1) ∨ τ.2 - τ.1 = u * conj (σ.2 - σ.1)

/-- For a fixed multiplier `u`, the numbers of point matches of the reversing motions
`z ↦ u z̄ + t` add up to at most `|P|²`. -/
theorem sum_card_revMatchSet_le (P : Finset ℂ) (u : ℂ) (Ts : Finset ℂ) :
    ∑ t ∈ Ts, #(revMatchSet P u t) ≤ #P ^ 2 := by
  rw [← Finset.card_sigma]
  have hmaps : Set.MapsTo (fun x : (_ : ℂ) × ℂ => (x.2, u * conj x.2 + x.1))
      (Ts.sigma (fun t => revMatchSet P u t) : Set ((_ : ℂ) × ℂ)) (P ×ˢ P : Finset (ℂ × ℂ)) := by
    rintro ⟨t, z⟩ hx
    have hx' := (Finset.mem_sigma.1 (Finset.mem_coe.1 hx)).2
    simp only [revMatchSet, mem_filter] at hx'
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨hx'.1, hx'.2⟩
  have hinj : Set.InjOn (fun x : (_ : ℂ) × ℂ => (x.2, u * conj x.2 + x.1))
      (Ts.sigma (fun t => revMatchSet P u t) : Set ((_ : ℂ) × ℂ)) := by
    rintro ⟨t, z⟩ - ⟨t', z'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hz, ht⟩ := h
    subst hz
    have : t = t' := by linear_combination ht
    subst this
    rfl
  calc #(Ts.sigma (fun t => revMatchSet P u t)) ≤ #(P ×ˢ P) := card_le_card_of_injOn _ hmaps hinj
    _ = #P ^ 2 := by rw [card_product]; ring

/-- The direct comparisons with multiplier `u` among segments of `P`: at most the sum of the
squares of the numbers of point matches of the motions `z ↦ u z + t`. -/
theorem card_direct_le (P : Finset ℂ) {S : Finset (ℂ × ℂ)} (hS : S ⊆ P ×ˢ P) (u : ℂ) :
    #((S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * (x.1.2 - x.1.1)) ≤
      ∑ t ∈ (P ×ˢ P).image (fun pq => pq.2 - u * pq.1), #(matchSet P u t) ^ 2 := by
  set Ts := (P ×ˢ P).image (fun pq => pq.2 - u * pq.1)
  have hmaps : Set.MapsTo (fun x : (ℂ × ℂ) × (ℂ × ℂ) => (⟨x.2.1 - u * x.1.1, x.1⟩ : Σ _ : ℂ, ℂ × ℂ))
      ((S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * (x.1.2 - x.1.1) : Set ((ℂ × ℂ) × (ℂ × ℂ)))
      (Ts.sigma fun t => matchSet P u t ×ˢ matchSet P u t) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hx
    rw [mem_coe, mem_filter, mem_product] at hx
    obtain ⟨⟨hσ, hτ⟩, h⟩ := hx
    have hσ' := mem_product.1 (hS hσ)
    have hτ' := mem_product.1 (hS hτ)
    simp only [mem_coe, mem_sigma, mem_product, matchSet, mem_filter]
    refine ⟨mem_image.2 ⟨(p, p'), mem_product.2 ⟨hσ'.1, hτ'.1⟩, rfl⟩, ⟨hσ'.1, ?_⟩, hσ'.2, ?_⟩
    · have : u * p + (p' - u * p) = p' := by ring
      rw [this]; exact hτ'.1
    · have : u * q + (p' - u * p) = q' := by linear_combination -h
      rw [this]; exact hτ'.2
  have hinj : Set.InjOn (fun x : (ℂ × ℂ) × (ℂ × ℂ) => (⟨x.2.1 - u * x.1.1, x.1⟩ : Σ _ : ℂ, ℂ × ℂ))
      ((S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * (x.1.2 - x.1.1) : Set ((ℂ × ℂ) × (ℂ × ℂ))) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hx ⟨⟨p₁, q₁⟩, ⟨p₁', q₁'⟩⟩ hx' he
    rw [mem_coe, mem_filter] at hx hx'
    simp only [Sigma.mk.inj_iff] at he
    obtain ⟨h1, h2⟩ := he
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp (eq_of_heq h2)
    have hp : p' = p₁' := by linear_combination h1
    subst hp
    have hq : q' = q₁' := by linear_combination hx.2 - hx'.2
    subst hq
    rfl
  calc _ ≤ #(Ts.sigma fun t => matchSet P u t ×ˢ matchSet P u t) :=
        card_le_card_of_injOn _ hmaps hinj
    _ = _ := by rw [card_sigma]; simp only [card_product, sq]

/-- The reversing comparisons with multiplier `u` among segments of `P`: at most the sum of the
squares of the numbers of point matches of the reversing motions `z ↦ u z̄ + t`. -/
theorem card_reverse_le (P : Finset ℂ) {S : Finset (ℂ × ℂ)} (hS : S ⊆ P ×ˢ P) (u : ℂ) :
    #((S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * conj (x.1.2 - x.1.1)) ≤
      ∑ t ∈ (P ×ˢ P).image (fun pq => pq.2 - u * conj pq.1), #(revMatchSet P u t) ^ 2 := by
  set Ts := (P ×ˢ P).image (fun pq => pq.2 - u * conj pq.1)
  have hmaps : Set.MapsTo
      (fun x : (ℂ × ℂ) × (ℂ × ℂ) => (⟨x.2.1 - u * conj x.1.1, x.1⟩ : Σ _ : ℂ, ℂ × ℂ))
      ((S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * conj (x.1.2 - x.1.1) :
        Set ((ℂ × ℂ) × (ℂ × ℂ)))
      (Ts.sigma fun t => revMatchSet P u t ×ˢ revMatchSet P u t) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hx
    rw [mem_coe, mem_filter, mem_product] at hx
    obtain ⟨⟨hσ, hτ⟩, h⟩ := hx
    have hσ' := mem_product.1 (hS hσ)
    have hτ' := mem_product.1 (hS hτ)
    simp only [mem_coe, mem_sigma, mem_product, revMatchSet, mem_filter]
    refine ⟨mem_image.2 ⟨(p, p'), mem_product.2 ⟨hσ'.1, hτ'.1⟩, rfl⟩, ⟨hσ'.1, ?_⟩, hσ'.2, ?_⟩
    · have : u * conj p + (p' - u * conj p) = p' := by ring
      rw [this]; exact hτ'.1
    · have h' : q' - p' = u * (conj q - conj p) := by rw [← map_sub]; exact h
      have : u * conj q + (p' - u * conj p) = q' := by linear_combination -h'
      rw [this]; exact hτ'.2
  have hinj : Set.InjOn
      (fun x : (ℂ × ℂ) × (ℂ × ℂ) => (⟨x.2.1 - u * conj x.1.1, x.1⟩ : Σ _ : ℂ, ℂ × ℂ))
      ((S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * conj (x.1.2 - x.1.1) :
        Set ((ℂ × ℂ) × (ℂ × ℂ))) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ hx ⟨⟨p₁, q₁⟩, ⟨p₁', q₁'⟩⟩ hx' he
    rw [mem_coe, mem_filter] at hx hx'
    simp only [Sigma.mk.inj_iff] at he
    obtain ⟨h1, h2⟩ := he
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp (eq_of_heq h2)
    have hp : p' = p₁' := by linear_combination h1
    subst hp
    have hq : q' = q₁' := by linear_combination hx.2 - hx'.2
    subst hq
    rfl
  calc _ ≤ #(Ts.sigma fun t => revMatchSet P u t ×ˢ revMatchSet P u t) :=
        card_le_card_of_injOn _ hmaps hinj
    _ = _ := by rw [card_sigma]; simp only [card_product, sq]

/-- **Poor and rich motions**: if numbers `m_t` add up to at most `n²`, the squares of those
below `T` add up to at most `T n²`. -/
theorem sum_sq_le_poor_add_rich {Ts : Finset ℂ} (m : ℂ → ℕ) {N : ℕ}
    (hsum : ∑ t ∈ Ts, m t ≤ N) {T : ℝ} (hT : 0 ≤ T) :
    ∑ t ∈ Ts, ((m t : ℝ)) ^ 2 ≤ T * N + ∑ t ∈ Ts.filter (fun t => T ≤ m t), ((m t : ℝ)) ^ 2 := by
  rw [← sum_filter_add_sum_filter_not Ts (fun t => T ≤ (m t : ℝ)), add_comm]
  refine add_le_add ?_ le_rfl
  calc ∑ t ∈ Ts.filter (fun t => ¬ T ≤ (m t : ℝ)), ((m t : ℝ)) ^ 2
      ≤ ∑ t ∈ Ts.filter (fun t => ¬ T ≤ (m t : ℝ)), T * m t := by
        refine sum_le_sum fun t ht => ?_
        have h1 := (mem_filter.1 ht).2
        have h0 : (0 : ℝ) ≤ m t := Nat.cast_nonneg _
        nlinarith
    _ ≤ ∑ t ∈ Ts, T * m t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = T * ∑ t ∈ Ts, (m t : ℝ) := by rw [mul_sum]
    _ ≤ T * N := by
        refine mul_le_mul_of_nonneg_left ?_ hT
        exact_mod_cast hsum

theorem card_matchSet_le_union (P : Finset ℂ) (u t : ℂ) :
    #(matchSet P u t) ≤ #(matchSet (P ∪ P.image conj) u t) := by
  refine card_le_card fun z hz => ?_
  simp only [matchSet, mem_filter, mem_union] at hz ⊢
  exact ⟨Or.inl hz.1, Or.inl hz.2⟩

theorem card_revMatchSet_le_union (P : Finset ℂ) (u t : ℂ) :
    #(revMatchSet P u t) ≤ #(matchSet (P ∪ P.image conj) u t) := by
  have hinj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
  rw [← card_image_of_injective _ hinj]
  refine card_le_card fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
  simp only [revMatchSet, mem_filter] at hz
  simp only [matchSet, mem_filter, mem_union, mem_image]
  exact ⟨Or.inr ⟨z, hz.1, rfl⟩, Or.inl hz.2⟩

/-- **Comparisons of segments of equal length through few multipliers (Section 21.3).** Let `S`
be a set of segments `(p, q)`, `p ≠ q`, of a finite set `P` of complex numbers, and `Λ` a finite
set of multipliers such that any two segments of `S` of equal length are compared by one of them,
directly or reversing. With the bound of Guth and Katz for `P ∪ P̄` and any `2 ≤ T ≤ |P|`,
`|S|² ≤ D(P) (2 |Λ| T |P|² + 16 C |P|³ (4 + 6 log(2|P|/T)))`. -/
theorem sq_card_le_of_compared {P : Finset ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hGK : RichMotionTail (P ∪ P.image conj) C) {S : Finset (ℂ × ℂ)} (hS : S ⊆ P.offDiag)
    (Λ : Finset ℂ)
    (hΛ : ∀ σ ∈ S, ∀ τ ∈ S, dist σ.1 σ.2 = dist τ.1 τ.2 → ∃ u ∈ Λ, Compared u σ τ)
    {T : ℝ} (hT : 2 ≤ T) (hTn : T ≤ #P) :
    (#S : ℝ) ^ 2 ≤ D P * (2 * #Λ * T * #P ^ 2 +
      16 * C * #P ^ 3 * (4 + 6 * Real.log (2 * #P / T))) := by
  set Q := P ∪ P.image conj with hQ
  have hSP : S ⊆ P ×ˢ P := fun x hx => by
    have := mem_offDiag.1 (hS hx)
    exact mem_product.2 ⟨this.1, this.2.1⟩
  -- Cauchy–Schwarz on lengths
  set E := (S ×ˢ S).filter fun x => dist x.1.1 x.1.2 = dist x.2.1 x.2.2 with hEdef
  have hmaps : Set.MapsTo (fun σ : ℂ × ℂ => dist σ.1 σ.2) S (distSet P) := fun σ hσ =>
    mem_image_of_mem _ (hS hσ)
  have hcard : #S = ∑ d ∈ distSet P, #(S.filter fun σ => dist σ.1 σ.2 = d) :=
    card_eq_sum_card_fiberwise hmaps
  have hmapsE : Set.MapsTo (fun x : (ℂ × ℂ) × (ℂ × ℂ) => dist x.1.1 x.1.2) E (distSet P) :=
    fun x hx => hmaps (mem_product.1 (mem_filter.1 hx).1).1
  have hcardE : #E = ∑ d ∈ distSet P, #(S.filter fun σ => dist σ.1 σ.2 = d) ^ 2 := by
    rw [card_eq_sum_card_fiberwise hmapsE]
    refine sum_congr rfl fun d _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨σ, τ⟩
    simp only [hEdef, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
  have hCS : (#S : ℝ) ^ 2 ≤ D P * #E := by
    have := sq_sum_le_card_mul_sum_sq (s := distSet P)
      (f := fun d => (#(S.filter fun σ => dist σ.1 σ.2 = d) : ℝ))
    rw [hcard, hcardE]
    push_cast
    exact this
  -- every comparison has a multiplier of absolute value 1
  set Λ₁ := Λ.filter fun u => ‖u‖ = 1 with hΛ₁
  set dir : ℂ → Finset ((ℂ × ℂ) × (ℂ × ℂ)) := fun u =>
    (S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * (x.1.2 - x.1.1) with hdir
  set rev : ℂ → Finset ((ℂ × ℂ) × (ℂ × ℂ)) := fun u =>
    (S ×ˢ S).filter fun x => x.2.2 - x.2.1 = u * conj (x.1.2 - x.1.1) with hrev
  have hEsub : E ⊆ Λ₁.biUnion fun u => dir u ∪ rev u := by
    rintro ⟨σ, τ⟩ hx
    simp only [hEdef, mem_filter, mem_product] at hx
    obtain ⟨⟨hσ, hτ⟩, hd⟩ := hx
    obtain ⟨u, hu, hc⟩ := hΛ σ hσ τ hτ hd
    have hne : σ.2 - σ.1 ≠ 0 := sub_ne_zero.2 (Ne.symm (mem_offDiag.1 (hS hσ)).2.2)
    have hn : ‖σ.2 - σ.1‖ ≠ 0 := norm_ne_zero_iff.2 hne
    have hlen : ‖τ.2 - τ.1‖ = ‖σ.2 - σ.1‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm τ.2, dist_comm σ.2]
      exact hd.symm
    have hu1 : ‖u‖ = 1 := by
      refine mul_right_cancel₀ hn ?_
      rcases hc with h | h
      · rw [one_mul, ← norm_mul, ← h, hlen]
      · rw [one_mul, ← Complex.norm_conj (σ.2 - σ.1), ← norm_mul, ← h, hlen,
          Complex.norm_conj]
    refine mem_biUnion.2 ⟨u, mem_filter.2 ⟨hu, hu1⟩, ?_⟩
    rcases hc with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨hσ, hτ⟩, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_product.2 ⟨hσ, hτ⟩, h⟩)
  have hE_le : (#E : ℝ) ≤ ∑ u ∈ Λ₁, ((#(dir u) : ℝ) + #(rev u)) := by
    have h1 := card_le_card hEsub
    have h2 := card_biUnion_le (s := Λ₁) (t := fun u => dir u ∪ rev u)
    have h3 : ∑ u ∈ Λ₁, #(dir u ∪ rev u) ≤ ∑ u ∈ Λ₁, (#(dir u) + #(rev u)) :=
      sum_le_sum fun u _ => card_union_le _ _
    exact_mod_cast h1.trans (h2.trans h3)
  -- poor and rich motions, for each multiplier
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set Ts : ℂ → Finset ℂ := fun u => (P ×ˢ P).image (fun pq => pq.2 - u * pq.1) with hTs
  set Ts' : ℂ → Finset ℂ := fun u => (P ×ˢ P).image (fun pq => pq.2 - u * conj pq.1) with hTs'
  set Rd : ℂ → Finset ℂ := fun u => (Ts u).filter fun t => T ≤ (#(matchSet P u t) : ℝ)
    with hRd
  set Rr : ℂ → Finset ℂ := fun u => (Ts' u).filter fun t => T ≤ (#(revMatchSet P u t) : ℝ)
    with hRr
  have hdir_le : ∀ u, (#(dir u) : ℝ) ≤
      T * #P ^ 2 + ∑ t ∈ Rd u, (#(matchSet Q u t) : ℝ) ^ 2 := by
    intro u
    have h1 : (#(dir u) : ℝ) ≤ ∑ t ∈ Ts u, (#(matchSet P u t) : ℝ) ^ 2 := by
      exact_mod_cast card_direct_le P hSP u
    have h2 := sum_sq_le_poor_add_rich (Ts := Ts u) (fun t => #(matchSet P u t))
      (sum_card_matchSet_le P u (Ts u)) hT0
    have h3 : ∑ t ∈ Rd u, (#(matchSet P u t) : ℝ) ^ 2 ≤
        ∑ t ∈ Rd u, (#(matchSet Q u t) : ℝ) ^ 2 :=
      sum_le_sum fun t _ => by
        have := card_matchSet_le_union P u t
        gcongr
    push_cast at h2
    linarith
  have hrev_le : ∀ u, (#(rev u) : ℝ) ≤
      T * #P ^ 2 + ∑ t ∈ Rr u, (#(matchSet Q u t) : ℝ) ^ 2 := by
    intro u
    have h1 : (#(rev u) : ℝ) ≤ ∑ t ∈ Ts' u, (#(revMatchSet P u t) : ℝ) ^ 2 := by
      exact_mod_cast card_reverse_le P hSP u
    have h2 := sum_sq_le_poor_add_rich (Ts := Ts' u) (fun t => #(revMatchSet P u t))
      (sum_card_revMatchSet_le P u (Ts' u)) hT0
    have h3 : ∑ t ∈ Rr u, (#(revMatchSet P u t) : ℝ) ^ 2 ≤
        ∑ t ∈ Rr u, (#(matchSet Q u t) : ℝ) ^ 2 :=
      sum_le_sum fun t _ => by
        have := card_revMatchSet_le_union P u t
        gcongr
    push_cast at h2
    linarith
  -- the rich motions, by the bound of Guth and Katz for `Q`
  have hTQ : T ≤ #Q := hTn.trans (by exact_mod_cast card_le_card subset_union_left)
  have hrich : ∀ R : ℂ → Finset ℂ, (∀ u ∈ Λ₁, ∀ t ∈ R u, T ≤ (#(matchSet Q u t) : ℝ)) →
      ∑ u ∈ Λ₁, ∑ t ∈ R u, (#(matchSet Q u t) : ℝ) ^ 2 ≤
        C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / T)) := by
    intro R hR
    set G : Finset (ℂ × ℂ) := (Λ₁.sigma R).image fun x => (x.1, x.2) with hG
    have hinj : Set.InjOn (fun x : (_ : ℂ) × ℂ => (x.1, x.2)) (Λ₁.sigma R : Set _) := by
      rintro ⟨u, t⟩ - ⟨u', t'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have hsum : ∑ g ∈ G, (#(matchSet Q g.1 g.2) : ℝ) ^ 2 =
        ∑ u ∈ Λ₁, ∑ t ∈ R u, (#(matchSet Q u t) : ℝ) ^ 2 := by
      rw [hG, sum_image hinj, sum_sigma]
    rw [← hsum]
    have hGK' : RichMotionTail (Q.image (RingHom.id ℂ)) C := by simpa using hGK
    refine sum_sq_matchSet_le_of_tail (RingHom.id ℂ) hC hGK' hT hTQ G fun g hg => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    obtain ⟨hu, ht⟩ := mem_sigma.1 hx
    exact ⟨by simpa using (mem_filter.1 hu).2, hR _ hu _ ht⟩
  have hRd : ∀ u ∈ Λ₁, ∀ t ∈ Rd u, T ≤ (#(matchSet Q u t) : ℝ) := fun u _ t ht =>
    (mem_filter.1 ht).2.trans (by exact_mod_cast card_matchSet_le_union P u t)
  have hRr : ∀ u ∈ Λ₁, ∀ t ∈ Rr u, T ≤ (#(matchSet Q u t) : ℝ) := fun u _ t ht =>
    (mem_filter.1 ht).2.trans (by exact_mod_cast card_revMatchSet_le_union P u t)
  have hrd := hrich Rd hRd
  have hrr := hrich Rr hRr
  have htot : (#E : ℝ) ≤ 2 * #Λ₁ * T * #P ^ 2 +
      2 * (C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / T))) := by
    refine hE_le.trans ?_
    calc ∑ u ∈ Λ₁, ((#(dir u) : ℝ) + #(rev u))
        ≤ ∑ u ∈ Λ₁, (2 * (T * #P ^ 2) + (∑ t ∈ Rd u, (#(matchSet Q u t) : ℝ) ^ 2 +
            ∑ t ∈ Rr u, (#(matchSet Q u t) : ℝ) ^ 2)) :=
          sum_le_sum fun u _ => by linarith [hdir_le u, hrev_le u]
      _ = 2 * #Λ₁ * T * #P ^ 2 + (∑ u ∈ Λ₁, ∑ t ∈ Rd u, (#(matchSet Q u t) : ℝ) ^ 2 +
            ∑ u ∈ Λ₁, ∑ t ∈ Rr u, (#(matchSet Q u t) : ℝ) ^ 2) := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by linarith
  -- the final arithmetic
  have hn : (0 : ℝ) < #P := by linarith
  have hQ2 : (#Q : ℝ) ≤ 2 * #P := by
    have h1 : #Q ≤ #P + #(P.image conj) := card_union_le P (P.image conj)
    have h2 := card_image_le (s := P) (f := conj)
    have : #Q ≤ 2 * #P := by omega
    exact_mod_cast this
  have hQT : 1 ≤ (#Q : ℝ) / T := (one_le_div (by linarith)).2 hTQ
  have hlog : Real.log (#Q / T) ≤ Real.log (2 * #P / T) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right hQ2 hT0)
  have hlog0 : 0 ≤ Real.log (#Q / T) := Real.log_nonneg hQT
  have hQ3 : (#Q : ℝ) ^ 3 ≤ 8 * #P ^ 3 := by
    have : (#Q : ℝ) ^ 3 ≤ (2 * #P) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ2 3
    linarith
  have hfin : C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / T)) ≤
      8 * C * #P ^ 3 * (4 + 6 * Real.log (2 * #P / T)) := by
    have h1 : C * (#Q : ℝ) ^ 3 ≤ 8 * C * #P ^ 3 := by nlinarith
    have h2 : (4 + 6 * Real.log (#Q / T)) ≤ 4 + 6 * Real.log (2 * #P / T) := by linarith
    calc C * (#Q : ℝ) ^ 3 * (4 + 6 * Real.log (#Q / T))
        ≤ 8 * C * #P ^ 3 * (4 + 6 * Real.log (#Q / T)) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hΛ₁ : (#Λ₁ : ℝ) ≤ #Λ := by exact_mod_cast card_filter_le _ _
  have hD : (0 : ℝ) ≤ D P := Nat.cast_nonneg _
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ hD)
  have : 2 * (#Λ₁ : ℝ) * T * #P ^ 2 ≤ 2 * #Λ * T * #P ^ 2 := by
    have : (0 : ℝ) ≤ T * #P ^ 2 := by positivity
    nlinarith
  linarith

end ArithmeticRigidity.AssertionB

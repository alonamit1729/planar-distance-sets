/-
The end of Section 18.2 of Price's manuscript (Hexagon 2612.03581v1): Proposition 18.1 from the
order patterns of Sections 16 and 17 and the lists of levels of Section 18.1.

"The orders at all finite places determine the principal fractional ideal of a displacement by
unique factorization of ideals. Thus outside the combined exclusions, this ideal has at most
`exp(2L^γ)` possibilities per squared length. There are at most `exp(O_A(dW))` choices of
log-size intervals at all embeddings by §18.1. Given these choices and one realizing
displacement `v`, any other `v′` has `v′/v` a unit of `𝒪_K`, of modulus at most `e` at every
embedding. The number of such units is at most `exp(O(d²))` uniformly."

"We may keep just segments passing in both orders, losing `o(n²)` segments. The set `M` of their
displacements has size at most `n exp(3L^γ)` by summing over lengths. Delete vertices of `U`
missing more than `|U|/4` neighbors in this relation, counting the diagonal as missing. This
leaves `V` of size `(1 − o(1))n`. For `x, y ∈ V` at least `|U|/2` points `z ∈ U` give both
`x − z, y − z ∈ M`, providing distinct representations of `x − y` in `M − M`. Thus
`|V − V| ≤ 2|M|²/|U|`, giving (18.1)." (Section 18.2)

* `card_sub_wellJoined_mul_le`, `card_sdiff_wellJoined_mul_le`,
  `card_offDiag_sdiff_bothOrders_le`: the graph argument (`|V − V| |U| ≤ 2|M|²`), the deleted
  points, and the cost of keeping the segments passing in both orders.
* `isIntegral_div_of_orderVector_eq`: the orders at all finite places determine the principal
  fractional ideal.
* `card_displacementSet_le`: the count of displacements, summed over the lengths, with the count
  of units of modulus at most `e` of `FixedIdeal.lean`.
* `OrderPatterns`: what Sections 16 and 17 and Section 18.1 give Section 18.2, as a statement;
  `PatternCount.lean` proves it (`orderPatterns_of_sections`) from Propositions 16.1 and 17.1
  and the lists of Section 18.1.
* `smallDifferenceSets_of_orderPatterns`: **Proposition 18.1** (`SmallDifferenceSets` of
  `HeightCompression.lean`) from `OrderPatterns`, through `SmallDifferenceSetsInField`, the
  proposition as the manuscript states it, for points of the field.
* `exists_compressed_of_patterns`: Proposition 21.1 with Section 21.5 on the theorem of
  Sanders, `OrderPatterns` and the elimination estimates (19.1) and (19.2).
-/
import ArithmeticRigidity.AssertionB.FixedIdeal
import ArithmeticRigidity.AssertionB.HeightAssertion

open Finset Module NumberField
open scoped Pointwise WithZero

namespace ArithmeticRigidity.AssertionB

section Graph

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The displacements `y − x` of a set of ordered pairs `(x, y)`. -/
def displacementSet (S : Finset (G × G)) : Finset G := S.image fun p => p.2 - p.1

/-- The segments of `S` that pass in both orders. -/
def bothOrders (S : Finset (G × G)) : Finset (G × G) := S.filter fun p => p.swap ∈ S

/-- The points `z` of `U` that `x` misses in the relation `S`, counting `x` itself. -/
def missedPoints (U : Finset G) (S : Finset (G × G)) (x : G) : Finset G :=
  U.filter fun z => z = x ∨ (x, z) ∉ S

/-- The points of `U` that miss at most `|U|/4` points of `U` in the relation `S`. -/
def wellJoined (U : Finset G) (S : Finset (G × G)) : Finset G :=
  U.filter fun x => 4 * #(missedPoints U S x) ≤ #U

omit [AddCommGroup G] in
theorem bothOrders_subset (S : Finset (G × G)) : bothOrders S ⊆ S := filter_subset _ _

omit [AddCommGroup G] in
theorem swap_mem_bothOrders {S : Finset (G × G)} {p : G × G} (hp : p ∈ bothOrders S) :
    p.swap ∈ bothOrders S := by
  rw [bothOrders, mem_filter] at hp ⊢
  exact ⟨hp.2, by rw [Prod.swap_swap]; exact hp.1⟩

omit [AddCommGroup G] in
/-- Keeping the segments that pass in both orders at most doubles the missing segments. -/
theorem card_offDiag_sdiff_bothOrders_le (U : Finset G) (S : Finset (G × G)) :
    #(U.offDiag \ bothOrders S) ≤ 2 * #(U.offDiag \ S) := by
  have hsub : U.offDiag \ bothOrders S ⊆
      (U.offDiag \ S) ∪ (U.offDiag \ S).image Prod.swap := by
    intro p hp
    rw [mem_sdiff] at hp
    obtain ⟨hpU, hpB⟩ := hp
    by_cases hS : p ∈ S
    · have hsw : p.swap ∉ S := fun h => hpB (mem_filter.2 ⟨hS, h⟩)
      refine mem_union_right _ (mem_image.2 ⟨p.swap, mem_sdiff.2 ⟨?_, hsw⟩, Prod.swap_swap p⟩)
      rw [mem_offDiag] at hpU ⊢
      exact ⟨hpU.2.1, hpU.1, fun h => hpU.2.2 h.symm⟩
    · exact mem_union_left _ (mem_sdiff.2 ⟨hpU, hS⟩)
  calc #(U.offDiag \ bothOrders S) ≤ #((U.offDiag \ S) ∪ (U.offDiag \ S).image Prod.swap) :=
        card_le_card hsub
    _ ≤ #(U.offDiag \ S) + #((U.offDiag \ S).image Prod.swap) := card_union_le _ _
    _ ≤ #(U.offDiag \ S) + #(U.offDiag \ S) := Nat.add_le_add_left card_image_le _
    _ = 2 * #(U.offDiag \ S) := by ring

/-- If every element of `X` has at least `k` representations as a difference of two elements
of `M`, then `|X| k ≤ |M|²`. -/
theorem card_mul_le_of_reps (X M : Finset G) (k : ℕ)
    (h : ∀ w ∈ X, k ≤ #((M ×ˢ M).filter fun q => q.1 - q.2 = w)) : #X * k ≤ #M ^ 2 := by
  calc #X * k = ∑ _w ∈ X, k := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ X, #((M ×ˢ M).filter fun q => q.1 - q.2 = w) := sum_le_sum h
    _ = #((M ×ˢ M).filter fun q => q.1 - q.2 ∈ X) :=
        sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ #(M ×ˢ M) := card_filter_le _ _
    _ = #M ^ 2 := by rw [card_product, sq]

/-- Two points that each miss at most `|U|/4` points of `U` have at least `|U|/2` common
neighbours `z`, and these give distinct representations `x − y = (x − z) − (y − z)` with
`x − z, y − z` displacements of the symmetric relation `S`. -/
theorem card_le_two_mul_reps {U : Finset G} {S : Finset (G × G)}
    (hsymm : ∀ p ∈ S, p.swap ∈ S) {x y : G} (hx : x ∈ wellJoined U S)
    (hy : y ∈ wellJoined U S) :
    #U ≤ 2 * #((displacementSet S ×ˢ displacementSet S).filter fun q => q.1 - q.2 = x - y) := by
  rw [wellJoined, mem_filter] at hx hy
  obtain ⟨T, hT⟩ : ∃ T, T = U \ (missedPoints U S x ∪ missedPoints U S y) := ⟨_, rfl⟩
  have hTc : #U ≤ 2 * #T := by
    have h1 : #U ≤ #T + #(missedPoints U S x ∪ missedPoints U S y) := by
      rw [hT]
      exact card_le_card_sdiff_add_card
    have h2 := card_union_le (missedPoints U S x) (missedPoints U S y)
    omega
  have hmem : ∀ z ∈ T, ∀ w ∈ ({x, y} : Finset G), w - z ∈ displacementSet S := by
    intro z hz w hw
    rw [hT, mem_sdiff, mem_union] at hz
    obtain ⟨hzU, hzm⟩ := hz
    have hwz : (w, z) ∈ S := by
      rcases mem_insert.1 hw with rfl | hw'
      · by_contra hc
        exact hzm (Or.inl (mem_filter.2 ⟨hzU, Or.inr hc⟩))
      · rw [mem_singleton] at hw'
        subst hw'
        by_contra hc
        exact hzm (Or.inr (mem_filter.2 ⟨hzU, Or.inr hc⟩))
    exact mem_image.2 ⟨(z, w), hsymm _ hwz, rfl⟩
  have hinj : Set.InjOn (fun z => (x - z, y - z)) T := by
    intro z₁ _ z₂ _ h
    have h1 : x - z₁ = x - z₂ := congrArg Prod.fst h
    exact sub_right_injective h1
  have hsub : T.image (fun z => (x - z, y - z)) ⊆
      (displacementSet S ×ˢ displacementSet S).filter fun q => q.1 - q.2 = x - y := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
    refine mem_filter.2 ⟨mem_product.2 ⟨hmem z hz x (mem_insert_self _ _),
      hmem z hz y (mem_insert_of_mem (mem_singleton_self _))⟩, ?_⟩
    simp only
    abel
  calc #U ≤ 2 * #T := hTc
    _ = 2 * #(T.image fun z => (x - z, y - z)) := by rw [card_image_of_injOn hinj]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hsub)

/-- **The difference set of the well-joined points**: `|V − V| |U| ≤ 2|M|²`, where `M` is the
set of displacements of the symmetric relation `S`. -/
theorem card_sub_wellJoined_mul_le (U : Finset G) {S : Finset (G × G)}
    (hsymm : ∀ p ∈ S, p.swap ∈ S) :
    #(wellJoined U S - wellJoined U S) * #U ≤ 2 * #(displacementSet S) ^ 2 := by
  have h := card_mul_le_of_reps (wellJoined U S - wellJoined U S) (displacementSet S)
    ((#U + 1) / 2) (by
      intro w hw
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.1 hw
      have := card_le_two_mul_reps hsymm hx hy
      omega)
  have h2 : #U ≤ 2 * ((#U + 1) / 2) := by omega
  calc #(wellJoined U S - wellJoined U S) * #U
      ≤ #(wellJoined U S - wellJoined U S) * (2 * ((#U + 1) / 2)) := Nat.mul_le_mul_left _ h2
    _ = 2 * (#(wellJoined U S - wellJoined U S) * ((#U + 1) / 2)) := by ring
    _ ≤ 2 * #(displacementSet S) ^ 2 := Nat.mul_le_mul_left _ h

omit [AddCommGroup G] in
/-- **Few points are deleted**: `|U \ V| |U| ≤ 4(|U| + m)`, where `m` counts the ordered pairs
of distinct points of `U` outside `S`. -/
theorem card_sdiff_wellJoined_mul_le (U : Finset G) (S : Finset (G × G)) :
    #(U \ wellJoined U S) * #U ≤ 4 * (#U + #(U.offDiag \ S)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = U \ wellJoined U S := ⟨_, rfl⟩
  rw [← hD]
  have hDU : D ⊆ U := by rw [hD]; exact sdiff_subset
  have hlt : ∀ x ∈ D, #U ≤ 4 * #(missedPoints U S x) := by
    intro x hx
    rw [hD, mem_sdiff, wellJoined, mem_filter] at hx
    have h4 : ¬ 4 * #(missedPoints U S x) ≤ #U := fun h => hx.2 ⟨hx.1, h⟩
    omega
  have hsum : ∑ x ∈ D, #(missedPoints U S x) =
      #((D ×ˢ U).filter fun p => p.2 = p.1 ∨ p ∉ S) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [missedPoints, card_filter]
  have hsub : (D ×ˢ U).filter (fun p => p.2 = p.1 ∨ p ∉ S) ⊆ U.diag ∪ (U.offDiag \ S) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
    by_cases he : p.1 = p.2
    · exact mem_union_left _ (mem_diag.2 ⟨hDU hp1, he⟩)
    · have hS : p ∉ S := by
        rcases hp3 with h | h
        · exact absurd h.symm he
        · exact h
      exact mem_union_right _ (mem_sdiff.2 ⟨mem_offDiag.2 ⟨hDU hp1, hp2, he⟩, hS⟩)
  have hcard : #((D ×ˢ U).filter fun p => p.2 = p.1 ∨ p ∉ S) ≤ #U + #(U.offDiag \ S) := by
    calc _ ≤ #(U.diag ∪ (U.offDiag \ S)) := card_le_card hsub
      _ ≤ #U.diag + #(U.offDiag \ S) := card_union_le _ _
      _ = #U + #(U.offDiag \ S) := by rw [diag_card]
  calc #D * #U = ∑ _x ∈ D, #U := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ D, 4 * #(missedPoints U S x) := sum_le_sum hlt
    _ = 4 * ∑ x ∈ D, #(missedPoints U S x) := by rw [mul_sum]
    _ ≤ 4 * (#U + #(U.offDiag \ S)) := by rw [hsum]; exact Nat.mul_le_mul_left _ hcard

end Graph

section Count

variable {E : Type*} [Field E] [NumberField E]

variable (E) in
/-- The orders of `v` at all finite places of `E`: for each nonzero prime `𝔭` of `𝓞 E`, the
`𝔭`-adic valuation `𝔭.valuation E v`, which is `exp(−ord_𝔭 v)` in Mathlib's multiplicative
notation, so that the vector of valuations and the vector of orders determine each other. -/
noncomputable def orderVector (v : E) : IsDedekindDomain.HeightOneSpectrum (𝓞 E) → ℤᵐ⁰ :=
  fun 𝔭 => 𝔭.valuation E v

/-- **The orders determine the principal fractional ideal**: two elements with the same orders
at all finite places differ by a factor which is an algebraic integer (and so a unit). -/
theorem isIntegral_div_of_orderVector_eq {u u' : E} (hu : u ≠ 0)
    (h : orderVector E u = orderVector E u') :
    IsIntegral ℤ (u' / u) := by
  have h1 : ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 E), 𝔭.valuation E (u' / u) ≤ 1 := by
    intro 𝔭
    have h2 : 𝔭.valuation E u = 𝔭.valuation E u' := congrFun h 𝔭
    rw [map_div₀, ← h2, div_self ((Valuation.ne_zero_iff _).2 hu)]
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one E _ h1
  rw [← hy]
  exact RingOfIntegers.isIntegral_coe y

/-- **The count at a fixed ideal, with lists of levels**: among nonzero elements whose ratios
are algebraic integers, at most `(∏_σ |I_σ|) · e^{9d²}` have `⌊log |σ u|⌋ ∈ I_σ` for every
embedding `σ`. -/
theorem card_le_of_levels (S : Finset E) (h0 : ∀ u ∈ S, u ≠ 0)
    (hint : ∀ u ∈ S, ∀ u' ∈ S, IsIntegral ℤ (u' / u)) (I : (E →+* ℂ) → Finset ℤ)
    (hI : ∀ u ∈ S, ∀ σ : E →+* ℂ, ⌊Real.log ‖σ u‖⌋ ∈ I σ) :
    (#S : ℝ) ≤ (∏ σ, (#(I σ) : ℝ)) * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := by
  classical
  let f : E → (E →+* ℂ) → ℤ := fun u σ => ⌊Real.log ‖σ u‖⌋
  let Bn : Finset ((E →+* ℂ) → ℤ) := Fintype.piFinset I
  have hpos : ∀ u ∈ S, ∀ σ : E →+* ℂ, 0 < ‖σ u‖ := fun u hu σ =>
    norm_pos_iff.2 ((map_ne_zero σ).2 (h0 u hu))
  have hmaps : ∀ u ∈ S, f u ∈ Bn := by
    intro u hu
    rw [Fintype.mem_piFinset]
    exact hI u hu
  -- each bin holds at most as many elements as there are small units
  set n := (boundedIntegers E (Real.exp 1)).ncard with hn
  have hfib : ∀ b ∈ Bn, #{u ∈ S | f u = b} ≤ n := by
    intro b _
    rcases Finset.eq_empty_or_nonempty {u ∈ S | f u = b} with hempty | ⟨u₀, hu₀⟩
    · rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · rw [Finset.mem_filter] at hu₀
      obtain ⟨hu₀S, hu₀b⟩ := hu₀
      have hinj : Function.Injective fun u : E => u / u₀ := fun a b hab =>
        (div_left_inj₀ (h0 u₀ hu₀S)).1 hab
      have hsub : (({u ∈ S | f u = b}.image fun u : E => u / u₀ : Finset E) : Set E) ⊆
          boundedIntegers E (Real.exp 1) := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        rw [Finset.mem_filter] at hu
        obtain ⟨huS, hub⟩ := hu
        refine ⟨hint u₀ hu₀S u huS, fun σ => ?_⟩
        have hfl : ⌊Real.log ‖σ u‖⌋ = ⌊Real.log ‖σ u₀‖⌋ :=
          (congrFun hub σ).trans (congrFun hu₀b σ).symm
        have habs := Int.abs_sub_lt_one_of_floor_eq_floor hfl
        have hpu := hpos u huS σ
        have hpu₀ := hpos u₀ hu₀S σ
        rw [map_div₀, norm_div]
        have hlt : Real.log (‖σ u‖ / ‖σ u₀‖) ≤ 1 := by
          rw [Real.log_div hpu.ne' hpu₀.ne']
          exact (le_abs_self _).trans habs.le
        exact (Real.log_le_iff_le_exp (div_pos hpu hpu₀)).1 hlt
      calc #{u ∈ S | f u = b} = #({u ∈ S | f u = b}.image fun u : E => u / u₀) :=
            (Finset.card_image_of_injective _ hinj).symm
        _ = (({u ∈ S | f u = b}.image fun u : E => u / u₀ : Finset E) : Set E).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ n := Set.ncard_le_ncard hsub (boundedIntegers_finite E _)
  have hcard : #S ≤ n * #Bn := Finset.card_le_mul_card_image_of_maps_to hmaps n hfib
  have hBn : (#Bn : ℝ) = ∏ σ, (#(I σ) : ℝ) := by
    rw [Fintype.card_piFinset]
    push_cast
    rfl
  calc (#S : ℝ) ≤ (n : ℝ) * #Bn := by exact_mod_cast hcard
    _ ≤ Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) * #Bn :=
        mul_le_mul_of_nonneg_right ncard_boundedIntegers_exp_one_le (Nat.cast_nonneg _)
    _ = (∏ σ, (#(I σ) : ℝ)) * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := by rw [hBn, mul_comm]

open scoped Classical in
/-- **The count of Section 18.2 for one set of values**: nonzero elements with given lists of
levels number at most the number of their order vectors times `(∏_σ |I_σ|) · e^{9d²}`. -/
theorem card_le_of_orderVector_levels (S : Finset E) (h0 : ∀ u ∈ S, u ≠ 0)
    (I : (E →+* ℂ) → Finset ℤ) (hI : ∀ u ∈ S, ∀ σ : E →+* ℂ, ⌊Real.log ‖σ u‖⌋ ∈ I σ) :
    (#S : ℝ) ≤ #(S.image (orderVector E)) *
      ((∏ σ, (#(I σ) : ℝ)) * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2)) := by
  have h1 : #S = ∑ o ∈ S.image (orderVector E), #{u ∈ S | orderVector E u = o} :=
    card_eq_sum_card_image _ _
  have h2 : ∀ o ∈ S.image (orderVector E), (#{u ∈ S | orderVector E u = o} : ℝ) ≤
      (∏ σ, (#(I σ) : ℝ)) * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := by
    intro o _
    refine card_le_of_levels _ (fun u hu => h0 u (mem_filter.1 hu).1) ?_ I
      (fun u hu => hI u (mem_filter.1 hu).1)
    intro u hu u' hu'
    rw [mem_filter] at hu hu'
    exact isIntegral_div_of_orderVector_eq (h0 u hu.1) (hu.2.trans hu'.2.symm)
  calc (#S : ℝ) = ∑ o ∈ S.image (orderVector E), (#{u ∈ S | orderVector E u = o} : ℝ) := by
        rw [h1]; push_cast; rfl
    _ ≤ ∑ _o ∈ S.image (orderVector E),
          (∏ σ, (#(I σ) : ℝ)) * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := sum_le_sum h2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

open scoped Classical in
/-- **The displacements, summed over the lengths** (Section 18.2): if at each length the order
vectors of the displacements `y − x` of the pairs `(x, y) ∈ S` take at most `N₁` values, and at
each embedding `σ` the integer parts of `log |σ(y − x)|` lie in a list of at most `N₂` integers,
then the set of displacements has at most `#lengths · N₁ · N₂^d · e^{9d²}` elements. -/
theorem card_displacementSet_le [DecidableEq E] (S : Finset (E × E)) (h0 : ∀ p ∈ S, p.1 ≠ p.2)
    (ι : E →+* ℂ) {N₁ N₂ : ℝ}
    (hord : ∀ r : ℝ, (#((S.filter fun p => ‖ι (p.2 - p.1)‖ = r).image
      fun p => orderVector E (p.2 - p.1)) : ℝ) ≤ N₁)
    (hlev : ∀ σ : E →+* ℂ, ∃ I : Finset ℤ, (#I : ℝ) ≤ N₂ ∧
      ∀ p ∈ S, ⌊Real.log ‖σ (p.2 - p.1)‖⌋ ∈ I) :
    (#(displacementSet S) : ℝ) ≤ #(S.image fun p => ‖ι (p.2 - p.1)‖) *
      (N₁ * (N₂ ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2))) := by
  choose I hIc hI using hlev
  obtain ⟨Bu, hBu⟩ : ∃ Bu : ℝ, Bu = Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := ⟨_, rfl⟩
  have hBu0 : 0 ≤ Bu := by rw [hBu]; exact (Real.exp_pos _).le
  have hprod : (∏ σ, (#(I σ) : ℝ)) ≤ N₂ ^ finrank ℚ E := by
    calc (∏ σ, (#(I σ) : ℝ)) ≤ ∏ _σ : E →+* ℂ, N₂ :=
          prod_le_prod₀ (fun σ _ => Nat.cast_nonneg _) (fun σ _ => hIc σ)
      _ = N₂ ^ finrank ℚ E := by
          rw [prod_const, card_univ, NumberField.Embeddings.card E ℂ]
  have hmaps : ∀ u ∈ displacementSet S, ‖ι u‖ ∈ S.image fun p => ‖ι (p.2 - p.1)‖ := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
    exact mem_image_of_mem _ hp
  have hfib : ∀ r ∈ S.image (fun p => ‖ι (p.2 - p.1)‖),
      (#{u ∈ displacementSet S | ‖ι u‖ = r} : ℝ) ≤ N₁ * (N₂ ^ finrank ℚ E * Bu) := by
    intro r _
    obtain ⟨T, hT⟩ : ∃ T, T = {u ∈ displacementSet S | ‖ι u‖ = r} := ⟨_, rfl⟩
    rw [← hT]
    have hT0 : ∀ u ∈ T, u ≠ 0 := by
      intro u hu
      rw [hT, mem_filter] at hu
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu.1
      exact sub_ne_zero.2 (h0 p hp).symm
    have hTI : ∀ u ∈ T, ∀ σ : E →+* ℂ, ⌊Real.log ‖σ u‖⌋ ∈ I σ := by
      intro u hu σ
      rw [hT, mem_filter] at hu
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu.1
      exact hI σ p hp
    have himg : T.image (orderVector E) ⊆ (S.filter fun p => ‖ι (p.2 - p.1)‖ = r).image
        fun p => orderVector E (p.2 - p.1) := by
      intro o ho
      obtain ⟨u, hu, rfl⟩ := mem_image.1 ho
      rw [hT, mem_filter] at hu
      obtain ⟨⟨p, hp, rfl⟩, hr⟩ := And.intro (mem_image.1 hu.1) hu.2
      exact mem_image.2 ⟨p, mem_filter.2 ⟨hp, hr⟩, rfl⟩
    have h1 := card_le_of_orderVector_levels T hT0 I hTI
    rw [← hBu] at h1
    have h2 : (#(T.image (orderVector E)) : ℝ) ≤ N₁ :=
      (by exact_mod_cast card_le_card himg : (#(T.image (orderVector E)) : ℝ) ≤ _).trans (hord r)
    have h3 : 0 ≤ (∏ σ, (#(I σ) : ℝ)) * Bu :=
      mul_nonneg (prod_nonneg fun σ _ => Nat.cast_nonneg _) hBu0
    calc (#T : ℝ) ≤ #(T.image (orderVector E)) * ((∏ σ, (#(I σ) : ℝ)) * Bu) := h1
      _ ≤ N₁ * ((∏ σ, (#(I σ) : ℝ)) * Bu) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ N₁ * (N₂ ^ finrank ℚ E * Bu) := by
          have hN₁ : 0 ≤ N₁ := (Nat.cast_nonneg _).trans h2
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hBu0) hN₁
  rw [← hBu]
  calc (#(displacementSet S) : ℝ) = ∑ r ∈ S.image (fun p => ‖ι (p.2 - p.1)‖),
        (#{u ∈ displacementSet S | ‖ι u‖ = r} : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ _r ∈ S.image (fun p => ‖ι (p.2 - p.1)‖), N₁ * (N₂ ^ finrank ℚ E * Bu) :=
        sum_le_sum hfib
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Count

/-! ### The statements -/

open scoped Classical in
/-- **What Sections 16 and 17 and Section 18.1 give Section 18.2**, as a statement: for every
`γ > 0`, on a set `U` of `(1 − o(1))n` of the points, outside `o(n²)` ordered pairs `S`, the
orders at all finite places of the displacements of `S` take at most `exp(2L^γ)` values at each
length ("Thus outside the combined exclusions, this ideal has at most `exp(2L^γ)` possibilities
per squared length"), and at each embedding `σ` the integer parts of `log |σ(y − x)|` lie in a
list of at most `L^A` integers ("There are at most `exp(O_A(dW))` choices of log-size intervals
at all embeddings by §18.1"). The points lie in a conjugation-stable field of degree at most
`100W²` and have at most `Cn/√L` distances. `orderPatterns_of_sections` (in `PatternCount.lean`)
proves it from Proposition 16.1, Proposition 17.1 with Section 17.5, and the lists of Section
18.1, three statements. -/
def OrderPatterns : Prop :=
  ∀ C γ δ : ℝ, 0 < γ → 0 < δ → ∃ (A : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P → ConjStable K →
      (finrank ℚ K : ℝ) ≤ 100 * Real.log (Real.log (2 * #P)) ^ 2 →
      FewDistances C (P.image (algebraMap K ℂ)) →
      ∃ U ⊆ P, ∃ S ⊆ U.offDiag, (1 - δ) * #P ≤ #U ∧ (#(U.offDiag \ S) : ℝ) ≤ δ * #P ^ 2 ∧
        (∀ r : ℝ, (#((S.filter fun p => ‖algebraMap K ℂ (p.2 - p.1)‖ = r).image
            fun p => orderVector K (p.2 - p.1)) : ℝ) ≤ Real.exp (2 * Real.log (2 * #P) ^ γ)) ∧
        ∀ σ : K →+* ℂ, ∃ I : Finset ℤ, (#I : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          ∀ p ∈ S, ⌊Real.log ‖σ (p.2 - p.1)‖⌋ ∈ I

/-- **Proposition 18.1 for points of the field**, as the manuscript states it: "Let
`D(P) ≤ n/√L` and let `P ⊂ K` in a conjugation-stable field of degree `d ≤ 100W²`, where
`L = log(2n)`, `W = log L`. Then for every fixed `0 < θ < 1/4`, a subset `V` with
`|V| = (1 − o(1))n` has `|V − V| ≤ n exp(L^θ)`." Here with a constant `C` in the bound for
`D(P)`. -/
def SmallDifferenceSetsInField : Prop :=
  ∀ C θ ε : ℝ, 0 < θ → θ < 1 / 4 → 0 < ε → ∃ n₀ : ℕ,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P → ConjStable K →
      (finrank ℚ K : ℝ) ≤ 100 * Real.log (Real.log (2 * #P)) ^ 2 →
      FewDistances C (P.image (algebraMap K ℂ)) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ (#(V - V) : ℝ) ≤ #P * Real.exp (Real.log (2 * #P) ^ θ)

/-- The conditions on `L = log 2n` used at the end of Section 18.2, for a constant `c`, the
exponent `A ≥ 0` of the lists of levels and the exponent `θ` of (18.1), with `γ = θ/8`. -/
theorem eventually_smallDifferences_arith (c A : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L ∧
      100 * A * Real.log L ^ 3 + 90000 * Real.log L ^ 4 ≤ L ^ (θ / 8) ∧
      c + 6 * L ^ (θ / 8) ≤ L ^ θ := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    eventually_monomial_le (200 * A) 3 (by positivity : (0 : ℝ) < θ / 8),
    eventually_monomial_le 180000 4 (by positivity : (0 : ℝ) < θ / 8),
    eventually_rpow_le 12 (by linarith : θ / 8 < θ), eventually_const_le (2 * c) hθ]
    with L h1 h2 h3 h4 h5
  rw [Real.rpow_zero, mul_one] at h2 h3
  exact ⟨h1, by linarith, by linarith⟩

/-- `L^{Ad} e^{9d²} ≤ exp(L^γ)` when `d ≤ 100 (log L)²` and `100A (log L)³ + 90000 (log L)⁴ ≤
L^γ`. -/
theorem rpow_pow_mul_exp_le {L A γ : ℝ} {d : ℕ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hd : (d : ℝ) ≤ 100 * Real.log L ^ 2)
    (h : 100 * A * Real.log L ^ 3 + 90000 * Real.log L ^ 4 ≤ L ^ γ) :
    (L ^ A) ^ d * Real.exp (9 * (d : ℝ) ^ 2) ≤ Real.exp (L ^ γ) := by
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have e1 : (L ^ A) ^ d = Real.exp (d * (Real.log L * A)) := by
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_natCast_mul]
  rw [e1, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k1 : (d : ℝ) * (Real.log L * A) ≤ 100 * A * Real.log L ^ 3 := by
    have := mul_le_mul_of_nonneg_right hd (mul_nonneg hl hA)
    calc (d : ℝ) * (Real.log L * A) ≤ 100 * Real.log L ^ 2 * (Real.log L * A) := this
      _ = 100 * A * Real.log L ^ 3 := by ring
  have k2 : 9 * (d : ℝ) ^ 2 ≤ 90000 * Real.log L ^ 4 := by
    have := pow_le_pow_left₀ hd0 hd 2
    calc 9 * (d : ℝ) ^ 2 ≤ 9 * (100 * Real.log L ^ 2) ^ 2 := by linarith
      _ = 90000 * Real.log L ^ 4 := by ring
  linarith

/-- The arithmetic of the size of `V`: if `a |U| ≤ 4|U| + 8δn²` with `|U| ≥ (1 − δ)n`,
`δ ≤ 1/4`, `40δ ≤ ε` and `n ≥ 8/ε`, then `|U| − a ≥ (1 − ε)n`. -/
theorem wellJoined_size_arith {a u n δ ε : ℝ} (hn : 0 < n) (ha : a * u ≤ 4 * u + 8 * δ * n ^ 2)
    (hu : (1 - δ) * n ≤ u) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδε : 40 * δ ≤ ε)
    (hnε : 8 ≤ n * ε) : (1 - ε) * n ≤ u - a := by
  have hu' : 3 / 4 * n ≤ u := by nlinarith
  have hab : a ≤ 4 + 32 / 3 * δ * n := by
    by_contra hc'
    have hc := not_le.1 hc'
    have h1 : 32 / 3 * δ * n < a - 4 := by linarith
    have h2 : 0 ≤ a - 4 := by nlinarith
    have h3 : (a - 4) * (3 / 4 * n) ≤ (a - 4) * u := mul_le_mul_of_nonneg_left hu' h2
    have h4 : 32 / 3 * δ * n * (3 / 4 * n) < (a - 4) * (3 / 4 * n) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    nlinarith
  have h5 : 40 * δ * n ≤ ε * n := mul_le_mul_of_nonneg_right hδε hn.le
  nlinarith

/-- The arithmetic of the difference set: `|V − V| ≤ n exp(L^θ)` from `|V − V| |U| ≤ 2|M|²`,
`|M| ≤ (Cn/√L) e^{3L^γ}`, `|U| ≥ 3n/4` and `log(4C² + 1) + 6L^γ ≤ L^θ`. -/
theorem wellJoined_differences_arith {x u m n C L γ θ : ℝ} (hn : 0 < n) (hL : 1 ≤ L) (hx : 0 ≤ x)
    (hm0 : 0 ≤ m) (hxu : x * u ≤ 2 * m ^ 2) (hu : 3 / 4 * n ≤ u)
    (hm : m ≤ C * n / Real.sqrt L * Real.exp (3 * L ^ γ))
    (hexp : Real.log (4 * C ^ 2 + 1) + 6 * L ^ γ ≤ L ^ θ) :
    x ≤ n * Real.exp (L ^ θ) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (6 * L ^ γ) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; exact Real.exp_pos _
  have hL0 : 0 < L := by linarith
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  -- `|M|² ≤ C² n² Z / L ≤ C² n² Z`
  have hm2 : m ^ 2 ≤ C ^ 2 * n ^ 2 * Z := by
    have h1 : 0 ≤ C * n / Real.sqrt L * Real.exp (3 * L ^ γ) := hm0.trans hm
    have h2 : m ^ 2 ≤ (C * n / Real.sqrt L * Real.exp (3 * L ^ γ)) ^ 2 :=
      pow_le_pow_left₀ hm0 hm 2
    have h3 : (C * n / Real.sqrt L * Real.exp (3 * L ^ γ)) ^ 2 = C ^ 2 * n ^ 2 * Z / L := by
      have e : Real.exp (3 * L ^ γ) ^ 2 = Z := by
        rw [hZ, ← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow, div_pow, mul_pow, hsq, e]
      ring
    have h4 : C ^ 2 * n ^ 2 * Z / L ≤ C ^ 2 * n ^ 2 * Z :=
      div_le_self (by positivity) hL
    linarith
  -- `4C² Z ≤ exp(L^θ)`
  have hCZ : 4 * C ^ 2 * Z ≤ Real.exp (L ^ θ) := by
    have h1 : 4 * C ^ 2 ≤ Real.exp (Real.log (4 * C ^ 2 + 1)) := by
      rw [Real.exp_log (by positivity)]
      linarith
    calc 4 * C ^ 2 * Z ≤ Real.exp (Real.log (4 * C ^ 2 + 1)) * Z :=
          mul_le_mul_of_nonneg_right h1 hZ0.le
      _ = Real.exp (Real.log (4 * C ^ 2 + 1) + 6 * L ^ γ) := by rw [hZ, Real.exp_add]
      _ ≤ Real.exp (L ^ θ) := Real.exp_le_exp.2 hexp
  have h5 : x * (3 / 4 * n) ≤ 2 * (C ^ 2 * n ^ 2 * Z) := by
    calc x * (3 / 4 * n) ≤ x * u := mul_le_mul_of_nonneg_left hu hx
      _ ≤ 2 * m ^ 2 := hxu
      _ ≤ 2 * (C ^ 2 * n ^ 2 * Z) := by linarith
  have h6 : 2 * (C ^ 2 * n ^ 2 * Z) ≤ (n * Real.exp (L ^ θ)) * (3 / 4 * n) := by
    have h7 : 0 ≤ C ^ 2 * Z := by positivity
    nlinarith
  by_contra hc'
  have hc := not_le.1 hc'
  have h8 : (n * Real.exp (L ^ θ)) * (3 / 4 * n) < x * (3 / 4 * n) :=
    mul_lt_mul_of_pos_right hc (by positivity)
  linarith

/-! ### The end of Section 18.2 -/

open scoped Classical in
/-- **The end of Section 18.2: Proposition 18.1 from the order patterns.** "We may keep just
segments passing in both orders, losing `o(n²)` segments. The set `M` of their displacements has
size at most `n exp(3L^γ)` by summing over lengths. Delete vertices of `U` missing more than
`|U|/4` neighbors in this relation, counting the diagonal as missing. This leaves `V` of size
`(1 − o(1))n`. For `x, y ∈ V` at least `|U|/2` points `z ∈ U` give both `x − z, y − z ∈ M`,
providing distinct representations of `x − y` in `M − M`. Thus `|V − V| ≤ 2|M|²/|U|`, giving
(18.1)." Here `γ = θ/8`. -/
theorem smallDifferenceSetsInField_of_orderPatterns (h : OrderPatterns) :
    SmallDifferenceSetsInField := by
  intro C θ ε hθ hθ1 hε
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (ε / 40) (1 / 4) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 4 := by rw [hδ]; exact min_le_right _ _
  have hδε : 40 * δ ≤ ε := by
    have := min_le_left (ε / 40) (1 / 4)
    rw [hδ]
    linarith
  obtain ⟨A, n₀, hA⟩ := h C (θ / 8) δ (by positivity) hδ0
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (eventually_smallDifferences_arith (Real.log (4 * C ^ 2 + 1)) (max A 0) hθ)
  refine ⟨max n₀ (max ⌈8 / ε⌉₊ ⌈Real.exp X₀⌉₊), ?_⟩
  intro K _ P hn hconj hdeg hfew
  obtain ⟨U, hUP, S, hSU, hUc, hSc, hord, hlev⟩ :=
    hA K P ((le_max_left _ _).trans hn) hconj hdeg hfew
  -- the size of `P` and `L = log 2n`
  have hn8 : ⌈8 / ε⌉₊ ≤ #P := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnX : ⌈Real.exp X₀⌉₊ ≤ #P := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnε : 8 ≤ (#P : ℝ) * ε := by
    have h1 : 8 / ε ≤ (#P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn8)
    rwa [div_le_iff₀ hε] at h1
  have hnX' : Real.exp X₀ ≤ (#P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnX)
  have hn0 : (0 : ℝ) < #P := (Real.exp_pos _).trans_le hnX'
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (2 * #P) := ⟨_, rfl⟩
  have hLX : X₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith
  obtain ⟨hL1, hLd, hLθ⟩ := hX₀ L hLX
  rw [← hL] at hdeg hord hlev
  -- the segments passing in both orders and their displacements
  obtain ⟨S', hS'⟩ : ∃ S', S' = bothOrders S := ⟨_, rfl⟩
  have hS'S : S' ⊆ S := by rw [hS']; exact bothOrders_subset S
  have hsymm : ∀ p ∈ S', p.swap ∈ S' := fun p hp => by
    rw [hS'] at hp ⊢
    exact swap_mem_bothOrders hp
  have hS'0 : ∀ p ∈ S', p.1 ≠ p.2 := fun p hp => (mem_offDiag.1 (hSU (hS'S hp))).2.2
  -- the count of displacements, summed over lengths
  have hM := card_displacementSet_le S' hS'0 (algebraMap K ℂ)
    (N₁ := Real.exp (2 * L ^ (θ / 8))) (N₂ := L ^ max A 0)
    (fun r => (by
      have h1 := card_le_card (image_subset_image (s₂ := (S.filter
        fun p => ‖algebraMap K ℂ (p.2 - p.1)‖ = r)) (f := fun p => orderVector K (p.2 - p.1))
        (filter_subset_filter _ hS'S))
      exact (by exact_mod_cast h1 : (_ : ℝ) ≤ _).trans (hord r)))
    (fun σ => by
      obtain ⟨I, hIc, hI⟩ := hlev σ
      exact ⟨I, hIc.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left A 0)),
        fun p hp => hI p (hS'S hp)⟩)
  have hN := rpow_pow_mul_exp_le hL1 (le_max_right A 0) hdeg hLd
  -- the lengths are distances of `P`
  have hlen : (#(S'.image fun p => ‖algebraMap K ℂ (p.2 - p.1)‖) : ℝ) ≤
      C * #P / Real.sqrt L := by
    have h1 : (S'.image fun p => ‖algebraMap K ℂ (p.2 - p.1)‖) ⊆
        distSet (P.image (algebraMap K ℂ)) := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
      have hpP := mem_offDiag.1 (offDiag_mono hUP (hSU (hS'S hp)))
      refine mem_image.2 ⟨(algebraMap K ℂ p.1, algebraMap K ℂ p.2), mem_offDiag.2
        ⟨mem_image_of_mem _ hpP.1, mem_image_of_mem _ hpP.2.1,
          fun he => hpP.2.2 ((algebraMap K ℂ).injective he)⟩, ?_⟩
      rw [dist_eq_norm, map_sub, norm_sub_rev]
    have h2 := card_le_card h1
    have h3 : #(P.image (algebraMap K ℂ)) = #P :=
      card_image_of_injective _ (algebraMap K ℂ).injective
    unfold FewDistances D at hfew
    rw [h3, ← hL] at hfew
    exact (by exact_mod_cast h2 : (_ : ℝ) ≤ _).trans hfew
  have hM' : (#(displacementSet S') : ℝ) ≤ C * #P / Real.sqrt L * Real.exp (3 * L ^ (θ / 8)) := by
    have h1 : Real.exp (2 * L ^ (θ / 8)) * ((L ^ max A 0) ^ finrank ℚ K *
        Real.exp (9 * (finrank ℚ K : ℝ) ^ 2)) ≤ Real.exp (3 * L ^ (θ / 8)) := by
      calc _ ≤ Real.exp (2 * L ^ (θ / 8)) * Real.exp (L ^ (θ / 8)) :=
            mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
        _ = Real.exp (3 * L ^ (θ / 8)) := by rw [← Real.exp_add]; ring_nf
    calc (#(displacementSet S') : ℝ) ≤ _ := hM
      _ ≤ (#(S'.image fun p => ‖algebraMap K ℂ (p.2 - p.1)‖) : ℝ) *
          Real.exp (3 * L ^ (θ / 8)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ C * #P / Real.sqrt L * Real.exp (3 * L ^ (θ / 8)) :=
          mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le
  -- the well-joined points
  refine ⟨wellJoined U S', (filter_subset _ _).trans hUP, ?_, ?_⟩
  · have h1 := card_sdiff_wellJoined_mul_le U S'
    have h2 := card_offDiag_sdiff_bothOrders_le U S
    rw [← hS'] at h2
    have h3 : #(U \ wellJoined U S') + #(wellJoined U S') = #U :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have h4 : (#(U \ wellJoined U S') : ℝ) * #U ≤ 4 * #U + 8 * δ * #P ^ 2 := by
      have k1 : (#(U \ wellJoined U S') : ℝ) * #U ≤ 4 * (#U + #(U.offDiag \ S')) := by
        exact_mod_cast h1
      have k2 : (#(U.offDiag \ S') : ℝ) ≤ 2 * #(U.offDiag \ S) := by exact_mod_cast h2
      linarith
    have h5 := wellJoined_size_arith hn0 h4 hUc hδ0 hδ1 hδε hnε
    have h6 : (#(wellJoined U S') : ℝ) = #U - #(U \ wellJoined U S') := by
      have : ((#(U \ wellJoined U S') + #(wellJoined U S') : ℕ) : ℝ) = #U := by
        exact_mod_cast h3
      push_cast at this
      linarith
    rw [h6]
    exact h5
  · have h1 := card_sub_wellJoined_mul_le U hsymm
    have h2 : (#(wellJoined U S' - wellJoined U S') : ℝ) * #U ≤
        2 * (#(displacementSet S') : ℝ) ^ 2 := by exact_mod_cast h1
    have hu : 3 / 4 * (#P : ℝ) ≤ #U := by nlinarith
    rw [← hL]
    exact wellJoined_differences_arith hn0 hL1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h2 hu hM' hLθ

/-- **Proposition 18.1 in the form `SmallDifferenceSets`** (after a similarity), from the form
inside the field: a similarity `z ↦ az + b` puts the points in the field, keeps the number of
distances, and keeps the sizes of a subset and of its difference set. -/
theorem smallDifferenceSets_of_inField (h : SmallDifferenceSetsInField) :
    SmallDifferenceSets := by
  intro C θ ε hθ hθ1 hε
  obtain ⟨n₀, hn₀⟩ := h C θ ε hθ hθ1 hε
  refine ⟨n₀, fun P hn hfew hfield => ?_⟩
  obtain ⟨a, b, ha, K, hfin, hconj, hdeg, hmem⟩ := hfield
  have : NumberField K := numberFieldOfFinite K hfin
  have hg := PriceDeduction.similarity_injective ha b
  obtain ⟨Q, hQ, hQc, -⟩ := exists_finset_of_mem K (P.image fun z => a * z + b) (by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact hmem z hz)
  rw [card_image_of_injective _ hg] at hQc
  obtain ⟨V', hV'Q, hV'c, hV'd⟩ := hn₀ K Q (by rw [hQc]; exact hn) hconj (by
    rw [hQc]
    exact hdeg) (by
    rw [hQ]
    unfold FewDistances
    rw [D_image_similarity P _ _ ha, card_image_of_injective _ hg]
    exact hfew)
  rw [hQc] at hV'c hV'd
  -- the corresponding points of `P`
  let V : Finset ℂ := P.filter fun z => a * z + b ∈ V'.image (algebraMap K ℂ)
  have hVim : V.image (fun z => a * z + b) = V'.image (algebraMap K ℂ) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hz).2
    · intro hy
      have h1 : y ∈ P.image fun z => a * z + b := by
        rw [← hQ]
        exact image_subset_image hV'Q hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
      exact mem_image_of_mem _ (mem_filter.2 ⟨hz, hy⟩)
  have hVc : #V = #V' := by
    rw [← card_image_of_injective V hg, hVim,
      card_image_of_injective _ (algebraMap K ℂ).injective]
  refine ⟨V, filter_subset _ _, by rw [hVc]; exact hV'c, ?_⟩
  have hVd : #(V - V) ≤ #(V' - V') := by
    have ha' : Function.Injective fun z : ℂ => a * z := mul_right_injective₀ ha
    have h1 : (V - V).image (fun z => a * z) ⊆
        (V'.image (algebraMap K ℂ) - V'.image (algebraMap K ℂ)) := by
      rw [← hVim]
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      obtain ⟨x, hx, z, hz, rfl⟩ := mem_sub.1 hw
      exact mem_sub.2 ⟨a * x + b, mem_image_of_mem _ hx, a * z + b, mem_image_of_mem _ hz,
        by ring⟩
    have h2 : (V'.image (algebraMap K ℂ) - V'.image (algebraMap K ℂ)) ⊆
        (V' - V').image (algebraMap K ℂ) := by
      intro y hy
      obtain ⟨x, hx, z, hz, rfl⟩ := mem_sub.1 hy
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
      exact mem_image.2 ⟨x' - z', sub_mem_sub hx' hz', map_sub _ _ _⟩
    calc #(V - V) = #((V - V).image fun z => a * z) := (card_image_of_injective _ ha').symm
      _ ≤ #((V' - V').image (algebraMap K ℂ)) := card_le_card (h1.trans h2)
      _ ≤ #(V' - V') := card_image_le
  calc (#(V - V) : ℝ) ≤ #(V' - V') := by exact_mod_cast hVd
    _ ≤ #P * Real.exp (Real.log (2 * #P) ^ θ) := hV'd
    _ = #P * Real.exp (Lof P ^ θ) := rfl

/-- **Proposition 18.1 from the order patterns** (`OrderPatterns`): the whole of Section 18.2
after the patterns are counted. -/
theorem smallDifferenceSets_of_orderPatterns (h : OrderPatterns) : SmallDifferenceSets :=
  smallDifferenceSets_of_inField (smallDifferenceSetsInField_of_orderPatterns h)

/-- **Proposition 21.1 with Section 21.5**, on the theorem of Sanders, the order patterns of
Sections 16 to 18.1, and the elimination estimates (19.1) and (19.2). -/
theorem exists_compressed_of_patterns (hSa : Sanders) (hP : OrderPatterns)
    (hS : SmallSolutions) (hE : EliminationEstimate) (C : ℝ) {a ρ ε : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_estimates hSa (smallDifferenceSets_of_orderPatterns hP) hS hE C ha hρ
    hρa hε

end ArithmeticRigidity.AssertionB

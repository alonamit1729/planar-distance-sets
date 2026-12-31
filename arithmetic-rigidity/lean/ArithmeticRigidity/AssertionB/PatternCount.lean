/-
The rest of Section 18.2 of Price's manuscript (Hexagon 2612.03581v1): the order patterns that
Propositions 16.1 and 17.1 and the lists of levels of Section 18.1 give Section 18.2.

"Fix `0 < γ < θ/4`. Use §16.1 with its `θ` replaced by `γ`, choosing `A` there for the range
`p > L^A`. It suffices to list the finite set of places there at which some nonzero difference
or its conjugate has nonzero order. We have `d ≤ L^{γ/10}` for large `n`. On `U` of size
`(1 − o(1))n`, except on `o(n²)` segments, the order patterns there number at most `exp(L^γ)`
per squared length."

"Use the lists of §18.1 with this `A`. For `L^ϵ ≤ p ≤ L^A`, `ϵ = γ/10`, use Section 17 with
`S = L`, `H = L^{0.005}`, applying it at most `d` times with one place per prime to cover all the
places. Its residue degree requirement follows from `d log p ≤ 100W²AW < √H`. Take the same
constants and the same fixed `b` as in §17.5 for this `γ`. Each application costs
`O(n²(L^{−β} + L^{−3}))` segments, so the combined loss is `o(n²)`. Within each application all
orders in the first coordinate are fixed by the normalizations except at at most
`L^{γ/3} + 2b₀ + L^{3η}` places. Include also the primes below `L^ϵ`. There are at most
`O(dL^{γ/3})` exceptional positions altogether. At each one a list of `L^{O_A(1)}` orders
suffices by §18.1. Including the choices of positions among at most `L^{A+1}` places, the total
log number of patterns over `p ≤ L^A` is `O_{A,γ}(dL^{γ/3}W) ≤ L^γ` for large `n`."
(Section 18.2)

* `LargeCharacteristics`, `SmallCharacteristics`, `ListsOfLevels`: Proposition 16.1,
  Proposition 17.1 with Section 17.5, and the lists of Section 18.1, in the forms Section 18.2
  uses; statements, not proved here.
* `exists_places_support`: the finite list of places at which some difference has nonzero
  order. `exists_places_le`: the places above the primes `p ≤ X`, at most `[K : ℚ](X + 1)` of
  them. `log_absNorm_le`: `f log p ≤ [K : ℚ] log p`, for the residue degree requirement.
  `exists_classes`: the places in at most `[K : ℚ]` classes with one place per prime, one
  application of Section 17 for each class.
* `card_image_near_base_le`: functions that differ from a fixed base in at most `m` places of
  `F`, with values in lists of at most `N` values, take at most `(|F|N + 1)^m` values on `F`:
  the count of the patterns over `p ≤ L^A`.
* `orderPatterns_of_sections`: the order patterns (`OrderPatterns` of `DisplacementCount.lean`)
  from the three statements.
* `smallDifferenceSets_of_sections`, `exists_compressed_of_sections`: Proposition 18.1, and
  Proposition 21.1 with Section 21.5, from them.
-/
import ArithmeticRigidity.AssertionB.DisplacementCount
import ArithmeticRigidity.AssertionB.AffineContent

open Finset Module NumberField IsDedekindDomain
open scoped Pointwise WithZero

namespace ArithmeticRigidity.AssertionB

/-! ### Places of a number field -/

section Places

variable {K : Type*} [Field K] [NumberField K]

/-- The rational prime below a place is a prime. -/
theorem resChar_place_prime (𝔭 : HeightOneSpectrum (𝓞 K)) : (resChar 𝔭.asIdeal).Prime :=
  resChar_prime 𝔭.isPrime 𝔭.ne_bot

/-- At most `[K : ℚ]` places lie above one rational prime. -/
theorem card_filter_resChar_le (F : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ) :
    #(F.filter fun 𝔭 => resChar 𝔭.asIdeal = p) ≤ finrank ℚ K := by
  have e : Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 K) => 𝔭.asIdeal) :=
    fun a b h => HeightOneSpectrum.ext h
  rw [← card_map ⟨_, e⟩]
  apply card_primes_above_le
  intro P hP
  obtain ⟨𝔭, h𝔭, rfl⟩ := mem_map.1 hP
  exact ⟨𝔭.isPrime, 𝔭.ne_bot, (mem_filter.1 h𝔭).2⟩

/-- At most `[K : ℚ](X + 1)` places lie above the primes `p ≤ X`. -/
theorem card_places_le (X : ℕ) (F : Finset (HeightOneSpectrum (𝓞 K)))
    (hF : ∀ 𝔭 ∈ F, resChar 𝔭.asIdeal ≤ X) : #F ≤ finrank ℚ K * (X + 1) := by
  rw [card_eq_sum_card_fiberwise (f := fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal)
    (s := F) (t := range (X + 1)) (fun 𝔭 h𝔭 => mem_range.2 (Nat.lt_succ_of_le (hF 𝔭 h𝔭)))]
  calc _ ≤ ∑ _b ∈ range (X + 1), finrank ℚ K := sum_le_sum fun b _ => card_filter_resChar_le F b
    _ = finrank ℚ K * (X + 1) := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- The places above the primes `p ≤ X` form a finite set of at most `[K : ℚ](X + 1)` places. -/
theorem exists_places_le (X : ℕ) : ∃ F : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ 𝔭, 𝔭 ∈ F ↔ resChar 𝔭.asIdeal ≤ X) ∧ #F ≤ finrank ℚ K * (X + 1) := by
  have hfin : {𝔭 : HeightOneSpectrum (𝓞 K) | resChar 𝔭.asIdeal ≤ X}.Finite := by
    have h0 : Ideal.span {((X.factorial : ℕ) : 𝓞 K)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.2 X.factorial_ne_zero
    refine (Ideal.finite_factors h0).subset fun 𝔭 h𝔭 => ?_
    simp only [Set.mem_ofPred_eq] at h𝔭 ⊢
    rw [Ideal.dvd_span_singleton]
    exact (natCast_mem_iff 𝔭.asIdeal _).2
      (Nat.dvd_factorial (resChar_place_prime 𝔭).pos h𝔭)
  obtain ⟨F, hF⟩ : ∃ F : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ 𝔭, 𝔭 ∈ F ↔ resChar 𝔭.asIdeal ≤ X :=
    ⟨hfin.toFinset, fun 𝔭 => by rw [Set.Finite.mem_toFinset]; rfl⟩
  exact ⟨F, hF, card_places_le X F fun 𝔭 h => (hF 𝔭).1 h⟩

/-- "It suffices to list the finite set of places there at which some nonzero difference or its
conjugate has nonzero order": the places at which some element of a finite set of nonzero
elements has nonzero order form a finite set. -/
theorem exists_places_support (D : Finset K) (hD : ∀ v ∈ D, v ≠ 0) :
    ∃ Z : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∈ D, ∀ 𝔭, 𝔭 ∉ Z → 𝔭.valuation K v = 1 := by
  classical
  have hfin : ∀ v : K, (HeightOneSpectrum.Support (𝓞 K) v ∪
      HeightOneSpectrum.Support (𝓞 K) v⁻¹).Finite := fun v =>
    (HeightOneSpectrum.Support.finite _ v).union (HeightOneSpectrum.Support.finite _ v⁻¹)
  refine ⟨D.biUnion fun v => (hfin v).toFinset, fun v hv 𝔭 h𝔭 => ?_⟩
  have h1 : 𝔭 ∉ HeightOneSpectrum.Support (𝓞 K) v ∪ HeightOneSpectrum.Support (𝓞 K) v⁻¹ :=
    fun h => h𝔭 (mem_biUnion.2 ⟨v, hv, (hfin v).mem_toFinset.2 h⟩)
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or, not_lt,
    map_inv₀] at h1
  have h2 : 𝔭.valuation K v ≠ 0 := by simpa using hD v hv
  exact le_antisymm h1.1 (by simpa [inv_le_one₀ (pos_iff_ne_zero.2 h2)] using h1.2)

/-- The residue degree requirement of Section 17 through `d log p`: `f log p = log N𝔭` is at most
`[K : ℚ] log p`. -/
theorem log_absNorm_le (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ finrank ℚ K * Real.log (resChar 𝔭.asIdeal) := by
  obtain ⟨p, hp⟩ : ∃ p, p = resChar 𝔭.asIdeal := ⟨_, rfl⟩
  have hpp : p.Prime := hp ▸ resChar_place_prime 𝔭
  have h1 : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (natCast_mem_iff 𝔭.asIdeal p).2 (hp ▸ dvd_rfl)
  have h2 := Ideal.absNorm_dvd_absNorm_of_le h1
  have h3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have h4 : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) p := by simp
    rw [h4, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [h3] at h2
  have h5 : Ideal.absNorm 𝔭.asIdeal ≤ p ^ finrank ℚ K := Nat.le_of_dvd (pow_pos hpp.pos _) h2
  have h6 : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
    have : Ideal.absNorm 𝔭.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔭.ne_bot
    exact_mod_cast Nat.pos_of_ne_zero this
  rw [← hp]
  calc Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log h6 (by exact_mod_cast h5)
    _ = finrank ℚ K * Real.log p := Real.log_pow _ _

end Places

/-! ### Counting the patterns -/

/-- "Applying it at most `d` times with one place per prime to cover all the places": if at most
`d` elements of `F` share each value of `f`, a class function with values below `d` is injective
on each fiber of `f` in `F`. -/
theorem exists_classes {ι : Type*} (F : Finset ι) (f : ι → ℕ) {d : ℕ}
    (hF : ∀ p, #(F.filter fun i => f i = p) ≤ d) :
    ∃ cls : ι → ℕ, (∀ i ∈ F, cls i < d) ∧
      ∀ i ∈ F, ∀ j ∈ F, f i = f j → cls i = cls j → i = j := by
  classical
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨fun i => #(F.filter fun j => f j = f i ∧ j < i), fun i hi => ?_, ?_⟩
  · refine lt_of_lt_of_le (card_lt_card ?_) (hF (f i))
    refine (ssubset_iff_of_subset ?_).2 ⟨i, mem_filter.2 ⟨hi, rfl⟩, ?_⟩
    · intro j hj
      rw [mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1⟩
    · simp
  · have key : ∀ i ∈ F, ∀ j ∈ F, f i = f j → i < j →
        #(F.filter fun k => f k = f i ∧ k < i) < #(F.filter fun k => f k = f j ∧ k < j) := by
      intro i hi j hj hij hlt
      refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨i, ?_, ?_⟩)
      · intro k hk
        rw [mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1.trans hij, hk.2.2.trans hlt⟩
      · exact mem_filter.2 ⟨hi, hij, hlt⟩
      · simp
    intro i hi j hj hij hc
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hc (key i hi j hj hij h).ne
    · exact h
    · exact absurd hc.symm (key j hj i hi hij.symm h).ne

/-- At most `(q + 1)^m` subsets of at most `m` elements of a set of `q` elements. -/
theorem sum_choose_le_pow (q m : ℕ) : ∑ k ∈ range (m + 1), q.choose k ≤ (q + 1) ^ m := by
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [one_pow, mul_one]
  have h1 : 1 ≤ m.choose k := Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
  calc q.choose k ≤ q ^ k := Nat.choose_le_pow q k
    _ ≤ q ^ k * m.choose k := Nat.le_mul_of_pos_right _ h1

/-- **The count of the patterns over the small primes**: functions on a finite set `F` with values
in lists of at most `N` values, differing from a fixed `base` in at most `m` places, take at most
`(|F| N + 1)^m` values on `F` ("Including the choices of positions among at most `L^{A+1}`
places"). -/
theorem card_image_near_base_le {α ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (F : Finset ι) (base : ι → β) (O : ι → Finset β) {N m : ℕ} (hO : ∀ i ∈ F, #(O i) ≤ N)
    (T : Finset α) (g : α → ι → β) (hg : ∀ a ∈ T, ∀ i ∈ F, g a i ∈ O i)
    (hE : ∀ a ∈ T, #(F.filter fun i => g a i ≠ base i) ≤ m) :
    #(T.image fun a (i : F) => g a i) ≤ (#F * N + 1) ^ m := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (ι × β), Q = F.biUnion fun i => (O i).image fun b => (i, b) :=
    ⟨_, rfl⟩
  have hQc : #Q ≤ #F * N := by
    rw [hQ]
    calc #(F.biUnion fun i => (O i).image fun b => (i, b))
        ≤ ∑ i ∈ F, #((O i).image fun b => (i, b)) := card_biUnion_le
      _ ≤ ∑ _i ∈ F, N := sum_le_sum fun i hi => card_image_le.trans (hO i hi)
      _ = #F * N := by rw [sum_const, smul_eq_mul]
  -- the code of a function on `F`: its pairs (place, value) away from the base
  obtain ⟨enc, henc⟩ : ∃ enc : (F → β) → Finset (ι × β), enc = fun r =>
      (F.attach.filter fun i => r i ≠ base i.1).image fun i => (i.1, r i) := ⟨_, rfl⟩
  have hinj : Function.Injective enc := by
    have key : ∀ (r r' : F → β) (i : F), enc r = enc r' → r i ≠ base i.1 → r' i = r i := by
      intro r r' i h hi
      have h1 : (i.1, r i) ∈ enc r' := by
        rw [← h, henc]
        exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_attach _ _, hi⟩, rfl⟩
      rw [henc] at h1
      obtain ⟨j, -, hji⟩ := mem_image.1 h1
      have hj : j = i := Subtype.ext (congrArg Prod.fst hji)
      rw [← hj]
      rw [← hj] at hji
      exact congrArg Prod.snd hji
    intro r r' h
    funext i
    by_cases h1 : r i = base i.1
    · by_cases h2 : r' i = base i.1
      · rw [h1, h2]
      · exact key r' r i h.symm h2
    · exact (key r r' i h h1).symm
  have hsub : (T.image fun a (i : F) => g a i).image enc ⊆
      (range (m + 1)).biUnion fun k => Q.powersetCard k := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
    have hc : #(enc fun i : F => g a i) ≤ m := by
      rw [henc]
      refine card_image_le.trans (le_trans ?_ (hE a ha))
      refine card_le_card_of_injOn (fun i : F => i.1) (fun i hi => ?_) ?_
      · have hi' := mem_filter.1 hi
        exact mem_filter.2 ⟨i.2, hi'.2⟩
      · intro i _ j _ hij
        exact Subtype.ext hij
    refine mem_biUnion.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le hc), mem_powersetCard.2 ⟨?_, rfl⟩⟩
    intro x hx
    rw [henc] at hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [hQ]
    exact mem_biUnion.2 ⟨i.1, i.2, mem_image.2 ⟨g a i, hg a ha i.1 i.2, rfl⟩⟩
  calc #(T.image fun a (i : F) => g a i) = #((T.image fun a (i : F) => g a i).image enc) :=
        (card_image_of_injective _ hinj).symm
    _ ≤ #((range (m + 1)).biUnion fun k => Q.powersetCard k) := card_le_card hsub
    _ ≤ ∑ k ∈ range (m + 1), #(Q.powersetCard k) := card_biUnion_le
    _ = ∑ k ∈ range (m + 1), (#Q).choose k := by simp_rw [card_powersetCard]
    _ ≤ (#Q + 1) ^ m := sum_choose_le_pow _ _
    _ ≤ (#F * N + 1) ^ m := Nat.pow_le_pow_left (by omega) m

/-- `x^m ≤ exp Y` when `m ≤ M` and `M log x ≤ Y`. -/
theorem natCast_pow_le_exp {x m : ℕ} {M Y : ℝ} (hx : 1 ≤ x) (hm : (m : ℝ) ≤ M)
    (h : M * Real.log x ≤ Y) : ((x ^ m : ℕ) : ℝ) ≤ Real.exp Y := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rw [Nat.cast_pow, ← Real.exp_log (pow_pos hx0 m), Real.log_pow]
  exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hm hl).trans h)

/-! ### The statements of Sections 16, 17 and 18.1 -/

/-- **Proposition 16.1** (order allocations in large characteristics), in the form Section 18.2
uses it: "Take `0 < θ < 1/2` and assume `d ≤ L^{θ/10}`. There is a threshold `A = A(θ)` so that,
for the list at `p > L^A`, the `U` from Section 15 satisfies the following. Apart from
`O_θ(n²L^{−c_θ})` nonzero segments of `U`, `c_θ > 0`, the vectors of the two orders at all
listed places take at most `exp(L^θ)` values per squared length." Here for any finite list `Λ`
of places above primes `p > L^A`, in a weaker form, with only the order of the difference
`y − x` itself at each listed place; with `(1 − o(1))n` and `O_θ(n²L^{−c_θ})` read as `(1 − δ)n`
and `δn²` for each `δ > 0` and large `n`; and with a constant `C` in the bound
`D(P) ≤ Cn/√L`. It is not proved in this library. -/
def LargeCharacteristics : Prop :=
  ∀ C θ δ : ℝ, 0 < θ → θ < 1 / 2 → 0 < δ → ∃ (A : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P → ConjStable K →
      (finrank ℚ K : ℝ) ≤ Real.log (2 * #P) ^ (θ / 10) →
      FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ A < resChar 𝔭.asIdeal) →
        ∃ U ⊆ P, ∃ S ⊆ U.offDiag, (1 - δ) * #P ≤ #U ∧ (#(U.offDiag \ S) : ℝ) ≤ δ * #P ^ 2 ∧
          ∀ r : ℝ, (#((S.filter fun p => ‖algebraMap K ℂ (p.2 - p.1)‖ = r).image
            fun p (𝔭 : Λ) => orderVector K (p.2 - p.1) 𝔭) : ℝ) ≤
              Real.exp (Real.log (2 * #P) ^ θ)

/-- **Proposition 17.1 with Section 17.5** (small residue characteristics), in the form Section
18.2 uses it, with `S = L`, `H = L^{0.005}` and `ϵ = γ/10`: for a list `Λ` of places, one over
each of some distinct primes `L^{γ/10} ≤ p ≤ L^A`, with `f log p = log N𝔭 ≤ √H` for each, outside
`O(nL^{−β})` points ("outside `O(nS^{−β})` points, each point is an outlier at most `b₀` times")
and `O(n²L^{−3})` pairs ("Then `N > S^{γ/3}` occurs on at most `O_{b,A}(n²S^{−3})` pairs"), the
orders of `y − x` at the listed places equal fixed values, those of the normalizations, except at
`O(L^{γ/3})` places: "On all remaining pairs both normalized difference orders are zero at each
good prime except in at most `S^{γ/3} + 2b₀` positions, including the outliers", and at most
`S^{3η}` primes of the list, `η < ϵ/4`, are not good. Here with a constant `C` in the bound
`D(P) ≤ Cn/√L`, and for degrees `d ≤ 100W²`. It is proved in
`AgreementCount.lean` from Proposition 17.1 (`SmallResidueClasses`), which `HeavyClasses.lean`
proves from the output of Sections 17.1 to 17.3 (`ClassesStart`), a statement. -/
def SmallCharacteristics : Prop :=
  ∀ C γ A : ℝ, 0 < γ → γ < 1 → 1 < A → ∃ (c β : ℝ) (n₀ : ℕ), 0 < β ∧
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P → ConjStable K →
      (finrank ℚ K : ℝ) ≤ 100 * Real.log (Real.log (2 * #P)) ^ 2 →
      FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑Λ →
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ (γ / 10) ≤ resChar 𝔭.asIdeal ∧
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        ∃ U ⊆ P, ∃ S ⊆ U.offDiag, (#(P \ U) : ℝ) ≤ c * #P * Real.log (2 * #P) ^ (-β) ∧
          (#(U.offDiag \ S) : ℝ) ≤ c * #P ^ 2 * Real.log (2 * #P) ^ (-3 : ℝ) ∧
          ∃ base : HeightOneSpectrum (𝓞 K) → ℤᵐ⁰, ∀ p ∈ S,
            (#(Λ.filter fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ base 𝔭) : ℝ) ≤
              c * Real.log (2 * #P) ^ (γ / 3)

/-- **The lists of levels of Section 18.1**: "Take any fixed `A > 1`. Use as individual
coordinates `z` at every finite place above `p ≤ L^A`, and `σz` at every embedding into `ℂ`. …
For each finite place there is a list of `L^{O_A(1)}` orders, and for each embedding a list of
`L^{O_A(1)}` intervals of length one, such that all but `O_A(n²L^{−1/4}W)` segments satisfy all
lists simultaneously. At the embeddings the test concerns `log |σ(z − z′)|`." Here an interval of
length one is replaced by the at most 2 integer parts of its points, and `O_A(n²L^{−1/4}W)` is
read as `δn²` for each `δ > 0` and large `n`; with a constant `C` in the bound `D(P) ≤ Cn/√L`. It
is proved in `MarkedParts.lean` (`listsOfLevels`). -/
def ListsOfLevels : Prop :=
  ∀ C A δ : ℝ, 1 < A → 0 < δ → ∃ (B : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P → ConjStable K →
      (finrank ℚ K : ℝ) ≤ 100 * Real.log (Real.log (2 * #P)) ^ 2 →
      FewDistances C (P.image (algebraMap K ℂ)) →
      ∃ S ⊆ P.offDiag, (#(P.offDiag \ S) : ℝ) ≤ δ * #P ^ 2 ∧
        (∀ 𝔭 : HeightOneSpectrum (𝓞 K),
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A →
          ∃ O : Finset ℤᵐ⁰, (#O : ℝ) ≤ Real.log (2 * #P) ^ B ∧
            ∀ p ∈ S, orderVector K (p.2 - p.1) 𝔭 ∈ O) ∧
        ∀ σ : K →+* ℂ, ∃ I : Finset ℤ, (#I : ℝ) ≤ Real.log (2 * #P) ^ B ∧
          ∀ p ∈ S, ⌊Real.log ‖σ (p.2 - p.1)‖⌋ ∈ I

/-! ### The arithmetic of Section 18.2 -/

/-- The conditions on `L = log 2n` used in Section 18.2 for the order patterns. -/
theorem eventually_patterns_arith (A B c β γ δ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in Filter.atTop, 2 ≤ L ∧
      100 * Real.log L ^ 2 ≤ L ^ (γ / 10) ∧
      100 * A * Real.log L ^ 3 ≤ L ^ (1 / 400 : ℝ) ∧
      800 / δ * c * Real.log L ^ 2 ≤ L ^ β ∧
      800 / δ * c * Real.log L ^ 2 ≤ L ^ (3 : ℝ) ∧
      100 * (2 + c) * (A + B + 3) * L ^ (γ / 3) * Real.log L ^ 3 ≤ L ^ γ := by
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    eventually_monomial_le 100 2 (by positivity : (0 : ℝ) < γ / 10),
    eventually_monomial_le (100 * A) 3 (by norm_num : (0 : ℝ) < 1 / 400),
    eventually_monomial_le (800 / δ * c) 2 hβ,
    eventually_monomial_le (800 / δ * c) 2 (by norm_num : (0 : ℝ) < 3),
    eventually_monomial_le (100 * (2 + c) * (A + B + 3)) 3 (by linarith : γ / 3 < γ)]
    with L h1 h2 h3 h4 h5 h6
  rw [Real.rpow_zero, mul_one] at h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The count of patterns over the small primes: with `m ≤ d(L^{γ/10} + 1) + dcL^{γ/3}`
exceptional positions among `f ≤ d(L^A + 1)` places, and lists of `N ≤ L^B` orders,
`m log(fN + 1) ≤ L^γ`. -/
theorem patterns_count_arith {L A B c γ : ℝ} {d f N : ℕ} (hL : 2 ≤ L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hγ : 0 < γ) (hd : (d : ℝ) ≤ 100 * Real.log L ^ 2)
    (hdL : 100 * Real.log L ^ 2 ≤ L) (hf : (f : ℝ) ≤ d * (L ^ A + 1)) (hN : (N : ℝ) ≤ L ^ B)
    (h : 100 * (2 + c) * (A + B + 3) * L ^ (γ / 3) * Real.log L ^ 3 ≤ L ^ γ) :
    (d * (L ^ (γ / 10) + 1) + d * c * L ^ (γ / 3)) * Real.log ((f * N + 1 : ℕ) : ℝ) ≤
      L ^ γ := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLA : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA
  have hLB : 0 ≤ L ^ B := (Real.rpow_pos_of_pos hL0 B).le
  have hLg3 : 1 ≤ L ^ (γ / 3) := Real.one_le_rpow hL1 (by positivity)
  have hLg10 : L ^ (γ / 10) ≤ L ^ (γ / 3) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  -- the size of `fN + 1`
  have hx : ((f * N + 1 : ℕ) : ℝ) ≤ L ^ (A + B + 3) := by
    have e : L ^ (A + B + 3) = L ^ A * L ^ B * L ^ 3 := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0]
      norm_cast
    rw [e]
    push_cast
    have k1 : (f : ℝ) * N ≤ d * (L ^ A + 1) * L ^ B :=
      mul_le_mul hf hN (Nat.cast_nonneg N) (by positivity)
    have k2 : (d : ℝ) * (L ^ A + 1) * L ^ B ≤ L * (2 * L ^ A) * L ^ B := by
      have := hd.trans hdL
      gcongr
      linarith
    have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB
    obtain ⟨X, hX⟩ : ∃ X, X = L ^ A * L ^ B * L := ⟨_, rfl⟩
    have k3 : 2 ≤ X := by
      rw [hX]
      have : 1 ≤ L ^ A * L ^ B := one_le_mul_of_one_le_of_one_le hLA hLB1
      nlinarith
    have k4 : L * (2 * L ^ A) * L ^ B = 2 * X := by rw [hX]; ring
    have k5 : L ^ A * L ^ B * L ^ 3 = X * L ^ 2 := by rw [hX]; ring
    rw [k5]
    have k6 : 4 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hx1 : (1 : ℝ) ≤ ((f * N + 1 : ℕ) : ℝ) := by
    have : 1 ≤ f * N + 1 := by omega
    exact_mod_cast this
  have hlx : Real.log ((f * N + 1 : ℕ) : ℝ) ≤ (A + B + 3) * Real.log L := by
    rw [← Real.log_rpow hL0]
    exact Real.log_le_log (by linarith) hx
  have hlx0 : 0 ≤ Real.log ((f * N + 1 : ℕ) : ℝ) := Real.log_nonneg hx1
  have hM : (d : ℝ) * (L ^ (γ / 10) + 1) + d * c * L ^ (γ / 3) ≤
      100 * Real.log L ^ 2 * (2 + c) * L ^ (γ / 3) := by
    have k1 : (d : ℝ) * (L ^ (γ / 10) + 1) + d * c * L ^ (γ / 3) ≤ d * ((2 + c) * L ^ (γ / 3)) := by
      have : L ^ (γ / 10) + 1 + c * L ^ (γ / 3) ≤ (2 + c) * L ^ (γ / 3) := by nlinarith
      nlinarith
    have k2 : (d : ℝ) * ((2 + c) * L ^ (γ / 3)) ≤ 100 * Real.log L ^ 2 * ((2 + c) * L ^ (γ / 3)) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    linarith
  calc ((d : ℝ) * (L ^ (γ / 10) + 1) + d * c * L ^ (γ / 3)) * Real.log ((f * N + 1 : ℕ) : ℝ)
      ≤ (100 * Real.log L ^ 2 * (2 + c) * L ^ (γ / 3)) * ((A + B + 3) * Real.log L) :=
        mul_le_mul hM hlx hlx0 (by positivity)
    _ = 100 * (2 + c) * (A + B + 3) * L ^ (γ / 3) * Real.log L ^ 3 := by ring
    _ ≤ L ^ γ := h

/-- The losses of the `d` applications of Section 17: `d · c x L^{−β} ≤ δx/8` when
`d ≤ 100 (log L)²` and `(800/δ) c (log L)² ≤ L^β`. -/
theorem loss_arith {d c L β δ x : ℝ} (hd : d ≤ 100 * Real.log L ^ 2) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hL : 0 < L) (hx : 0 ≤ x) (h : 800 / δ * c * Real.log L ^ 2 ≤ L ^ β) :
    d * (c * x * L ^ (-β)) ≤ δ / 8 * x := by
  have hLb : 0 < L ^ β := Real.rpow_pos_of_pos hL β
  rw [Real.rpow_neg hL.le β]
  have k1 : 100 * Real.log L ^ 2 * c ≤ δ / 8 * L ^ β := by
    have e : 100 * Real.log L ^ 2 * c = δ / 8 * (800 / δ * c * Real.log L ^ 2) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have k2 : d * c ≤ δ / 8 * L ^ β := (mul_le_mul_of_nonneg_right hd hc).trans k1
  calc d * (c * x * (L ^ β)⁻¹) = d * c * x * (L ^ β)⁻¹ := by ring
    _ ≤ δ / 8 * L ^ β * x * (L ^ β)⁻¹ := by gcongr
    _ = δ / 8 * x := by field_simp

/-! ### Section 18.2: the order patterns -/

open scoped Classical in
/-- **Section 18.2, the order patterns**: `OrderPatterns` (what Sections 16 and 17 and Section
18.1 give Section 18.2) from Proposition 16.1, Proposition 17.1 with Section 17.5, and the lists
of Section 18.1. As in the manuscript, with `γ₀ = min(γ, 1/4)` in place of `γ` and
`A = max(A(γ₀), 2)`: Proposition 16.1 at the finite list of places above `p > L^A` at which some
difference has nonzero order (`d ≤ L^{γ₀/10}` for large `n`); Section 17 applied at most `d`
times, to classes of places above `L^{γ₀/10} ≤ p ≤ L^A` with one place per prime, its residue
degree requirement from `d log p ≤ 100W²·AW ≤ L^{1/400} = √H`, the combined loss
`d · O(n²(L^{−β} + L^{−3})) = o(n²)`; at most `d(L^{γ₀/10} + 1) + dcL^{γ₀/3}` exceptional
positions, the places above the primes below `L^{γ₀/10}` included; a list of `L^B` orders at each
by Section 18.1; at most `(d(L^A + 1)L^B + 1)^m ≤ exp(L^{γ₀})` patterns over `p ≤ L^A`; so at most
`exp(L^{γ₀})² ≤ exp(2L^γ)` order vectors at each length. -/
theorem orderPatterns_of_sections (h16 : LargeCharacteristics) (h17 : SmallCharacteristics)
    (h18 : ListsOfLevels) : OrderPatterns := by
  intro C γ δ hγ hδ
  -- the exponent of Section 16.1, the threshold `A`, and the constants
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ, γ₀ = min γ (1 / 4) := ⟨_, rfl⟩
  have hγ₀0 : 0 < γ₀ := by rw [hγ₀]; positivity
  have hγ₀γ : γ₀ ≤ γ := by rw [hγ₀]; exact min_le_left _ _
  have hγ₀4 : γ₀ ≤ 1 / 4 := by rw [hγ₀]; exact min_le_right _ _
  obtain ⟨A₀, n₁, h16'⟩ := h16 C γ₀ (δ / 4) hγ₀0 (by linarith) (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max A₀ 2 := ⟨_, rfl⟩
  have hA1 : 1 < A := by rw [hA]; exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hAA₀ : A₀ ≤ A := by rw [hA]; exact le_max_left _ _
  obtain ⟨B, n₂, h18'⟩ := h18 C A (δ / 4) hA1 (by positivity)
  obtain ⟨c, β, n₃, hβ, h17'⟩ := h17 C γ₀ A hγ₀0 (by linarith) hA1
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = max c 0 := ⟨_, rfl⟩
  have hcc' : c ≤ c' := by rw [hc']; exact le_max_left _ _
  have hc'0 : 0 ≤ c' := by rw [hc']; exact le_max_right _ _
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max B 0 := ⟨_, rfl⟩
  have hBB' : B ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB'0 : 0 ≤ B' := by rw [hB']; exact le_max_right _ _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (eventually_patterns_arith A B' c' β γ₀ δ hβ hγ₀0)
  refine ⟨B, max (max n₁ n₂) (max n₃ ⌈Real.exp X₀⌉₊), ?_⟩
  intro K _ P hn hconj hdeg hfew
  have hn1 : n₁ ≤ #P := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ #P := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n₃ ≤ #P := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnX : ⌈Real.exp X₀⌉₊ ≤ #P := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnX' : Real.exp X₀ ≤ (#P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnX)
  have hn0 : (0 : ℝ) < #P := (Real.exp_pos _).trans_le hnX'
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (2 * #P) := ⟨_, rfl⟩
  have hLX : X₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith
  obtain ⟨hL2, hLd, hLres, hLβ, hL3, hLcount⟩ := hX₀ L hLX
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hdeg' := hdeg
  rw [← hL] at hdeg'
  rw [← hL]
  have hdL : 100 * Real.log L ^ 2 ≤ L := hLd.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : γ₀ / 10 ≤ 1))
  -- Section 16.1 at the places above `p > L^A` where some difference has nonzero order
  have hD : ∀ v ∈ P.offDiag.image (fun p => p.2 - p.1), v ≠ 0 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    exact sub_ne_zero.2 (mem_offDiag.1 hp).2.2.symm
  obtain ⟨Z, hZ⟩ := exists_places_support _ hD
  obtain ⟨Λb, hΛb⟩ : ∃ Λb : Finset (HeightOneSpectrum (𝓞 K)),
      Λb = Z.filter fun 𝔭 => L ^ A < resChar 𝔭.asIdeal := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁P, S₁, hS₁U, hU₁c, hS₁c, hord₁⟩ := h16' K P hn1 hconj
    (by rw [← hL]; linarith) hfew Λb (by
      intro 𝔭 h𝔭
      rw [hΛb] at h𝔭
      rw [← hL]
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hL1 hAA₀) (mem_filter.1 h𝔭).2)
  rw [← hL] at hord₁
  -- the lists of Section 18.1
  obtain ⟨S₃, hS₃P, hS₃c, hO, hI⟩ := h18' K P hn2 hconj hdeg hfew
  rw [← hL] at hO hI
  -- the places above `p ≤ L^A`, those above `p ≤ L^ϵ`, and the classes of the others
  obtain ⟨F, hF, hFc⟩ := exists_places_le (K := K) ⌊L ^ A⌋₊
  obtain ⟨Fe, hFe, hFec⟩ := exists_places_le (K := K) ⌊L ^ (γ₀ / 10)⌋₊
  obtain ⟨cls, hcls, hclsinj⟩ := exists_classes (F \ Fe)
    (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) (d := finrank ℚ K)
    (fun p => card_filter_resChar_le _ p)
  -- Section 17 for each class
  have hsm : ∀ j : ℕ, ∃ U ⊆ P, ∃ S ⊆ U.offDiag, (#(P \ U) : ℝ) ≤ c * #P * L ^ (-β) ∧
      (#(U.offDiag \ S) : ℝ) ≤ c * #P ^ 2 * L ^ (-3 : ℝ) ∧
      ∃ base : HeightOneSpectrum (𝓞 K) → ℤᵐ⁰, ∀ p ∈ S,
        (#(((F \ Fe).filter fun 𝔭 => cls 𝔭 = j).filter
          fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ base 𝔭) : ℝ) ≤ c * L ^ (γ₀ / 3) := by
    intro j
    have h := h17' K P hn3 hconj hdeg hfew ((F \ Fe).filter fun 𝔭 => cls 𝔭 = j) (by
      intro 𝔭 h𝔭 𝔮 h𝔮 heq
      have h1 := mem_filter.1 (mem_coe.1 h𝔭)
      have h2 := mem_filter.1 (mem_coe.1 h𝔮)
      exact hclsinj 𝔭 h1.1 𝔮 h2.1 heq (h1.2.trans h2.2.symm)) (by
      intro 𝔭 h𝔭
      have h2 := mem_sdiff.1 (mem_filter.1 h𝔭).1
      have hpF := (hF 𝔭).1 h2.1
      have hpFe : ¬ resChar 𝔭.asIdeal ≤ ⌊L ^ (γ₀ / 10)⌋₊ := fun h => h2.2 ((hFe 𝔭).2 h)
      have hpA : (resChar 𝔭.asIdeal : ℝ) ≤ L ^ A :=
        (Nat.le_floor_iff (Real.rpow_nonneg hL0.le _)).1 hpF
      rw [← hL]
      refine ⟨((Nat.floor_lt (Real.rpow_nonneg hL0.le _)).1 (not_le.1 hpFe)).le, hpA, ?_⟩
      have hp := resChar_place_prime 𝔭
      have hp0 : (0 : ℝ) < resChar 𝔭.asIdeal := by exact_mod_cast hp.pos
      have hlogp : Real.log (resChar 𝔭.asIdeal) ≤ A * Real.log L := by
        rw [← Real.log_rpow hL0]
        exact Real.log_le_log hp0 hpA
      have hlogp0 : 0 ≤ Real.log (resChar 𝔭.asIdeal) :=
        Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hsq : Real.sqrt (L ^ (1 / 200 : ℝ)) = L ^ (1 / 400 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        norm_num
      rw [hsq]
      calc Real.log (Ideal.absNorm 𝔭.asIdeal)
          ≤ finrank ℚ K * Real.log (resChar 𝔭.asIdeal) := log_absNorm_le 𝔭
        _ ≤ (100 * Real.log L ^ 2) * (A * Real.log L) :=
          mul_le_mul hdeg' hlogp hlogp0 (by positivity)
        _ = 100 * A * Real.log L ^ 3 := by ring
        _ ≤ L ^ (1 / 400 : ℝ) := hLres)
    rw [← hL] at h
    exact h
  choose Us hUsP Ss hSsU hUsc hSsc bases hbases using hsm
  -- the retained points and segments
  obtain ⟨U, hU⟩ : ∃ U : Finset K, U = U₁ ∩ P.filter fun x => ∀ j < finrank ℚ K, x ∈ Us j :=
    ⟨_, rfl⟩
  have hUP : U ⊆ P := by rw [hU]; exact inter_subset_left.trans hU₁P
  have hUU₁ : U ⊆ U₁ := by rw [hU]; exact inter_subset_left
  have hUUs : ∀ j < finrank ℚ K, U ⊆ Us j := by
    intro j hj x hx
    rw [hU] at hx
    exact (mem_filter.1 (mem_inter.1 hx).2).2 j hj
  obtain ⟨S, hS⟩ : ∃ S : Finset (K × K),
      S = (S₁ ∩ S₃).filter fun p => p ∈ U.offDiag ∧ ∀ j < finrank ℚ K, p ∈ Ss j := ⟨_, rfl⟩
  have hSU : S ⊆ U.offDiag := fun p hp => by rw [hS] at hp; exact (mem_filter.1 hp).2.1
  have hSS₁ : S ⊆ S₁ := fun p hp => by
    rw [hS] at hp; exact (mem_inter.1 (mem_filter.1 hp).1).1
  have hSS₃ : S ⊆ S₃ := fun p hp => by
    rw [hS] at hp; exact (mem_inter.1 (mem_filter.1 hp).1).2
  have hSSs : ∀ j < finrank ℚ K, S ⊆ Ss j := fun j hj p hp => by
    rw [hS] at hp; exact (mem_filter.1 hp).2.2 j hj
  have hd0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  refine ⟨U, hUP, S, hSU, ?_, ?_, ?_, ?_⟩
  -- the size of `U`
  · have hPU : P \ U ⊆ (P \ U₁) ∪ (range (finrank ℚ K)).biUnion fun j => P \ Us j := by
      intro x hx
      obtain ⟨hxP, hxU⟩ := mem_sdiff.1 hx
      by_cases h1 : x ∈ U₁
      · have h2 : ¬ ∀ j < finrank ℚ K, x ∈ Us j := fun h =>
          hxU (by rw [hU]; exact mem_inter.2 ⟨h1, mem_filter.2 ⟨hxP, h⟩⟩)
        obtain ⟨j, hj⟩ := Classical.not_forall.1 h2
        obtain ⟨hj1, hj2⟩ := not_imp.1 hj
        exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj1, mem_sdiff.2 ⟨hxP, hj2⟩⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨hxP, h1⟩)
    have h1 : #(P \ U) ≤ #(P \ U₁) + ∑ j ∈ range (finrank ℚ K), #(P \ Us j) :=
      (card_le_card hPU).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h1' : (#(P \ U) : ℝ) ≤ #(P \ U₁) + ∑ j ∈ range (finrank ℚ K), (#(P \ Us j) : ℝ) := by
      exact_mod_cast h1
    have h2 : (#(P \ U₁) : ℝ) ≤ δ / 4 * #P := by
      have e := card_sdiff_add_card_eq_card hU₁P
      have e' : ((#(P \ U₁) + #U₁ : ℕ) : ℝ) = #P := by exact_mod_cast e
      push_cast at e'
      linarith
    have h3 : ∑ j ∈ range (finrank ℚ K), (#(P \ Us j) : ℝ) ≤
        finrank ℚ K * (c' * #P * L ^ (-β)) := by
      calc ∑ j ∈ range (finrank ℚ K), (#(P \ Us j) : ℝ)
          ≤ ∑ _j ∈ range (finrank ℚ K), c' * #P * L ^ (-β) := sum_le_sum fun j _ =>
            (hUsc j).trans (by gcongr)
        _ = finrank ℚ K * (c' * #P * L ^ (-β)) := by rw [sum_const, card_range, nsmul_eq_mul]
    have h4 := loss_arith hdeg' hc'0 hδ hL0 hn0.le hLβ
    have e := card_sdiff_add_card_eq_card hUP
    have e' : ((#(P \ U) + #U : ℕ) : ℝ) = #P := by exact_mod_cast e
    push_cast at e'
    nlinarith
  -- the omitted segments of `U`
  · have hUS : U.offDiag \ S ⊆ ((U₁.offDiag \ S₁) ∪ (P.offDiag \ S₃)) ∪
        (range (finrank ℚ K)).biUnion fun j => (Us j).offDiag \ Ss j := by
      intro p hp
      obtain ⟨hpU, hpS⟩ := mem_sdiff.1 hp
      by_cases h1 : p ∈ S₁
      · by_cases h3 : p ∈ S₃
        · have h4 : ¬ ∀ j < finrank ℚ K, p ∈ Ss j := fun h =>
            hpS (by rw [hS]; exact mem_filter.2 ⟨mem_inter.2 ⟨h1, h3⟩, hpU, h⟩)
          obtain ⟨j, hj⟩ := Classical.not_forall.1 h4
          obtain ⟨hj1, hj2⟩ := not_imp.1 hj
          exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj1,
            mem_sdiff.2 ⟨offDiag_mono (hUUs j hj1) hpU, hj2⟩⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨offDiag_mono hUP hpU, h3⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨offDiag_mono hUU₁ hpU, h1⟩))
    have h1 : #(U.offDiag \ S) ≤ #(U₁.offDiag \ S₁) + #(P.offDiag \ S₃) +
        ∑ j ∈ range (finrank ℚ K), #((Us j).offDiag \ Ss j) :=
      (card_le_card hUS).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
    have h1' : (#(U.offDiag \ S) : ℝ) ≤ #(U₁.offDiag \ S₁) + #(P.offDiag \ S₃) +
        ∑ j ∈ range (finrank ℚ K), (#((Us j).offDiag \ Ss j) : ℝ) := by exact_mod_cast h1
    have h3 : ∑ j ∈ range (finrank ℚ K), (#((Us j).offDiag \ Ss j) : ℝ) ≤
        finrank ℚ K * (c' * (#P : ℝ) ^ 2 * L ^ (-3 : ℝ)) := by
      calc ∑ j ∈ range (finrank ℚ K), (#((Us j).offDiag \ Ss j) : ℝ)
          ≤ ∑ _j ∈ range (finrank ℚ K), c' * (#P : ℝ) ^ 2 * L ^ (-3 : ℝ) :=
            sum_le_sum fun j _ => (hSsc j).trans (by gcongr)
        _ = finrank ℚ K * (c' * (#P : ℝ) ^ 2 * L ^ (-3 : ℝ)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
    have h4 := loss_arith hdeg' hc'0 hδ hL0 (by positivity : (0 : ℝ) ≤ (#P : ℝ) ^ 2) hL3
    linarith
  -- the order patterns at each length
  · intro r
    obtain ⟨T, hT⟩ : ∃ T : Finset (K × K),
        T = S.filter fun p => ‖algebraMap K ℂ (p.2 - p.1)‖ = r := ⟨_, rfl⟩
    rw [← hT]
    have hTS : T ⊆ S := by rw [hT]; exact filter_subset _ _
    -- the patterns at the places above `p > L^A`: Section 16.1
    have hbig : (#(T.image fun p (𝔭 : Λb) => orderVector K (p.2 - p.1) 𝔭) : ℝ) ≤
        Real.exp (L ^ γ₀) := by
      refine le_trans ?_ (hord₁ r)
      have h1 : T ⊆ S₁.filter fun p => ‖algebraMap K ℂ (p.2 - p.1)‖ = r := by
        intro p hp
        rw [hT] at hp
        exact mem_filter.2 ⟨hSS₁ (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
      exact_mod_cast card_le_card (image_subset_image h1)
    -- the patterns at the places above `p ≤ L^A`: Sections 17 and 18.1
    have hsmall : (#(T.image fun p (𝔭 : F) => orderVector K (p.2 - p.1) 𝔭) : ℝ) ≤
        Real.exp (L ^ γ₀) := by
      have hO' : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ∃ O : Finset ℤᵐ⁰,
          (resChar 𝔭.asIdeal : ℝ) ≤ L ^ A →
            (#O : ℝ) ≤ L ^ B ∧ ∀ p ∈ S₃, orderVector K (p.2 - p.1) 𝔭 ∈ O := by
        intro 𝔭
        by_cases h : (resChar 𝔭.asIdeal : ℝ) ≤ L ^ A
        · obtain ⟨O, hO1, hO2⟩ := hO 𝔭 h
          exact ⟨O, fun _ => ⟨hO1, hO2⟩⟩
        · exact ⟨∅, fun h' => absurd h' h⟩
      choose O hOs using hO'
      have hFA : ∀ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ) ≤ L ^ A := fun 𝔭 h𝔭 =>
        (Nat.le_floor_iff (Real.rpow_nonneg hL0.le _)).1 ((hF 𝔭).1 h𝔭)
      have hON : ∀ 𝔭 ∈ F, #(O 𝔭) ≤ ⌊L ^ B'⌋₊ := fun 𝔭 h𝔭 =>
        Nat.le_floor (((hOs 𝔭 (hFA 𝔭 h𝔭)).1).trans
          (Real.rpow_le_rpow_of_exponent_le hL1 hBB'))
      have hg : ∀ p ∈ T, ∀ 𝔭 ∈ F, orderVector K (p.2 - p.1) 𝔭 ∈ O 𝔭 := fun p hp 𝔭 h𝔭 =>
        (hOs 𝔭 (hFA 𝔭 h𝔭)).2 p (hSS₃ (hTS hp))
      -- the exceptional positions
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = finrank ℚ K * (L ^ (γ₀ / 10) + 1) +
          finrank ℚ K * c' * L ^ (γ₀ / 3) := ⟨_, rfl⟩
      have hM0 : 0 ≤ M := by rw [hM]; positivity
      have hE : ∀ p ∈ T,
          #(F.filter fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ bases (cls 𝔭) 𝔭) ≤ ⌊M⌋₊ := by
        intro p hp
        apply Nat.le_floor
        have hpS := hTS hp
        obtain ⟨Ex, hEx⟩ : ∃ Ex : ℕ → Finset (HeightOneSpectrum (𝓞 K)), Ex = fun j =>
            ((F \ Fe).filter fun 𝔭 => cls 𝔭 = j).filter
              fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ bases j 𝔭 := ⟨_, rfl⟩
        have hsub : (F.filter fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ bases (cls 𝔭) 𝔭) ⊆
            Fe ∪ (range (finrank ℚ K)).biUnion Ex := by
          intro 𝔭 h𝔭
          obtain ⟨h1, h2⟩ := mem_filter.1 h𝔭
          by_cases h3 : 𝔭 ∈ Fe
          · exact mem_union_left _ h3
          · have h4 : 𝔭 ∈ F \ Fe := mem_sdiff.2 ⟨h1, h3⟩
            refine mem_union_right _ (mem_biUnion.2 ⟨cls 𝔭, mem_range.2 (hcls 𝔭 h4), ?_⟩)
            rw [hEx]
            exact mem_filter.2 ⟨mem_filter.2 ⟨h4, rfl⟩, h2⟩
        have k1 : #(F.filter fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ bases (cls 𝔭) 𝔭) ≤
            #Fe + ∑ j ∈ range (finrank ℚ K), #(Ex j) :=
          (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_biUnion_le _))
        have k1' : (#(F.filter fun 𝔭 => orderVector K (p.2 - p.1) 𝔭 ≠ bases (cls 𝔭) 𝔭) : ℝ) ≤
            #Fe + ∑ j ∈ range (finrank ℚ K), (#(Ex j) : ℝ) := by exact_mod_cast k1
        have k2 : (#Fe : ℝ) ≤ finrank ℚ K * (L ^ (γ₀ / 10) + 1) := by
          have h1 : (#Fe : ℝ) ≤ finrank ℚ K * (⌊L ^ (γ₀ / 10)⌋₊ + 1) := by exact_mod_cast hFec
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hd0)
          gcongr
          exact Nat.floor_le (Real.rpow_nonneg hL0.le _)
        have k3 : ∑ j ∈ range (finrank ℚ K), (#(Ex j) : ℝ) ≤
            finrank ℚ K * (c' * L ^ (γ₀ / 3)) := by
          calc ∑ j ∈ range (finrank ℚ K), (#(Ex j) : ℝ)
              ≤ ∑ _j ∈ range (finrank ℚ K), c' * L ^ (γ₀ / 3) := sum_le_sum fun j hj => by
                rw [hEx]
                exact (hbases j p (hSSs j (mem_range.1 hj) hpS)).trans (by gcongr)
            _ = finrank ℚ K * (c' * L ^ (γ₀ / 3)) := by
              rw [sum_const, card_range, nsmul_eq_mul]
        rw [hM]
        nlinarith
      have h1 : #(T.image fun p (𝔭 : F) => orderVector K (p.2 - p.1) 𝔭) ≤
          (#F * ⌊L ^ B'⌋₊ + 1) ^ ⌊M⌋₊ :=
        card_image_near_base_le F (fun 𝔭 => bases (cls 𝔭) 𝔭) O hON T
          (fun p => orderVector K (p.2 - p.1)) hg hE
      have hFc' : (#F : ℝ) ≤ finrank ℚ K * (L ^ A + 1) := by
        have h2 : (#F : ℝ) ≤ finrank ℚ K * (⌊L ^ A⌋₊ + 1) := by exact_mod_cast hFc
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hd0)
        gcongr
        exact Nat.floor_le (Real.rpow_nonneg hL0.le _)
      have hN' : (⌊L ^ B'⌋₊ : ℝ) ≤ L ^ B' := Nat.floor_le (Real.rpow_nonneg hL0.le _)
      have hcount := patterns_count_arith hL2 (by linarith : (0 : ℝ) ≤ A) hB'0 hc'0 hγ₀0
        hdeg' hdL hFc' hN' hLcount
      have h1' : (#(T.image fun p (𝔭 : F) => orderVector K (p.2 - p.1) 𝔭) : ℝ) ≤
          (((#F * ⌊L ^ B'⌋₊ + 1) ^ ⌊M⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      refine h1'.trans ?_
      refine natCast_pow_le_exp (by omega) (Nat.floor_le hM0) ?_
      rw [hM]
      exact hcount
    -- an order vector is determined by its patterns at the two kinds of places
    have hinj : Set.InjOn (fun g : HeightOneSpectrum (𝓞 K) → ℤᵐ⁰ =>
        ((fun 𝔭 : Λb => g 𝔭), (fun 𝔭 : F => g 𝔭)))
        ↑(T.image fun p => orderVector K (p.2 - p.1)) := by
      intro g hg g' hg' h
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hg)
      obtain ⟨p', hp', rfl⟩ := mem_image.1 (mem_coe.1 hg')
      funext 𝔭
      by_cases h1 : 𝔭 ∈ F
      · exact congrFun (congrArg Prod.snd h) ⟨𝔭, h1⟩
      · by_cases h2 : 𝔭 ∈ Λb
        · exact congrFun (congrArg Prod.fst h) ⟨𝔭, h2⟩
        · have h3 : L ^ A < resChar 𝔭.asIdeal :=
            (Nat.floor_lt (Real.rpow_nonneg hL0.le _)).1
              (not_le.1 fun h' => h1 ((hF 𝔭).2 h'))
          have h4 : 𝔭 ∉ Z := fun hz => h2 (by rw [hΛb]; exact mem_filter.2 ⟨hz, h3⟩)
          show 𝔭.valuation K (p.2 - p.1) = 𝔭.valuation K (p'.2 - p'.1)
          rw [hZ _ (mem_image_of_mem _ (offDiag_mono hUP (hSU (hTS hp)))) 𝔭 h4,
            hZ _ (mem_image_of_mem _ (offDiag_mono hUP (hSU (hTS hp')))) 𝔭 h4]
    calc (#(T.image fun p => orderVector K (p.2 - p.1)) : ℝ)
        = #((T.image fun p => orderVector K (p.2 - p.1)).image fun g =>
            ((fun 𝔭 : Λb => g 𝔭), (fun 𝔭 : F => g 𝔭))) := by rw [card_image_of_injOn hinj]
      _ ≤ #((T.image fun p (𝔭 : Λb) => orderVector K (p.2 - p.1) 𝔭) ×ˢ
            (T.image fun p (𝔭 : F) => orderVector K (p.2 - p.1) 𝔭)) := by
          refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
          obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hg
          exact mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
      _ = (#(T.image fun p (𝔭 : Λb) => orderVector K (p.2 - p.1) 𝔭) : ℝ) *
            #(T.image fun p (𝔭 : F) => orderVector K (p.2 - p.1) 𝔭) := by
          rw [card_product, Nat.cast_mul]
      _ ≤ Real.exp (L ^ γ₀) * Real.exp (L ^ γ₀) :=
          mul_le_mul hbig hsmall (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * L ^ γ₀) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * L ^ γ) := by
          gcongr
  -- the levels at the embeddings
  · intro σ
    obtain ⟨I, hIc, hIm⟩ := hI σ
    exact ⟨I, hIc, fun p hp => hIm p (hSS₃ hp)⟩

/-- **Proposition 18.1 from Sections 16, 17 and 18.1**: `SmallDifferenceSets` from Proposition
16.1, Proposition 17.1 with Section 17.5, and the lists of Section 18.1. -/
theorem smallDifferenceSets_of_sections (h16 : LargeCharacteristics) (h17 : SmallCharacteristics)
    (h18 : ListsOfLevels) : SmallDifferenceSets :=
  smallDifferenceSets_of_orderPatterns (orderPatterns_of_sections h16 h17 h18)

/-- **Proposition 21.1 with Section 21.5**, on the theorem of Sanders, Propositions 16.1 and
17.1 with Section 17.5, the lists of Section 18.1, and the elimination estimates (19.1) and
(19.2). -/
theorem exists_compressed_of_sections (hSa : Sanders) (h16 : LargeCharacteristics)
    (h17 : SmallCharacteristics) (h18 : ListsOfLevels) (hS : SmallSolutions)
    (hE : EliminationEstimate) (C : ℝ) {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_patterns hSa (orderPatterns_of_sections h16 h17 h18) hS hE C ha hρ hρa hε

end ArithmeticRigidity.AssertionB

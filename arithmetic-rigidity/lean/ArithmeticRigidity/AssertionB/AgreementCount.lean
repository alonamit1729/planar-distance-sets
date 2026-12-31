/-
Section 17.5 of Price's manuscript (Hexagon 2612.03581v1), counting agreements: Proposition 17.1
gives the form of Section 17 that Section 18.2 uses.

"17.5. Counting agreements. On the retained set let `N` count good primes at which both points
are integral in both coordinates and at least one first residue agrees. Then
`∑_{x ≠ y} (N(x, y) choose b) ≪_b n² S^D (2 ∑_{p ≤ S^A} 1/p)^b` (17.6). For each choice of `b`
primes and one agreeing coordinate per prime use (17.1) with one endpoint fixed. For each such
choice, allow the diagonal as well in the upper bound. The event is then a disjoint union of
rectangles. Across all choices there are at most `S^{O_b(A+1)} exp(O_b(√H))` rectangles used, by
grouping by the common labels. For any fixed `γ > 0`, choose `b` with `bγ/3 > D + 4`. Then
`N > S^{γ/3}` occurs on at most `O_{b,A}(n²S^{−3})` pairs, using even the harmonic sum over all
integers. On all remaining pairs both normalized difference orders are zero at each good prime
except in at most `S^{γ/3} + 2b₀` positions, including the outliers." (Section 17.5)

The count of pairs needs only (17.1); the rectangles of the manuscript serve other uses of the
same event. With one coordinate per place (Section 18.2 uses only the order of `y − x` itself),
(17.6) holds without the factor `2^b`.

* `SmallResidueClasses`: Proposition 17.1 with `S = L`, `H = L^{0.005}`, in a weaker form with one
  coordinate per place; a statement, proved in `HeavyClasses.lean` from the output of Sections
  17.1 to 17.3 (`ClassesStart`).
* `sum_powersetCard_prod_le_pow`, `sum_choose_card_eq`, `card_filter_mul_choose_le`,
  `sum_inv_le_one_add_log`: sums over `b`-subsets, double counting, Markov's inequality for a
  binomial moment, and the harmonic sum.
* `agreements`, `card_agree_on_le`, `sum_choose_agreements_le`: the agreements of a pair, and
  (17.6) from the class bound (17.1).
* `orderVector_sub_eq_of_integral`: where both points are integral and their first residues
  differ, the order of the difference is that of the normalization.
* `smallCharacteristics_of_residueClasses`: Section 17.5, the statement `SmallCharacteristics` of
  `PatternCount.lean` from Proposition 17.1.
* `orderPatterns_of_residueClasses`, `smallDifferenceSets_of_residueClasses`,
  `exists_compressed_of_residueClasses`: the order patterns, Proposition 18.1, and Proposition 21.1
  with Section 21.5 on Propositions 16.1 and 17.1.
-/
import ArithmeticRigidity.AssertionB.MarkedParts

open Finset Module NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-! ### Sums over subsets, binomial moments, harmonic sums -/

/-- The elementary symmetric sum of nonnegative weights is at most the power of their sum:
`∑_{J ⊆ s, |J| = b} ∏_{i ∈ J} w_i ≤ (∑_{i ∈ s} w_i)^b`. -/
theorem sum_powersetCard_prod_le_pow {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 ≤ w i) (b : ℕ) :
    ∑ J ∈ s.powersetCard b, ∏ i ∈ J, w i ≤ (∑ i ∈ s, w i) ^ b := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    cases b with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.2 (by simp)]
      simp
  | insert a s ha ih =>
    have hw' : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    have hwa : 0 ≤ w a := hw a (mem_insert_self a s)
    have hx : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hw'
    cases b with
    | zero => simp
    | succ k =>
      rw [powersetCard_succ_insert ha]
      have h1 := ih hw' (k + 1)
      have h2 := ih hw' k
      have hint : 0 ≤ ∑ J ∈ s.powersetCard (k + 1) ∩ (s.powersetCard k).image (insert a),
          ∏ i ∈ J, w i := by
        refine sum_nonneg fun J hJ => prod_nonneg fun i hi => hw' i ?_
        exact (mem_powersetCard.1 (mem_inter.1 hJ).1).1 hi
      have hunion := sum_union_inter (s₁ := s.powersetCard (k + 1))
        (s₂ := (s.powersetCard k).image (insert a)) (f := fun J => ∏ i ∈ J, w i)
      have himg : ∑ J ∈ (s.powersetCard k).image (insert a), ∏ i ∈ J, w i ≤
          w a * ∑ J ∈ s.powersetCard k, ∏ i ∈ J, w i := by
        refine (sum_image_le_of_nonneg fun J hJ => ?_).trans (le_of_eq ?_)
        · obtain ⟨J', hJ', rfl⟩ := mem_image.1 hJ
          refine prod_nonneg fun i hi => ?_
          rcases mem_insert.1 hi with rfl | hi
          · exact hwa
          · exact hw' i ((mem_powersetCard.1 hJ').1 hi)
        · rw [mul_sum]
          refine sum_congr rfl fun J hJ => ?_
          have haJ : a ∉ J := fun h => ha ((mem_powersetCard.1 hJ).1 h)
          rw [prod_insert haJ]
      have hpow : (∑ i ∈ s, w i) ^ k ≤ (w a + ∑ i ∈ s, w i) ^ k :=
        pow_le_pow_left₀ hx (by linarith) k
      rw [sum_insert ha]
      calc ∑ J ∈ s.powersetCard (k + 1) ∪ (s.powersetCard k).image (insert a), ∏ i ∈ J, w i
          ≤ (∑ i ∈ s, w i) ^ (k + 1) + w a * (∑ i ∈ s, w i) ^ k := by
            nlinarith [mul_le_mul_of_nonneg_left h2 hwa]
        _ = (w a + ∑ i ∈ s, w i) * (∑ i ∈ s, w i) ^ k := by ring
        _ ≤ (w a + ∑ i ∈ s, w i) * (w a + ∑ i ∈ s, w i) ^ k :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
        _ = (w a + ∑ i ∈ s, w i) ^ (k + 1) := by ring

/-- Double counting of `b`-subsets: the binomial moments of the sets `A q ⊆ G` add up to the
number of pairs `(q, J)` with `J ⊆ A q`, `|J| = b`. -/
theorem sum_choose_card_eq {α ι : Type*} [DecidableEq ι] (T : Finset α) (G : Finset ι)
    (A : α → Finset ι) (hA : ∀ q ∈ T, A q ⊆ G) (b : ℕ) :
    ∑ q ∈ T, (#(A q)).choose b = ∑ J ∈ G.powersetCard b, #(T.filter fun q => J ⊆ A q) := by
  have h1 : ∀ q ∈ T, (#(A q)).choose b =
      ∑ J ∈ G.powersetCard b, if J ⊆ A q then 1 else 0 := by
    intro q hq
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext J
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hJ, hc⟩
      exact ⟨⟨hJ.trans (hA q hq), hc⟩, hJ⟩
    · rintro ⟨⟨-, hc⟩, hJ⟩
      exact ⟨hJ, hc⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [card_filter]

/-- Markov's inequality for a binomial moment. -/
theorem card_filter_mul_choose_le {α : Type*} (T : Finset α) (N : α → ℕ) (t b : ℕ) :
    #(T.filter fun q => t ≤ N q) * t.choose b ≤ ∑ q ∈ T, (N q).choose b := by
  calc #(T.filter fun q => t ≤ N q) * t.choose b
      = ∑ _q ∈ T.filter (fun q => t ≤ N q), t.choose b := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ q ∈ T.filter (fun q => t ≤ N q), (N q).choose b :=
        sum_le_sum fun q hq => Nat.choose_le_choose b (mem_filter.1 hq).2
    _ ≤ ∑ q ∈ T, (N q).choose b := sum_le_sum_of_subset (filter_subset _ _)

/-- "Using even the harmonic sum over all integers": the reciprocals of distinct integers
`1 ≤ m ≤ X` add up to at most `1 + log X`. -/
theorem sum_inv_le_one_add_log {ι : Type*} (G : Finset ι) (p : ι → ℕ) (hinj : Set.InjOn p G)
    (hp : ∀ i ∈ G, 1 ≤ p i) {X : ℝ} (hX : 1 ≤ X) (hpX : ∀ i ∈ G, (p i : ℝ) ≤ X) :
    ∑ i ∈ G, ((p i : ℝ))⁻¹ ≤ 1 + Real.log X := by
  classical
  have h1 : ∑ m ∈ G.image p, ((m : ℝ))⁻¹ = ∑ i ∈ G, ((p i : ℝ))⁻¹ := sum_image hinj
  have hsub : G.image p ⊆ Icc 1 ⌊X⌋₊ := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
    exact mem_Icc.2 ⟨hp i hi, Nat.le_floor (hpX i hi)⟩
  have h2 : ∑ m ∈ G.image p, ((m : ℝ))⁻¹ ≤ ∑ m ∈ Icc 1 ⌊X⌋₊, ((m : ℝ))⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  have h3 : ∑ m ∈ Icc 1 ⌊X⌋₊, ((m : ℝ))⁻¹ = (harmonic ⌊X⌋₊ : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have h4 := harmonic_le_one_add_log ⌊X⌋₊
  have hf : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff X).2 hX
  have h5 : Real.log ⌊X⌋₊ ≤ Real.log X :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  linarith


section Agreements

variable {K : Type*} [Field K] [NumberField K]

/-- At a place where `x` and `y` are both integral in the coordinate normalized by
`z ↦ (z − z₀)/a`, and their first residues differ, the order of `y − x` is that of `a`. -/
theorem orderVector_sub_eq_of_integral (𝔭 : HeightOneSpectrum (𝓞 K)) {a z₀ x y : K}
    (hx : orderVector K (x - z₀) 𝔭 ≤ orderVector K a 𝔭)
    (hy : orderVector K (y - z₀) 𝔭 ≤ orderVector K a 𝔭)
    (hne : ¬ orderVector K (y - x) 𝔭 < orderVector K a 𝔭) :
    orderVector K (y - x) 𝔭 = orderVector K a 𝔭 := by
  have h : y - x = (y - z₀) - (x - z₀) := by ring
  have hle : orderVector K (y - x) 𝔭 ≤ orderVector K a 𝔭 := by
    unfold orderVector at hx hy ⊢
    rw [h]
    exact (Valuation.map_sub _ _ _).trans (max_le hy hx)
  exact le_antisymm hle (not_lt.1 hne)

variable (K) in
/-- The agreements of Section 17.5 for a segment `q = (x, y)`: the places of `G` at which both
points are integral in the normalized coordinate (`z ↦ (z − z₀ 𝔭)/a 𝔭`) and have the same first
residue there. -/
noncomputable def agreements (G : Finset (HeightOneSpectrum (𝓞 K)))
    (a z₀ : HeightOneSpectrum (𝓞 K) → K) (q : K × K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  G.filter fun 𝔭 => orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭 ∧
    orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭 ∧
    orderVector K (q.2 - q.1) 𝔭 < orderVector K (a 𝔭) 𝔭

/-- One `b`-subset `J` of places: the pairs of `U` that agree throughout `J` number at most
`|U|` times the bound for one class. -/
theorem card_agree_on_le [DecidableEq K] [DecidableEq (HeightOneSpectrum (𝓞 K))] (U : Finset K)
    (G : Finset (HeightOneSpectrum (𝓞 K))) (a z₀ : HeightOneSpectrum (𝓞 K) → K)
    (J : Finset (HeightOneSpectrum (𝓞 K))) {B : ℝ}
    (hB : 0 ≤ B)
    (hcls : ∀ x ∈ U, (∀ 𝔭 ∈ J, orderVector K (x - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭) →
      (#(U.filter fun y => ∀ 𝔭 ∈ J, orderVector K (y - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭 ∧
        orderVector K (y - x) 𝔭 < orderVector K (a 𝔭) 𝔭) : ℝ) ≤ B) :
    (#(U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q) : ℝ) ≤ #U * B := by
  have hmaps : ∀ q ∈ U.offDiag.filter (fun q => J ⊆ agreements K G a z₀ q), q.1 ∈ U :=
    fun q hq => (mem_offDiag.1 (mem_filter.1 hq).1).1
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hfib : ∀ x ∈ U, (#((U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q).filter
      fun q => q.1 = x) : ℝ) ≤ B := by
    intro x hx
    have h1 : #((U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q).filter
        fun q => q.1 = x) ≤ #(U.filter fun y => J ⊆ agreements K G a z₀ (x, y)) := by
      refine card_le_card_of_injOn (fun q => q.2) (fun q hq => ?_) ?_
      · have hq' := mem_filter.1 hq
        have hq'' := mem_filter.1 hq'.1
        have hq2 : q.2 ∈ U := (mem_offDiag.1 hq''.1).2.1
        refine mem_filter.2 ⟨hq2, ?_⟩
        have : q = (x, q.2) := Prod.ext hq'.2 rfl
        rw [← this]
        exact hq''.2
      · intro q hq q' hq' h
        exact Prod.ext ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) h
    refine (Nat.cast_le.2 h1).trans ?_
    by_cases hxJ : ∀ 𝔭 ∈ J, orderVector K (x - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭
    · refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)) (hcls x hx hxJ)
      have hy' := mem_filter.1 hy
      refine mem_filter.2 ⟨hy'.1, fun 𝔭 h𝔭 => ?_⟩
      have := (mem_filter.1 (hy'.2 h𝔭)).2
      exact ⟨this.2.1, this.2.2⟩
    · have h0 : (U.filter fun y => J ⊆ agreements K G a z₀ (x, y)) = ∅ := by
        refine filter_eq_empty_iff.2 fun y _ hJ => hxJ fun 𝔭 h𝔭 => ?_
        exact (mem_filter.1 (hJ h𝔭)).2.1
      rw [h0, card_empty, Nat.cast_zero]
      exact hB
  calc ∑ x ∈ U, (#((U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q).filter
        fun q => q.1 = x) : ℝ) ≤ ∑ _x ∈ U, B := sum_le_sum hfib
    _ = #U * B := by rw [sum_const, nsmul_eq_mul]

/-- **Estimate (17.6) of Section 17.5**: "On the retained set let `N` count good primes at which
both points are integral in both coordinates and at least one first residue agrees. Then
`∑_{x ≠ y} (N(x, y) choose b) ≪_b n² S^D (2 ∑_{p ≤ S^A} 1/p)^b`. For each choice of `b` primes
and one agreeing coordinate per prime use (17.1) with one endpoint fixed." Here with one
coordinate per place, so without the factor `2^b`, and with the class bound `M / q` of (17.1)
as a hypothesis, `q` the product of the weights `p 𝔭` of the chosen places. -/
theorem sum_choose_agreements_le [DecidableEq K] [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (U : Finset K) (G : Finset (HeightOneSpectrum (𝓞 K)))
    (a z₀ : HeightOneSpectrum (𝓞 K) → K) (p : HeightOneSpectrum (𝓞 K) → ℝ)
    (hp : ∀ 𝔭 ∈ G, 0 < p 𝔭) (b : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hcls : ∀ x ∈ U, ∀ J ⊆ G, #J ≤ b →
      (∀ 𝔭 ∈ J, orderVector K (x - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭) →
      (#(U.filter fun y => ∀ 𝔭 ∈ J, orderVector K (y - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭 ∧
        orderVector K (y - x) 𝔭 < orderVector K (a 𝔭) 𝔭) : ℝ) ≤ M / ∏ 𝔭 ∈ J, p 𝔭) :
    ∑ q ∈ U.offDiag, ((#(agreements K G a z₀ q)).choose b : ℝ) ≤
      #U * M * (∑ 𝔭 ∈ G, (p 𝔭)⁻¹) ^ b := by
  have hsub : ∀ q ∈ U.offDiag, agreements K G a z₀ q ⊆ G := fun q _ => filter_subset _ _
  have heq := sum_choose_card_eq U.offDiag G (agreements K G a z₀) hsub b
  have heq' : ∑ q ∈ U.offDiag, ((#(agreements K G a z₀ q)).choose b : ℝ) =
      ∑ J ∈ G.powersetCard b, (#(U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q) : ℝ) := by
    exact_mod_cast heq
  rw [heq']
  have hJ : ∀ J ∈ G.powersetCard b,
      (#(U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q) : ℝ) ≤
        #U * M * ∏ 𝔭 ∈ J, (p 𝔭)⁻¹ := by
    intro J hJ
    have hJ' := mem_powersetCard.1 hJ
    have hprod : 0 < ∏ 𝔭 ∈ J, p 𝔭 := prod_pos fun 𝔭 h𝔭 => hp 𝔭 (hJ'.1 h𝔭)
    have h := card_agree_on_le U G a z₀ J (div_nonneg hM hprod.le)
      (fun x hx hxJ => hcls x hx J hJ'.1 hJ'.2.le hxJ)
    rw [prod_inv_distrib, ← div_eq_mul_inv, mul_div_assoc]
    exact h
  calc ∑ J ∈ G.powersetCard b, (#(U.offDiag.filter fun q => J ⊆ agreements K G a z₀ q) : ℝ)
      ≤ ∑ J ∈ G.powersetCard b, #U * M * ∏ 𝔭 ∈ J, (p 𝔭)⁻¹ := sum_le_sum hJ
    _ = #U * M * ∑ J ∈ G.powersetCard b, ∏ 𝔭 ∈ J, (p 𝔭)⁻¹ := by rw [mul_sum]
    _ ≤ #U * M * (∑ 𝔭 ∈ G, (p 𝔭)⁻¹) ^ b :=
        mul_le_mul_of_nonneg_left
          (sum_powersetCard_prod_le_pow _ G (fun 𝔭 h𝔭 => (inv_pos.2 (hp 𝔭 h𝔭)).le) b)
          (by positivity)

end Agreements


/-! ### Proposition 17.1 as a statement, and Section 17.5 -/

/-- **Proposition 17.1** (small residue characteristics), in the form Section 17.5 uses it, with
`S = L`, `H = L^{0.005}`: "Use §11.1, with fixed `A > 1`, `0 < ϵ < 1`, and a list of places, one
over each of some distinct primes `S^ϵ ≤ p ≤ S^A`. Assume `f log p ≤ √H` for each. … We will
obtain some `η > 0` with `η < ϵ/4`, and `β > 0`. There are at most `S^{3η}` primes of this list to
set aside. At each remaining prime, called good, we normalize the two coordinates by separate
affine changes. A point is called an outlier at the prime if at least one coordinate is then
nonintegral. … There are constants `b₀`, `D`, independent of the fixed integer `b` in the next
assertion. For large enough `S` depending also on `b`, outside `O(nS^{−β})` points, each point is
an outlier at most `b₀` times. On this retained set, for every sublist of at most `b` good primes
and a choice of one first residue per prime, each joint class has mass `≤ S^D/q`,
`q = ∏ p` (17.1), over the chosen sublist."

Here in a weaker form, with one coordinate per place: the coordinate `z` at `𝔭` normalized by
`z ↦ (z − z₀ 𝔭)/a 𝔭`, so that `x` is integral when `ord_𝔭(x − z₀ 𝔭) ≥ ord_𝔭(a 𝔭)` and two
integral points have the same first residue when `ord_𝔭(y − x) > ord_𝔭(a 𝔭)` (in Mathlib's
multiplicative valuations, `orderVector` of `DisplacementCount.lean`, the inequalities turn
around). An outlier is a point that is not integral in this coordinate, and a joint class is
the class of an integral point `x`: the `y` integral with the same first residue at every place
of the sublist. Such a class lies in at most `2^b` joint classes of the manuscript (the places
where `y` is an outlier in the other coordinate), so the bound `S^D/q` becomes `S^{D+1}/q` for
large `S`. The good places, the normalizations and `β` may depend on `b`; the degree bound
`d ≤ 100W²` and the constant `C` in `D(P) ≤ Cn/√L` are as in `SmallCharacteristics`.
`smallResidueClasses_of_start` in `HeavyClasses.lean` proves it from `ClassesStart`, the output of
Sections 17.1 to 17.3, a statement not proved in this library. -/
def SmallResidueClasses : Prop :=
  ∀ C ϵ A : ℝ, 0 < ϵ → ϵ < 1 → 1 < A → ∃ (η D : ℝ) (b₀ : ℕ), 0 < η ∧ η < ϵ / 4 ∧
    ∀ b : ℕ, ∃ (c β : ℝ) (n₀ : ℕ), 0 < β ∧
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P → ConjStable K →
      (finrank ℚ K : ℝ) ≤ 100 * Real.log (Real.log (2 * #P)) ^ 2 →
      FewDistances C (P.image (algebraMap K ℂ)) →
      ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) ↑Λ →
        (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ ϵ ≤ resChar 𝔭.asIdeal ∧
          (resChar 𝔭.asIdeal : ℝ) ≤ Real.log (2 * #P) ^ A ∧
          Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.sqrt (Real.log (2 * #P) ^ (1 / 200 : ℝ))) →
        ∃ G ⊆ Λ, (#Λ : ℝ) ≤ #G + Real.log (2 * #P) ^ (3 * η) ∧
          ∃ a z₀ : HeightOneSpectrum (𝓞 K) → K, ∃ U ⊆ P,
            (#(P \ U) : ℝ) ≤ c * #P * Real.log (2 * #P) ^ (-β) ∧
            (∀ x ∈ U, #(G.filter fun 𝔭 =>
              ¬ orderVector K (x - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭) ≤ b₀) ∧
            ∀ x ∈ U, ∀ J ⊆ G, #J ≤ b →
              (∀ 𝔭 ∈ J, orderVector K (x - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭) →
              (#(U.filter fun y => ∀ 𝔭 ∈ J,
                orderVector K (y - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭 ∧
                orderVector K (y - x) 𝔭 < orderVector K (a 𝔭) 𝔭) : ℝ) ≤
                #P * Real.log (2 * #P) ^ D / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)

/-- The conditions on `L = log 2n` used in Section 17.5 for the fixed `b`. -/
theorem eventually_agreements_arith (A γ : ℝ) (b : ℕ) (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in Filter.atTop, 3 ≤ L ∧ 2 * (b : ℝ) ≤ L ^ (γ / 3) ∧
      (b.factorial : ℝ) * 2 ^ b * (1 + A * Real.log L) ^ b ≤ L := by
  have h2 : Filter.Tendsto (fun L : ℝ => L ^ (γ / 3)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), h2.eventually_ge_atTop (2 * (b : ℝ)),
    eventually_monomial_le ((b.factorial : ℝ) * 2 ^ b * (1 + A) ^ b) b
      (by norm_num : (0 : ℝ) < 1),
    Filter.eventually_ge_atTop (Real.exp 1)] with L h1 h2 h3 h4
  refine ⟨h1, h2, ?_⟩
  have hL0 : 0 < L := by linarith
  have hlog : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    exact h4
  rw [Real.rpow_zero, mul_one, Real.rpow_one] at h3
  have hY : 1 + A * Real.log L ≤ (1 + A) * Real.log L := by nlinarith
  have hY0 : 0 ≤ 1 + A * Real.log L := by nlinarith
  calc (b.factorial : ℝ) * 2 ^ b * (1 + A * Real.log L) ^ b
      ≤ (b.factorial : ℝ) * 2 ^ b * ((1 + A) * Real.log L) ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0 hY b) (by positivity)
    _ = (b.factorial : ℝ) * 2 ^ b * (1 + A) ^ b * Real.log L ^ b := by rw [mul_pow]; ring
    _ ≤ L := h3

open scoped Classical in
/-- **Section 17.5, counting agreements**: Proposition 17.1 (`SmallResidueClasses`) gives
`SmallCharacteristics`, the form in which Section 18.2 uses Proposition 17.1 with Section 17.5.
"For any fixed `γ > 0`, choose `b` with `bγ/3 > D + 4`. Then `N > S^{γ/3}` occurs on at most
`O_{b,A}(n²S^{−3})` pairs, using even the harmonic sum over all integers. On all remaining pairs
both normalized difference orders are zero at each good prime except in at most `S^{γ/3} + 2b₀`
positions, including the outliers." With `ϵ = γ/10`, the primes set aside, at most
`L^{3η} ≤ L^{γ/3}`, are added to the exceptional positions. -/
theorem smallCharacteristics_of_residueClasses (h17 : SmallResidueClasses) :
    SmallCharacteristics := by
  intro C γ A hγ hγ1 hA
  obtain ⟨η, D, b₀, hη, hηϵ, h⟩ := h17 C (γ / 10) A (by positivity) (by linarith) hA
  -- the fixed `b` of Section 17.5, with `bγ/3 ≥ D + 4`
  obtain ⟨b, hb⟩ : ∃ b : ℕ, D + 4 ≤ γ / 3 * b := by
    obtain ⟨b, hb⟩ := exists_nat_gt ((D + 4) / (γ / 3))
    refine ⟨b, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hb
    linarith
  obtain ⟨c, β, n₀, hβ, h'⟩ := h b
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (eventually_agreements_arith A γ b (by linarith) hγ)
  refine ⟨max c 0 + 2 + 2 * b₀, β, max n₀ ⌈Real.exp X₀⌉₊, hβ, ?_⟩
  intro K _ P hn hconj hdeg hfew Λ hinj hΛ
  have hn0 : n₀ ≤ #P := (le_max_left _ _).trans hn
  have hnX : ⌈Real.exp X₀⌉₊ ≤ #P := (le_max_right _ _).trans hn
  have hnX' : Real.exp X₀ ≤ (#P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnX)
  have hnpos : (0 : ℝ) < #P := (Real.exp_pos _).trans_le hnX'
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (2 * #P) := ⟨_, rfl⟩
  have hLX : X₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith
  obtain ⟨hL3, hLb, hLpoly⟩ := hX₀ L hLX
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨G, hGΛ, hGc, a, z₀, U, hUP, hUc, hout, hcls⟩ := h' K P hn0 hconj hdeg hfew Λ hinj hΛ
  rw [← hL] at hGc hUc hcls
  rw [← hL]
  have hΛ' : ∀ 𝔭 ∈ Λ, (resChar 𝔭.asIdeal : ℝ) ≤ L ^ A := fun 𝔭 h𝔭 => by
    have := (hΛ 𝔭 h𝔭).2.1
    rwa [← hL] at this
  -- the constants
  have hc' : c ≤ max c 0 + 2 + 2 * b₀ := by
    have := le_max_left c 0
    have : (0 : ℝ) ≤ 2 * b₀ := by positivity
    linarith
  have hc1 : (1 : ℝ) ≤ max c 0 + 2 + 2 * b₀ := by
    have := le_max_right c 0
    have : (0 : ℝ) ≤ 2 * b₀ := by positivity
    linarith
  have hLg : 1 ≤ L ^ (γ / 3) := Real.one_le_rpow hL1 (by positivity)
  -- (17.6): the binomial moment of the agreements
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + A * Real.log L) ^ b := ⟨_, rfl⟩
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hY1 : 1 ≤ Y := by
    rw [hY]
    exact one_le_pow₀ (by nlinarith)
  have hharm : ∑ 𝔭 ∈ G, ((resChar 𝔭.asIdeal : ℝ))⁻¹ ≤ 1 + A * Real.log L := by
    have h := sum_inv_le_one_add_log G (fun 𝔭 => resChar 𝔭.asIdeal)
      (hinj.mono (coe_subset.2 hGΛ)) (fun 𝔭 _ => (resChar_place_prime 𝔭).one_lt.le)
      (Real.one_le_rpow hL1 (by linarith)) (fun 𝔭 h𝔭 => hΛ' 𝔭 (hGΛ h𝔭))
    rwa [Real.log_rpow hL0] at h
  have hmom : ∑ q ∈ U.offDiag, ((#(agreements K G a z₀ q)).choose b : ℝ) ≤
      #P * (#P * L ^ D) * Y := by
    have h := sum_choose_agreements_le U G a z₀ (fun 𝔭 => (resChar 𝔭.asIdeal : ℝ))
      (fun 𝔭 _ => by exact_mod_cast (resChar_place_prime 𝔭).pos) b
      (by positivity : (0 : ℝ) ≤ #P * L ^ D) (fun x hx J hJ hJb hxJ => hcls x hx J hJ hJb hxJ)
    have hU : (#U : ℝ) ≤ #P := by exact_mod_cast card_le_card hUP
    have hpow : (∑ 𝔭 ∈ G, ((resChar 𝔭.asIdeal : ℝ))⁻¹) ^ b ≤ Y := by
      rw [hY]
      exact pow_le_pow_left₀ (sum_nonneg fun 𝔭 _ => by positivity) hharm b
    refine h.trans ?_
    have h0 : 0 ≤ (∑ 𝔭 ∈ G, ((resChar 𝔭.asIdeal : ℝ))⁻¹) ^ b :=
      pow_nonneg (sum_nonneg fun 𝔭 _ => by positivity) b
    calc (#U : ℝ) * (#P * L ^ D) * (∑ 𝔭 ∈ G, ((resChar 𝔭.asIdeal : ℝ))⁻¹) ^ b
        ≤ #P * (#P * L ^ D) * (∑ 𝔭 ∈ G, ((resChar 𝔭.asIdeal : ℝ))⁻¹) ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (by positivity)) h0
      _ ≤ #P * (#P * L ^ D) * Y := mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the retained pairs
  refine ⟨U, hUP, U.offDiag.filter fun q => (#(agreements K G a z₀ q) : ℝ) ≤ L ^ (γ / 3),
    filter_subset _ _, ?_, ?_, fun 𝔭 => orderVector K (a 𝔭) 𝔭, ?_⟩
  · -- the points left out
    refine hUc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' ?_) ?_)
    · positivity
    · positivity
  · -- the pairs with more than `L^{γ/3}` agreements: Markov for the binomial moment
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈L ^ (γ / 3)⌉₊ := ⟨_, rfl⟩
    have hTL : L ^ (γ / 3) ≤ T := hT ▸ Nat.le_ceil _
    have hsub : U.offDiag \ U.offDiag.filter (fun q => (#(agreements K G a z₀ q) : ℝ) ≤
        L ^ (γ / 3)) ⊆ U.offDiag.filter fun q => T ≤ #(agreements K G a z₀ q) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
      refine mem_filter.2 ⟨hq1, ?_⟩
      have : ¬ (#(agreements K G a z₀ q) : ℝ) ≤ L ^ (γ / 3) := fun h => hq2 (mem_filter.2 ⟨hq1, h⟩)
      rw [hT]
      exact Nat.ceil_le.2 (not_le.1 this).le
    have hmark := card_filter_mul_choose_le U.offDiag (fun q => #(agreements K G a z₀ q)) T b
    have hmark' : (#(U.offDiag.filter fun q => T ≤ #(agreements K G a z₀ q)) : ℝ) *
        (T.choose b : ℝ) ≤ #P * (#P * L ^ D) * Y := by
      refine le_trans ?_ hmom
      exact_mod_cast hmark
    -- the binomial coefficient at the threshold
    have hbT : 2 * (b : ℝ) ≤ T := hLb.trans hTL
    have hTb : (T : ℝ) / 2 ≤ ((T + 1 - b : ℕ) : ℝ) := by
      have hle : b ≤ T + 1 := by
        have : (b : ℝ) ≤ T + 1 := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hle]
      push_cast
      linarith
    have hchoose : (L ^ (γ / 3) / 2) ^ b / (b.factorial : ℝ) ≤ (T.choose b : ℝ) := by
      refine le_trans ?_ (Nat.pow_le_choose b T)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : L ^ (γ / 3) / 2 ≤ ((T + 1 - b : ℕ) : ℝ) := by linarith
      exact_mod_cast pow_le_pow_left₀ (by positivity) this b
    have hpowL : L ^ (D + 4) ≤ (L ^ (γ / 3)) ^ b := by
      rw [← Real.rpow_mul_natCast hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hb
    have hQ : L ^ (D + 3) * Y ≤ (T.choose b : ℝ) := by
      refine le_trans ?_ hchoose
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      have h4 : L ^ (D + 4) = L ^ (D + 3) * L := by
        rw [show D + 4 = (D + 3) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
      have hLD : 0 < L ^ (D + 3) := Real.rpow_pos_of_pos hL0 _
      calc L ^ (D + 3) * Y * (2 ^ b * (b.factorial : ℝ))
          = L ^ (D + 3) * ((b.factorial : ℝ) * 2 ^ b * Y) := by ring
        _ ≤ L ^ (D + 3) * L := mul_le_mul_of_nonneg_left (hY ▸ hLpoly) hLD.le
        _ = L ^ (D + 4) := h4.symm
        _ ≤ (L ^ (γ / 3)) ^ b := hpowL
    have hZ : (#(U.offDiag.filter fun q => T ≤ #(agreements K G a z₀ q)) : ℝ) ≤
        #P ^ 2 * L ^ (-3 : ℝ) := by
      have hY0 : 0 < Y := by linarith
      have hLD : 0 < L ^ (D + 3) := Real.rpow_pos_of_pos hL0 _
      have h1 : (#(U.offDiag.filter fun q => T ≤ #(agreements K G a z₀ q)) : ℝ) *
          (L ^ (D + 3) * Y) ≤ #P * (#P * L ^ D) * Y :=
        (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)).trans hmark'
      have h2 : L ^ (-3 : ℝ) * L ^ (D + 3) = L ^ D := by
        rw [← Real.rpow_add hL0]
        ring_nf
      rw [← mul_le_mul_iff_of_pos_right (mul_pos hLD hY0)]
      calc (#(U.offDiag.filter fun q => T ≤ #(agreements K G a z₀ q)) : ℝ) *
            (L ^ (D + 3) * Y) ≤ #P * (#P * L ^ D) * Y := h1
        _ = #P ^ 2 * L ^ (-3 : ℝ) * (L ^ (D + 3) * Y) := by rw [← h2]; ring
    calc (#(U.offDiag \ U.offDiag.filter (fun q => (#(agreements K G a z₀ q) : ℝ) ≤
          L ^ (γ / 3))) : ℝ)
        ≤ #(U.offDiag.filter fun q => T ≤ #(agreements K G a z₀ q)) := by
          exact_mod_cast card_le_card hsub
      _ ≤ #P ^ 2 * L ^ (-3 : ℝ) := hZ
      _ ≤ (max c 0 + 2 + 2 * b₀) * #P ^ 2 * L ^ (-3 : ℝ) := by
          have : 0 ≤ (#P : ℝ) ^ 2 * L ^ (-3 : ℝ) := by positivity
          nlinarith
  · -- the exceptional positions on a retained pair
    intro q hq
    obtain ⟨hqU, hqN⟩ := mem_filter.1 hq
    have hqU' := mem_offDiag.1 hqU
    have hsub : Λ.filter (fun 𝔭 => orderVector K (q.2 - q.1) 𝔭 ≠ orderVector K (a 𝔭) 𝔭) ⊆
        (Λ \ G) ∪ (G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭) ∪
          (G.filter fun 𝔭 => ¬ orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭) ∪
          agreements K G a z₀ q := by
      intro 𝔭 h𝔭
      obtain ⟨h𝔭Λ, hne⟩ := mem_filter.1 h𝔭
      by_cases hG : 𝔭 ∈ G
      · by_cases hx : orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭
        · by_cases hy : orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤ orderVector K (a 𝔭) 𝔭
          · by_cases hs : orderVector K (q.2 - q.1) 𝔭 < orderVector K (a 𝔭) 𝔭
            · exact mem_union_right _ (mem_filter.2 ⟨hG, hx, hy, hs⟩)
            · exact absurd (orderVector_sub_eq_of_integral 𝔭 hx hy hs) hne
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hG, hy⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hG, hx⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨h𝔭Λ, hG⟩)))
    have hcard := card_le_card hsub
    have hu1 := card_union_le ((Λ \ G) ∪ (G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤
      orderVector K (a 𝔭) 𝔭) ∪ (G.filter fun 𝔭 => ¬ orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤
      orderVector K (a 𝔭) 𝔭)) (agreements K G a z₀ q)
    have hu2 := card_union_le ((Λ \ G) ∪ (G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤
      orderVector K (a 𝔭) 𝔭)) (G.filter fun 𝔭 => ¬ orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤
      orderVector K (a 𝔭) 𝔭)
    have hu3 := card_union_le (Λ \ G) (G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤
      orderVector K (a 𝔭) 𝔭)
    have hsd : #(Λ \ G) + #G = #Λ := card_sdiff_add_card_eq_card hGΛ
    have hsd' : (#(Λ \ G) : ℝ) ≤ L ^ (3 * η) := by
      have : (#(Λ \ G) : ℝ) + #G = #Λ := by exact_mod_cast hsd
      linarith
    have hx := hout q.1 hqU'.1
    have hy := hout q.2 hqU'.2.1
    have hη3 : L ^ (3 * η) ≤ L ^ (γ / 3) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have htot : (#(Λ.filter fun 𝔭 => orderVector K (q.2 - q.1) 𝔭 ≠ orderVector K (a 𝔭) 𝔭) : ℝ)
        ≤ L ^ (3 * η) + b₀ + b₀ + L ^ (γ / 3) := by
      have h1 : (#(Λ.filter fun 𝔭 => orderVector K (q.2 - q.1) 𝔭 ≠ orderVector K (a 𝔭) 𝔭) : ℝ)
          ≤ #(Λ \ G) + #(G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤
            orderVector K (a 𝔭) 𝔭) + #(G.filter fun 𝔭 => ¬ orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤
            orderVector K (a 𝔭) 𝔭) + #(agreements K G a z₀ q) := by
        have : #(Λ.filter fun 𝔭 => orderVector K (q.2 - q.1) 𝔭 ≠ orderVector K (a 𝔭) 𝔭) ≤
            #(Λ \ G) + #(G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤
            orderVector K (a 𝔭) 𝔭) + #(G.filter fun 𝔭 => ¬ orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤
            orderVector K (a 𝔭) 𝔭) + #(agreements K G a z₀ q) := by omega
        exact_mod_cast this
      have hx' : (#(G.filter fun 𝔭 => ¬ orderVector K (q.1 - z₀ 𝔭) 𝔭 ≤
          orderVector K (a 𝔭) 𝔭) : ℝ) ≤ b₀ := by exact_mod_cast hx
      have hy' : (#(G.filter fun 𝔭 => ¬ orderVector K (q.2 - z₀ 𝔭) 𝔭 ≤
          orderVector K (a 𝔭) 𝔭) : ℝ) ≤ b₀ := by exact_mod_cast hy
      linarith
    have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
    have hmc : (0 : ℝ) ≤ max c 0 := le_max_right _ _
    nlinarith


/-! ### What Section 17.5 gives -/

/-- **The order patterns of Section 18.2** on Propositions 16.1 and 17.1 (Section 17.5 is proved
here). -/
theorem orderPatterns_of_residueClasses (h16 : LargeCharacteristics)
    (h17 : SmallResidueClasses) : OrderPatterns :=
  orderPatterns_of_characteristics h16 (smallCharacteristics_of_residueClasses h17)

/-- **Proposition 18.1** on Propositions 16.1 and 17.1 (Section 17.5 is proved here). -/
theorem smallDifferenceSets_of_residueClasses (h16 : LargeCharacteristics)
    (h17 : SmallResidueClasses) : SmallDifferenceSets :=
  smallDifferenceSets_of_characteristics h16 (smallCharacteristics_of_residueClasses h17)

/-- **Proposition 21.1 with Section 21.5**, on the theorem of Sanders, Propositions 16.1 and
17.1, and the elimination estimates (19.1) and (19.2). -/
theorem exists_compressed_of_residueClasses (hSa : Sanders) (h16 : LargeCharacteristics)
    (h17 : SmallResidueClasses) (hS : SmallSolutions) (hE : EliminationEstimate) (C : ℝ)
    {a ρ ε : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (Module.finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_characteristics hSa h16 (smallCharacteristics_of_residueClasses h17) hS hE
    C ha hρ hρa hε

end ArithmeticRigidity.AssertionB

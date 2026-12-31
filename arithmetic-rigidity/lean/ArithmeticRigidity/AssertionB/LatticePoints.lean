/-
# Lattice points of a fractional ideal in a box, with multiplicity

Section 22.7 of Price, *Distinct distances in the plane* (Hexagon 2612.03581v1), bounds from
below the number of points of a fractional ideal `𝔞` of a number field `E` in a product `ℛ`
of intervals and disks:

> Take one embedding from each of the `r₂` complex conjugate pairs and all the real embeddings.
> The covolume of `𝔞` is `2^{−r₂} √|disc E| N_E 𝔞`, by the basis determinant. Write `ℛ` for the
> indicated product of intervals and disks. Averaging over translations modulo `𝔞`, the mean
> number of lattice points in a translate of `½ℛ` is its volume divided by the covolume. In a
> translate attaining at least the mean, subtract one of these lattice points from all the
> others and itself to get as many points in `ℛ`.

Mathlib has this argument for one nonzero lattice point: Blichfeldt's principle
(`MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd`) and Minkowski's theorem
(`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`), and it has
the covolume of a fractional ideal in the mixed space `E_∞ = ℝ^{r₁} × ℂ^{r₂}`
(`NumberField.mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis`,
`NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis`). This file proves the
versions with multiplicity that the manuscript uses.

* `sum_measure_le_mul_of_card_le`: if every point lies in at most `k` of finitely many
  subsets of `F`, the sum of their measures is at most `k μ(F)`.
* `exists_card_lt_forall_mem_vadd`: Blichfeldt's principle with multiplicity. If
  `μ(s) > k μ(F)` for a fundamental domain `F` of the countable group `L`, some point lies in
  more than `k` translates `g + s`, `g ∈ L`. ("The mean number of lattice points in a
  translate is its volume divided by the covolume", and some translate attains the mean.)
* `exists_card_lt_lattice_of_mul_measure_lt`: Minkowski's theorem with multiplicity. A convex
  symmetric set `s` with `μ(s) > k 2^{dim} μ(F)` contains more than `k` points of the lattice
  `L`. ("Subtract one of these lattice points from all the others and itself.")
* `exists_card_lt_mem_ideal_lt`: for a fractional ideal `I` of a number field `K` and the box
  `{x : |x|_w < f_w for all places w}`: if the volume of the box is larger than `k` times
  Minkowski's bound for `I`, the box contains more than `k` elements of `I`.
* `prod_pow_mult_le_of_card_le`: if that box contains at most `N` elements of `I`, then
  `∏_w f_w^{m_w} ≤ N √|disc K| N(I)`, with `m_w = 1` at a real place and `m_w = 2` at a
  complex place.
-/
import Mathlib

open Finset Module NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Pointwise ENNReal NNReal nonZeroDivisors

namespace ArithmeticRigidity.AssertionB

section Blichfeldt

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If every point lies in at most `k` of finitely many subsets of `F`, the sum of their
measures is at most `k μ(F)`. -/
theorem sum_measure_le_mul_of_card_le {J : Type*} (S : Finset J) (A : J → Set X) {F : Set X}
    {k : ℕ} (hA : ∀ j ∈ S, NullMeasurableSet (A j) μ) (hF : NullMeasurableSet F μ)
    (hAF : ∀ j ∈ S, A j ⊆ F)
    (hk : ∀ x, ∀ T ⊆ S, (∀ j ∈ T, x ∈ A j) → #T ≤ k) :
    ∑ j ∈ S, μ (A j) ≤ k * μ F := by
  classical
  calc ∑ j ∈ S, μ (A j) = ∑ j ∈ S, ∫⁻ x, (A j).indicator 1 x ∂μ :=
        Finset.sum_congr rfl fun j hj => (lintegral_indicator_one₀ (hA j hj)).symm
    _ = ∫⁻ x, ∑ j ∈ S, (A j).indicator 1 x ∂μ := by
        rw [lintegral_finsetSum' _ fun j hj => ?_]
        exact (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hA j hj)
    _ ≤ ∫⁻ x, F.indicator (fun _ => (k : ℝ≥0∞)) x ∂μ := by
        refine lintegral_mono fun x => ?_
        have h1 : ∑ j ∈ S, (A j).indicator (1 : X → ℝ≥0∞) x =
            (#(S.filter (fun j => x ∈ A j)) : ℝ≥0∞) := by
          simp [Set.indicator_apply, Finset.sum_boole]
        rw [h1]
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx]
          exact_mod_cast hk x _ (Finset.filter_subset _ _)
            (fun j hj => (Finset.mem_filter.1 hj).2)
        · have h0 : S.filter (fun j => x ∈ A j) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun j hj hxj => hx (hAF j hj hxj)
          rw [h0]
          simp
    _ = k * μ F := lintegral_indicator_const₀ hF _

/-- **Blichfeldt's principle with multiplicity.** If the measure of `s` is larger than `k`
times the covolume of the countable group `L`, some point lies in more than `k` translates
of `s` by elements of `L`. -/
theorem exists_card_lt_forall_mem_vadd {L : Type*} [AddGroup L] [Countable L] [AddAction L X]
    [MeasurableSpace L] [MeasurableVAdd L X] [VAddInvariantMeasure L X μ] {F s : Set X}
    (fund : IsAddFundamentalDomain L F μ) (hS : NullMeasurableSet s μ) {k : ℕ}
    (h : k * μ F < μ s) :
    ∃ x : X, ∃ T : Finset L, k < #T ∧ ∀ g ∈ T, x ∈ g +ᵥ s := by
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.2 ?_)
  rw [fund.measure_eq_tsum s, tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  refine sum_measure_le_mul_of_card_le S (fun g => (g +ᵥ s) ∩ F)
    (fun g _ => (hS.vadd g).inter fund.nullMeasurableSet) fund.nullMeasurableSet
    (fun g _ => Set.inter_subset_right) ?_
  intro x T _ hT
  by_contra hlt
  obtain ⟨g, hg, hx⟩ := hcon x T (not_le.1 hlt)
  exact hx (hT g hg).1

end Blichfeldt

section Minkowski

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} {F s : Set V}

/-- **Minkowski's theorem with multiplicity.** A convex symmetric set whose measure is larger
than `k 2^dim` times the covolume of the lattice `L` contains more than `k` points of `L`. -/
theorem exists_card_lt_lattice_of_mul_measure_lt [NormedAddCommGroup V] [NormedSpace ℝ V]
    [BorelSpace V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] {L : AddSubgroup V}
    [Countable L] (fund : IsAddFundamentalDomain L F μ) (h_symm : ∀ x ∈ s, -x ∈ s)
    (h_conv : Convex ℝ s) {k : ℕ} (h : k * (μ F * 2 ^ finrank ℝ V) < μ s) :
    ∃ T : Finset L, k < #T ∧ ∀ g ∈ T, (g : V) ∈ s := by
  classical
  have h_vol : k * μ F < μ ((2⁻¹ : ℝ) • s) := by
    rw [Measure.addHaar_smul_of_nonneg μ (by simp : 0 ≤ (2 : ℝ)⁻¹) s,
      ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (finrank ℝ V) (two_ne_zero' _))
        (by finiteness),
      mul_right_comm, ENNReal.ofReal_pow (by simp : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos zero_lt_two]
    have e2 : (2⁻¹ : ℝ≥0∞) ^ finrank ℝ V * μ s * 2 ^ finrank ℝ V = μ s := by
      rw [mul_right_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_pow, one_mul]
    rw [ENNReal.ofReal_ofNat, e2, mul_assoc, mul_comm (2 ^ finrank ℝ V)]
    exact h
  obtain ⟨x, T, hT, hx⟩ :=
    exists_card_lt_forall_mem_vadd fund ((h_conv.smul _).nullMeasurableSet _) h_vol
  obtain ⟨g₀, hg₀⟩ : T.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hT)
  refine ⟨T.image (fun g => g - g₀), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ sub_left_injective]
    exact hT
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨v, hv, hvx⟩ := hx g' hg'
    obtain ⟨w, hw, hwx⟩ := hx g₀ hg₀
    rw [Set.mem_inv_smul_set_iff₀ (two_ne_zero' ℝ)] at hv hw
    have hvx' : (g' : V) + v = x := hvx
    have hwx' : (g₀ : V) + w = x := hwx
    have e : ((g' - g₀ : L) : V) = (2⁻¹ : ℝ) • ((2 : ℝ) • w) + (2⁻¹ : ℝ) • (-((2 : ℝ) • v)) := by
      rw [smul_neg, inv_smul_smul₀ (two_ne_zero' ℝ), inv_smul_smul₀ (two_ne_zero' ℝ),
        AddSubgroup.coe_sub]
      have : (g' : V) - g₀ = ((g' : V) + v) - ((g₀ : V) + w) + (w + -v) := by abel
      rw [this, hvx', hwx']
      abel
    rw [e]
    exact h_conv hw (h_symm _ hv) (by norm_num) (by norm_num) (by norm_num)

end Minkowski

section Ideal

variable (K : Type*) [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  (f : InfinitePlace K → ℝ≥0)

open scoped Classical in
/-- **Lattice points of a fractional ideal in a box, with multiplicity.** If the volume of
the box `{x : |x|_w < f_w for all w}` is larger than `k` times Minkowski's bound for the
fractional ideal `I`, the box contains more than `k` elements of `I`. -/
theorem exists_card_lt_mem_ideal_lt {k : ℕ}
    (h : k * minkowskiBound K I < volume (convexBodyLT K f)) :
    ∃ G : Finset K, k < #G ∧
      ∀ a ∈ G, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧ ∀ w : InfinitePlace K, w a < f w := by
  have h_fund := ZSpan.isAddFundamentalDomain' (fractionalIdealLatticeBasis K I) volume
  have : Countable
      (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I)))
    infer_instance
  obtain ⟨T, hT, hTmem⟩ := exists_card_lt_lattice_of_mul_measure_lt
    h_fund (convexBodyLT_neg_mem K f) (convexBodyLT_convex K f) h
  have hL : ∀ g : (Submodule.span ℤ
      (Set.range (fractionalIdealLatticeBasis K I))).toAddSubgroup,
      ∃ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧ mixedEmbedding K a = g := by
    rintro ⟨x, hx⟩
    rw [Submodule.mem_toAddSubgroup, mem_span_fractionalIdealLatticeBasis] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, rfl⟩
  choose a haI ha using hL
  have hinj : Function.Injective a := by
    intro g g' hgg'
    apply Subtype.ext
    rw [← ha g, ← ha g', hgg']
  refine ⟨T.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hT
  · intro b hb
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨haI g, (convexBodyLT_mem K f).mp ?_⟩
    rw [ha g]
    exact hTmem g hg

/-- **The volume of a box with few points of a fractional ideal.** If the box
`{x : |x|_w < f_w for all w}` contains at most `N` elements of the fractional ideal `I`, then
`∏_w f_w^{m_w} ≤ N √|disc K| N(I)`, where `m_w` is `1` at a real place and `2` at a complex
place, so that the product is over all embeddings. -/
theorem prod_pow_mult_le_of_card_le {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ G : Finset K, (∀ a ∈ G, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧
      ∀ w : InfinitePlace K, w a < f w) → (#G : ℝ) ≤ N) :
    ∏ w, (f w : ℝ) ^ InfinitePlace.mult w ≤
      N * Real.sqrt |(discr K : ℝ)| *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hvol : (⌊N⌋₊ : ℝ≥0∞) * minkowskiBound K I < volume (convexBodyLT K f) := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, convexBodyLT_volume, mixedEmbedding.finrank,
      ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, ENNReal.toReal_natCast, Real.coe_sqrt, coe_nnNorm,
      Int.norm_eq_abs,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg I.val))]
    rw [(InfinitePlace.card_add_two_mul_card_eq_rank K).symm]
    push_cast [convexBodyLTFactor]
    set r₁ := InfinitePlace.nrRealPlaces K
    set r₂ := InfinitePlace.nrComplexPlaces K
    set A := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    set D := √|(discr K : ℝ)|
    set Pf := ∏ w, (f w : ℝ) ^ InfinitePlace.mult w
    have hA : 0 ≤ A := Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg I.val)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hfl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN
    have h2pi : (2 : ℝ) ^ r₂ ≤ Real.pi ^ r₂ := pow_le_pow_left₀ (by norm_num) Real.two_le_pi r₂
    have e0 : (2⁻¹ : ℝ) ^ r₂ * 2 ^ r₂ = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    have e : (⌊N⌋₊ : ℝ) * (A * ((2⁻¹ : ℝ) ^ r₂ * D) * 2 ^ (r₁ + 2 * r₂)) =
        2 ^ r₁ * 2 ^ r₂ * (⌊N⌋₊ * D * A) := by
      rw [show r₁ + 2 * r₂ = r₁ + r₂ + r₂ by ring, pow_add, pow_add]
      linear_combination ((⌊N⌋₊ : ℝ) * A * D * 2 ^ r₁ * 2 ^ r₂) * e0
    rw [e]
    calc (2 : ℝ) ^ r₁ * 2 ^ r₂ * (⌊N⌋₊ * D * A) ≤ 2 ^ r₁ * Real.pi ^ r₂ * (N * D * A) := by
          gcongr
      _ < 2 ^ r₁ * Real.pi ^ r₂ * Pf := by
          have hpos : (0 : ℝ) < 2 ^ r₁ * Real.pi ^ r₂ := by positivity
          exact mul_lt_mul_of_pos_left hlt hpos
  obtain ⟨G, hG, hGmem⟩ := exists_card_lt_mem_ideal_lt K I f hvol
  have h1 := h G hGmem
  have h2 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  have h3 : (⌊N⌋₊ : ℝ) + 1 ≤ #G := by exact_mod_cast hG
  linarith

end Ideal

end ArithmeticRigidity.AssertionB

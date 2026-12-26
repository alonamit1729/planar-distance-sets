import ArithmeticRigidity.GoelBridge

/-!
# Goel's "Every point" theorem (Theorem 5.2) and the split of `GoelInputB`

Reference: D. Goel, *Few distinct distances and rich lines* (v3), Section 5; cited below by
theorem, step and equation number only.

## Contents

* Section 5.1 and Definition 5.1: `realField K` (`F = K ∩ ℝ`), `crd₁`, `crd₂`, `coords` (`φ`),
  `denomIdeal`, `denom` (`Q`), `height` (`H`), `weight` (`W = Q H`), `coreSet` (the core (5.1)
  after the homothety by `f₀`).
* `GoelInput52`: Theorem 5.2 (every point of `P` is in `K` and `Q(z) H(z) ≤ J √(log 2n)`).
* `GoelInput56`: the tail bounds (5.13) of Theorem 5.6, for this `W`.
* `goelInputB_of_56`, `goelInputB_of_52_56`: `GoelInput52 → GoelInput56 → GoelInputB`.
* `goel_input_52 : GoelInput52`, proved in full (no `sorry`), following the paper's Steps 1-5:
  `sq_card_le_eqPairs` (Step 1), `placeNorm_le_of_boxPt` ((5.4)), `exists_normalized` (Step 3),
  `one_le_sizeR`, `sizeR_le_of_pair`, `pairs_on_line_le` ((5.7)), `admissible_lform` ((5.8)),
  `denom_le_of_mem` ((5.9)), `cell_lemma` (Step 4(b), (c)), `lines_at_scale_le` ((5.11)),
  `eqPairs_le` (Step 5).  Membership in `K` is Goel's formalized `thm_5_2_field`; the counting
  on a line uses his `lem_5_3`.

* `goel_input_56 : GoelInput56`, by conversion from Goel’s `thm_5_6_tail`.

## Modelling choices

1. *Constants.* In the paper the constants depend on `C` alone, through the finite list of
   fields of Theorem A and the choice of `ω` per field. Here `K`, `ω`, `c₁`, `M` are universally
   quantified and `J`, `X₀`, `n₁` may depend on all of them (and on `C`). This is the form
   `GoelInputB` has, and it is what the paper's proof gives for one field.
2. *Homothety.* The paper replaces `P` by `f₀ P` and then assumes `φ(U) ⊆ 𝒪_F²`.
   `GoelInput52` and `GoelInput56` are stated for the set after this replacement: the core
   `coreSet` consists of points of `𝒪_K` in the box with `φ(z) ∈ 𝒪_F²`. The homothety itself
   is done in `goelInputB_of_56`, where `f₀` is any positive integer with
   `f₀ φ(𝒪_K) ⊆ 𝒪_F²` (`exists_scale`), not necessarily the index.
3. *`ω`* is any algebraic integer of `K` with nonzero imaginary part (`exists_omega` gives one
   when `K ⊄ ℝ`). The coordinates of an arbitrary `z ∈ ℂ` are the real numbers `crd₁ ω z`,
   `crd₂ ω z`; for `z ∈ K` they lie in `F` and `coords K ω z : F × F` is that pair (junk `0`
   outside `K`).
4. *Integrality* of elements of `F` is stated for their images in `ℂ` (`IntCoords`,
   `denomIdeal`), to avoid instance clashes; `isIntegral_coe_iff` converts.
5. *Places.* The embeddings `ρ` of `F` up to conjugation are `InfinitePlace (realField K)`,
   `e_ρ` is `InfinitePlace.mult`, and `‖ρ z‖` is Goel's `placeNorm`. The height uses
   `n^{1/d}` with `n = |P|`, `d = [K : ℚ]`.
6. *Tail sets.* `GoelInput56` bounds the number of distinct first, and of distinct second,
   coordinates of `{z ∈ P : X ≤ W(z) < 2X}` by `√n / X²` for `X ≥ X₀`, the form consumed by
   `ProjectionData` in `GoelBridge.lean`. It has the hypothesis `P ⊆ K` (true by Theorem 5.2),
   so that it does not depend on the junk values.

Inside the proof of Theorem 5.2 (not visible in the statements):

7. `F`-lines through `0` are the real lines `lineOf v = {u : Im(ū v) = 0}` of `ℂ`, for `v` the
   point of `K` with coordinates in `𝒪_F²`.
8. Step 3: instead of ideal-class representatives, each line gets a generator `v ∈ 𝒪_F²`
   whose coordinate ideal has norm at most `N₀` (Minkowski) and which is balanced at the
   places up to a constant `κ` (units); `Normalized`. Where the paper uses `𝔠(v)^{-1}` we use
   the fractional ideals `(N₀!)^{-1} 𝒪_F`, resp. `(Δ N₀!)^{-1} 𝒪_F`, in `lem_5_3`.
9. Step 4(c): the packing in `ℙ¹(F_ρ)` is done with square grid cells in the two affine
   charts, with an integer number `T` of subdivisions per place (`cell_lemma`), instead of
   chordal balls; the count per scale is the same up to constants.

## ISSUES

(1) *Theorem 5.2 is not needed to derive `GoelInputB` from Theorem 5.6.* What `rem_6_2`
    (via `ProjectionData`) consumes besides the tail bounds is: `q = Q(z) ≥ 1`,
    `Q(z) z ∈ 𝒪_K` after scaling, and all conjugates of `z` at most `q · B · W(z) · n^{1/d}`.
    These follow from the definitions of `Q` and `H` alone (as in Step 1 of the paper's proof
    of Theorem 6.1), with no upper bound on `W`. Hence `goelInputB_of_56 : GoelInput56 →
    GoelInputB`, and the hypothesis `GoelInput52` of `goelInputB_of_52_56` is unused. In the
    paper the bound `Q H ≤ J √L` of Theorem 5.2 enters only through the proof of Theorem 5.6.
    (The other assertion of Theorem 5.2, `P ⊆ K`, is a hypothesis of `GoelInputB` and of
    `GoelInput56`.)
(2) *No gap was found in the paper's proof of Theorem 5.2*; it is formalized here completely.
    The formal proof differs from the printed one only in the choices of items 8 and 9 above
    and in harmless constants (in (5.9) the element found in `𝔡(z)` is `4 Δ D`, with
    `Δ = t₀² - 4ν` and `D` the determinant of two generators, where the paper has `2 Δ D`).
(3) `GoelInput56` has the dyadic sets and the constant-free bound `√n / X²` exactly as
    printed in Theorem 5.6; the only differences from the print are items 1, 2 and 6 above
    (constants may depend on `K, ω, c₁, M`; the set is already scaled; `P ⊆ K` is assumed).
-/

open scoped ComplexConjugate nonZeroDivisors
open NumberField
open PlanarDistinctDistances (DistBound BoxPt ConjStable Nonreal placeNorm sizeR)

namespace ArithmeticRigidity

noncomputable section

/-! ## The real subfield and the coordinates (Goel, Section 5.1) -/

/-- `F = K ∩ ℝ`, as a subfield of `ℂ`. -/
def realField (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ where
  carrier := {z | z ∈ K ∧ z.im = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨K.mul_mem ha hb, by simp [ha', hb']⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨K.add_mem ha hb, by simp [ha', hb']⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, by simp⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨K.inv_mem ha, by simp [ha']⟩

theorem mem_realField {K : IntermediateField ℚ ℂ} {z : ℂ} :
    z ∈ realField K ↔ z ∈ K ∧ z.im = 0 := Iff.rfl

theorem realField_le (K : IntermediateField ℚ ℂ) : realField K ≤ K := fun _ h => h.1

instance (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    FiniteDimensional ℚ (realField K) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion (realField_le K)).toLinearMap
    (IntermediateField.inclusion_injective (realField_le K))

instance (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : NumberField (realField K) :=
  ⟨⟩

/-- The second coordinate `z₂` of `z = z₁ + z₂ ω` (`z₁, z₂` real), for `ω ∉ ℝ`. -/
def crd₂ (ω z : ℂ) : ℝ := z.im / ω.im

/-- The first coordinate `z₁` of `z = z₁ + z₂ ω`. -/
def crd₁ (ω z : ℂ) : ℝ := z.re - crd₂ ω z * ω.re

theorem crd_eq {ω : ℂ} (hω : ω.im ≠ 0) (z : ℂ) : z = crd₁ ω z + crd₂ ω z * ω := by
  apply Complex.ext
  · simp [crd₁, crd₂]
  · simp [crd₁, crd₂]; field_simp

theorem crd₂_eq {ω : ℂ} (hω : ω.im ≠ 0) (z : ℂ) :
    (crd₂ ω z : ℂ) = (z - conj z) / (ω - conj ω) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hω' : (ω.im : ℂ) ≠ 0 := by exact_mod_cast hω
  rw [Complex.sub_conj, Complex.sub_conj, crd₂]
  push_cast
  field_simp

theorem crd₂_mem {K : IntermediateField ℚ ℂ} (hconj : ConjStable K) {ω z : ℂ} (hωK : ω ∈ K)
    (hω : ω.im ≠ 0) (hz : z ∈ K) : (crd₂ ω z : ℂ) ∈ realField K := by
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [crd₂_eq hω]
  exact K.div_mem (K.sub_mem hz (hconj z hz)) (K.sub_mem hωK (hconj ω hωK))

theorem crd₁_mem {K : IntermediateField ℚ ℂ} (hconj : ConjStable K) {ω z : ℂ} (hωK : ω ∈ K)
    (hω : ω.im ≠ 0) (hz : z ∈ K) : (crd₁ ω z : ℂ) ∈ realField K := by
  refine ⟨?_, Complex.ofReal_im _⟩
  have h : (crd₁ ω z : ℂ) = z - crd₂ ω z * ω := by
    linear_combination -(crd_eq hω z)
  rw [h]
  exact K.sub_mem hz (K.mul_mem (crd₂_mem hconj hωK hω hz).1 hωK)

open Classical in
/-- `φ(z) = (z₁, z₂) ∈ F²` (junk value `0` when the real coordinates are not in `F`; they are
in `F` whenever `z ∈ K`, see `coords_fst`, `coords_snd`). -/
def coords (K : IntermediateField ℚ ℂ) (ω z : ℂ) : realField K × realField K :=
  if h : (crd₁ ω z : ℂ) ∈ realField K ∧ (crd₂ ω z : ℂ) ∈ realField K then
    (⟨_, h.1⟩, ⟨_, h.2⟩) else 0

theorem coords_fst {K : IntermediateField ℚ ℂ} (hconj : ConjStable K) {ω z : ℂ} (hωK : ω ∈ K)
    (hω : ω.im ≠ 0) (hz : z ∈ K) : ((coords K ω z).1 : ℂ) = crd₁ ω z := by
  simp [coords, crd₁_mem hconj hωK hω hz, crd₂_mem hconj hωK hω hz]

theorem coords_snd {K : IntermediateField ℚ ℂ} (hconj : ConjStable K) {ω z : ℂ} (hωK : ω ∈ K)
    (hω : ω.im ≠ 0) (hz : z ∈ K) : ((coords K ω z).2 : ℂ) = crd₂ ω z := by
  simp [coords, crd₁_mem hconj hωK hω hz, crd₂_mem hconj hωK hω hz]

theorem coords_eq {K : IntermediateField ℚ ℂ} (hconj : ConjStable K) {ω z : ℂ} (hωK : ω ∈ K)
    (hω : ω.im ≠ 0) (hz : z ∈ K) :
    z = ((coords K ω z).1 : ℂ) + ((coords K ω z).2 : ℂ) * ω := by
  rw [coords_fst hconj hωK hω hz, coords_snd hconj hωK hω hz]
  exact crd_eq hω z

/-- `φ(z) ∈ 𝒪_F²`. -/
def IntCoords (K : IntermediateField ℚ ℂ) (ω z : ℂ) : Prop :=
  IsIntegral ℤ ((coords K ω z).1 : ℂ) ∧ IsIntegral ℤ ((coords K ω z).2 : ℂ)

theorem isIntegral_coe_iff {F : IntermediateField ℚ ℂ} (a : F) :
    IsIntegral ℤ (a : ℂ) ↔ IsIntegral ℤ a :=
  isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := ℂ) (x := a)

theorem ringOfIntegers_isIntegral {F : IntermediateField ℚ ℂ} (c : 𝓞 F) :
    IsIntegral ℤ (((c : F)) : ℂ) :=
  (isIntegral_coe_iff _).2 c.2

/-! ## Denominator and height (Goel, Definition 5.1) -/

/-- The denominator ideal `𝔡(z) = {a ∈ 𝒪_F : a φ(z) ∈ 𝒪_F²}`. -/
def denomIdeal (K : IntermediateField ℚ ℂ) (ω z : ℂ) : Ideal (𝓞 (realField K)) where
  carrier := {a | IsIntegral ℤ (((a : realField K) : ℂ) * (coords K ω z).1) ∧
    IsIntegral ℤ (((a : realField K) : ℂ) * (coords K ω z).2)}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, ?_⟩
    · have := ha.add hb
      simpa [add_mul] using this
    · have := ha'.add hb'
      simpa [add_mul] using this
  zero_mem' := by
    refine ⟨?_, ?_⟩ <;> simpa using isIntegral_zero
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨?_, ?_⟩
    · have := (ringOfIntegers_isIntegral c).mul ha
      simpa [mul_assoc] using this
    · have := (ringOfIntegers_isIntegral c).mul ha'
      simpa [mul_assoc] using this

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]

/-- The denominator `Q(z) = N_{F/ℚ} 𝔡(z)`. -/
def denom (ω z : ℂ) : ℕ := Ideal.absNorm (denomIdeal K ω z)

/-- The height `H(z) = ∏_ρ h_ρ(z)^{e_ρ}`, `h_ρ(z) = max(1, ‖ρ z‖ / n^{1/d})`, for a set of `n`
points; the places `ρ` of `F` are Mathlib's `InfinitePlace F`, `e_ρ` is `mult`. -/
def height (ω : ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  ∏ w : InfinitePlace (realField K),
    max 1 (placeNorm w (coords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult

/-- The weight `W(z) = Q(z) H(z)`. -/
def weight (ω : ℂ) (n : ℕ) (z : ℂ) : ℝ := denom K ω z * height K ω n z

/-- The core `U` of Goel's (5.1), after the homothety of his Section 5.1: the points of `P`
in `𝒪_K` with all conjugates at most `M n^{1/d}` and with `φ(z) ∈ 𝒪_F²`. -/
def coreSet (ω : ℂ) (M : ℝ) (P : Finset ℂ) : Set ℂ :=
  {z | z ∈ P ∧ BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) z ∧ IntCoords K ω z}


/-! ## The two inputs -/

/-- GOEL, Theorem 5.2 ("Every point"): for a set `P` of `n ≥ n₁` points with
`D(P) ≤ C n / √(log 2n)` whose core (`coreSet`: points of `𝒪_K` in the box of size `M n^{1/d}`
with coordinates in `𝒪_F²`) has at least `c₁ n` points, every `z ∈ P` lies in `K` and
`Q(z) H(z) ≤ J √(log 2n)`. Stated after the homothety of Section 5.1; `J`, `n₁` depend on
`C, K, ω, c₁, M`. See "Modelling choices" 1-5 at the top of the file. Proved: `goel_input_52`. -/
def GoelInput52 : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K →
    ∀ ω : ℂ, ω ∈ K → IsIntegral ℤ ω → ω.im ≠ 0 → ∀ c₁ M : ℝ, 0 < c₁ →
      ∃ (J : ℝ) (n₁ : ℕ), ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ (coreSet K ω M P).ncard →
        ∀ z ∈ P, z ∈ K ∧ weight K ω P.card z ≤ J * Real.sqrt (Real.log (2 * P.card))

/-- GOEL, Theorem 5.6 ("Coordinate projections"), the tail bound (5.13), for the weight `W` of
Theorem 5.2: under the hypotheses of `GoelInput52` and `P ⊆ K`, for every `X ≥ X₀` the points
of `P` with `X ≤ W(z) < 2X` have at most `√n / X²` distinct first coordinates and at most
`√n / X²` distinct second coordinates. See "Modelling choices" 1-6 and ISSUES (3) at the top
of the file. Proved below by `goel_input_56`. -/
def GoelInput56 : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K →
    ∀ ω : ℂ, ω ∈ K → IsIntegral ℤ ω → ω.im ≠ 0 → ∀ c₁ M : ℝ, 0 < c₁ →
      ∃ (X₀ : ℝ) (n₁ : ℕ), ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ (coreSet K ω M P).ncard → (∀ z ∈ P, z ∈ K) →
        ∀ X : ℝ, X₀ ≤ X →
          (((P.filter (fun z => X ≤ weight K ω P.card z ∧
            weight K ω P.card z < 2 * X)).image (crd₁ ω)).card : ℝ) ≤
              Real.sqrt P.card / X ^ 2 ∧
          (((P.filter (fun z => X ≤ weight K ω P.card z ∧
            weight K ω P.card z < 2 * X)).image (crd₂ ω)).card : ℝ) ≤
              Real.sqrt P.card / X ^ 2

/-! ## What `rem_6_2` needs beyond the tail bounds: formal properties of `Q` and `H` -/

omit [FiniteDimensional ℚ K] in
theorem mem_isAlgebraic_int [FiniteDimensional ℚ K] {z : ℂ} (hz : z ∈ K) : IsAlgebraic ℤ z := by
  have h1 : IsAlgebraic ℚ (⟨z, hz⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ℚ z := h1.algebraMap (A := ℂ)
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h2

/-- `ω ∈ 𝒪_K ∖ F` exists. -/
theorem exists_omega (hnr : Nonreal K) : ∃ ω ∈ K, IsIntegral ℤ ω ∧ ω.im ≠ 0 := by
  obtain ⟨z, hz, him⟩ := hnr
  obtain ⟨y, hy, hint⟩ := (mem_isAlgebraic_int K hz).exists_integral_multiple
  refine ⟨y • z, ?_, hint, ?_⟩
  · rw [zsmul_eq_mul]; exact K.mul_mem (K.intCast_mem y) hz
  · simp [zsmul_eq_mul, him, hy]

/-- The homothety of Goel's Section 5.1: a positive integer `f₀` with `f₀ φ(𝒪_K) ⊆ 𝒪_F²`. -/
theorem exists_scale {ω : ℂ} (hωi : IsIntegral ℤ ω) (hω : ω.im ≠ 0) :
    ∃ f₀ : ℕ, 0 < f₀ ∧ ∀ x : ℂ, IsIntegral ℤ x →
      IsIntegral ℤ (crd₁ ω (f₀ * x) : ℂ) ∧ IsIntegral ℤ (crd₂ ω (f₀ * x) : ℂ) := by
  have hconjint : ∀ x : ℂ, IsIntegral ℤ x → IsIntegral ℤ (conj x) := fun x hx =>
    map_isIntegral_int (starRingEnd ℂ) hx
  set δ := ω - conj ω with hδdef
  have hδ : δ ≠ 0 := by
    rw [hδdef, Complex.sub_conj]; simp [hω]
  have hδi : IsIntegral ℤ δ := hωi.sub (hconjint ω hωi)
  have halg : IsAlgebraic ℤ δ⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp hδi.isAlgebraic).inv
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  rw [zsmul_eq_mul] at hint
  have hint' : IsIntegral ℤ ((y.natAbs : ℂ) * δ⁻¹) := by
    rcases Int.natAbs_eq y with h | h
    · have : (y.natAbs : ℂ) = (y : ℂ) := by
        conv_rhs => rw [h]
        simp
      rw [this]; exact hint
    · have : (y.natAbs : ℂ) = -(y : ℂ) := by
        conv_rhs => rw [h]
        simp
      rw [this, neg_mul]; exact hint.neg
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun x hx => ?_⟩
  have h2 : IsIntegral ℤ (crd₂ ω (y.natAbs * x) : ℂ) := by
    rw [crd₂_eq hω]
    have e : ((y.natAbs : ℂ) * x - conj ((y.natAbs : ℂ) * x)) / δ =
        (y.natAbs : ℂ) * δ⁻¹ * (x - conj x) := by
      simp only [map_mul, map_natCast]; field_simp
    rw [e]
    exact hint'.mul (hx.sub (hconjint x hx))
  refine ⟨?_, h2⟩
  have h : (crd₁ ω (y.natAbs * x) : ℂ) = y.natAbs * x - crd₂ ω (y.natAbs * x) * ω := by
    linear_combination -(crd_eq hω (y.natAbs * x))
  rw [h]
  exact ((isIntegral_natCast y.natAbs : IsIntegral ℤ ((y.natAbs : ℕ) : ℂ)).mul hx).sub (h2.mul hωi)

omit [FiniteDimensional ℚ K] in
theorem boxPt_natMul {R : ℝ} {x : ℂ} (f : ℕ) (h : BoxPt K R x) : BoxPt K (f * R) (f * x) := by
  obtain ⟨hx, hi, hσ⟩ := h
  refine ⟨K.mul_mem (K.natCast_mem _) hx, ?_, ?_⟩
  · rw [show (⟨f * x, K.mul_mem (K.natCast_mem _) hx⟩ : K) = (f : K) * ⟨x, hx⟩ from
      Subtype.ext (by simp)]
    exact (isIntegral_natCast f).mul hi
  · intro σ
    rw [show (⟨f * x, K.mul_mem (K.natCast_mem _) hx⟩ : K) = (f : K) * ⟨x, hx⟩ from
      Subtype.ext (by simp), map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hσ σ) (Nat.cast_nonneg _)

/-- `Q(z) ≥ 1`: the denominator ideal is nonzero. -/
theorem denom_pos (ω z : ℂ) : 0 < denom K ω z := by
  have key : ∀ x : realField K, ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ ((y : ℂ) * (x : ℂ)) := by
    intro x
    obtain ⟨y, hy, hint⟩ := (mem_isAlgebraic_int K x.2.1).exists_integral_multiple
    exact ⟨y, hy, by simpa [zsmul_eq_mul] using hint⟩
  obtain ⟨y₁, hy₁, h₁⟩ := key (coords K ω z).1
  obtain ⟨y₂, hy₂, h₂⟩ := key (coords K ω z).2
  have hc : ∀ y : ℤ, ((((y : 𝓞 (realField K)) : realField K)) : ℂ) = y := fun y => by simp
  have hmem : ((y₁ * y₂ : ℤ) : 𝓞 (realField K)) ∈ denomIdeal K ω z := by
    refine ⟨?_, ?_⟩
    · have := (isIntegral_intCast y₂ : IsIntegral ℤ ((y₂ : ℤ) : ℂ)).mul h₁
      convert this using 1
      rw [hc]; push_cast; ring
    · have := (isIntegral_intCast y₁ : IsIntegral ℤ ((y₁ : ℤ) : ℂ)).mul h₂
      convert this using 1
      rw [hc]; push_cast; ring
  have hne : denomIdeal K ω z ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact mul_ne_zero hy₁ hy₂ (by exact_mod_cast hmem)
  exact Nat.pos_of_ne_zero fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)

/-- `Q(z) φ(z) ∈ 𝒪_F²` (Goel, proof of Theorem 6.1, Step 1). -/
theorem denom_mul_coords (ω z : ℂ) :
    IsIntegral ℤ ((denom K ω z : ℂ) * (coords K ω z).1) ∧
    IsIntegral ℤ ((denom K ω z : ℂ) * (coords K ω z).2) := by
  have h := Ideal.absNorm_mem (denomIdeal K ω z)
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · convert h₁ using 2; simp [denom]
  · convert h₂ using 2; simp [denom]

theorem one_le_height (ω : ℂ) (n : ℕ) (z : ℂ) : 1 ≤ height K ω n z := by
  unfold height
  exact Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_max_left _ _)

/-- `‖ρ z‖ ≤ n^{1/d} H(z)` at every place. -/
theorem placeNorm_le_height (ω : ℂ) (n : ℕ) (hn : 0 < n) (z : ℂ)
    (w : InfinitePlace (realField K)) :
    placeNorm w (coords K ω z) ≤
      (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) * height K ω n z := by
  classical
  set Bn := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) with hBn
  have hBpos : 0 < Bn := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set g : InfinitePlace (realField K) → ℝ := fun w =>
    max 1 (placeNorm w (coords K ω z) / Bn) ^ w.mult with hg
  have hg1 : ∀ w, 1 ≤ g w := fun w => one_le_pow₀ (le_max_left _ _)
  have h1 : placeNorm w (coords K ω z) / Bn ≤ g w :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) w.mult_pos.ne')
  have h2 : g w ≤ height K ω n z := by
    unfold height
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have : (1 : ℝ) ≤ ∏ x ∈ Finset.univ.erase w, g x :=
      Finset.one_le_prod₀ fun x _ => hg1 x
    exact le_mul_of_one_le_right (zero_le_one.trans (hg1 w)) this
  calc placeNorm w (coords K ω z) = Bn * (placeNorm w (coords K ω z) / Bn) := by
        field_simp
    _ ≤ Bn * height K ω n z := mul_le_mul_of_nonneg_left (h1.trans h2) hBpos.le

omit [FiniteDimensional ℚ K] in
theorem exists_conj_bound [FiniteDimensional ℚ K] (a : K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : K →+* ℂ, ‖σ a‖ ≤ B := by
  have : NumberField K := ⟨⟩
  refine ⟨∑ σ : K →+* ℂ, ‖σ a‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun σ => ?_⟩
  exact Finset.single_le_sum (f := fun σ : K →+* ℂ => ‖σ a‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ σ)

/-- Goel, proof of Theorem 6.1, Step 1 (used again in Remark 6.2): `Q(z) z ∈ 𝒪_K`, and every
conjugate of `z` is at most `c_K n^{1/d} H(z)`. In the form that `rem_6_2` consumes. -/
theorem weight_box (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω)
    (hω : ω.im ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (z : ℂ), 0 < n → z ∈ K →
      0 < denom K ω z ∧ (denom K ω z : ℝ) ≤ weight K ω n z ∧
      BoxPt K (denom K ω z * B * weight K ω n z *
        (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (denom K ω z * z) := by
  obtain ⟨Bω, hBω, hBωσ⟩ := exists_conj_bound K ⟨ω, hωK⟩
  refine ⟨1 + Bω, by linarith, fun n z hn hz => ?_⟩
  have hq := denom_pos K ω z
  have hq1 : (1 : ℝ) ≤ denom K ω z := by exact_mod_cast hq
  have hH := one_le_height K ω n z
  have hqW : (denom K ω z : ℝ) ≤ weight K ω n z := by
    unfold weight
    exact le_mul_of_one_le_right (by positivity) hH
  refine ⟨hq, hqW, ?_⟩
  obtain ⟨hi₁, hi₂⟩ := denom_mul_coords K ω z
  set a₁ : K := ⟨((coords K ω z).1 : ℂ), (coords K ω z).1.2.1⟩ with ha₁
  set a₂ : K := ⟨((coords K ω z).2 : ℂ), (coords K ω z).2.2.1⟩ with ha₂
  have hqz : (denom K ω z : ℂ) * z ∈ K := K.mul_mem (K.natCast_mem _) hz
  have hdecomp : (⟨(denom K ω z : ℂ) * z, hqz⟩ : K) =
      (denom K ω z : K) * (a₁ + a₂ * ⟨ω, hωK⟩) := by
    apply Subtype.ext
    simp only [ha₁, ha₂, MulMemClass.coe_mul, AddMemClass.coe_add, SubringClass.coe_natCast]
    rw [← coords_eq hconj hωK hω hz]
  refine ⟨hqz, ?_, fun σ => ?_⟩
  · rw [← isIntegral_coe_iff]
    change IsIntegral ℤ ((denom K ω z : ℂ) * z)
    have e : (denom K ω z : ℂ) * z = (denom K ω z : ℂ) * (coords K ω z).1 +
        (denom K ω z : ℂ) * (coords K ω z).2 * ω := by
      linear_combination (denom K ω z : ℂ) * coords_eq hconj hωK hω hz
    rw [e]
    exact hi₁.add (hi₂.mul hωi)
  · rw [hdecomp, map_mul, map_natCast, norm_mul, Complex.norm_natCast, map_add, map_mul]
    set ρ : realField K →+* ℂ :=
      σ.comp (IntermediateField.inclusion (realField_le K)).toRingHom with hρ
    set w := InfinitePlace.mk ρ
    have hp := placeNorm_le_height K ω n hn z w
    have e₁ : ‖σ a₁‖ ≤ placeNorm w (coords K ω z) := by
      have : ‖σ a₁‖ = w (coords K ω z).1 := (InfinitePlace.apply ρ _).symm
      rw [this]; exact le_max_left _ _
    have e₂ : ‖σ a₂‖ ≤ placeNorm w (coords K ω z) := by
      have : ‖σ a₂‖ = w (coords K ω z).2 := (InfinitePlace.apply ρ _).symm
      rw [this]; exact le_max_right _ _
    set Bn := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
    have hBn : 0 ≤ Bn := Real.rpow_nonneg (Nat.cast_nonneg _) _
    set H := height K ω n z
    have hW : weight K ω n z = denom K ω z * H := rfl
    have hpn : 0 ≤ placeNorm w (coords K ω z) := (norm_nonneg _).trans e₁
    have h3 : ‖σ a₁ + σ a₂ * σ ⟨ω, hωK⟩‖ ≤ (1 + Bω) * (Bn * H) := by
      calc ‖σ a₁ + σ a₂ * σ ⟨ω, hωK⟩‖ ≤ ‖σ a₁‖ + ‖σ a₂‖ * ‖σ ⟨ω, hωK⟩‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ placeNorm w (coords K ω z) + placeNorm w (coords K ω z) * Bω :=
            add_le_add e₁ (mul_le_mul e₂ (hBωσ σ) (norm_nonneg _) hpn)
        _ = (1 + Bω) * placeNorm w (coords K ω z) := by ring
        _ ≤ (1 + Bω) * (Bn * H) := mul_le_mul_of_nonneg_left hp (by linarith)
    calc (denom K ω z : ℝ) * ‖σ a₁ + σ a₂ * σ ⟨ω, hωK⟩‖
        ≤ (denom K ω z : ℝ) * ((1 + Bω) * (Bn * H)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = (denom K ω z : ℝ) * (1 + Bω) * (1 * H) * Bn := by ring
      _ ≤ (denom K ω z : ℝ) * (1 + Bω) * (denom K ω z * H) * Bn := by
          have hH0 : 0 ≤ H := zero_le_one.trans hH
          have : (1 : ℝ) * H ≤ denom K ω z * H := mul_le_mul_of_nonneg_right hq1 hH0
          have h0 : 0 ≤ (denom K ω z : ℝ) * (1 + Bω) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hBn


/-! ## `GoelInputB` from the two inputs -/

/-- `GoelInputB` (what Goel's Remark 6.2 consumes) from Theorem 5.6 alone; see ISSUES (1). -/
theorem goelInputB_of_56 (h56 : GoelInput56) : GoelInputB := by
  classical
  intro C hC K hfd hconj hnr c₁ M hc₁
  obtain ⟨ω, hωK, hωi, hω⟩ := exists_omega K hnr
  obtain ⟨f₀, hf₀, hscale⟩ := exists_scale hωi hω
  obtain ⟨X₀, n₁, h⟩ := h56 C hC K hconj ω hωK hωi hω c₁ (f₀ * M) hc₁
  obtain ⟨B, hB, hbox⟩ := weight_box K hconj hωK hωi hω
  refine ⟨f₀, B, X₀, max n₁ 1, hf₀, hB, fun P hn hD hcore hPK => ?_⟩
  have hf₀' : (f₀ : ℂ) ≠ 0 := by exact_mod_cast hf₀.ne'
  have hinj : Function.Injective fun z : ℂ => (f₀ : ℂ) * z := fun _ _ h =>
    mul_left_cancel₀ hf₀' h
  set P' := P.image fun z => (f₀ : ℂ) * z with hP'
  have hcard : P'.card = P.card := Finset.card_image_of_injective _ hinj
  have hpos : 0 < P'.card := by rw [hcard]; exact lt_of_lt_of_le (by simp) hn
  have hPK' : ∀ w ∈ P', w ∈ K := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact K.mul_mem (K.natCast_mem _) (hPK z hz)
  have hD' : DistBound C P' := by
    have h1 : D (P.image fun z => (f₀ : ℂ) * z + 0) = D P := D_image_similarity P f₀ 0 hf₀'
    simp only [add_zero] at h1
    rw [DistBound, hcard, ← D_eq_goel, h1, D_eq_goel]
    exact hD
  have hcore' : c₁ * P'.card ≤ (coreSet K ω (f₀ * M) P').ncard := by
    rw [hcard]
    refine hcore.trans ?_
    rw [← Set.ncard_image_of_injective _ hinj]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (P'.finite_toSet.subset fun z hz => hz.1))
    rintro _ ⟨z, ⟨hz, hbz⟩, rfl⟩
    have hzK : z ∈ K := hbz.1
    have hzi : IsIntegral ℤ z := (isIntegral_coe_iff (⟨z, hzK⟩ : K)).2 hbz.2.1
    have hfz : (f₀ : ℂ) * z ∈ K := K.mul_mem (K.natCast_mem _) hzK
    refine ⟨Finset.mem_image_of_mem _ hz, ?_, ?_⟩
    · rw [hcard, mul_assoc]
      exact boxPt_natMul K f₀ hbz
    · rw [IntCoords, coords_fst hconj hωK hω hfz, coords_snd hconj hωK hω hfz]
      exact hscale z hzi
  refine ⟨crd₁ ω, crd₂ ω, weight K ω P'.card, ?_, ?_, ?_⟩
  · intro z _ w _ hzw
    simp only [Prod.mk.injEq] at hzw
    rw [crd_eq hω z, crd_eq hω w, hzw.1, hzw.2]
  · intro w hw
    exact ⟨denom K ω w, hbox P'.card w hpos (hPK' w hw)⟩
  · exact h P' (by rw [hcard]; exact (le_max_left _ _).trans hn) hD' hcore' hPK'

/-- The split asked for: Theorems 5.2 and 5.6 give `GoelInputB`. The hypothesis `GoelInput52`
is not used: see ISSUES (1). -/
theorem goelInputB_of_52_56 (_h52 : GoelInput52) (h56 : GoelInput56) : GoelInputB :=
  goelInputB_of_56 h56


/-! ## Theorem 5.2: the chain of lemmas -/

/-- The equidistant pairs of Step 1: ordered pairs `(x, y) ∈ U²`, `x ≠ y`, `|z - x| = |z - y|`. -/
def eqPairs (U : Finset ℂ) (z : ℂ) : Finset (ℂ × ℂ) :=
  U.offDiag.filter fun p => dist z p.1 = dist z p.2

/-- Goel, Theorem 5.2, Step 1 (Cauchy–Schwarz): `|U|² ≤ (E(z) + |U|) (D(P) + 1)`. -/
theorem sq_card_le_eqPairs (P U : Finset ℂ) (hUP : U ⊆ P) (z : ℂ) (hz : z ∈ P) :
    U.card ^ 2 ≤ ((eqPairs U z).card + U.card) * (D P + 1) := by
  classical
  set f : ℂ → ℝ := fun x => dist z x with hf
  set I := U.image f with hI
  have hIcard : I.card ≤ D P + 1 := by
    have : I ⊆ insert 0 (distSet P) := by
      intro ℓ hℓ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hℓ
      by_cases hzx : z = x
      · simp [hf, hzx]
      · exact Finset.mem_insert_of_mem (mem_distSet.mpr ⟨z, hz, x, hUP hx, hzx, rfl⟩)
    exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  set T := (U ×ˢ U).filter fun p => f p.1 = f p.2 with hT
  have hTle : T.card ≤ (eqPairs U z).card + U.card := by
    have : T ⊆ eqPairs U z ∪ U.diag := by
      intro p hp
      obtain ⟨hpU, hpf⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpU
      by_cases hpe : p.1 = p.2
      · exact Finset.mem_union_right _ (Finset.mem_diag.mpr ⟨h1, hpe⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hpe⟩, hpf⟩)
    calc T.card ≤ (eqPairs U z ∪ U.diag).card := Finset.card_le_card this
      _ ≤ (eqPairs U z).card + U.diag.card := Finset.card_union_le _ _
      _ = _ := by rw [Finset.diag_card]
  have hU : U.card = ∑ ℓ ∈ I, (U.filter fun x => f x = ℓ).card :=
    Finset.card_eq_sum_card_image f U
  have hTsum : T.card = ∑ ℓ ∈ I, (U.filter fun x => f x = ℓ).card ^ 2 := by
    have hmaps : ∀ p ∈ T, f p.1 ∈ I := fun p hp =>
      Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have : (T.filter fun p => f p.1 = ℓ) =
        (U.filter fun x => f x = ℓ) ×ˢ (U.filter fun x => f x = ℓ) := by
      ext p
      simp only [hT, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    rw [this, Finset.card_product, sq]
  calc U.card ^ 2 = (∑ ℓ ∈ I, (U.filter fun x => f x = ℓ).card) ^ 2 := by rw [← hU]
    _ ≤ I.card * ∑ ℓ ∈ I, (U.filter fun x => f x = ℓ).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = T.card * I.card := by rw [← hTsum, mul_comm]
    _ ≤ _ := Nat.mul_le_mul hTle hIcard

/-- The real line `ℝ v ⊂ ℂ` through `0` and `v`. For `u, v ∈ K` it is the `F`-line of Step 3:
`u ∈ ℝ v ↔ φ(u) ∈ F φ(v)`. -/
def lineOf (v : ℂ) : Set ℂ := {u | (u * conj v).im = 0}

theorem self_mem_lineOf (v : ℂ) : v ∈ lineOf v := by
  simp [lineOf]; ring

theorem lineOf_eq {v v' : ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) (h : v' ∈ lineOf v) :
    lineOf v' = lineOf v := by
  have hn : (Complex.normSq v : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hv).ne'
  set t : ℝ := (v' * conj v).re / Complex.normSq v with ht
  have hvt : v' = t * v := by
    have h1 : v' * conj v = ((v' * conj v).re : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact h
    have h2 : v' * Complex.normSq v = ((v' * conj v).re : ℂ) * v := by
      rw [← h1, ← Complex.mul_conj]; ring
    rw [ht]; push_cast
    field_simp
    exact h2
  have ht0 : t ≠ 0 := by
    rintro h0
    rw [h0] at hvt
    exact hv' (by simpa using hvt)
  ext u
  simp only [lineOf, Set.mem_ofPred_eq]
  rw [hvt]
  have : (u * conj ((t : ℂ) * v)).im = t * (u * conj v).im := by
    rw [show u * conj ((t : ℂ) * v) = (t : ℂ) * (u * conj v) by
      simp only [map_mul, Complex.conj_ofReal]; ring, Complex.im_ofReal_mul]
  rw [this]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left ht0, fun h => by rw [h, mul_zero]⟩

/-- A vector `v ∈ 𝒪_F²` as the complex number `v₁ + v₂ ω ∈ K`. -/
def vecC (ω : ℂ) (v : 𝓞 (realField K) × 𝓞 (realField K)) : ℂ :=
  ((v.1 : realField K) : ℂ) + ((v.2 : realField K) : ℂ) * ω

/-- The same vector in `F²`. -/
def vecF (v : 𝓞 (realField K) × 𝓞 (realField K)) : realField K × realField K :=
  ((v.1 : realField K), (v.2 : realField K))

/-- The representative `v_Λ` of an `F`-line in Step 3: `v ∈ 𝒪_F² ∖ {0}`, coordinate ideal of
norm at most `N₀` (in the paper: one of the fixed representatives of the ideal classes), and
balanced by a unit, `κ⁻¹ R(v) ≤ ‖ρ v‖ ≤ κ R(v)` at every place (Lemma 5.4). -/
def Normalized (κ : ℝ) (N₀ : ℕ) (v : 𝓞 (realField K) × 𝓞 (realField K)) : Prop :=
  v ≠ 0 ∧ Ideal.absNorm (Ideal.span {v.1, v.2}) ≤ N₀ ∧
  ∀ w : InfinitePlace (realField K),
    κ⁻¹ * sizeR (realField K) (vecF K v) ≤ placeNorm w (vecF K v) ∧
    placeNorm w (vecF K v) ≤ κ * sizeR (realField K) (vecF K v)

/-- The core, with the bounds at the places of `F` (Goel, the consequence of (5.4) stated after
it): `U ⊂ K`, `φ(U) ⊂ 𝒪_F²`, `‖ρ x‖ ≤ M' n^{1/d}`. -/
def CoreIn (ω : ℂ) (M' : ℝ) (n : ℕ) (U : Finset ℂ) : Prop :=
  ∀ x ∈ U, x ∈ K ∧ IntCoords K ω x ∧ ∀ w : InfinitePlace (realField K),
    placeNorm w (coords K ω x) ≤ M' * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)

/-- Complex conjugation on `K` (the `τ` of Goel's Section 5.1). -/
def conjK (hconj : ConjStable K) : K →+* K where
  toFun x := ⟨conj (x : ℂ), hconj _ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- Every place of `F` lies under an embedding of `K`. -/
theorem exists_embedding_of_place (w : InfinitePlace (realField K)) :
    ∃ σ : K →+* ℂ, ∀ a : realField K, w a = ‖σ ⟨(a : ℂ), a.2.1⟩‖ := by
  let _ : Algebra (realField K) K :=
    (IntermediateField.inclusion (realField_le K)).toRingHom.toAlgebra
  have : IsScalarTower ℚ (realField K) K := IsScalarTower.of_algebraMap_eq (fun q => by
    apply Subtype.ext; simp [RingHom.algebraMap_toAlgebra])
  have : Algebra.IsAlgebraic (realField K) K := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  obtain ⟨W, rfl⟩ := InfinitePlace.comap_surjective (k := realField K) (K := K) w
  refine ⟨W.embedding, fun a => ?_⟩
  rw [InfinitePlace.comap_apply, ← InfinitePlace.norm_embedding_eq]
  rfl

/-- A nonzero algebraic integer `a` has `∏_ρ |ρ a|^{e_ρ} = |N a| ≥ 1`. -/
theorem one_le_prod_place {F : Type*} [Field F] [NumberField F] {a : 𝓞 F} (ha : a ≠ 0) :
    1 ≤ ∏ w : InfinitePlace F, w (a : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  have h : (Algebra.norm ℤ) a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have := Int.one_le_abs h
  exact_mod_cast this

/-- Goel, (5.4), the direction `‖ρ z‖ ≪ max(|σ z|, |στ z|)`: a bound for all conjugates of
`x ∈ K` bounds the coordinates of `x` at every place of `F`. -/
theorem placeNorm_le_of_boxPt (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K)
    (hωi : IsIntegral ℤ ω) (hω : ω.im ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : ℂ) (R : ℝ), BoxPt K R x →
      ∀ w : InfinitePlace (realField K), placeNorm w (coords K ω x) ≤ c * R := by
  obtain ⟨Bω, hBω, hBωσ⟩ := exists_conj_bound K ⟨ω, hωK⟩
  set ω' : K := ⟨ω, hωK⟩ with hω'
  set δ₀ : K := ω' - conjK K hconj ω' with hδ₀
  have hδ₀ne : δ₀ ≠ 0 := by
    intro h
    have h1 : ω - conj ω = 0 := congrArg (fun y : K => (y : ℂ)) h
    rw [Complex.sub_conj] at h1
    simp [hω] at h1
  obtain ⟨Bδ, hBδ, hBδσ⟩ := exists_conj_bound K δ₀⁻¹
  refine ⟨1 + 2 * Bδ + 2 * Bδ * Bω, by positivity, fun x R hx w => ?_⟩
  obtain ⟨hxK, -, hσ⟩ := hx
  obtain ⟨σ, hσw⟩ := exists_embedding_of_place K w
  set x' : K := ⟨x, hxK⟩ with hx'
  have hR : 0 ≤ R := (norm_nonneg _).trans (hσ σ)
  set a' : K := ⟨((coords K ω x).1 : ℂ), (coords K ω x).1.2.1⟩ with ha'
  set b' : K := ⟨((coords K ω x).2 : ℂ), (coords K ω x).2.2.1⟩ with hb'
  have hδC : ((δ₀ : K) : ℂ) = ω - conj ω := rfl
  have hδC0 : ω - conj ω ≠ 0 := fun h => hδ₀ne (Subtype.ext h)
  have hbe : b' = (x' - conjK K hconj x') * δ₀⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hδ₀ne]
    apply Subtype.ext
    change ((coords K ω x).2 : ℂ) * (ω - conj ω) = x - conj x
    rw [coords_snd hconj hωK hω hxK, crd₂_eq hω]
    field_simp
  have hae : a' = x' - b' * ω' := by
    apply Subtype.ext
    change ((coords K ω x).1 : ℂ) = x - ((coords K ω x).2 : ℂ) * ω
    linear_combination -(coords_eq hconj hωK hω hxK)
  have hb : ‖σ b'‖ ≤ 2 * R * Bδ := by
    rw [hbe, map_mul, norm_mul, map_sub]
    have h1 : ‖σ x' - σ (conjK K hconj x')‖ ≤ R + R :=
      (norm_sub_le _ _).trans (add_le_add (hσ σ) (hσ (σ.comp (conjK K hconj))))
    calc _ ≤ (R + R) * Bδ := mul_le_mul h1 (hBδσ σ) (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have ha : ‖σ a'‖ ≤ R + 2 * R * Bδ * Bω := by
    rw [hae, map_sub, map_mul]
    calc _ ≤ ‖σ x'‖ + ‖σ b'‖ * ‖σ ω'‖ := by rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ R + (2 * R * Bδ) * Bω :=
          add_le_add (hσ σ) (mul_le_mul hb (hBωσ σ) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  rw [placeNorm, hσw, hσw]
  have h2 : 0 ≤ R * Bδ := by positivity
  have h3 : 0 ≤ R * Bδ * Bω := by positivity
  apply max_le
  · calc ‖σ a'‖ ≤ R + 2 * R * Bδ * Bω := ha
      _ ≤ _ := by nlinarith
  · calc ‖σ b'‖ ≤ 2 * R * Bδ := hb
      _ ≤ _ := by nlinarith

omit [FiniteDimensional ℚ K] in
/-- An element of `F` as a real number. -/
theorem realField_coe_eq (a : realField K) : (a : ℂ) = ((a : ℂ).re : ℝ) := by
  apply Complex.ext
  · simp
  · simpa using a.2.2

omit [FiniteDimensional ℚ K] in
theorem exists_int_mul_integral [FiniteDimensional ℚ K] (x : realField K) :
    ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ ((y : ℂ) * (x : ℂ)) := by
  obtain ⟨y, hy, hint⟩ := (mem_isAlgebraic_int K x.2.1).exists_integral_multiple
  exact ⟨y, hy, by simpa [zsmul_eq_mul] using hint⟩

/-- `R(v)` lies between any two bounds valid for `‖ρ v‖` at every place. -/
theorem sizeR_bounds {F : Type*} [Field F] [NumberField F] (v : F × F) {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : InfinitePlace F, c ≤ placeNorm w v ∧ placeNorm w v ≤ C) :
    c ≤ sizeR F v ∧ sizeR F v ≤ C := by
  have hm : Module.finrank ℚ F ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hC : 0 ≤ C := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact hc.trans ((h w).1.trans (h w).2)
  have e : ∀ x : ℝ, 0 ≤ x → (∏ w : InfinitePlace F, x ^ w.mult) ^
      ((1 : ℝ) / Module.finrank ℚ F) = x := by
    intro x hx
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, one_div]
    exact Real.pow_rpow_inv_natCast hx hm
  unfold sizeR
  constructor
  · rw [← e c hc]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact Finset.prod_le_prod₀ (fun w _ => by positivity)
      (fun w _ => pow_le_pow_left₀ hc (h w).1 _)
  · rw [← e C hC]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun w _ => pow_nonneg (hc.trans (h w).1) _)
      ?_ (by positivity)
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hc.trans (h w).1) _)
      (fun w _ => pow_le_pow_left₀ (hc.trans (h w).1) (h w).2 _)

theorem mem_lineOf_real_mul (t : ℝ) (u : ℂ) : u ∈ lineOf ((t : ℂ) * u) := by
  simp only [lineOf, Set.mem_ofPred_eq, map_mul, Complex.conj_ofReal]
  rw [show u * ((t : ℂ) * conj u) = (t : ℂ) * (u * conj u) by ring, Complex.im_ofReal_mul,
    Complex.mul_conj]
  simp

/-- Goel, Theorem 5.2, Step 3, first paragraph: every `F`-line of `K` has a representative
`v ∈ 𝒪_F²` with coordinate ideal of bounded norm (finiteness of the class group) and balanced
by a unit (Lemma 5.4, `lem_5_4`). -/
theorem exists_normalized (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω)
    (hω : ω.im ≠ 0) :
    ∃ (κ : ℝ) (N₀ : ℕ), 1 ≤ κ ∧ ∀ u ∈ K, u ≠ 0 →
      ∃ v, Normalized K κ N₀ v ∧ u ∈ lineOf (vecC K ω v) := by
  obtain ⟨κ, hκ, hunit⟩ := PlanarDistinctDistances.lem_5_4 (realField K)
  have hκ0 : 0 < κ := by linarith
  refine ⟨κ ^ 2, ⌊minkowskiNormBound (realField K)⌋₊, by nlinarith, fun u huK hu0 => ?_⟩
  -- clear denominators
  obtain ⟨c₁, hc₁, hi₁⟩ := exists_int_mul_integral K (coords K ω u).1
  obtain ⟨c₂, hc₂, hi₂⟩ := exists_int_mul_integral K (coords K ω u).2
  set c : ℤ := c₁ * c₂ with hcdef
  have hc : c ≠ 0 := mul_ne_zero hc₁ hc₂
  have hcc : (((c : ℤ) : realField K) : ℂ) = (c : ℂ) := by simp
  have hA : IsIntegral ℤ ((((c : realField K) * (coords K ω u).1 : realField K)) : ℂ) := by
    have := (isIntegral_intCast c₂ : IsIntegral ℤ ((c₂ : ℤ) : ℂ)).mul hi₁
    rw [MulMemClass.coe_mul, hcc]
    convert this using 1
    rw [hcdef]; push_cast; ring
  have hB : IsIntegral ℤ ((((c : realField K) * (coords K ω u).2 : realField K)) : ℂ) := by
    have := (isIntegral_intCast c₁ : IsIntegral ℤ ((c₁ : ℤ) : ℂ)).mul hi₂
    rw [MulMemClass.coe_mul, hcc]
    convert this using 1
    rw [hcdef]; push_cast; ring
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : 𝓞 (realField K),
      (a₀ : realField K) = (c : realField K) * (coords K ω u).1 :=
    ⟨⟨_, (isIntegral_coe_iff _).1 hA⟩, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : 𝓞 (realField K),
      (b₀ : realField K) = (c : realField K) * (coords K ω u).2 :=
    ⟨⟨_, (isIntegral_coe_iff _).1 hB⟩, rfl⟩
  have hcF : (c : realField K) ≠ 0 := by exact_mod_cast hc
  have hab₀ : ¬ (a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h1, h2⟩
    rw [h1] at ha₀
    rw [h2] at hb₀
    have e1 : (coords K ω u).1 = 0 := by
      have : (c : realField K) * (coords K ω u).1 = 0 := by rw [← ha₀]; rfl
      exact (mul_eq_zero.mp this).resolve_left hcF
    have e2 : (coords K ω u).2 = 0 := by
      have : (c : realField K) * (coords K ω u).2 = 0 := by rw [← hb₀]; rfl
      exact (mul_eq_zero.mp this).resolve_left hcF
    apply hu0
    rw [coords_eq hconj hωK hω huK, e1, e2]
    simp
  -- the ideal class
  set I₀ : Ideal (𝓞 (realField K)) := Ideal.span {a₀, b₀} with hI₀
  have hI₀ne : I₀ ≠ ⊥ := by
    rw [hI₀, Ne, Ideal.span_eq_bot]
    intro h
    exact hab₀ ⟨h _ (by simp), h _ (by simp)⟩
  obtain ⟨J, hJ, hJn⟩ := exists_ideal_in_class_of_norm_le
    (ClassGroup.mk0 ⟨I₀, mem_nonZeroDivisors_iff_ne_zero.mpr hI₀ne⟩)
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hJ
  have hJne : (J : Ideal (𝓞 (realField K))) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.2
  have hmem : ∀ i ∈ I₀, ∃ j ∈ (J : Ideal (𝓞 (realField K))), x * j = y * i := by
    intro i hi
    have : y * i ∈ Ideal.span {x} * (J : Ideal (𝓞 (realField K))) := by
      rw [hxy]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) hi
    exact Ideal.mem_span_singleton_mul.mp this
  obtain ⟨a₁, ha₁J, ha₁⟩ := hmem a₀ (Ideal.subset_span (by simp))
  obtain ⟨b₁, hb₁J, hb₁⟩ := hmem b₀ (Ideal.subset_span (by simp))
  have hab₁ : ((a₁ : realField K), (b₁ : realField K)) ≠ 0 := by
    intro h
    have h1' : (a₁ : realField K) = 0 := congrArg Prod.fst h
    have h2' : (b₁ : realField K) = 0 := congrArg Prod.snd h
    have h1 : a₁ = 0 := RingOfIntegers.coe_eq_zero_iff.mp h1'
    have h2 : b₁ = 0 := RingOfIntegers.coe_eq_zero_iff.mp h2'
    rw [h1, mul_zero] at ha₁
    rw [h2, mul_zero] at hb₁
    exact hab₀ ⟨(mul_eq_zero.mp ha₁.symm).resolve_left hy,
      (mul_eq_zero.mp hb₁.symm).resolve_left hy⟩
  obtain ⟨η, hη⟩ := hunit _ hab₁
  set v : 𝓞 (realField K) × 𝓞 (realField K) := ((η : 𝓞 (realField K)) * a₁, (η : 𝓞 (realField K)) * b₁)
    with hv
  have hvF : vecF K v = (((η : 𝓞 (realField K)) : realField K) * (a₁ : realField K),
      ((η : 𝓞 (realField K)) : realField K) * (b₁ : realField K)) := by
    simp [vecF, hv]
  have hηne : ((η : 𝓞 (realField K)) : realField K) ≠ 0 := by
    simpa using η.ne_zero
  refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    apply hab₁
    have h1 : (η : 𝓞 (realField K)) * a₁ = 0 := congrArg Prod.fst h
    have h2 : (η : 𝓞 (realField K)) * b₁ = 0 := congrArg Prod.snd h
    have e1 : a₁ = 0 := (mul_eq_zero.mp h1).resolve_left η.ne_zero
    have e2 : b₁ = 0 := (mul_eq_zero.mp h2).resolve_left η.ne_zero
    rw [e1, e2]; rfl
  · -- the coordinate ideal contains J
    have hJle : (J : Ideal (𝓞 (realField K))) ≤ Ideal.span {v.1, v.2} := by
      intro j hj
      have : x * j ∈ Ideal.span {y} * I₀ := by
        rw [← hxy]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hj
      obtain ⟨i, hi, hyi⟩ := Ideal.mem_span_singleton_mul.mp this
      obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hi
      have hj' : j = p * a₁ + q * b₁ := by
        apply mul_left_cancel₀ hx
        rw [← hyi, ← hpq]
        linear_combination -p * ha₁ - q * hb₁
      rw [Ideal.mem_span_pair]
      refine ⟨p * (η⁻¹ : (𝓞 (realField K))ˣ), q * (η⁻¹ : (𝓞 (realField K))ˣ), ?_⟩
      rw [hj', hv]
      have hinv : ((η⁻¹ : (𝓞 (realField K))ˣ) : 𝓞 (realField K)) * (η : 𝓞 (realField K)) = 1 :=
        η.inv_mul
      linear_combination (p * a₁ + q * b₁) * hinv
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hJle
    have hpos : 0 < Ideal.absNorm (J : Ideal (𝓞 (realField K))) :=
      Nat.pos_of_ne_zero fun h => hJne (Ideal.absNorm_eq_zero_iff.mp h)
    exact (Nat.le_of_dvd hpos hdvd).trans (Nat.le_floor hJn)
  · intro w
    rw [hvF]
    set R₁ := sizeR (realField K) ((a₁ : realField K), (b₁ : realField K)) with hR₁
    have hR₁0 : 0 ≤ R₁ := by
      rw [hR₁]; unfold sizeR
      exact Real.rpow_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (le_max_of_le_left (apply_nonneg _ _)) _) _
    obtain ⟨hlo, hhi⟩ := sizeR_bounds _ (by positivity : 0 ≤ κ⁻¹ * R₁) hη
    set R := sizeR (realField K) (((η : 𝓞 (realField K)) : realField K) * (a₁ : realField K),
      ((η : 𝓞 (realField K)) : realField K) * (b₁ : realField K)) with hR
    have h1 : R₁ ≤ κ * R := by
      have := mul_le_mul_of_nonneg_left hlo hκ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul] at this
    have h2 : κ⁻¹ * R ≤ R₁ := by
      rw [inv_mul_le_iff₀ hκ0]; exact hhi
    constructor
    · calc (κ ^ 2)⁻¹ * R = κ⁻¹ * (κ⁻¹ * R) := by rw [sq, mul_inv, mul_assoc]
        _ ≤ κ⁻¹ * R₁ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := (hη w).1
    · calc _ ≤ κ * R₁ := (hη w).2
        _ ≤ κ * (κ * R) := mul_le_mul_of_nonneg_left h1 hκ0.le
        _ = κ ^ 2 * R := by ring
  · -- `vecC v` is a real multiple of `u`
    have hxF : (x : realField K) ≠ 0 := by simpa using hx
    set ρ : realField K := ((η : 𝓞 (realField K)) : realField K) * (y : realField K) *
      (c : realField K) / (x : realField K) with hρ
    have h3 : (x : realField K) * (a₁ : realField K) =
        (y : realField K) * ((c : realField K) * (coords K ω u).1) := by
      rw [← ha₀]; exact_mod_cast congrArg (fun t : 𝓞 (realField K) => (t : realField K)) ha₁
    have h4 : (x : realField K) * (b₁ : realField K) =
        (y : realField K) * ((c : realField K) * (coords K ω u).2) := by
      rw [← hb₀]; exact_mod_cast congrArg (fun t : 𝓞 (realField K) => (t : realField K)) hb₁
    have e1 : ((v.1 : 𝓞 (realField K)) : realField K) = ρ * (coords K ω u).1 := by
      change ((((η : 𝓞 (realField K)) * a₁ : 𝓞 (realField K))) : realField K) = _
      rw [hρ]
      simp only [map_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hxF]
      linear_combination ((η : 𝓞 (realField K)) : realField K) * h3
    have e2 : ((v.2 : 𝓞 (realField K)) : realField K) = ρ * (coords K ω u).2 := by
      change ((((η : 𝓞 (realField K)) * b₁ : 𝓞 (realField K))) : realField K) = _
      rw [hρ]
      simp only [map_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hxF]
      linear_combination ((η : 𝓞 (realField K)) : realField K) * h4
    have hvC : vecC K ω v = (ρ : ℂ) * u := by
      rw [vecC, e1, e2]
      conv_rhs => rw [coords_eq hconj hωK hω huK]
      push_cast; ring
    rw [hvC, realField_coe_eq K ρ]
    exact mem_lineOf_real_mul _ _

/-- Goel, Theorem 5.2, Step 3: `R_Λ ≫ 1`. -/
theorem one_le_sizeR {κ : ℝ} {N₀ : ℕ} {v : 𝓞 (realField K) × 𝓞 (realField K)}
    (hv : Normalized K κ N₀ v) : 1 ≤ sizeR (realField K) (vecF K v) := by
  obtain ⟨hv0, -, -⟩ := hv
  have key : ∀ a : 𝓞 (realField K), a ≠ 0 →
      (∀ w : InfinitePlace (realField K), w (a : realField K) ≤ placeNorm w (vecF K v)) →
      1 ≤ sizeR (realField K) (vecF K v) := by
    intro a ha hle
    unfold sizeR
    apply Real.one_le_rpow _ (by positivity)
    exact (one_le_prod_place ha).trans (Finset.prod_le_prod₀ (fun w _ => by positivity)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg _ _) (hle w) _))
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv0 (Prod.ext h1 h2)
    exact key v.2 h2 (fun w => le_max_right _ _)
  · exact key v.1 h1 (fun w => le_max_left _ _)

omit [FiniteDimensional ℚ K] in
theorem vecC_ne_zero {ω : ℂ} (hω : ω.im ≠ 0) {v : 𝓞 (realField K) × 𝓞 (realField K)}
    (hv : v ≠ 0) : vecC K ω v ≠ 0 := by
  intro h
  apply hv
  have h1 := (v.1 : realField K).2.2
  have h2 := (v.2 : realField K).2.2
  have hb : (((v.2 : realField K)) : ℂ) = 0 := by
    have him := congrArg Complex.im h
    simp only [vecC, Complex.add_im, Complex.mul_im, h1, h2, Complex.zero_im, zero_mul,
      add_zero, zero_add] at him
    apply Complex.ext
    · simpa using (mul_eq_zero.mp him).resolve_right hω
    · simpa using h2
  have ha : (((v.1 : realField K)) : ℂ) = 0 := by
    have := h
    rw [vecC, hb, zero_mul, add_zero] at this
    exact this
  have e1 : v.1 = 0 := Subtype.ext (Subtype.ext ha)
  have e2 : v.2 = 0 := Subtype.ext (Subtype.ext hb)
  exact Prod.ext e1 e2

theorem exists_real_of_mem_lineOf {v u : ℂ} (hv : v ≠ 0) (h : u ∈ lineOf v) :
    ∃ t : ℝ, u = t * v := by
  have hn : (Complex.normSq v : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hv).ne'
  refine ⟨(u * conj v).re / Complex.normSq v, ?_⟩
  have h1 : u * conj v = ((u * conj v).re : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]; exact h
  have h2 : u * Complex.normSq v = ((u * conj v).re : ℂ) * v := by
    rw [← h1, ← Complex.mul_conj]; ring
  push_cast
  field_simp
  exact h2

theorem crd₂_real_add {ω : ℂ} (hω : ω.im ≠ 0) (a b : ℝ) : crd₂ ω (a + b * ω) = b := by
  simp [crd₂]; field_simp

theorem crd₁_real_add {ω : ℂ} (hω : ω.im ≠ 0) (a b : ℝ) : crd₁ ω (a + b * ω) = a := by
  rw [crd₁, crd₂_real_add hω]; simp

theorem crd₁_sub (ω x y : ℂ) : crd₁ ω (y - x) = crd₁ ω y - crd₁ ω x := by
  simp [crd₁, crd₂]; ring

theorem crd₂_sub (ω x y : ℂ) : crd₂ ω (y - x) = crd₂ ω y - crd₂ ω x := by
  simp [crd₂]; ring

theorem placeNorm_sub_le {F : Type*} [Field F] (w : InfinitePlace F) (a b : F × F) :
    placeNorm w (a - b) ≤ placeNorm w a + placeNorm w b := by
  unfold placeNorm
  have h : ∀ x y : F, w (x - y) ≤ w x + w y := fun x y => by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq w x,
      ← InfinitePlace.norm_embedding_eq w y, map_sub]
    exact norm_sub_le _ _
  apply max_le
  · exact (h _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (h _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem one_le_prod_place' {F : Type*} [Field F] [NumberField F] {x : F} (hx : IsIntegral ℤ x)
    (h0 : x ≠ 0) : 1 ≤ ∏ w : InfinitePlace F, w x ^ w.mult := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 F, (a : F) = x := ⟨⟨x, hx⟩, rfl⟩
  exact one_le_prod_place (fun h => h0 (by rw [h]; rfl))

omit [FiniteDimensional ℚ K] in
/-- Step 3: a difference `y - x` on the `F`-line of `v` is `λ v` with `λ ∈ F`, in coordinates. -/
theorem diff_on_line (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hω : ω.im ≠ 0) {x y : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) {v : 𝓞 (realField K) × 𝓞 (realField K)}
    (hv : v ≠ 0) (h : y - x ∈ lineOf (vecC K ω v)) :
    ∃ lam : realField K, lam ≠ 0 ∧ coords K ω y - coords K ω x =
      (lam * (v.1 : realField K), lam * (v.2 : realField K)) ∧
      y - x = (lam : ℂ) * vecC K ω v := by
  have hvC := vecC_ne_zero K hω hv
  obtain ⟨t, ht⟩ := exists_real_of_mem_lineOf hvC h
  have hvK : vecC K ω v ∈ K :=
    K.add_mem (v.1 : realField K).2.1 (K.mul_mem (v.2 : realField K).2.1 hωK)
  have htK : (t : ℂ) ∈ realField K := by
    refine ⟨?_, Complex.ofReal_im t⟩
    have : (t : ℂ) = (y - x) / vecC K ω v := by rw [ht]; field_simp
    rw [this]; exact K.div_mem (K.sub_mem hy hx) hvK
  refine ⟨⟨t, htK⟩, ?_, ?_, ht⟩
  · intro h0
    have : (t : ℂ) = 0 := congrArg Subtype.val h0
    rw [this, zero_mul] at ht
    exact hxy (sub_eq_zero.mp ht).symm
  · have ha := realField_coe_eq K (v.1 : realField K)
    have hb := realField_coe_eq K (v.2 : realField K)
    set a : ℝ := ((v.1 : realField K) : ℂ).re
    set b : ℝ := ((v.2 : realField K) : ℂ).re
    have hdiff : y - x = ((t * a : ℝ) : ℂ) + ((t * b : ℝ) : ℂ) * ω := by
      rw [ht, vecC, ha, hb]; push_cast; ring
    have c1 : crd₁ ω y - crd₁ ω x = t * a := by
      rw [← crd₁_sub, hdiff]; exact crd₁_real_add hω _ _
    have c2 : crd₂ ω y - crd₂ ω x = t * b := by
      rw [← crd₂_sub, hdiff]; exact crd₂_real_add hω _ _
    apply Prod.ext
    · apply Subtype.ext
      change ((coords K ω y).1 : ℂ) - ((coords K ω x).1 : ℂ) = (t : ℂ) * ((v.1 : realField K) : ℂ)
      rw [coords_fst hconj hωK hω hy, coords_fst hconj hωK hω hx, ha]
      exact_mod_cast c1
    · apply Subtype.ext
      change ((coords K ω y).2 : ℂ) - ((coords K ω x).2 : ℂ) = (t : ℂ) * ((v.2 : realField K) : ℂ)
      rw [coords_snd hconj hωK hω hy, coords_snd hconj hωK hω hx, hb]
      exact_mod_cast c2

/-- Goel, Theorem 5.2, Step 3: `R_Λ ≪ B` for a line that contains a difference of two points
of the core. -/
theorem sizeR_le_of_pair (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω)
    (hω : ω.im ≠ 0) (κ : ℝ) (hκ : 1 ≤ κ) (N₀ : ℕ) (M' : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n : ℕ) (U : Finset ℂ) (v : 𝓞 (realField K) × 𝓞 (realField K)),
      0 < n → CoreIn K ω M' n U → Normalized K κ N₀ v →
      (∃ p ∈ U.offDiag, p.2 - p.1 ∈ lineOf (vecC K ω v)) →
      sizeR (realField K) (vecF K v) ≤ c₀ * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by
  refine ⟨2 * N₀ * |M'| * κ + 1, by positivity, fun n U v hn hU hv hp => ?_⟩
  obtain ⟨p, hp, hmem⟩ := hp
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨hxK, hxi, hxb⟩ := hU _ hx
  obtain ⟨hyK, hyi, hyb⟩ := hU _ hy
  obtain ⟨lam, hlam0, hlam, -⟩ := diff_on_line K hconj hωK hω hxK hyK hne hv.1 hmem
  set R := sizeR (realField K) (vecF K v) with hR
  have hR1 : 1 ≤ R := one_le_sizeR K hv
  set Bn := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) with hBn
  have hBn0 : 0 < Bn := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set N := Ideal.absNorm (Ideal.span {v.1, v.2}) with hN
  have hNmem : ((N : ℕ) : 𝓞 (realField K)) ∈ Ideal.span {v.1, v.2} := Ideal.absNorm_mem _
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hNmem
  have hi1 : IsIntegral ℤ ((lam * (v.1 : realField K) : realField K) : ℂ) := by
    have e : lam * (v.1 : realField K) = (coords K ω p.2).1 - (coords K ω p.1).1 :=
      (congrArg Prod.fst hlam).symm
    rw [e]
    exact hyi.1.sub hxi.1
  have hi2 : IsIntegral ℤ ((lam * (v.2 : realField K) : realField K) : ℂ) := by
    have e : lam * (v.2 : realField K) = (coords K ω p.2).2 - (coords K ω p.1).2 :=
      (congrArg Prod.snd hlam).symm
    rw [e]
    exact hyi.2.sub hxi.2
  set μ : realField K := lam * (N : realField K) with hμ
  have hμi : IsIntegral ℤ μ := by
    rw [← isIntegral_coe_iff]
    have e : μ = (a : realField K) * (lam * (v.1 : realField K)) +
        (b : realField K) * (lam * (v.2 : realField K)) := by
      have := congrArg (fun c : 𝓞 (realField K) => (c : realField K)) hab
      simp only [map_add, map_mul, map_natCast] at this
      rw [hμ, ← this]; ring
    rw [e]
    exact ((ringOfIntegers_isIntegral a).mul hi1).add ((ringOfIntegers_isIntegral b).mul hi2)
  have hN0 : N ≠ 0 := by
    rw [hN, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    exact hv.1 (Prod.ext (h _ (by simp)) (h _ (by simp)))
  have hμ0 : μ ≠ 0 := mul_ne_zero hlam0 (by exact_mod_cast hN0)
  have hprod := one_le_prod_place' hμi hμ0
  have hκ0 : 0 < κ := by linarith
  set T := N * (2 * |M'| * Bn * κ / R) with hT
  have hT0 : 0 ≤ T := by positivity
  have hw : ∀ w : InfinitePlace (realField K), w μ ≤ T := by
    intro w
    have h1 : w lam * placeNorm w (vecF K v) ≤ 2 * |M'| * Bn := by
      rw [← PlanarDistinctDistances.h10_placeNorm_smul]
      have : ((lam * (vecF K v).1, lam * (vecF K v).2) : realField K × realField K) =
          coords K ω p.2 - coords K ω p.1 := hlam.symm
      rw [this]
      refine (placeNorm_sub_le w _ _).trans ?_
      have h1 := hyb w
      have h2 := hxb w
      have hM : M' * Bn ≤ |M'| * Bn := mul_le_mul_of_nonneg_right (le_abs_self _) hBn0.le
      linarith
    have h2 : κ⁻¹ * R ≤ placeNorm w (vecF K v) := (hv.2.2 w).1
    have h3 : w lam * (κ⁻¹ * R) ≤ 2 * |M'| * Bn :=
      (mul_le_mul_of_nonneg_left h2 (apply_nonneg _ _)).trans h1
    have h4 : w lam ≤ 2 * |M'| * Bn * κ / R := by
      rw [le_div_iff₀ (by linarith)]
      have : w lam * R = (w lam * (κ⁻¹ * R)) * κ := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right h3 hκ0.le
    rw [hμ, map_mul]
    have hwN : w (N : realField K) = N := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    rw [hwN, mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  have hTm : 1 ≤ T ^ (Module.finrank ℚ (realField K)) := by
    calc 1 ≤ ∏ w : InfinitePlace (realField K), w μ ^ w.mult := hprod
      _ ≤ ∏ w : InfinitePlace (realField K), T ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => by positivity)
            (fun w _ => pow_le_pow_left₀ (apply_nonneg _ _) (hw w) _)
      _ = T ^ (Module.finrank ℚ (realField K)) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hT1 : 1 ≤ T := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_one₀ hT0 hlt (Module.finrank_pos (R := ℚ) (M := realField K)).ne'
    linarith
  have h5 : R ≤ N * (2 * |M'| * Bn * κ) := by
    have : T = N * (2 * |M'| * Bn * κ) / R := by rw [hT]; ring
    rw [this, le_div_iff₀ (by linarith)] at hT1
    linarith
  have hNN : (N : ℝ) ≤ N₀ := by exact_mod_cast hv.2.1
  have h6 : (N : ℝ) * (2 * |M'| * Bn * κ) ≤ N₀ * (2 * |M'| * Bn * κ) :=
    mul_le_mul_of_nonneg_right hNN (by positivity)
  have e : (2 * N₀ * |M'| * κ + 1) * Bn = N₀ * (2 * |M'| * Bn * κ) + Bn := by ring
  rw [e]; linarith

/-- Lemma 5.3 (`lem_5_3`) for the fractional ideal `g⁻¹ 𝒪_F` and equal radii. -/
theorem card_le_of_bounded {F : Type*} [Field F] [NumberField F] (g : 𝓞 F) (hg : g ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ Λ : Finset F,
      (∀ x ∈ Λ, IsIntegral ℤ (x * (g : F)) ∧ ∀ w : InfinitePlace F, w x ≤ s) →
      (Λ.card : ℝ) ≤ C * s ^ Module.finrank ℚ F := by
  obtain ⟨c, hc⟩ := PlanarDistinctDistances.lem_5_3 F
  have hgF : (g : F) ≠ 0 := by simpa using hg
  set 𝔞 : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ (g : F)⁻¹ with h𝔞
  have h1 : 1 ≤ 𝔞 := by
    rw [FractionalIdeal.one_le, h𝔞, FractionalIdeal.mem_spanSingleton]
    exact ⟨g, by rw [Algebra.smul_def]; exact mul_inv_cancel₀ hgF⟩
  set q : ℝ := ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)⁻¹ with hq
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))
  refine ⟨|c| * q, by positivity, fun s hs Λ hΛ => ?_⟩
  obtain ⟨hfin, hcard⟩ := hc 𝔞 h1 (fun _ => s) (fun _ => hs)
  have hsub : (↑Λ : Set F) ⊆ {x : F | x ∈ 𝔞 ∧ ∀ w : InfinitePlace F, w x ≤ s} := by
    intro x hx
    obtain ⟨hi, hw⟩ := hΛ x hx
    refine ⟨?_, hw⟩
    rw [h𝔞, FractionalIdeal.mem_spanSingleton]
    obtain ⟨r, hr⟩ : ∃ r : 𝓞 F, (r : F) = x * (g : F) := ⟨⟨_, hi⟩, rfl⟩
    refine ⟨r, ?_⟩
    rw [Algebra.smul_def]
    change (r : F) * (g : F)⁻¹ = x
    rw [hr]
    field_simp
  have h2 : (Λ.card : ℝ) ≤
      (({x : F | x ∈ 𝔞 ∧ ∀ w : InfinitePlace F, w x ≤ s} : Set F).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset Λ]; exact_mod_cast Set.ncard_le_ncard hsub hfin
  refine h2.trans (hcard.trans ?_)
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hs0 : 0 ≤ s ^ Module.finrank ℚ F := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c) hq0) hs0

/-- `[K : ℚ] = 2 [F : ℚ]`, from `K = F ⊕ F ω`. -/
theorem finrank_eq_two_mul (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hω : ω.im ≠ 0) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ (realField K) := by
  let f : K →+ realField K × realField K :=
    { toFun := fun z => (⟨crd₁ ω z, crd₁_mem hconj hωK hω z.2⟩,
        ⟨crd₂ ω z, crd₂_mem hconj hωK hω z.2⟩)
      map_zero' := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [crd₁, crd₂]
      map_add' := fun x y => by
        apply Prod.ext <;> apply Subtype.ext <;> simp [crd₁, crd₂] <;> ring }
  have hbij : Function.Bijective f.toRatLinearMap := by
    constructor
    · intro x y h
      have h1 : crd₁ ω x = crd₁ ω y := by
        have h1' : ((crd₁ ω x : ℝ) : ℂ) = (crd₁ ω y : ℝ) :=
          congrArg (fun p : realField K × realField K => ((p.1 : ℂ))) h
        exact_mod_cast h1'
      have h2 : crd₂ ω x = crd₂ ω y := by
        have h2' : ((crd₂ ω x : ℝ) : ℂ) = (crd₂ ω y : ℝ) :=
          congrArg (fun p : realField K × realField K => ((p.2 : ℂ))) h
        exact_mod_cast h2'
      apply Subtype.ext
      rw [crd_eq hω x, crd_eq hω y, h1, h2]
    · intro p
      refine ⟨⟨(p.1 : ℂ) + (p.2 : ℂ) * ω, K.add_mem p.1.2.1 (K.mul_mem p.2.2.1 hωK)⟩, ?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · change ((crd₁ ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) : ℝ) : ℂ) = p.1
        rw [realField_coe_eq K p.1, realField_coe_eq K p.2, crd₁_real_add hω]
      · change ((crd₂ ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) : ℝ) : ℂ) = p.2
        rw [realField_coe_eq K p.1, realField_coe_eq K p.2, crd₂_real_add hω]
  rw [(LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_prod]
  ring

/-- The perpendicular bisector: `|z - x| = |z - (x + t V)|` reads
`2 t Re((z - x) V̄) = t² |V|²` (Goel, (5.6), first form). -/
theorem bisector_real {z x V : ℂ} {t : ℝ} (h : dist z x = dist z (x + t * V)) :
    2 * t * ((z - x) * conj V).re = t ^ 2 * Complex.normSq V := by
  have h2 : Complex.normSq (z - x) = Complex.normSq (z - (x + t * V)) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, h]
  have id : Complex.normSq (z - x) - Complex.normSq (z - (x + t * V)) =
      2 * t * ((z - x) * conj V).re - t ^ 2 * Complex.normSq V := by
    simp [Complex.normSq_apply]; ring
  linarith

/-- Two points `x, x'` on the same bisector differ by a real multiple of `(ω - ω̄) V`
(Goel, Step 3: the affine `F`-line after (5.6)). -/
theorem mem_lineOf_of_bisectors {z x x' V ω : ℂ} {t : ℝ} (ht : t ≠ 0)
    (h : dist z x = dist z (x + t * V)) (h' : dist z x' = dist z (x' + t * V)) :
    x - x' ∈ lineOf ((ω - conj ω) * V) := by
  have e := bisector_real h
  have e' := bisector_real h'
  have h1 : t * ((x - x') * conj V).re = 0 := by
    have : ((z - x') * conj V).re - ((z - x) * conj V).re = ((x - x') * conj V).re := by
      simp; ring
    have h2 : 2 * (t * ((x - x') * conj V).re) = 0 := by rw [← this]; linarith
    linarith
  have h3 : ((x - x') * conj V).re = 0 := (mul_eq_zero.mp h1).resolve_left ht
  simp only [lineOf, Set.mem_ofPred_eq, map_mul, map_sub, Complex.conj_conj]
  have h4 : conj ω - ω = ((-2 * ω.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [h4, show (x - x') * (((-2 * ω.im : ℝ) : ℂ) * Complex.I * conj V) =
    ((-2 * ω.im : ℝ) : ℂ) * (Complex.I * ((x - x') * conj V)) by ring, Complex.im_ofReal_mul,
    Complex.I_mul_im, h3, mul_zero]

/-- If `μ a` and `μ b` are integral and `c ∈ (a, b)`, then `μ c` is integral. -/
theorem isIntegral_mul_of_mem_span {F : IntermediateField ℚ ℂ} (μ : F) {a b c : 𝓞 F}
    (hc : c ∈ Ideal.span {a, b}) (ha : IsIntegral ℤ ((μ * (a : F) : F) : ℂ))
    (hb : IsIntegral ℤ ((μ * (b : F) : F) : ℂ)) : IsIntegral ℤ ((μ * (c : F) : F) : ℂ) := by
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hc
  have e : μ * (c : F) = (p : F) * (μ * (a : F)) + (q : F) * (μ * (b : F)) := by
    have := congrArg (fun t : 𝓞 F => (t : F)) hpq
    simp only [map_add, map_mul] at this
    rw [← this]; ring
  rw [e]
  exact ((ringOfIntegers_isIntegral p).mul ha).add ((ringOfIntegers_isIntegral q).mul hb)

/-- `t₀ = ω + ω̄` and `ν = ω ω̄` in `𝒪_F` (Goel, Section 5.1). -/
theorem exists_trace_norm (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω) :
    ∃ t₀ ν : 𝓞 (realField K), ((t₀ : realField K) : ℂ) = ω + conj ω ∧
      ((ν : realField K) : ℂ) = ω * conj ω := by
  have hc : IsIntegral ℤ (conj ω) := map_isIntegral_int (starRingEnd ℂ) hωi
  have h1 : ω + conj ω ∈ realField K := ⟨K.add_mem hωK (hconj ω hωK), by simp⟩
  have h2 : ω * conj ω ∈ realField K :=
    ⟨K.mul_mem hωK (hconj ω hωK), by rw [Complex.mul_conj]; exact Complex.ofReal_im _⟩
  have i1 : IsIntegral ℤ ((⟨ω + conj ω, h1⟩ : realField K) : ℂ) := hωi.add hc
  have i2 : IsIntegral ℤ ((⟨ω * conj ω, h2⟩ : realField K) : ℂ) := hωi.mul hc
  exact ⟨⟨_, (isIntegral_coe_iff _).1 i1⟩, ⟨_, (isIntegral_coe_iff _).1 i2⟩, rfl, rfl⟩

/-- The vector `u = (-w₂, w₁)`, `w = 2 G v`, of Goel's Step 3: the direction of the bisector. -/
def perpVec (t₀ ν : 𝓞 (realField K)) (v : 𝓞 (realField K) × 𝓞 (realField K)) :
    𝓞 (realField K) × 𝓞 (realField K) :=
  (-(t₀ * v.1 + 2 * ν * v.2), 2 * v.1 + t₀ * v.2)

omit [FiniteDimensional ℚ K] in
theorem vecC_perpVec {ω : ℂ} {t₀ ν : 𝓞 (realField K)}
    (ht₀ : ((t₀ : realField K) : ℂ) = ω + conj ω) (hν : ((ν : realField K) : ℂ) = ω * conj ω)
    (v : 𝓞 (realField K) × 𝓞 (realField K)) :
    vecC K ω (perpVec K t₀ ν v) = (ω - conj ω) * vecC K ω v := by
  have h2 : (((algebraMap (𝓞 (realField K)) (realField K)) 2 : realField K) : ℂ) = 2 := by
    rw [map_ofNat]; rfl
  have e1 : ((((perpVec K t₀ ν v).1 : 𝓞 (realField K)) : realField K) : ℂ) =
      -(((t₀ : realField K) : ℂ) * ((v.1 : realField K) : ℂ) +
        2 * ((ν : realField K) : ℂ) * ((v.2 : realField K) : ℂ)) := by
    simp [perpVec, h2]
  have e2 : ((((perpVec K t₀ ν v).2 : 𝓞 (realField K)) : realField K) : ℂ) =
      2 * ((v.1 : realField K) : ℂ) + ((t₀ : realField K) : ℂ) * ((v.2 : realField K) : ℂ) := by
    simp [perpVec, h2]
  rw [vecC, e1, e2, ht₀, hν, vecC]
  ring

theorem place_add_le {F : Type*} [Field F] (w : InfinitePlace F) (x y : F) :
    w (x + y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq w x,
    ← InfinitePlace.norm_embedding_eq w y, map_add]
  exact norm_add_le _ _

theorem place_neg {F : Type*} [Field F] (w : InfinitePlace F) (x : F) : w (-x) = w x := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq w x, map_neg, norm_neg]

theorem place_two {F : Type*} [Field F] (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; simp

theorem place_le_div {F : Type*} [Field F] (w : InfinitePlace F) (lam : F) (vv : F × F)
    {D₀ low : ℝ} (hlow : 0 < low) (h1 : placeNorm w (lam * vv.1, lam * vv.2) ≤ D₀)
    (h2 : low ≤ placeNorm w vv) : w lam ≤ D₀ / low := by
  rw [PlanarDistinctDistances.h10_placeNorm_smul] at h1
  rw [le_div_iff₀ hlow]
  exact (mul_le_mul_of_nonneg_left h2 (apply_nonneg _ _)).trans h1

open Classical in
/-- Goel, Theorem 5.2, Step 3, (5.7): the equidistant pairs with difference on one `F`-line
number `≪ n R_Λ^{-2m}` (`2m = d`). Two applications of Lemma 5.3 (`lem_5_3`). -/
theorem pairs_on_line_le (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω)
    (hω : ω.im ≠ 0) (κ : ℝ) (hκ : 1 ≤ κ) (N₀ : ℕ) (M' : ℝ) :
    ∃ A₃ : ℝ, 0 ≤ A₃ ∧ ∀ (n : ℕ) (U : Finset ℂ) (z : ℂ)
      (v : 𝓞 (realField K) × 𝓞 (realField K)),
      0 < n → CoreIn K ω M' n U → Normalized K κ N₀ v →
      ((((eqPairs U z).filter fun p => p.2 - p.1 ∈ lineOf (vecC K ω v)).card : ℕ) : ℝ) ≤
        A₃ * n / sizeR (realField K) (vecF K v) ^ Module.finrank ℚ K := by
  obtain ⟨t₀, ν, ht₀, hν⟩ := exists_trace_norm K hconj hωK hωi
  have hδ0 : ω - conj ω ≠ 0 := by
    rw [Complex.sub_conj]; simp [hω]
  set Δ : 𝓞 (realField K) := t₀ ^ 2 - 4 * ν with hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro h
    have h4 : (((algebraMap (𝓞 (realField K)) (realField K)) 4 : realField K) : ℂ) = 4 := by
      rw [map_ofNat]; rfl
    have hΔC : (((Δ : 𝓞 (realField K)) : realField K) : ℂ) = (ω - conj ω) ^ 2 := by
      rw [hΔ]; simp [h4, ht₀, hν]; ring
    rw [h] at hΔC
    simp at hΔC
    exact hδ0 ((pow_eq_zero_iff two_ne_zero).mp hΔC.symm)
  have hΔF : ((Δ : 𝓞 (realField K)) : realField K) ≠ 0 := by simpa using hΔ0
  set g₁ : 𝓞 (realField K) := ((N₀.factorial : ℕ) : 𝓞 (realField K)) with hg₁def
  have hg₁ : g₁ ≠ 0 := by
    rw [hg₁def]; exact_mod_cast N₀.factorial_ne_zero
  obtain ⟨C₁, hC₁, hcount₁⟩ := card_le_of_bounded g₁ hg₁
  obtain ⟨C₂, hC₂, hcount₂⟩ := card_le_of_bounded (Δ * g₁) (mul_ne_zero hΔ0 hg₁)
  obtain ⟨c₀, hc₀, hrange⟩ := sizeR_le_of_pair K hconj hωK hωi hω κ hκ N₀ M'
  set gw : InfinitePlace (realField K) → ℝ := fun w =>
    (w (Δ : realField K))⁻¹ * (w (t₀ : realField K) + 2 * w (ν : realField K) + 2) with hgw
  have hgw0 : ∀ w, 0 ≤ gw w := fun w => by rw [hgw]; positivity
  set G : ℝ := 1 + ∑ w : InfinitePlace (realField K), gw w with hG
  have hG0 : 0 < G := by
    have : 0 ≤ ∑ w : InfinitePlace (realField K), gw w := Finset.sum_nonneg fun w _ => hgw0 w
    linarith
  have hκ0 : 0 < κ := by linarith
  set m := Module.finrank ℚ (realField K) with hm
  set s₁c : ℝ := c₀ + 2 * |M'| * κ with hs₁c
  set s₂c : ℝ := c₀ + 2 * |M'| * G * κ with hs₂c
  refine ⟨C₁ * C₂ * (s₁c * s₂c) ^ m, by positivity, fun n U z v hn hU hv => ?_⟩
  set 𝓔 := (eqPairs U z).filter fun p => p.2 - p.1 ∈ lineOf (vecC K ω v) with h𝓔
  set R := sizeR (realField K) (vecF K v) with hR
  have hR1 : 1 ≤ R := one_le_sizeR K hv
  have hR0 : 0 < R := by linarith
  set Bn := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) with hBn
  have hBn0 : 0 < Bn := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rcases 𝓔.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨p₀, hp₀⟩ := hne
  have hRB : R ≤ c₀ * Bn := hrange n U v hn hU hv
    ⟨p₀, (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1, (Finset.mem_filter.mp hp₀).2⟩
  have hBR : 1 ≤ c₀ * (Bn / R) := by
    rw [← mul_div_assoc, le_div_iff₀ hR0]; linarith
  have hBR0 : 0 ≤ Bn / R := by positivity
  set s₁ := s₁c * (Bn / R) with hs₁
  set s₂ := s₂c * (Bn / R) with hs₂
  have hs₁1 : 1 ≤ s₁ := by
    have : 0 ≤ 2 * |M'| * κ * (Bn / R) := by positivity
    rw [hs₁, hs₁c, add_mul]; linarith
  have hs₂1 : 1 ≤ s₂ := by
    have : 0 ≤ 2 * |M'| * G * κ * (Bn / R) := by positivity
    rw [hs₂, hs₂c, add_mul]; linarith
  -- differences of core points
  have hdiff : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace (realField K),
      placeNorm w (coords K ω y - coords K ω x) ≤ 2 * |M'| * Bn := by
    intro x hx y hy w
    refine (placeNorm_sub_le w _ _).trans ?_
    have h1 := (hU _ hy).2.2 w
    have h2 := (hU _ hx).2.2 w
    have hM : M' * Bn ≤ |M'| * Bn := mul_le_mul_of_nonneg_right (le_abs_self _) hBn0.le
    linarith
  have hpair : ∀ p ∈ 𝓔, ∃ lam : realField K, lam ≠ 0 ∧ coords K ω p.2 - coords K ω p.1 =
      (lam * (v.1 : realField K), lam * (v.2 : realField K)) ∧
      p.2 - p.1 = (lam : ℂ) * vecC K ω v := by
    intro p hp
    obtain ⟨hpe, hmem⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpe).1
    exact diff_on_line K hconj hωK hω (hU _ hx).1 (hU _ hy).1 hne hv.1 hmem
  choose! lam hlam0 hlamc hlamC using hpair
  -- the coordinate ideal
  set N := Ideal.absNorm (Ideal.span {v.1, v.2}) with hN
  have hNmem : ((N : ℕ) : 𝓞 (realField K)) ∈ Ideal.span {v.1, v.2} := Ideal.absNorm_mem _
  have hN0 : N ≠ 0 := by
    rw [hN, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    exact hv.1 (Prod.ext (h _ (by simp)) (h _ (by simp)))
  have hNdvd : N ∣ N₀.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hN0) hv.2.1
  have hint_g₁ : ∀ μ : realField K, IsIntegral ℤ ((μ * (v.1 : realField K) : realField K) : ℂ) →
      IsIntegral ℤ ((μ * (v.2 : realField K) : realField K) : ℂ) →
      IsIntegral ℤ ((μ * (g₁ : realField K) : realField K) : ℂ) := by
    intro μ h1 h2
    have h3 := isIntegral_mul_of_mem_span μ hNmem h1 h2
    obtain ⟨k, hk⟩ := hNdvd
    have e : μ * (g₁ : realField K) =
        (μ * (((N : ℕ) : 𝓞 (realField K)) : realField K)) * ((k : ℕ) : realField K) := by
      rw [hg₁def, hk]; push_cast; ring
    have hkc : (((k : ℕ) : realField K) : ℂ) = (k : ℂ) := by simp
    rw [e, MulMemClass.coe_mul, hkc]
    exact h3.mul (isIntegral_natCast k)
  -- the perpendicular vector
  set u := perpVec K t₀ ν v with hu
  have huC : vecC K ω u = (ω - conj ω) * vecC K ω v := vecC_perpVec K ht₀ hν v
  have hvC0 : vecC K ω v ≠ 0 := vecC_ne_zero K hω hv.1
  have hu0 : u ≠ 0 := by
    intro h
    have : vecC K ω u = 0 := by rw [h]; simp [vecC]
    rw [huC] at this
    exact (mul_ne_zero hδ0 hvC0) this
  have hrel1 : Δ * v.1 = -(t₀ * u.1) - 2 * ν * u.2 := by
    simp only [hu, perpVec, hΔ]; ring
  have hrel2 : Δ * v.2 = 2 * u.1 + t₀ * u.2 := by
    simp only [hu, perpVec, hΔ]; ring
  have hrel1F : (Δ : realField K) * (v.1 : realField K) =
      -((t₀ : realField K) * (u.1 : realField K)) - 2 * (ν : realField K) * (u.2 : realField K) := by
    have := congrArg (fun t : 𝓞 (realField K) => (t : realField K)) hrel1
    simp only [map_sub, map_neg, map_mul, map_add, map_ofNat] at this
    exact this
  have hrel2F : (Δ : realField K) * (v.2 : realField K) =
      2 * (u.1 : realField K) + (t₀ : realField K) * (u.2 : realField K) := by
    have := congrArg (fun t : 𝓞 (realField K) => (t : realField K)) hrel2
    simp only [map_sub, map_neg, map_mul, map_add, map_ofNat] at this
    exact this
  have hGle : ∀ w : InfinitePlace (realField K),
      placeNorm w (vecF K v) ≤ G * placeNorm w (vecF K u) := by
    intro w
    set Pu := placeNorm w (vecF K u) with hPu
    have hu1 : w (u.1 : realField K) ≤ Pu := le_max_left _ _
    have hu2 : w (u.2 : realField K) ≤ Pu := le_max_right _ _
    have hPu0 : 0 ≤ Pu := (apply_nonneg _ _).trans hu1
    have hwΔ : 0 < w (Δ : realField K) := InfinitePlace.pos_iff.mpr hΔF
    have ht0 : 0 ≤ w (t₀ : realField K) := apply_nonneg _ _
    have hν0 : 0 ≤ w (ν : realField K) := apply_nonneg _ _
    have a1 : w (Δ : realField K) * w (v.1 : realField K) ≤
        (w (t₀ : realField K) + 2 * w (ν : realField K) + 2) * Pu := by
      rw [← map_mul, hrel1F, sub_eq_add_neg]
      refine (place_add_le w _ _).trans ?_
      rw [place_neg, place_neg, map_mul, map_mul, map_mul, place_two]
      nlinarith [mul_le_mul_of_nonneg_left hu1 ht0, mul_le_mul_of_nonneg_left hu2 hν0]
    have a2 : w (Δ : realField K) * w (v.2 : realField K) ≤
        (w (t₀ : realField K) + 2 * w (ν : realField K) + 2) * Pu := by
      rw [← map_mul, hrel2F]
      refine (place_add_le w _ _).trans ?_
      rw [map_mul, map_mul, place_two]
      nlinarith [mul_le_mul_of_nonneg_left hu2 ht0, mul_le_mul_of_nonneg_left hu1 hν0,
        mul_nonneg hν0 hPu0]
    have hgG : gw w ≤ G := by
      have := Finset.single_le_sum (f := gw) (fun w _ => hgw0 w) (Finset.mem_univ w)
      rw [hG]; linarith
    have hb : ∀ q : ℝ, w (Δ : realField K) * q ≤
        (w (t₀ : realField K) + 2 * w (ν : realField K) + 2) * Pu → q ≤ G * Pu := by
      intro q hq
      have h1 : q ≤ gw w * Pu := by
        rw [hgw]
        simp only
        rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hwΔ]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hgG hPu0)
    exact max_le (hb _ a1) (hb _ a2)
  have hlowv : ∀ w : InfinitePlace (realField K), κ⁻¹ * R ≤ placeNorm w (vecF K v) :=
    fun w => (hv.2.2 w).1
  have hlowu : ∀ w : InfinitePlace (realField K), κ⁻¹ * R / G ≤ placeNorm w (vecF K u) := by
    intro w
    rw [div_le_iff₀ hG0, mul_comm _ G]
    exact (hlowv w).trans (hGle w)
  -- (1) the multipliers λ
  set Λ := 𝓔.image lam with hΛ
  have hΛcard : (Λ.card : ℝ) ≤ C₁ * s₁ ^ m := by
    apply hcount₁ s₁ hs₁1
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpe, hmem⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpe).1
    obtain ⟨hxK, hxi, hxb⟩ := hU _ hx
    obtain ⟨hyK, hyi, hyb⟩ := hU _ hy
    constructor
    · rw [← isIntegral_coe_iff]
      apply hint_g₁
      · have e : lam p * (v.1 : realField K) = (coords K ω p.2).1 - (coords K ω p.1).1 :=
          (congrArg Prod.fst (hlamc p hp)).symm
        rw [e]; exact hyi.1.sub hxi.1
      · have e : lam p * (v.2 : realField K) = (coords K ω p.2).2 - (coords K ω p.1).2 :=
          (congrArg Prod.snd (hlamc p hp)).symm
        rw [e]; exact hyi.2.sub hxi.2
    · intro w
      have h1 : placeNorm w (lam p * (vecF K v).1, lam p * (vecF K v).2) ≤ 2 * |M'| * Bn := by
        have : ((lam p * (vecF K v).1, lam p * (vecF K v).2) : realField K × realField K) =
            coords K ω p.2 - coords K ω p.1 := (hlamc p hp).symm
        rw [this]; exact hdiff _ hx _ hy w
      have h2 := place_le_div w (lam p) (vecF K v) (by positivity) h1 (hlowv w)
      refine h2.trans ?_
      have e : 2 * |M'| * Bn / (κ⁻¹ * R) = 2 * |M'| * κ * (Bn / R) := by field_simp
      rw [e, hs₁, hs₁c, add_mul]
      have : 0 ≤ c₀ * (Bn / R) := by positivity
      linarith
  -- (2) the pairs with a given λ
  have hfiber : ∀ l ∈ Λ, ((𝓔.filter fun p => lam p = l).card : ℝ) ≤ C₂ * s₂ ^ m := by
    intro l hl
    set 𝓕 := 𝓔.filter fun p => lam p = l with h𝓕
    have hl0 : l ≠ 0 := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      exact hlam0 p hp
    set τ : ℝ := (l : ℂ).re with hτ
    have hlτ : (l : ℂ) = (τ : ℂ) := realField_coe_eq K l
    have hτ0 : τ ≠ 0 := by
      intro h
      apply hl0
      apply Subtype.ext
      rw [hlτ, h]; simp
    have hsnd : ∀ p ∈ 𝓕, p.2 = p.1 + (τ : ℂ) * vecC K ω v := by
      intro p hp
      obtain ⟨hp𝓔, hpl⟩ := Finset.mem_filter.mp hp
      have := hlamC p hp𝓔
      rw [hpl, hlτ] at this
      linear_combination this
    set X := 𝓕.image Prod.fst with hX
    have hcardX : 𝓕.card = X.card := by
      rw [hX, Finset.card_image_of_injOn]
      intro p hp p' hp' h
      have h1 : p.1 = p'.1 := h
      exact Prod.ext h1 (by rw [hsnd p hp, hsnd p' hp', h1])
    rw [hcardX]
    have hXU : ∀ x ∈ X, x ∈ U ∧ dist z x = dist z (x + (τ : ℂ) * vecC K ω v) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp𝓔, -⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpe, -⟩ := Finset.mem_filter.mp hp𝓔
      obtain ⟨hpo, hd⟩ := Finset.mem_filter.mp hpe
      exact ⟨(Finset.mem_offDiag.mp hpo).1, by rw [← hsnd p hp]; exact hd⟩
    rcases X.eq_empty_or_nonempty with hXe | ⟨x₀, hx₀⟩
    · rw [hXe, Finset.card_empty, Nat.cast_zero]; positivity
    have hmu : ∀ x ∈ X, ∃ μ : realField K, coords K ω x - coords K ω x₀ =
        (μ * (u.1 : realField K), μ * (u.2 : realField K)) := by
      intro x hx
      by_cases hxx : x = x₀
      · exact ⟨0, by rw [hxx, sub_self, zero_mul, zero_mul]; rfl⟩
      · have hline : x - x₀ ∈ lineOf (vecC K ω u) := by
          rw [huC]
          exact mem_lineOf_of_bisectors hτ0 (hXU x hx).2 (hXU x₀ hx₀).2
        obtain ⟨μ, -, hμ, -⟩ := diff_on_line K hconj hωK hω (hU _ (hXU x₀ hx₀).1).1
          (hU _ (hXU x hx).1).1 (Ne.symm hxx) hu0 hline
        exact ⟨μ, hμ⟩
    choose! mu hmu' using hmu
    have hinj : Set.InjOn mu (↑X : Set ℂ) := by
      intro x hx x' hx' h
      have h1 := hmu' x hx
      have h2 := hmu' x' hx'
      rw [h] at h1
      have h3 : coords K ω x = coords K ω x' := by
        have : coords K ω x - coords K ω x₀ = coords K ω x' - coords K ω x₀ := h1.trans h2.symm
        exact sub_left_injective this
      rw [coords_eq hconj hωK hω (hU _ (hXU x hx).1).1,
        coords_eq hconj hωK hω (hU _ (hXU x' hx').1).1, h3]
    rw [← Finset.card_image_of_injOn hinj]
    apply hcount₂ s₂ hs₂1
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxU := (hXU x hx).1
    have hx₀U := (hXU x₀ hx₀).1
    have i1 : IsIntegral ℤ ((mu x * (u.1 : realField K) : realField K) : ℂ) := by
      have e : mu x * (u.1 : realField K) = (coords K ω x).1 - (coords K ω x₀).1 :=
        (congrArg Prod.fst (hmu' x hx)).symm
      rw [e]; exact (hU _ hxU).2.1.1.sub (hU _ hx₀U).2.1.1
    have i2 : IsIntegral ℤ ((mu x * (u.2 : realField K) : realField K) : ℂ) := by
      have e : mu x * (u.2 : realField K) = (coords K ω x).2 - (coords K ω x₀).2 :=
        (congrArg Prod.snd (hmu' x hx)).symm
      rw [e]; exact (hU _ hxU).2.1.2.sub (hU _ hx₀U).2.1.2
    constructor
    · rw [← isIntegral_coe_iff]
      have j1 : IsIntegral ℤ ((mu x * ((Δ * v.1 : 𝓞 (realField K)) : realField K) :
          realField K) : ℂ) :=
        isIntegral_mul_of_mem_span (mu x)
          (by rw [hrel1, Ideal.mem_span_pair]; exact ⟨-t₀, -(2 * ν), by ring⟩) i1 i2
      have j2 : IsIntegral ℤ ((mu x * ((Δ * v.2 : 𝓞 (realField K)) : realField K) :
          realField K) : ℂ) :=
        isIntegral_mul_of_mem_span (mu x)
          (by rw [hrel2, Ideal.mem_span_pair]; exact ⟨2, t₀, by ring⟩) i1 i2
      have e1 : mu x * (Δ : realField K) * (v.1 : realField K) =
          mu x * ((Δ * v.1 : 𝓞 (realField K)) : realField K) := by
        simp only [map_mul]; ring
      have e2 : mu x * (Δ : realField K) * (v.2 : realField K) =
          mu x * ((Δ * v.2 : 𝓞 (realField K)) : realField K) := by
        simp only [map_mul]; ring
      have e3 : mu x * ((Δ * g₁ : 𝓞 (realField K)) : realField K) =
          mu x * (Δ : realField K) * (g₁ : realField K) := by
        simp only [map_mul]; ring
      have k := hint_g₁ (mu x * (Δ : realField K)) (by rw [e1]; exact j1) (by rw [e2]; exact j2)
      rw [e3]; exact k
    · intro w
      have h1 : placeNorm w (mu x * (vecF K u).1, mu x * (vecF K u).2) ≤ 2 * |M'| * Bn := by
        have : ((mu x * (vecF K u).1, mu x * (vecF K u).2) : realField K × realField K) =
            coords K ω x - coords K ω x₀ := (hmu' x hx).symm
        rw [this]; exact hdiff _ hx₀U _ hxU w
      have h2 := place_le_div w (mu x) (vecF K u) (by positivity) h1 (hlowu w)
      refine h2.trans ?_
      have e : 2 * |M'| * Bn / (κ⁻¹ * R / G) = 2 * |M'| * G * κ * (Bn / R) := by field_simp
      rw [e, hs₂, hs₂c, add_mul]
      have : 0 ≤ c₀ * (Bn / R) := by positivity
      linarith
  -- total
  have hd2 : Module.finrank ℚ K = 2 * m := finrank_eq_two_mul K hconj hωK hω
  have hBpow : Bn ^ Module.finrank ℚ K = n := by
    rw [hBn, one_div]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) Module.finrank_pos.ne'
  have htot : (𝓔.card : ℝ) = ∑ l ∈ Λ, ((𝓔.filter fun p => lam p = l).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image lam 𝓔
  have hs₁0 : 0 ≤ s₁ := by linarith
  have hs₂0 : 0 ≤ s₂ := by linarith
  calc (𝓔.card : ℝ) = ∑ l ∈ Λ, ((𝓔.filter fun p => lam p = l).card : ℝ) := htot
    _ ≤ ∑ _l ∈ Λ, C₂ * s₂ ^ m := Finset.sum_le_sum hfiber
    _ = Λ.card * (C₂ * s₂ ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C₁ * s₁ ^ m * (C₂ * s₂ ^ m) := mul_le_mul_of_nonneg_right hΛcard (by positivity)
    _ = C₁ * C₂ * (s₁c * s₂c) ^ m * (Bn / R) ^ (2 * m) := by
        rw [hs₁, hs₂, pow_mul, mul_pow, mul_pow, mul_pow]; ring
    _ = C₁ * C₂ * (s₁c * s₂c) ^ m * n / R ^ Module.finrank ℚ K := by
        rw [← hd2, div_pow, hBpow]; ring

/-! ### Step 4 (c): packing at one place

The paper covers a ball of `ℙ¹(F_ρ)` by `O(t^{-e_ρ})` chordal balls. Here the cells are those
of a square grid of mesh `1 / T` (`T` a positive integer) in an affine chart of `ℙ¹(ℂ)`: the
slope `a₂ / a₁` or `a₁ / a₂` of a vector `a ∈ ℂ²`, recentred at the slope forced by the
admissibility condition `(5.8)` when the height is large. -/

/-- The cell of `τ ∈ ℂ` in the square grid of mesh `1 / s`. -/
def grid (s : ℝ) (τ : ℂ) : ℤ × ℤ := (⌊τ.re * s⌋, ⌊τ.im * s⌋)

theorem grid_mem {s ρ : ℝ} {Tg : ℕ} (hρ : 0 < ρ) (hs : s = Tg / ρ) {τ : ℂ} (hτ : ‖τ‖ ≤ ρ) :
    (grid s τ).1 ∈ Finset.Icc (-(Tg : ℤ)) Tg ∧ (grid s τ).2 ∈ Finset.Icc (-(Tg : ℤ)) Tg := by
  have key : ∀ x : ℝ, |x| ≤ ρ → ⌊x * s⌋ ∈ Finset.Icc (-(Tg : ℤ)) Tg := by
    intro x hx
    have h1 : |x * s| ≤ Tg := by
      rw [hs, abs_mul, abs_div, Nat.abs_cast, abs_of_pos hρ, ← mul_div_assoc,
        div_le_iff₀ hρ, mul_comm]
      exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    obtain ⟨h2, h3⟩ := abs_le.mp h1
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; exact h2
    · have : ((⌊x * s⌋ : ℤ) : ℝ) ≤ ((Tg : ℤ) : ℝ) := (Int.floor_le _).trans (by push_cast; exact h3)
      exact_mod_cast this
  exact ⟨key _ ((Complex.abs_re_le_norm τ).trans hτ), key _ ((Complex.abs_im_le_norm τ).trans hτ)⟩

theorem grid_snd_of_real {s : ℝ} {τ : ℂ} (h : τ.im = 0) : (grid s τ).2 = 0 := by
  simp [grid, h]

theorem norm_sub_le_of_grid_eq {s : ℝ} (hs : 0 < s) {τ τ' : ℂ} (h : grid s τ = grid s τ') :
    ‖τ - τ'‖ ≤ 2 / s := by
  have key : ∀ x y : ℝ, ⌊x * s⌋ = ⌊y * s⌋ → |x - y| ≤ 1 / s := by
    intro x y hxy
    have := (Int.abs_sub_lt_one_of_floor_eq_floor hxy).le
    rw [← sub_mul, abs_mul, abs_of_pos hs] at this
    rw [le_div_iff₀ hs]; exact this
  have h1 := key _ _ (congrArg Prod.fst h)
  have h2 := key _ _ (congrArg Prod.snd h)
  calc ‖τ - τ'‖ ≤ |(τ - τ').re| + |(τ - τ').im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / s + 1 / s := by
        rw [Complex.sub_re, Complex.sub_im]; exact add_le_add h1 h2
    _ = 2 / s := by ring

theorem det_le_of_ratio {a₁ a₂ b₁ b₂ : ℂ} {ρ δ : ℝ} (ha : a₂ ≠ 0) (hb : b₂ ≠ 0)
    (ha' : ‖a₂‖ ≤ ρ) (hb' : ‖b₂‖ ≤ ρ) (h : ‖a₁ / a₂ - b₁ / b₂‖ ≤ δ) :
    ‖a₁ * b₂ - a₂ * b₁‖ ≤ ρ ^ 2 * δ := by
  have e : a₁ * b₂ - a₂ * b₁ = a₂ * b₂ * (a₁ / a₂ - b₁ / b₂) := by field_simp
  rw [e, norm_mul, norm_mul]
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans ha'
  calc _ ≤ ρ * ρ * δ :=
        mul_le_mul (mul_le_mul ha' hb' (norm_nonneg _) hρ) h (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Goel, (5.10): when `|γ|` is large, the condition `|γ · a| ≤ c_L B R` forces the slope of
`a` to be near `-γ₂ / γ₁`. -/
theorem ratio_near {κ cL R B : ℝ} (hκ : 1 ≤ κ) (hcL : 0 < cL) (hR : 0 < R) (hB : 0 < B)
    {γ₁ γ₂ a₁ a₂ : ℂ} (hγ : ‖γ₂‖ ≤ ‖γ₁‖) (hbig : 2 * κ * cL * B < ‖γ₁‖)
    (hlow : κ⁻¹ * R ≤ max ‖a₁‖ ‖a₂‖) (hform : ‖γ₁ * a₁ + γ₂ * a₂‖ ≤ cL * B * R) :
    a₂ ≠ 0 ∧ ‖a₁ / a₂ + γ₂ / γ₁‖ ≤ 2 * κ * cL * B / ‖γ₁‖ := by
  have hκ0 : 0 < κ := by linarith
  have hγ1 : 0 < ‖γ₁‖ := by
    have : 0 ≤ 2 * κ * cL * B := by positivity
    linarith
  have hγ1' : γ₁ ≠ 0 := norm_pos_iff.mp hγ1
  have h2 : R / (2 * κ) ≤ ‖a₂‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have h3 : ‖γ₁‖ * ‖a₁‖ ≤ cL * B * R + ‖γ₁‖ * ‖a₂‖ := by
      have : γ₁ * a₁ = (γ₁ * a₁ + γ₂ * a₂) - γ₂ * a₂ := by ring
      calc ‖γ₁‖ * ‖a₁‖ = ‖γ₁ * a₁‖ := (norm_mul _ _).symm
        _ = ‖(γ₁ * a₁ + γ₂ * a₂) - γ₂ * a₂‖ := by rw [← this]
        _ ≤ ‖γ₁ * a₁ + γ₂ * a₂‖ + ‖γ₂ * a₂‖ := norm_sub_le _ _
        _ ≤ cL * B * R + ‖γ₁‖ * ‖a₂‖ := by
            rw [norm_mul]
            exact add_le_add hform (mul_le_mul_of_nonneg_right hγ (norm_nonneg _))
    have h5 : cL * B * R < ‖γ₁‖ * (R / (2 * κ)) := by
      have : 2 * κ * cL * B * (R / (2 * κ)) = cL * B * R := by field_simp
      rw [← this]; exact mul_lt_mul_of_pos_right hbig (by positivity)
    have h6 : ‖γ₁‖ * ‖a₂‖ < ‖γ₁‖ * (R / (2 * κ)) := mul_lt_mul_of_pos_left hlt hγ1
    have h7 : ‖γ₁‖ * ‖a₁‖ < ‖γ₁‖ * (κ⁻¹ * R) := by
      have : ‖γ₁‖ * (κ⁻¹ * R) = ‖γ₁‖ * (R / (2 * κ)) + ‖γ₁‖ * (R / (2 * κ)) := by
        field_simp; ring
      linarith
    have h4 : ‖a₁‖ < κ⁻¹ * R := lt_of_mul_lt_mul_left h7 hγ1.le
    have h8 : ‖a₂‖ < κ⁻¹ * R := by
      have e : κ⁻¹ * R = R / (2 * κ) + R / (2 * κ) := by field_simp; ring
      have : 0 < R / (2 * κ) := by positivity
      linarith
    exact absurd hlow (not_le.mpr (max_lt h4 h8))
  have ha2 : a₂ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h2
    have : 0 < R / (2 * κ) := by positivity
    linarith
  refine ⟨ha2, ?_⟩
  have e : a₁ / a₂ + γ₂ / γ₁ = (γ₁ * a₁ + γ₂ * a₂) / (γ₁ * a₂) := by field_simp
  have ha2n : 0 < ‖a₂‖ := norm_pos_iff.mpr ha2
  rw [e, norm_div, norm_mul, div_le_div_iff₀ (by positivity) hγ1]
  calc ‖γ₁ * a₁ + γ₂ * a₂‖ * ‖γ₁‖ ≤ cL * B * R * ‖γ₁‖ :=
        mul_le_mul_of_nonneg_right hform hγ1.le
    _ = 2 * κ * cL * B * (‖γ₁‖ * (R / (2 * κ))) := by field_simp
    _ ≤ 2 * κ * cL * B * (‖γ₁‖ * ‖a₂‖) := by gcongr

/-- The conditions on `a = ρ(v_Λ) ∈ ℂ²` at one place: `‖a‖ ≍ R` and (5.8), `|γ · a| ≤ c_L B R`. -/
def Valid (κ cL R B : ℝ) (γ₁ γ₂ : ℂ) (a : ℂ × ℂ) : Prop :=
  κ⁻¹ * R ≤ max ‖a.1‖ ‖a.2‖ ∧ max ‖a.1‖ ‖a.2‖ ≤ 2 * κ * R ∧
    ‖γ₁ * a.1 + γ₂ * a.2‖ ≤ cL * B * R

theorem Valid.swap {κ cL R B : ℝ} {γ₁ γ₂ : ℂ} {a : ℂ × ℂ} (h : Valid κ cL R B γ₁ γ₂ a) :
    Valid κ cL R B γ₂ γ₁ (a.2, a.1) :=
  ⟨by rw [max_comm]; exact h.1, by rw [max_comm]; exact h.2.1, by rw [add_comm]; exact h.2.2⟩

theorem cell_lemma_B {κ cL R B : ℝ} (hκ : 1 ≤ κ) (hcL : 0 < cL) (hR : 0 < R) (hB : 0 < B)
    {γ₁ γ₂ : ℂ} (hγ : ‖γ₂‖ ≤ ‖γ₁‖) (hbig : 2 * κ * cL * B < ‖γ₁‖) {Tg : ℕ} (hT : 0 < Tg) :
    ∃ cell : ℂ × ℂ → Bool × ℤ × ℤ, ∀ a, Valid κ cL R B γ₁ γ₂ a →
      ((cell a).2.1 ∈ Finset.Icc (-(Tg : ℤ)) Tg ∧ (cell a).2.2 ∈ Finset.Icc (-(Tg : ℤ)) Tg) ∧
      (a.1.im = 0 → a.2.im = 0 → γ₁.im = 0 → γ₂.im = 0 → (cell a).2.2 = 0) ∧
      ∀ a', Valid κ cL R B γ₁ γ₂ a' → cell a = cell a' →
        ‖a.1 * a'.2 - a.2 * a'.1‖ ≤ 16 * κ ^ 3 * cL * R ^ 2 / (Tg * (‖γ₁‖ / B)) := by
  have hκ0 : 0 < κ := by linarith
  have hγ1 : 0 < ‖γ₁‖ := by
    have : 0 ≤ 2 * κ * cL * B := by positivity
    linarith
  set r := 2 * κ * cL * B / ‖γ₁‖ with hr
  have hr0 : 0 < r := by positivity
  have hTg : (0 : ℝ) < Tg := by exact_mod_cast hT
  refine ⟨fun a => (true, grid (Tg / r) (a.1 / a.2 + γ₂ / γ₁)), fun a ha => ?_⟩
  obtain ⟨ha2, hnear⟩ := ratio_near hκ hcL hR hB hγ hbig ha.1 ha.2.2
  refine ⟨grid_mem hr0 rfl hnear, ?_, ?_⟩
  · intro h1 h2 h3 h4
    apply grid_snd_of_real
    simp [Complex.div_im, h1, h2, h3, h4]
  · intro a' ha' hcell
    obtain ⟨ha2', -⟩ := ratio_near hκ hcL hR hB hγ hbig ha'.1 ha'.2.2
    have hg : grid (Tg / r) (a.1 / a.2 + γ₂ / γ₁) = grid (Tg / r) (a'.1 / a'.2 + γ₂ / γ₁) :=
      congrArg Prod.snd hcell
    have h1 := norm_sub_le_of_grid_eq (by positivity) hg
    rw [add_sub_add_right_eq_sub] at h1
    have h2 := det_le_of_ratio ha2 ha2' ((le_max_right _ _).trans ha.2.1)
      ((le_max_right _ _).trans ha'.2.1) h1
    refine h2.trans (le_of_eq ?_)
    rw [hr]; field_simp; ring

/-- Step 4 (c) at one place: cells in which two admissible directions have a small
determinant, `|det(a, a')| ≪ R² / (T h)`, `h = max(1, |γ| / B)`; `(2T + 1)^e` cells. -/
theorem cell_lemma (κ cL : ℝ) (hκ : 1 ≤ κ) (hcL : 0 < cL) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (R B : ℝ), 0 < R → 0 < B → ∀ (γ₁ γ₂ : ℂ) (Tg : ℕ), 0 < Tg →
      ∃ cell : ℂ × ℂ → Bool × ℤ × ℤ, ∀ a, Valid κ cL R B γ₁ γ₂ a →
        ((cell a).2.1 ∈ Finset.Icc (-(Tg : ℤ)) Tg ∧ (cell a).2.2 ∈ Finset.Icc (-(Tg : ℤ)) Tg) ∧
        (a.1.im = 0 → a.2.im = 0 → γ₁.im = 0 → γ₂.im = 0 → (cell a).2.2 = 0) ∧
        ∀ a', Valid κ cL R B γ₁ γ₂ a' → cell a = cell a' →
          ‖a.1 * a'.2 - a.2 * a'.1‖ ≤
            c' * R ^ 2 / (Tg * max 1 (max ‖γ₁‖ ‖γ₂‖ / B)) := by
  have hκ0 : 0 < κ := by linarith
  set cbig := 2 * κ * cL + 1 with hcbig
  have hcbig1 : 1 ≤ cbig := by
    have : 0 ≤ 2 * κ * cL := by positivity
    linarith
  refine ⟨8 * κ ^ 2 * cbig + 16 * κ ^ 3 * cL, by positivity, fun R B hR hB γ₁ γ₂ Tg hT => ?_⟩
  have hTg : (0 : ℝ) < Tg := by exact_mod_cast hT
  set c' := 8 * κ ^ 2 * cbig + 16 * κ ^ 3 * cL with hc'
  have hc'1 : 8 * κ ^ 2 * cbig ≤ c' := by
    have : 0 ≤ 16 * κ ^ 3 * cL := by positivity
    linarith
  have hc'2 : 16 * κ ^ 3 * cL ≤ c' := by
    have : 0 ≤ 8 * κ ^ 2 * cbig := by positivity
    linarith
  by_cases hA : max ‖γ₁‖ ‖γ₂‖ ≤ cbig * B
  · have hθ : max 1 (max ‖γ₁‖ ‖γ₂‖ / B) ≤ cbig :=
      max_le hcbig1 (by rw [div_le_iff₀ hB]; exact hA)
    have hθ0 : 0 < max 1 (max ‖γ₁‖ ‖γ₂‖ / B) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hfin : (2 * κ * R) ^ 2 * (2 / (Tg : ℝ)) ≤
        c' * R ^ 2 / (Tg * max 1 (max ‖γ₁‖ ‖γ₂‖ / B)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 * κ * R) ^ 2 * (2 / (Tg : ℝ)) * (Tg * max 1 (max ‖γ₁‖ ‖γ₂‖ / B)) =
          8 * κ ^ 2 * R ^ 2 * max 1 (max ‖γ₁‖ ‖γ₂‖ / B) := by field_simp; ring
      rw [this]
      calc 8 * κ ^ 2 * R ^ 2 * max 1 (max ‖γ₁‖ ‖γ₂‖ / B) ≤ 8 * κ ^ 2 * R ^ 2 * cbig := by gcongr
        _ = 8 * κ ^ 2 * cbig * R ^ 2 := by ring
        _ ≤ c' * R ^ 2 := by gcongr
    have chart : ∀ x y : ℂ, ‖y‖ ≤ ‖x‖ → κ⁻¹ * R ≤ max ‖x‖ ‖y‖ → x ≠ 0 ∧ ‖y / x‖ ≤ 1 := by
      intro x y hxy hlo
      rw [max_eq_left hxy] at hlo
      have hx : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hlo
      exact ⟨norm_pos_iff.mp hx, by rw [norm_div, div_le_one hx]; exact hxy⟩
    refine ⟨fun a => if ‖a.2‖ ≤ ‖a.1‖ then (true, grid Tg (a.2 / a.1))
      else (false, grid Tg (a.1 / a.2)), fun a ha => ?_⟩
    by_cases hc : ‖a.2‖ ≤ ‖a.1‖
    · obtain ⟨hx, hτ⟩ := chart a.1 a.2 hc ha.1
      simp only [if_pos hc]
      refine ⟨grid_mem one_pos (by simp) hτ, ?_, ?_⟩
      · intro h1 h2 _ _
        apply grid_snd_of_real
        simp [Complex.div_im, h1, h2]
      · intro a' ha' hcell
        by_cases hc' : ‖a'.2‖ ≤ ‖a'.1‖
        · simp only [if_pos hc'] at hcell
          obtain ⟨hx', -⟩ := chart a'.1 a'.2 hc' ha'.1
          have h1 := norm_sub_le_of_grid_eq hTg (congrArg Prod.snd hcell)
          have h2 := det_le_of_ratio hx hx' ((le_max_left _ _).trans ha.2.1)
            ((le_max_left _ _).trans ha'.2.1) h1
          rw [norm_sub_rev] at h2
          exact h2.trans hfin
        · simp only [if_neg hc'] at hcell
          exact absurd (congrArg Prod.fst hcell) (by simp)
    · have hc2 : ‖a.1‖ ≤ ‖a.2‖ := (not_le.mp hc).le
      obtain ⟨hx, hτ⟩ := chart a.2 a.1 hc2 (by rw [max_comm]; exact ha.1)
      simp only [if_neg hc]
      refine ⟨grid_mem one_pos (by simp) hτ, ?_, ?_⟩
      · intro h1 h2 _ _
        apply grid_snd_of_real
        simp [Complex.div_im, h1, h2]
      · intro a' ha' hcell
        by_cases hc' : ‖a'.2‖ ≤ ‖a'.1‖
        · simp only [if_pos hc'] at hcell
          exact absurd (congrArg Prod.fst hcell) (by simp)
        · simp only [if_neg hc'] at hcell
          have hc2' : ‖a'.1‖ ≤ ‖a'.2‖ := (not_le.mp hc').le
          obtain ⟨hx', -⟩ := chart a'.2 a'.1 hc2' (by rw [max_comm]; exact ha'.1)
          have h1 := norm_sub_le_of_grid_eq hTg (congrArg Prod.snd hcell)
          have h2 := det_le_of_ratio hx hx' ((le_max_right _ _).trans ha.2.1)
            ((le_max_right _ _).trans ha'.2.1) h1
          exact h2.trans hfin
  · rw [not_le] at hA
    have hθeq : max 1 (max ‖γ₁‖ ‖γ₂‖ / B) = max ‖γ₁‖ ‖γ₂‖ / B := by
      apply max_eq_right
      rw [le_div_iff₀ hB]
      nlinarith
    rw [hθeq]
    by_cases hγ : ‖γ₂‖ ≤ ‖γ₁‖
    · have hmax : max ‖γ₁‖ ‖γ₂‖ = ‖γ₁‖ := max_eq_left hγ
      rw [hmax] at hA ⊢
      have hbig : 2 * κ * cL * B < ‖γ₁‖ := by
        rw [hcbig] at hA; nlinarith
      obtain ⟨cell, hcell⟩ := cell_lemma_B hκ hcL hR hB hγ hbig hT
      refine ⟨cell, fun a ha => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hcell a ha
      refine ⟨h1, h2, fun a' ha' he => (h3 a' ha' he).trans ?_⟩
      have hpos : 0 < ‖γ₁‖ := by
        have : 0 ≤ 2 * κ * cL * B := by positivity
        linarith
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr
    · have hγ' : ‖γ₁‖ ≤ ‖γ₂‖ := (not_le.mp hγ).le
      have hmax : max ‖γ₁‖ ‖γ₂‖ = ‖γ₂‖ := max_eq_right hγ'
      rw [hmax] at hA ⊢
      have hbig : 2 * κ * cL * B < ‖γ₂‖ := by
        rw [hcbig] at hA; nlinarith
      obtain ⟨cell, hcell⟩ := cell_lemma_B hκ hcL hR hB hγ' hbig hT
      refine ⟨fun a => cell (a.2, a.1), fun a ha => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hcell (a.2, a.1) ha.swap
      refine ⟨h1, fun i1 i2 i3 i4 => h2 i2 i1 i4 i3, fun a' ha' he => ?_⟩
      have h4 := h3 (a'.2, a'.1) ha'.swap he
      rw [norm_sub_rev] at h4
      have hpos : 0 < ‖γ₂‖ := by
        have : 0 ≤ 2 * κ * cL * B := by positivity
        linarith
      refine h4.trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr

/-! ### Step 4: admissible lines, (5.8) and (5.9) -/

/-- The polar form of the relative norm in the coordinates `φ`, doubled:
`2 β(s, v) = s v̄ + s̄ v ∈ F` (Goel, Section 5.1; `2G` is the integral matrix). -/
def lformF (t₀ ν : 𝓞 (realField K)) (s : realField K × realField K)
    (v : 𝓞 (realField K) × 𝓞 (realField K)) : realField K :=
  2 * s.1 * (v.1 : realField K) + (t₀ : realField K) * (s.1 * (v.2 : realField K) +
    s.2 * (v.1 : realField K)) + 2 * (ν : realField K) * s.2 * (v.2 : realField K)

omit [FiniteDimensional ℚ K] in
theorem conj_realField (a : realField K) : conj (a : ℂ) = a :=
  Complex.conj_eq_iff_im.mpr a.2.2

omit [FiniteDimensional ℚ K] in
theorem lformF_coe {ω : ℂ} {t₀ ν : 𝓞 (realField K)}
    (ht₀ : ((t₀ : realField K) : ℂ) = ω + conj ω) (hν : ((ν : realField K) : ℂ) = ω * conj ω)
    (s : realField K × realField K) (v : 𝓞 (realField K) × 𝓞 (realField K)) :
    ((lformF K t₀ ν s v : realField K) : ℂ) =
      ((s.1 : ℂ) + (s.2 : ℂ) * ω) * conj (vecC K ω v) +
        conj ((s.1 : ℂ) + (s.2 : ℂ) * ω) * vecC K ω v := by
  have h2 : (((2 : realField K)) : ℂ) = 2 := rfl
  simp only [lformF, vecC, map_add, map_mul, conj_realField, IntermediateField.coe_mul,
    IntermediateField.coe_add, h2, ht₀, hν]
  ring

theorem two_re_eq (q V : ℂ) : q * conj V + conj q * V = ((2 * (q * conj V).re : ℝ) : ℂ) := by
  rw [← Complex.add_conj]; simp

theorem bisector_sum {z x y V : ℂ} {t : ℝ} (ht : t ≠ 0) (hy : y - x = t * V)
    (hd : dist z x = dist z y) :
    2 * (2 * (z * conj V).re) = 2 * ((x + y) * conj V).re := by
  have hy' : y = x + t * V := by linear_combination hy
  rw [hy'] at hd
  have e := bisector_real hd
  have e1 : ((z - x) * conj V).re = (z * conj V).re - (x * conj V).re := by simp [sub_mul]
  have e2 : ((x + (x + t * V)) * conj V).re = 2 * (x * conj V).re + t * Complex.normSq V := by
    have : (x + (x + t * V)) * conj V = 2 * (x * conj V) + t * (V * conj V) := by ring
    rw [this, Complex.mul_conj]
    simp
  rw [hy', e2]
  rw [e1] at e
  have h3 : t * (2 * ((z * conj V).re - (x * conj V).re)) = t * (t * Complex.normSq V) := by
    linarith
  have := mul_left_cancel₀ ht h3
  linarith

omit [FiniteDimensional ℚ K] in
/-- Goel, (5.6), second form, `2 β(z, v) = β(x + y, v)`, in the coordinates `φ`. -/
theorem admissible_lform (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hω : ω.im ≠ 0)
    {t₀ ν : 𝓞 (realField K)}
    (ht₀ : ((t₀ : realField K) : ℂ) = ω + conj ω) (hν : ((ν : realField K) : ℂ) = ω * conj ω)
    {z x y : ℂ} (hz : z ∈ K) (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (hd : dist z x = dist z y) {v : 𝓞 (realField K) × 𝓞 (realField K)} (hv : v ≠ 0)
    (hline : y - x ∈ lineOf (vecC K ω v)) :
    2 * lformF K t₀ ν (coords K ω z) v = lformF K t₀ ν (coords K ω x + coords K ω y) v := by
  obtain ⟨t, ht⟩ := exists_real_of_mem_lineOf (vecC_ne_zero K hω hv) hline
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    exact hxy (sub_eq_zero.mp ht).symm
  have key := bisector_sum ht0 ht hd
  apply Subtype.ext
  have h2 : (((2 : realField K)) : ℂ) = 2 := rfl
  rw [IntermediateField.coe_mul, h2, lformF_coe K ht₀ hν, lformF_coe K ht₀ hν,
    ← coords_eq hconj hωK hω hz]
  have exy : (((coords K ω x + coords K ω y).1 : realField K) : ℂ) +
      (((coords K ω x + coords K ω y).2 : realField K) : ℂ) * ω = x + y := by
    simp only [Prod.fst_add, Prod.snd_add, IntermediateField.coe_add]
    linear_combination -(coords_eq hconj hωK hω hx) - (coords_eq hconj hωK hω hy)
  rw [exy, two_re_eq, two_re_eq]
  exact_mod_cast key

/-- `Q(z) ≤ |N a|` for a nonzero `a ∈ 𝔡(z)`. -/
theorem denom_le_of_mem {ω z : ℂ} {a : 𝓞 (realField K)} (ha : a ∈ denomIdeal K ω z)
    (ha0 : a ≠ 0) :
    (denom K ω z : ℝ) ≤ ∏ w : InfinitePlace (realField K), w (a : realField K) ^ w.mult := by
  have hle : Ideal.span {a} ≤ denomIdeal K ω z := (Ideal.span_singleton_le_iff_mem _).mpr ha
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hn : (Algebra.norm ℤ) a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha0
  have h1 : denom K ω z ≤ ((Algebra.norm ℤ) a).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  have h2 : ((denom K ω z : ℕ) : ℝ) ≤ (((Algebra.norm ℤ) a).natAbs : ℝ) := by exact_mod_cast h1
  refine h2.trans (le_of_eq ?_)
  rw [Nat.cast_natAbs]
  push_cast
  rfl

omit [FiniteDimensional ℚ K] in
/-- `Δ = t₀² - 4ν = (ω - ω̄)² ≠ 0` (`-4 det G` in Goel's notation). -/
theorem disc_ne_zero {ω : ℂ} (hω : ω.im ≠ 0) {t₀ ν : 𝓞 (realField K)}
    (ht₀ : ((t₀ : realField K) : ℂ) = ω + conj ω) (hν : ((ν : realField K) : ℂ) = ω * conj ω) :
    t₀ ^ 2 - 4 * ν ≠ 0 := by
  have hδ0 : ω - conj ω ≠ 0 := by
    rw [Complex.sub_conj]; simp [hω]
  intro h
  have h4 : (((algebraMap (𝓞 (realField K)) (realField K)) 4 : realField K) : ℂ) = 4 := by
    rw [map_ofNat]; rfl
  have hΔC : (((t₀ ^ 2 - 4 * ν : 𝓞 (realField K)) : realField K) : ℂ) = (ω - conj ω) ^ 2 := by
    simp [h4, ht₀, hν]; ring
  rw [h] at hΔC
  simp at hΔC
  exact hδ0 ((pow_eq_zero_iff two_ne_zero).mp hΔC.symm)

theorem place_four {F : Type*} [Field F] (w : InfinitePlace F) : w (4 : F) = 4 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; simp

theorem placeNorm_add_le {F : Type*} [Field F] (w : InfinitePlace F) (a b : F × F) :
    placeNorm w (a + b) ≤ placeNorm w a + placeNorm w b := by
  unfold placeNorm
  apply max_le
  · exact (place_add_le w _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (place_add_le w _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem embedding_im_eq_zero {F : Type*} [Field F] {w : InfinitePlace F} (hw : w.IsReal)
    (x : F) : (w.embedding x).im = 0 := by
  have h1 : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.mp hw
  have h2 := ComplexEmbedding.isReal_iff.mp h1
  have h3 : conj (w.embedding x) = w.embedding x := by
    conv_rhs => rw [← h2]
    rfl
  exact Complex.conj_eq_iff_im.mp h3

/-- The number of cells at one place. -/
theorem card_box_le {F : Type*} [Field F] (w : InfinitePlace F) [Decidable w.IsReal]
    {Tg : ℕ} (hT : 0 < Tg) :
    (((Finset.univ : Finset Bool) ×ˢ (Finset.Icc (-(Tg : ℤ)) Tg ×ˢ
      (if w.IsReal then ({0} : Finset ℤ) else Finset.Icc (-(Tg : ℤ)) Tg))).card : ℝ) ≤
      (6 * (Tg : ℝ)) ^ w.mult := by
  have hIcc : (Finset.Icc (-(Tg : ℤ)) Tg).card = 2 * Tg + 1 := by
    simp [Int.card_Icc]; omega
  rw [Finset.card_product, Finset.card_product, hIcc]
  unfold InfinitePlace.mult
  by_cases hw : w.IsReal
  · simp only [if_pos hw, Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
    have : 2 * ((2 * Tg + 1) * 1) ≤ 6 * Tg := by omega
    rw [pow_one]
    exact_mod_cast this
  · simp only [if_neg hw, hIcc, Finset.card_univ, Fintype.card_bool]
    have h3 : 2 * Tg + 1 ≤ 3 * Tg := by omega
    have : 2 * ((2 * Tg + 1) * (2 * Tg + 1)) ≤ (6 * Tg) ^ 2 := by nlinarith
    exact_mod_cast this

set_option maxHeartbeats 1600000 in
-- one long proof (Steps 4(a)-(c) in sequence); the default budget is per declaration
/-- Goel, Theorem 5.2, Step 4, (5.11): the admissible lines with `R ≤ R_Λ < 2R` number
`≪ 1 + R^{2m} / (H(z) Q(z))`. -/
theorem lines_at_scale_le (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω)
    (hω : ω.im ≠ 0) (κ : ℝ) (hκ : 1 ≤ κ) (N₀ : ℕ) (M' : ℝ) :
    ∃ A₄ : ℝ, 0 ≤ A₄ ∧ ∀ (n : ℕ) (U : Finset ℂ) (z : ℂ) (R : ℝ)
      (𝒱 : Finset (𝓞 (realField K) × 𝓞 (realField K))),
      0 < n → CoreIn K ω M' n U → z ∈ K → 1 ≤ R →
      (∀ v ∈ 𝒱, Normalized K κ N₀ v ∧ R ≤ sizeR (realField K) (vecF K v) ∧
        sizeR (realField K) (vecF K v) < 2 * R ∧
        ∃ p ∈ eqPairs U z, p.2 - p.1 ∈ lineOf (vecC K ω v)) →
      (∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → vecC K ω v' ∉ lineOf (vecC K ω v)) →
      (𝒱.card : ℝ) ≤ A₄ * (1 + R ^ Module.finrank ℚ K / weight K ω n z) := by
  classical
  obtain ⟨t₀, ν, ht₀, hν⟩ := exists_trace_norm K hconj hωK hωi
  set Δ : 𝓞 (realField K) := t₀ ^ 2 - 4 * ν with hΔ
  have hΔ0 : Δ ≠ 0 := disc_ne_zero K hω ht₀ hν
  have h4ΔF : ((4 * Δ : 𝓞 (realField K)) : realField K) ≠ 0 := by simpa using hΔ0
  have h4Δ0 : (4 * Δ : 𝓞 (realField K)) ≠ 0 := fun h => h4ΔF (by rw [h]; rfl)
  have hκ0 : 0 < κ := by linarith
  set S₀ : ℝ := ∑ w : InfinitePlace (realField K),
    (w (t₀ : realField K) + w (ν : realField K)) with hS₀
  have hS₀0 : 0 ≤ S₀ := Finset.sum_nonneg fun w _ => by positivity
  set cL : ℝ := 8 * |M'| * κ * (1 + S₀) + 1 with hcL
  have hcL0 : 0 < cL := by positivity
  obtain ⟨c', hc', hcell⟩ := cell_lemma κ cL hκ hcL0
  set gz : InfinitePlace (realField K) → ℝ := fun w =>
    (w ((4 * Δ : 𝓞 (realField K)) : realField K))⁻¹ *
      (4 * w (ν : realField K) + 2 * w (t₀ : realField K) + 4) with hgz
  have hgz0 : ∀ w, 0 ≤ gz w := fun w => by rw [hgz]; positivity
  set cG : ℝ := 1 + ∑ w : InfinitePlace (realField K), gz w with hcG
  have hcG1 : 1 ≤ cG := by
    have : 0 ≤ ∑ w : InfinitePlace (realField K), gz w := Finset.sum_nonneg fun w _ => hgz0 w
    linarith
  set cΔ : ℝ := ∏ w : InfinitePlace (realField K),
    w ((4 * Δ : 𝓞 (realField K)) : realField K) ^ w.mult with hcΔ
  have hcΔ0 : 0 ≤ cΔ := Finset.prod_nonneg fun w _ => by positivity
  set m := Module.finrank ℚ (realField K) with hm
  have hm0 : m ≠ 0 := (Module.finrank_pos (R := ℚ) (M := realField K)).ne'
  set c₁ : ℝ := cΔ * (c' * cG) ^ m with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨12 ^ m * max 1 c₁, by positivity, fun n U z R 𝒱 hn hU hz hR h𝒱 hsep => ?_⟩
  have hR0 : 0 < R := by linarith
  set Bn := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) with hBn
  have hBn0 : 0 < Bn := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set zc := coords K ω z with hzc
  set γ₁ : realField K := 4 * zc.1 + 2 * (t₀ : realField K) * zc.2 with hγ₁
  set γ₂ : realField K := 2 * (t₀ : realField K) * zc.1 + 4 * (ν : realField K) * zc.2 with hγ₂
  set Lf : 𝓞 (realField K) × 𝓞 (realField K) → realField K := fun v =>
    γ₁ * (v.1 : realField K) + γ₂ * (v.2 : realField K) with hLf
  have hLf2 : ∀ v, Lf v = 2 * lformF K t₀ ν zc v := by
    intro v; simp only [hLf, lformF, hγ₁, hγ₂]; ring
  have h2C : (((2 : realField K)) : ℂ) = 2 := rfl
  -- (5.8)
  have hadm : ∀ v ∈ 𝒱, IsIntegral ℤ ((Lf v : realField K) : ℂ) ∧
      ∀ w : InfinitePlace (realField K), w (Lf v) ≤ cL * Bn * R := by
    intro v hv
    obtain ⟨hvN, hRlo, hRhi, p, hp, hline⟩ := h𝒱 v hv
    obtain ⟨hpo, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hpo
    obtain ⟨hxK, hxi, hxb⟩ := hU _ hx
    obtain ⟨hyK, hyi, hyb⟩ := hU _ hy
    have e := admissible_lform K hconj hωK hω ht₀ hν hz hxK hyK hne hd hvN.1 hline
    rw [hLf2, e]
    set s := coords K ω p.1 + coords K ω p.2 with hs
    constructor
    · have hs1 : IsIntegral ℤ ((s.1 : realField K) : ℂ) := by
        rw [hs, Prod.fst_add, IntermediateField.coe_add]; exact hxi.1.add hyi.1
      have hs2 : IsIntegral ℤ ((s.2 : realField K) : ℂ) := by
        rw [hs, Prod.snd_add, IntermediateField.coe_add]; exact hxi.2.add hyi.2
      have h2 : IsIntegral ℤ (2 : ℂ) := by
        have := (isIntegral_natCast 2 : IsIntegral ℤ ((2 : ℕ) : ℂ))
        simpa using this
      simp only [lformF, IntermediateField.coe_add, IntermediateField.coe_mul, h2C]
      exact (((h2.mul hs1).mul (ringOfIntegers_isIntegral v.1)).add
        ((ringOfIntegers_isIntegral t₀).mul ((hs1.mul (ringOfIntegers_isIntegral v.2)).add
          (hs2.mul (ringOfIntegers_isIntegral v.1))))).add
        (((h2.mul (ringOfIntegers_isIntegral ν)).mul hs2).mul (ringOfIntegers_isIntegral v.2))
    · intro w
      set Ps := placeNorm w s with hPs
      set Pv := placeNorm w (vecF K v) with hPv
      have hPs' : Ps ≤ 2 * |M'| * Bn := by
        refine (placeNorm_add_le w _ _).trans ?_
        have h1 := hxb w
        have h2 := hyb w
        have hM : M' * Bn ≤ |M'| * Bn := mul_le_mul_of_nonneg_right (le_abs_self _) hBn0.le
        linarith
      have hPv' : Pv ≤ 2 * κ * R := by
        refine ((hvN.2.2 w).2).trans ?_
        nlinarith
      have a1 : w s.1 ≤ Ps := le_max_left _ _
      have a2 : w s.2 ≤ Ps := le_max_right _ _
      have b1 : w (v.1 : realField K) ≤ Pv := le_max_left _ _
      have b2 : w (v.2 : realField K) ≤ Pv := le_max_right _ _
      have n1 : 0 ≤ w s.1 := apply_nonneg _ _
      have n2 : 0 ≤ w s.2 := apply_nonneg _ _
      have n3 : 0 ≤ w (v.1 : realField K) := apply_nonneg _ _
      have n4 : 0 ≤ w (v.2 : realField K) := apply_nonneg _ _
      have nT : 0 ≤ w (t₀ : realField K) := apply_nonneg _ _
      have nN : 0 ≤ w (ν : realField K) := apply_nonneg _ _
      have hPs0 : 0 ≤ Ps := n1.trans a1
      have hPv0 : 0 ≤ Pv := n3.trans b1
      have p11 : w s.1 * w (v.1 : realField K) ≤ Ps * Pv := mul_le_mul a1 b1 n3 hPs0
      have p12 : w s.1 * w (v.2 : realField K) ≤ Ps * Pv := mul_le_mul a1 b2 n4 hPs0
      have p21 : w s.2 * w (v.1 : realField K) ≤ Ps * Pv := mul_le_mul a2 b1 n3 hPs0
      have p22 : w s.2 * w (v.2 : realField K) ≤ Ps * Pv := mul_le_mul a2 b2 n4 hPs0
      have hform : w (lformF K t₀ ν s v) ≤
          (2 + 2 * w (t₀ : realField K) + 2 * w (ν : realField K)) * (Ps * Pv) := by
        unfold lformF
        refine (place_add_le w _ _).trans ?_
        refine (add_le_add (place_add_le w _ _) le_rfl).trans ?_
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, place_two]
        have h3 := place_add_le w (s.1 * (v.2 : realField K)) (s.2 * (v.1 : realField K))
        rw [map_mul, map_mul] at h3
        have h4 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add p12 p21)) nT
        have h5 := mul_le_mul_of_nonneg_left p22 nN
        nlinarith
      have hTN : w (t₀ : realField K) + w (ν : realField K) ≤ S₀ :=
        Finset.single_le_sum (f := fun w : InfinitePlace (realField K) =>
          w (t₀ : realField K) + w (ν : realField K)) (fun w _ => by positivity)
          (Finset.mem_univ w)
      have hPP : Ps * Pv ≤ (2 * |M'| * Bn) * (2 * κ * R) :=
        mul_le_mul hPs' hPv' hPv0 (by positivity)
      calc w (lformF K t₀ ν s v)
          ≤ (2 + 2 * w (t₀ : realField K) + 2 * w (ν : realField K)) * (Ps * Pv) := hform
        _ ≤ (2 + 2 * S₀) * ((2 * |M'| * Bn) * (2 * κ * R)) :=
            mul_le_mul (by linarith) hPP (by positivity) (by positivity)
        _ = 8 * |M'| * κ * (1 + S₀) * Bn * R := by ring
        _ ≤ cL * Bn * R := by
            rw [hcL]
            have : 0 ≤ Bn * R := by positivity
            nlinarith
  -- (5.9)
  have hQ : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → (denom K ω z : ℝ) ≤
      cΔ * ∏ w : InfinitePlace (realField K),
        w ((v.1 * v'.2 - v.2 * v'.1 : 𝓞 (realField K)) : realField K) ^ w.mult := by
    intro v hv v' hv' hne
    set D : 𝓞 (realField K) := v.1 * v'.2 - v.2 * v'.1 with hD
    have hD0 : D ≠ 0 := by
      intro h
      apply hsep v hv v' hv' hne
      have hDc : ((v.1 : realField K) : ℂ) * ((v'.2 : realField K) : ℂ) -
          ((v.2 : realField K) : ℂ) * ((v'.1 : realField K) : ℂ) = 0 := by
        have := congrArg (fun t : 𝓞 (realField K) => (((t : realField K)) : ℂ)) h
        simpa [hD] using this
      have ha := realField_coe_eq K (v.1 : realField K)
      have hb := realField_coe_eq K (v.2 : realField K)
      have ha' := realField_coe_eq K (v'.1 : realField K)
      have hb' := realField_coe_eq K (v'.2 : realField K)
      rw [ha, hb, ha', hb'] at hDc
      have hreal : ((v.1 : realField K) : ℂ).re * ((v'.2 : realField K) : ℂ).re -
          ((v.2 : realField K) : ℂ).re * ((v'.1 : realField K) : ℂ).re = 0 := by
        exact_mod_cast hDc
      simp only [lineOf, Set.mem_ofPred_eq, vecC]
      rw [ha, hb, ha', hb']
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      linear_combination ω.im * hreal
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : 𝓞 (realField K), (ℓ : realField K) = Lf v :=
      ⟨⟨_, (isIntegral_coe_iff _).1 (hadm v hv).1⟩, rfl⟩
    obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : 𝓞 (realField K), (ℓ' : realField K) = Lf v' :=
      ⟨⟨_, (isIntegral_coe_iff _).1 (hadm v' hv').1⟩, rfl⟩
    have e1 : ((4 * Δ * D : 𝓞 (realField K)) : realField K) * zc.1 =
        ((-(4 * ν * (ℓ * v'.2 - ℓ' * v.2)) + 2 * t₀ * (ℓ' * v.1 - ℓ * v'.1) :
          𝓞 (realField K)) : realField K) := by
      simp only [map_add, map_neg, map_mul, map_sub, map_pow, map_ofNat, hℓ, hℓ', hD, hΔ, hLf,
        hγ₁, hγ₂]
      ring
    have e2 : ((4 * Δ * D : 𝓞 (realField K)) : realField K) * zc.2 =
        ((2 * t₀ * (ℓ * v'.2 - ℓ' * v.2) - 4 * (ℓ' * v.1 - ℓ * v'.1) :
          𝓞 (realField K)) : realField K) := by
      simp only [map_add, map_neg, map_mul, map_sub, map_pow, map_ofNat, hℓ, hℓ', hD, hΔ, hLf,
        hγ₁, hγ₂]
      ring
    have hmem : 4 * Δ * D ∈ denomIdeal K ω z := by
      refine ⟨?_, ?_⟩
      · have := ringOfIntegers_isIntegral (-(4 * ν * (ℓ * v'.2 - ℓ' * v.2)) +
          2 * t₀ * (ℓ' * v.1 - ℓ * v'.1) : 𝓞 (realField K))
        rw [← e1, IntermediateField.coe_mul] at this
        exact this
      · have := ringOfIntegers_isIntegral (2 * t₀ * (ℓ * v'.2 - ℓ' * v.2) -
          4 * (ℓ' * v.1 - ℓ * v'.1) : 𝓞 (realField K))
        rw [← e2, IntermediateField.coe_mul] at this
        exact this
    have h1 := denom_le_of_mem K hmem (mul_ne_zero h4Δ0 hD0)
    refine h1.trans (le_of_eq ?_)
    rw [hcΔ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← mul_pow, ← map_mul]
    congr 2
  -- the height against `γ`
  have hθ : ∀ w : InfinitePlace (realField K),
      max 1 (placeNorm w zc / Bn) ≤ cG * max 1 (max ‖w.embedding γ₁‖ ‖w.embedding γ₂‖ / Bn) := by
    intro w
    rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
    set Γ := max (w γ₁) (w γ₂) with hΓ
    have g1 : w γ₁ ≤ Γ := le_max_left _ _
    have g2 : w γ₂ ≤ Γ := le_max_right _ _
    have hΓ0 : 0 ≤ Γ := (apply_nonneg _ _).trans g1
    have nT : 0 ≤ w (t₀ : realField K) := apply_nonneg _ _
    have nN : 0 ≤ w (ν : realField K) := apply_nonneg _ _
    have hw4 : 0 < w ((4 * Δ : 𝓞 (realField K)) : realField K) := InfinitePlace.pos_iff.mpr h4ΔF
    have i1 : ((4 * Δ : 𝓞 (realField K)) : realField K) * zc.1 =
        -(4 * (ν : realField K) * γ₁) + 2 * (t₀ : realField K) * γ₂ := by
      simp only [map_mul, map_sub, map_pow, map_ofNat, hΔ, hγ₁, hγ₂]; ring
    have i2 : ((4 * Δ : 𝓞 (realField K)) : realField K) * zc.2 =
        2 * (t₀ : realField K) * γ₁ + -(4 * γ₂) := by
      simp only [map_mul, map_sub, map_pow, map_ofNat, hΔ, hγ₁, hγ₂]; ring
    have b1 : w ((4 * Δ : 𝓞 (realField K)) : realField K) * w zc.1 ≤
        (4 * w (ν : realField K) + 2 * w (t₀ : realField K) + 4) * Γ := by
      rw [← map_mul, i1]
      refine (place_add_le w _ _).trans ?_
      rw [place_neg, map_mul, map_mul, map_mul, map_mul, place_four, place_two]
      have q1 := mul_le_mul_of_nonneg_left g1 nN
      have q2 := mul_le_mul_of_nonneg_left g2 nT
      linarith
    have b2 : w ((4 * Δ : 𝓞 (realField K)) : realField K) * w zc.2 ≤
        (4 * w (ν : realField K) + 2 * w (t₀ : realField K) + 4) * Γ := by
      rw [← map_mul, i2]
      refine (place_add_le w _ _).trans ?_
      rw [place_neg, map_mul, map_mul, map_mul, place_four, place_two]
      have q1 := mul_le_mul_of_nonneg_left g1 nT
      have q2 := mul_nonneg nN hΓ0
      linarith
    have hgG : gz w ≤ cG := by
      have := Finset.single_le_sum (f := gz) (fun w _ => hgz0 w) (Finset.mem_univ w)
      rw [hcG]; linarith
    have hb : ∀ q : ℝ, w ((4 * Δ : 𝓞 (realField K)) : realField K) * q ≤
        (4 * w (ν : realField K) + 2 * w (t₀ : realField K) + 4) * Γ → q ≤ cG * Γ := by
      intro q hq
      have h1 : q ≤ gz w * Γ := by
        have hgzw : gz w = (w ((4 * Δ : 𝓞 (realField K)) : realField K))⁻¹ *
            (4 * w (ν : realField K) + 2 * w (t₀ : realField K) + 4) := rfl
        rw [hgzw, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hw4]
        calc q * w ((4 * Δ : 𝓞 (realField K)) : realField K) = _ * q := mul_comm _ _
          _ ≤ _ := hq
      exact h1.trans (mul_le_mul_of_nonneg_right hgG hΓ0)
    have hpn : placeNorm w zc ≤ cG * Γ := max_le (hb _ b1) (hb _ b2)
    have hmax1 : (1 : ℝ) ≤ max 1 (Γ / Bn) := le_max_left _ _
    apply max_le
    · calc (1 : ℝ) ≤ cG * 1 := by linarith
        _ ≤ cG * max 1 (Γ / Bn) := mul_le_mul_of_nonneg_left hmax1 (by linarith)
    · calc placeNorm w zc / Bn ≤ cG * Γ / Bn := div_le_div_of_nonneg_right hpn hBn0.le
        _ = cG * (Γ / Bn) := by ring
        _ ≤ cG * max 1 (Γ / Bn) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  -- the number of subdivisions
  set W := weight K ω n z with hWdef
  have hQ1 : (1 : ℝ) ≤ denom K ω z := by exact_mod_cast denom_pos K ω z
  have hH1 := one_le_height K ω n z
  have hW : 0 < W := by
    rw [hWdef, weight]; positivity
  set x₀ : ℝ := c₁ * R ^ (2 * m) / W with hx₀
  have hx₀0 : 0 ≤ x₀ := by positivity
  set y := x₀ ^ ((m : ℝ)⁻¹) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx₀0 _
  have hym : y ^ m = x₀ := Real.rpow_inv_natCast_pow hx₀0 hm0
  set Tg : ℕ := ⌊y⌋₊ + 1 with hTg
  have hTgpos : 0 < Tg := Nat.succ_pos _
  have hTgy : y < Tg := by
    rw [hTg]; push_cast; exact Nat.lt_floor_add_one _
  have hTgpow : x₀ < (Tg : ℝ) ^ m := by
    rw [← hym]; exact pow_lt_pow_left₀ hTgy hy0 hm0
  have hcells : ∀ w : InfinitePlace (realField K), ∃ cell : ℂ × ℂ → Bool × ℤ × ℤ,
      ∀ a, Valid κ cL R Bn (w.embedding γ₁) (w.embedding γ₂) a →
        ((cell a).2.1 ∈ Finset.Icc (-(Tg : ℤ)) Tg ∧ (cell a).2.2 ∈ Finset.Icc (-(Tg : ℤ)) Tg) ∧
        (a.1.im = 0 → a.2.im = 0 → (w.embedding γ₁).im = 0 → (w.embedding γ₂).im = 0 →
          (cell a).2.2 = 0) ∧
        ∀ a', Valid κ cL R Bn (w.embedding γ₁) (w.embedding γ₂) a' → cell a = cell a' →
          ‖a.1 * a'.2 - a.2 * a'.1‖ ≤ c' * R ^ 2 /
            (Tg * max 1 (max ‖w.embedding γ₁‖ ‖w.embedding γ₂‖ / Bn)) :=
    fun w => hcell R Bn hR0 hBn0 _ _ Tg hTgpos
  choose cell hcellspec using hcells
  set av : InfinitePlace (realField K) → 𝓞 (realField K) × 𝓞 (realField K) → ℂ × ℂ :=
    fun w v => (w.embedding (v.1 : realField K), w.embedding (v.2 : realField K)) with hav
  have hvalid : ∀ v ∈ 𝒱, ∀ w : InfinitePlace (realField K),
      Valid κ cL R Bn (w.embedding γ₁) (w.embedding γ₂) (av w v) := by
    intro v hv w
    obtain ⟨hvN, hRlo, hRhi, -⟩ := h𝒱 v hv
    have hmax : max ‖w.embedding (v.1 : realField K)‖ ‖w.embedding (v.2 : realField K)‖ =
        placeNorm w (vecF K v) := by
      rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]; rfl
    refine ⟨?_, ?_, ?_⟩
    · change κ⁻¹ * R ≤ max ‖w.embedding (v.1 : realField K)‖ ‖w.embedding (v.2 : realField K)‖
      rw [hmax]
      exact (mul_le_mul_of_nonneg_left hRlo (by positivity)).trans (hvN.2.2 w).1
    · change max ‖w.embedding (v.1 : realField K)‖ ‖w.embedding (v.2 : realField K)‖ ≤ _
      rw [hmax]
      refine ((hvN.2.2 w).2).trans ?_
      nlinarith
    · change ‖w.embedding γ₁ * w.embedding (v.1 : realField K) +
        w.embedding γ₂ * w.embedding (v.2 : realField K)‖ ≤ _
      rw [← map_mul, ← map_mul, ← map_add, InfinitePlace.norm_embedding_eq]
      exact (hadm v hv).2 w
  set box : InfinitePlace (realField K) → Finset (Bool × ℤ × ℤ) := fun w =>
    (Finset.univ : Finset Bool) ×ˢ (Finset.Icc (-(Tg : ℤ)) Tg ×ˢ
      (if w.IsReal then ({0} : Finset ℤ) else Finset.Icc (-(Tg : ℤ)) Tg)) with hbox
  set code : 𝓞 (realField K) × 𝓞 (realField K) →
      (InfinitePlace (realField K) → Bool × ℤ × ℤ) := fun v w => cell w (av w v) with hcode
  have hcode_mem : ∀ v ∈ 𝒱, code v ∈ Fintype.piFinset box := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro w
    obtain ⟨⟨h1, h2⟩, hreal, -⟩ := hcellspec w (av w v) (hvalid v hv w)
    simp only [hbox, hcode, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨h1, ?_⟩
    split_ifs with hw
    · rw [Finset.mem_singleton]
      exact hreal (embedding_im_eq_zero hw _) (embedding_im_eq_zero hw _)
        (embedding_im_eq_zero hw _) (embedding_im_eq_zero hw _)
    · exact h2
  have hcode_inj : Set.InjOn code (↑𝒱 : Set (𝓞 (realField K) × 𝓞 (realField K))) := by
    intro v hv v' hv' hcv
    by_contra hne
    have hdet : ∀ w : InfinitePlace (realField K),
        w ((v.1 * v'.2 - v.2 * v'.1 : 𝓞 (realField K)) : realField K) ≤ c' * R ^ 2 /
          (Tg * max 1 (max ‖w.embedding γ₁‖ ‖w.embedding γ₂‖ / Bn)) := by
      intro w
      obtain ⟨-, -, h3⟩ := hcellspec w (av w v) (hvalid v hv w)
      have h4 := h3 (av w v') (hvalid v' hv' w) (congrFun hcv w)
      rw [← InfinitePlace.norm_embedding_eq]
      simp only [map_sub, map_mul]
      exact h4
    have hTgR : (0 : ℝ) < Tg := by exact_mod_cast hTgpos
    set θ : InfinitePlace (realField K) → ℝ := fun w =>
      max 1 (max ‖w.embedding γ₁‖ ‖w.embedding γ₂‖ / Bn) with hθdef
    have hθ1 : ∀ w, 1 ≤ θ w := fun w => le_max_left _ _
    have hQle : (denom K ω z : ℝ) ≤ cΔ * ∏ w : InfinitePlace (realField K),
        (c' * R ^ 2 / (Tg * θ w)) ^ w.mult :=
      (hQ v hv v' hv' hne).trans (mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun w _ => by positivity)
          (fun w _ => pow_le_pow_left₀ (apply_nonneg _ _) (hdet w) _)) hcΔ0)
    have hHle : height K ω n z ≤ ∏ w : InfinitePlace (realField K), (cG * θ w) ^ w.mult := by
      unfold height
      exact Finset.prod_le_prod₀ (fun w _ => by positivity)
        (fun w _ => pow_le_pow_left₀ (by positivity) (hθ w) _)
    have hprod : (∏ w : InfinitePlace (realField K), (c' * R ^ 2 / (Tg * θ w)) ^ w.mult) *
        ∏ w : InfinitePlace (realField K), (cG * θ w) ^ w.mult = (c' * cG * R ^ 2 / Tg) ^ m := by
      rw [← Finset.prod_mul_distrib]
      have : ∀ w : InfinitePlace (realField K), (c' * R ^ 2 / (Tg * θ w)) ^ w.mult *
          (cG * θ w) ^ w.mult = (c' * cG * R ^ 2 / Tg) ^ w.mult := by
        intro w
        have hθ0 : 0 < θ w := by linarith [hθ1 w]
        rw [← mul_pow]
        congr 1
        field_simp
      rw [Finset.prod_congr rfl fun w _ => this w, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]
    have hWle : W ≤ cΔ * (c' * cG * R ^ 2 / Tg) ^ m := by
      rw [hWdef, weight, ← hprod, ← mul_assoc]
      exact mul_le_mul hQle hHle (by linarith) (by positivity)
    have hfin : (Tg : ℝ) ^ m ≤ x₀ := by
      rw [hx₀, le_div_iff₀ hW]
      have e : cΔ * (c' * cG * R ^ 2 / Tg) ^ m * (Tg : ℝ) ^ m = c₁ * R ^ (2 * m) := by
        rw [hc₁, div_pow, pow_mul]
        field_simp
        ring
      calc (Tg : ℝ) ^ m * W ≤ (Tg : ℝ) ^ m * (cΔ * (c' * cG * R ^ 2 / Tg) ^ m) :=
            mul_le_mul_of_nonneg_left hWle (by positivity)
        _ = c₁ * R ^ (2 * m) := by rw [← e]; ring
    linarith
  have hcard : 𝒱.card ≤ (Fintype.piFinset box).card :=
    Finset.card_le_card_of_injOn code hcode_mem hcode_inj
  rw [Fintype.card_piFinset] at hcard
  have hcardR : (𝒱.card : ℝ) ≤ ∏ w : InfinitePlace (realField K), ((box w).card : ℝ) := by
    exact_mod_cast hcard
  have hboxle : ∏ w : InfinitePlace (realField K), ((box w).card : ℝ) ≤ (6 * (Tg : ℝ)) ^ m := by
    calc ∏ w : InfinitePlace (realField K), ((box w).card : ℝ)
        ≤ ∏ w : InfinitePlace (realField K), (6 * (Tg : ℝ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => by positivity) (fun w _ => card_box_le w hTgpos)
      _ = (6 * (Tg : ℝ)) ^ m := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hTgle : (Tg : ℝ) ≤ y + 1 := by
    rw [hTg]; push_cast
    linarith [Nat.floor_le hy0]
  have hy1 : (y + 1) ^ m ≤ 2 ^ m * (1 + x₀) := by
    rcases le_total y 1 with h | h
    · calc (y + 1) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ ≤ 2 ^ m * (1 + x₀) := le_mul_of_one_le_right (by positivity) (by linarith)
    · calc (y + 1) ^ m ≤ (2 * y) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ = 2 ^ m * x₀ := by rw [mul_pow, hym]
        _ ≤ 2 ^ m * (1 + x₀) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd2 : Module.finrank ℚ K = 2 * m := finrank_eq_two_mul K hconj hωK hω
  have hx₀le : 1 + x₀ ≤ max 1 c₁ * (1 + R ^ Module.finrank ℚ K / W) := by
    rw [hx₀, hd2, mul_div_assoc]
    have hq : 0 ≤ R ^ (2 * m) / W := by positivity
    have h1 : c₁ * (R ^ (2 * m) / W) ≤ max 1 c₁ * (R ^ (2 * m) / W) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    have h2 : (1 : ℝ) ≤ max 1 c₁ := le_max_left _ _
    nlinarith
  calc (𝒱.card : ℝ) ≤ (6 * (Tg : ℝ)) ^ m := hcardR.trans hboxle
    _ ≤ (6 * (y + 1)) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    _ = 6 ^ m * (y + 1) ^ m := mul_pow _ _ _
    _ ≤ 6 ^ m * (2 ^ m * (1 + x₀)) := mul_le_mul_of_nonneg_left hy1 (by positivity)
    _ = 12 ^ m * (1 + x₀) := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 12 ^ m * (max 1 c₁ * (1 + R ^ Module.finrank ℚ K / W)) :=
        mul_le_mul_of_nonneg_left hx₀le (by positivity)
    _ = 12 ^ m * max 1 c₁ * (1 + R ^ Module.finrank ℚ K / W) := by ring


/-- Goel, Theorem 5.2, Steps 3 to 5 (the display of Step 5):
`E(z) ≪ n + n L / (H(z) Q(z))`. Proved here from the lemmas of Steps 3 and 4 by the dyadic
summation of Step 5. -/
theorem eqPairs_le (hconj : ConjStable K) {ω : ℂ} (hωK : ω ∈ K) (hωi : IsIntegral ℤ ω)
    (hω : ω.im ≠ 0) (M' : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (U : Finset ℂ) (z : ℂ), 0 < n → CoreIn K ω M' n U → z ∈ K →
      ((eqPairs U z).card : ℝ) ≤ A * (n + n * Real.log (2 * n) / weight K ω n z) := by
  classical
  obtain ⟨κ, N₀, hκ, hnorm⟩ := exists_normalized K hconj hωK hωi hω
  obtain ⟨A₃, hA₃, hline⟩ := pairs_on_line_le K hconj hωK hωi hω κ hκ N₀ M'
  obtain ⟨c₀, hc₀, hrange⟩ := sizeR_le_of_pair K hconj hωK hωi hω κ hκ N₀ M'
  obtain ⟨A₄, hA₄, hscale⟩ := lines_at_scale_le K hconj hωK hωi hω κ hκ N₀ M'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A₅ : ℝ := (2 + |Real.logb 2 c₀|) / Real.log 2 with hA₅
  have hA₅0 : 0 ≤ A₅ := by positivity
  refine ⟨A₃ * A₄ * (2 + A₅), by positivity, fun n U z hn hU hz => ?_⟩
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  set W := weight K ω n z with hWdef
  have hW : 0 < W := by
    have h1 : (1 : ℝ) ≤ denom K ω z := by exact_mod_cast denom_pos K ω z
    have h2 := one_le_height K ω n z
    rw [hWdef, weight]; positivity
  set Bn : ℝ := (n : ℝ) ^ ((1 : ℝ) / d) with hBn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBn1 : 1 ≤ Bn := Real.one_le_rpow hn1 (by positivity)
  let Sz : 𝓞 (realField K) × 𝓞 (realField K) → ℝ := fun v => sizeR (realField K) (vecF K v)
  let rep : Set ℂ → 𝓞 (realField K) × 𝓞 (realField K) := fun S =>
    if h : ∃ v, Normalized K κ N₀ v ∧ lineOf (vecC K ω v) = S then h.choose else 0
  let ν : ℂ × ℂ → 𝓞 (realField K) × 𝓞 (realField K) := fun p => rep (lineOf (p.2 - p.1))
  have hν : ∀ p ∈ eqPairs U z,
      Normalized K κ N₀ (ν p) ∧ lineOf (vecC K ω (ν p)) = lineOf (p.2 - p.1) := by
    intro p hp
    obtain ⟨hpo, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hpo
    have hu0 : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨v, hv, hmem⟩ := hnorm (p.2 - p.1) (K.sub_mem (hU _ h2).1 (hU _ h1).1) hu0
    have hex : ∃ v, Normalized K κ N₀ v ∧ lineOf (vecC K ω v) = lineOf (p.2 - p.1) :=
      ⟨v, hv, (lineOf_eq (vecC_ne_zero K hω hv.1) hu0 hmem).symm⟩
    simp only [ν, rep, dif_pos hex]
    exact hex.choose_spec
  set 𝒱 := (eqPairs U z).image ν with h𝒱
  have hsep : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → vecC K ω v' ∉ lineOf (vecC K ω v) := by
    intro v hv v' hv' hne hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hv'
    apply hne
    have e := lineOf_eq (vecC_ne_zero K hω (hν p hp).1.1)
      (vecC_ne_zero K hω (hν p' hp').1.1) hmem
    rw [(hν p hp).2, (hν p' hp').2] at e
    simp only [ν]; rw [e]
  have hadm : ∀ v ∈ 𝒱, ∃ p ∈ eqPairs U z, p.2 - p.1 ∈ lineOf (vecC K ω v) := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨p, hp, by rw [(hν p hp).2]; exact self_mem_lineOf _⟩
  have hN : ∀ v ∈ 𝒱, Normalized K κ N₀ v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (hν p hp).1
  let jj : 𝓞 (realField K) × 𝓞 (realField K) → ℕ := fun v => ⌊Real.logb 2 (Sz v)⌋₊
  have hS1 : ∀ v ∈ 𝒱, 1 ≤ Sz v := fun v hv => one_le_sizeR K (hN v hv)
  have hj : ∀ v ∈ 𝒱, (2 : ℝ) ^ (jj v) ≤ Sz v ∧ Sz v < 2 * 2 ^ (jj v) := by
    intro v hv
    have h1 := hS1 v hv
    have hpos : 0 < Sz v := by linarith
    have hl : 0 ≤ Real.logb 2 (Sz v) := Real.logb_nonneg (by norm_num) h1
    constructor
    · have := Nat.floor_le hl
      calc (2 : ℝ) ^ (jj v) = (2 : ℝ) ^ ((jj v : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (Sz v)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = Sz v := Real.rpow_logb (by norm_num) (by norm_num) hpos
    · have := Nat.lt_floor_add_one (Real.logb 2 (Sz v))
      calc Sz v = (2 : ℝ) ^ (Real.logb 2 (Sz v)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
        _ < (2 : ℝ) ^ (((jj v : ℕ) : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) this
        _ = 2 * 2 ^ (jj v) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, mul_comm]
  set J := ⌊Real.logb 2 (c₀ * Bn)⌋₊ with hJ
  have hjJ : ∀ v ∈ 𝒱, jj v ≤ J := by
    intro v hv
    obtain ⟨p, hp, hmem⟩ := hadm v hv
    have h1 := hrange n U v hn hU (hN v hv) ⟨p, (Finset.mem_filter.mp hp).1, hmem⟩
    have hpos : 0 < Sz v := by linarith [hS1 v hv]
    exact Nat.floor_le_floor (Real.logb_le_logb_of_le (by norm_num) hpos h1)
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have hL0 : 0 < Real.log (2 * n) := hlog2.trans_le hL
  have hJL : (J : ℝ) + 1 ≤ A₅ * Real.log (2 * n) := by
    have hc : 0 ≤ |Real.logb 2 c₀| + Real.log (2 * n) / Real.log 2 := by positivity
    have h1 : (J : ℝ) ≤ |Real.logb 2 c₀| + Real.log (2 * n) / Real.log 2 := by
      rcases le_or_gt 0 (Real.logb 2 (c₀ * Bn)) with h | h
      · refine (Nat.floor_le h).trans ?_
        rw [Real.logb_mul hc₀.ne' (by positivity)]
        refine add_le_add (le_abs_self _) ?_
        rw [Real.logb, hBn, Real.log_rpow (by positivity)]
        have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
        have hd1 : (1 : ℝ) / d ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hdpos)]
          exact_mod_cast hdpos
        have : (1 : ℝ) / d * Real.log n ≤ Real.log (2 * n) :=
          (mul_le_of_le_one_left hlogn hd1).trans
            (Real.log_le_log (by linarith) (by linarith))
        exact div_le_div_of_nonneg_right this hlog2.le
      · rw [hJ, Nat.floor_of_nonpos h.le]; simpa using hc
    have h2 : (1 : ℝ) ≤ Real.log (2 * n) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    have h3 : |Real.logb 2 c₀| ≤ |Real.logb 2 c₀| * (Real.log (2 * n) / Real.log 2) :=
      le_mul_of_one_le_right (abs_nonneg _) h2
    calc (J : ℝ) + 1 ≤ |Real.logb 2 c₀| * (Real.log (2 * n) / Real.log 2) +
          Real.log (2 * n) / Real.log 2 + Real.log (2 * n) / Real.log 2 := by linarith
      _ = A₅ * Real.log (2 * n) := by rw [hA₅]; field_simp; ring
  have h1 : ((eqPairs U z).card : ℝ) =
      ∑ v ∈ 𝒱, (((eqPairs U z).filter fun p => ν p = v).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image ν (eqPairs U z)
  have h2 : ∀ v ∈ 𝒱, (((eqPairs U z).filter fun p => ν p = v).card : ℝ) ≤
      A₃ * n / ((2 : ℝ) ^ (jj v)) ^ d := by
    intro v hv
    have hsub : ((eqPairs U z).filter fun p => ν p = v) ⊆
        (eqPairs U z).filter fun p => p.2 - p.1 ∈ lineOf (vecC K ω v) := by
      intro p hp
      obtain ⟨hp1, rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp1, by rw [(hν p hp1).2]; exact self_mem_lineOf _⟩
    have h := hline n U z v hn hU (hN v hv)
    have hcard : (((eqPairs U z).filter fun p => ν p = v).card : ℝ) ≤
        (((eqPairs U z).filter fun p => p.2 - p.1 ∈ lineOf (vecC K ω v)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine hcard.trans (h.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (hj v hv).1 d)
  have h3 : ∑ v ∈ 𝒱, A₃ * n / ((2 : ℝ) ^ (jj v)) ^ d =
      ∑ j ∈ Finset.range (J + 1), ∑ v ∈ 𝒱.filter (fun v => jj v = j),
        A₃ * n / ((2 : ℝ) ^ j) ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := jj) (t := Finset.range (J + 1))
      (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (hjJ v hv)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2]
  have h4 : ∀ j : ℕ, ∑ v ∈ 𝒱.filter (fun v => jj v = j), A₃ * n / ((2 : ℝ) ^ j) ^ d ≤
      A₃ * A₄ * (n * (1 / 2) ^ j + n / W) := by
    intro j
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc := hscale n U z ((2 : ℝ) ^ j) (𝒱.filter fun v => jj v = j) hn hU hz
      (one_le_pow₀ (by norm_num))
      (by
        intro v hv
        obtain ⟨hv1, rfl⟩ := Finset.mem_filter.mp hv
        exact ⟨hN v hv1, (hj v hv1).1, (hj v hv1).2, hadm v hv1⟩)
      (fun v hv v' hv' =>
        hsep v (Finset.mem_filter.mp hv).1 v' (Finset.mem_filter.mp hv').1)
    set X := ((2 : ℝ) ^ j) ^ d with hX
    have hXpos : 0 < X := by positivity
    have hX2 : (2 : ℝ) ^ j ≤ X := le_self_pow₀ (one_le_pow₀ (by norm_num)) hdpos.ne'
    have hnX : (n : ℝ) / X ≤ n * (1 / 2) ^ j := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hX2
    calc _ ≤ A₄ * (1 + X / W) * (A₃ * n / X) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = A₃ * A₄ * (n / X + n / W) := by field_simp
      _ ≤ A₃ * A₄ * (n * (1 / 2) ^ j + n / W) := by gcongr
  have hgeo : ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j ≤ 2 := sum_geometric_two_le _
  have hnW : 0 ≤ (n : ℝ) / W := by positivity
  calc ((eqPairs U z).card : ℝ)
      = ∑ v ∈ 𝒱, (((eqPairs U z).filter fun p => ν p = v).card : ℝ) := h1
    _ ≤ ∑ v ∈ 𝒱, A₃ * n / ((2 : ℝ) ^ (jj v)) ^ d := Finset.sum_le_sum h2
    _ = _ := h3
    _ ≤ ∑ j ∈ Finset.range (J + 1), A₃ * A₄ * (n * (1 / 2) ^ j + n / W) :=
        Finset.sum_le_sum fun j _ => h4 j
    _ = A₃ * A₄ * (n * ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j + (J + 1) * (n / W)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ A₃ * A₄ * (n * 2 + A₅ * Real.log (2 * n) * (n / W)) := by gcongr
    _ ≤ A₃ * A₄ * (2 + A₅) * (n + n * Real.log (2 * n) / W) := by
        have e : A₃ * A₄ * (2 + A₅) * (n + n * Real.log (2 * n) / W) -
            A₃ * A₄ * (n * 2 + A₅ * Real.log (2 * n) * (n / W)) =
            A₃ * A₄ * (A₅ * n + 2 * (Real.log (2 * n) * (n / W))) := by ring
        have : 0 ≤ A₃ * A₄ * (A₅ * n + 2 * (Real.log (2 * n) * (n / W))) := by positivity
        linarith

/-- **Goel, Theorem 5.2 ("Every point")**, from the lemmas above. -/
theorem goel_input_52 : GoelInput52 := by
  classical
  intro C hC K _ hconj ω hωK hωi hω c₁ M hc₁
  obtain ⟨cN, hcN, hN⟩ := placeNorm_le_of_boxPt K hconj hωK hωi hω
  obtain ⟨A, hA, hE⟩ := eqPairs_le K hconj hωK hωi hω (cN * M)
  set T₀ : ℝ := 4 * C * (A + 1) / c₁ ^ 2 with hT₀
  refine ⟨4 * C * A / c₁ ^ 2, max (⌈Real.exp ((2 * C / c₁) ^ 2)⌉₊ + 1)
    (⌈Real.exp (T₀ ^ 2)⌉₊ + 1), fun P hn hD hcore => ?_⟩
  have hn1 := (le_max_left _ _).trans hn
  have hn2 := (le_max_right _ _).trans hn
  set n := P.card with hncard
  have hnpos : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  set U := P.filter (fun z => BoxPt K (M * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) z ∧
    IntCoords K ω z) with hU
  have hUset : coreSet K ω M P = ↑U := by
    ext z; simp [hU, coreSet, hncard]
  rw [hUset, Set.ncard_coe_finset] at hcore
  have hUP : U ⊆ P := Finset.filter_subset _ _
  have hUK : ∀ x ∈ U, x ∈ K := fun x hx => (Finset.mem_filter.mp hx).2.1.1
  have hDb : (PlanarDistinctDistances.D P : ℝ) ≤ C * n / Real.sqrt (Real.log (2 * n)) := hD
  have hthr := PlanarDistinctDistances.h8_threshold C c₁ hc₁ n hn1
  have h2D : 2 * PlanarDistinctDistances.D P < U.card := by
    have : ((2 * PlanarDistinctDistances.D P : ℕ) : ℝ) < U.card := by
      push_cast
      have e : 2 * (C * n / Real.sqrt (Real.log (2 * n))) =
          2 * C * n / Real.sqrt (Real.log (2 * n)) := by ring
      linarith
    exact_mod_cast this
  have hPK := PlanarDistinctDistances.thm_5_2_field K hconj P U hUP hUK h2D
  have hcoreIn : CoreIn K ω (cN * M) n U := by
    intro x hx
    obtain ⟨-, hbox, hint⟩ := Finset.mem_filter.mp hx
    exact ⟨hbox.1, hint, fun w => by have := hN x _ hbox w; rwa [← mul_assoc] at this⟩
  intro z hz
  refine ⟨hPK z hz, ?_⟩
  have hE' := hE n U z hnpos hcoreIn (hPK z hz)
  have hstep : ((U.card : ℝ)) ^ 2 ≤ ((eqPairs U z).card + U.card) * (D P + 1) := by
    exact_mod_cast sq_card_le_eqPairs P U hUP z hz
  rw [D_eq_goel] at hstep
  set W := weight K ω n z with hWdef
  have hW : 0 < W := by
    have h1 : (1 : ℝ) ≤ denom K ω z := by exact_mod_cast denom_pos K ω z
    have h2 := one_le_height K ω n z
    rw [hWdef, weight]; positivity
  set L := Real.log (2 * n) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  set S := Real.sqrt L with hS
  have hSpos : 0 < S := Real.sqrt_pos.mpr hLpos
  have hSS : S ^ 2 = L := Real.sq_sqrt hLpos.le
  have hSn : S ≤ n := by
    rw [hS, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * n by linarith)
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hST : T₀ ≤ S := by
    have h1 : Real.exp (T₀ ^ 2) ≤ 2 * n := by
      have : Real.exp (T₀ ^ 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn2)
      linarith
    have h2 : T₀ ^ 2 ≤ L := (Real.le_log_iff_exp_le (by linarith)).mpr h1
    exact (le_abs_self _).trans (Real.abs_le_sqrt h2)
  have hUn : (U.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hUP
  have hc1n : 0 ≤ c₁ * n := by positivity
  have hD1 : (PlanarDistinctDistances.D P : ℝ) + 1 ≤ 2 * C * n / S := by
    have : (1 : ℝ) ≤ C * n / S := by
      rw [le_div_iff₀ hSpos]; nlinarith
    have e : 2 * C * n / S = C * n / S + C * n / S := by ring
    linarith
  have hEn : ((eqPairs U z).card : ℝ) + U.card ≤ A * (n + n * S ^ 2 / W) + n := by
    rw [hSS]; linarith
  have ha : (c₁ * n) ^ 2 ≤ (A * (n + n * S ^ 2 / W) + n) * (2 * C * n / S) :=
    calc (c₁ * n) ^ 2 ≤ (U.card : ℝ) ^ 2 := pow_le_pow_left₀ hc1n hcore 2
      _ ≤ _ := hstep
      _ ≤ _ := mul_le_mul hEn hD1 (by positivity) (by positivity)
  have e : (A * (n + n * S ^ 2 / W) + n) * (2 * C * n / S) =
      (n : ℝ) ^ 2 * (2 * C * ((A + 1) * W + A * S ^ 2)) / (W * S) := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)] at ha
  have hb : c₁ ^ 2 * S * W ≤ 2 * C * ((A + 1) * W + A * S ^ 2) := by
    have : (n : ℝ) ^ 2 * (c₁ ^ 2 * S * W) ≤ (n : ℝ) ^ 2 * (2 * C * ((A + 1) * W + A * S ^ 2)) := by
      linarith [ha]
    exact le_of_mul_le_mul_left this (by positivity)
  have hc : 4 * C * (A + 1) ≤ c₁ ^ 2 * S := by
    have := hST
    rw [hT₀, div_le_iff₀ (by positivity)] at this
    linarith
  have hd : S * (c₁ ^ 2 * W) ≤ S * (4 * C * A * S) := by nlinarith
  have hfin : c₁ ^ 2 * W ≤ 4 * C * A * S := le_of_mul_le_mul_left hd hSpos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end

/-! ## Dictionary for Goel's Theorem 5.6

The definitions agree by kernel reduction, including the fallback branch of the
coordinate pair. No membership or nonvanishing premise is needed for these identities. -/
namespace Goel56

variable (K : IntermediateField ℚ ℂ) (ω z : ℂ)

theorem realField_eq : realField K = PlanarDistinctDistances.realSubfield K := rfl

theorem crd₁_eq : crd₁ ω = PlanarDistinctDistances.coord₁ ω := rfl

theorem crd₂_eq : crd₂ ω = PlanarDistinctDistances.coord₂ ω := rfl

theorem coords_eq : coords K ω z = PlanarDistinctDistances.phiCoords K ω z := rfl

theorem intCoords_iff : IntCoords K ω z ↔ PlanarDistinctDistances.HasIntCoords K ω z :=
  Iff.rfl

theorem denomIdeal_eq : denomIdeal K ω z = PlanarDistinctDistances.denomIdealOf K ω z := rfl

theorem coreSet_eq (M : ℝ) (P : Finset ℂ) :
    coreSet K ω M P = PlanarDistinctDistances.coreIntSet K ω M P := rfl

variable [FiniteDimensional ℚ K]

theorem denom_eq : denom K ω z = PlanarDistinctDistances.denomQ K ω z := rfl

theorem height_eq (n : ℕ) : height K ω n z = PlanarDistinctDistances.heightH K ω n z := rfl

theorem weight_eq (n : ℕ) :
    weight K ω n z = (PlanarDistinctDistances.denomQ K ω z : ℝ) *
      PlanarDistinctDistances.heightH K ω n z := rfl

end Goel56

/-- Goel's single-field (5.13) gives both projections. Its threshold lower bounds
are extra conclusions, and it does not require the local field-membership premise. -/
theorem goel_input_56 : GoelInput56 := by
  intro C hC K _ hconj ω hωK hωi hω c₁ M hc₁
  obtain ⟨X₀, n₁, _, _, tail⟩ :=
    PlanarDistinctDistances.thm_5_6_tail C hC K hconj ω hωK hωi hω c₁ M hc₁
  exact ⟨X₀, n₁, fun P hn hD hcore _ => tail P hn hD hcore⟩

/-- The projection data that Remark 6.2 consumes, from `goel_input_56`. -/
theorem goel_inputs_b : GoelInputB := goelInputB_of_56 goel_input_56

/-- Theorem 6.1 with Propositions 3.9 and 4.5 explicit as the only remaining input. -/
theorem goel_structure_of_inputA (ha : GoelInputA) : GoelHypothesis :=
  goelHypothesis_of_inputs ha goel_inputs_b

/-- Goel's Theorem 6.1, from `goel_inputs_a` (PRICE/GOEL) and `goel_input_56` (GOEL). -/
theorem goel_structure_theorem : GoelHypothesis :=
  goel_structure_of_inputA goel_inputs_a

end ArithmeticRigidity

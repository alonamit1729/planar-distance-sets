/-
# Section 22.7 of Price's manuscript: the fractional ideal and the radii

Section 22.7 of Price, *Distinct distances in the plane* (Hexagon 2612.03581v1), with
`W_* = E^r / N_H`, the lattice `Λ`, the body `𝒦` and the evaluation `φ` of Section 22.3 (file
`LatticeCount.lean`) and the line `W₀` spanned by the long classes (file `LongIndices.lean`),
begins:

> Choose a long generator `w_*` of the line `W₀` with `γ = φ(w_*) ≠ 0`. Write
> `Λ ∩ W₀ = 𝔞 w_*`,  `𝒞 = {λ ∈ E_∞ : λ w_* ∈ 𝒦}`.
> Here `𝔞` is a fractional ideal. It contains 1 and is a submodule of a fixed scalar multiple
> of `𝒪_E`, as seen by using any `E`-linear coordinate nonzero at `w_*`. For each embedding let
> `T_σ > 0` be the largest modulus of that component on the compact set `𝒞`, with equal radii
> at conjugate embeddings. Positivity follows from the defining coordinate of `w_*`.
> Componentwise multiplication by any `λ` with all moduli at most one preserves `𝒦`, by its
> construction. Hence `𝒞` contains a product of intervals and disks of radii `T_σ / d`, by
> isolating one real coordinate or complex pair at a time and using convexity.
>
> Take one embedding from each of the `r₂` complex conjugate pairs and all the real embeddings.
> The covolume of `𝔞` is `2^{−r₂} √|disc E| N_E 𝔞`, by the basis determinant. Write `ℛ` for the
> indicated product of intervals and disks. Averaging over translations modulo `𝔞`, the mean
> number of lattice points in a translate of `½ℛ` is its volume divided by the covolume. In a
> translate attaining at least the mean, subtract one of these lattice points from all the
> others and itself to get as many points in `ℛ`. Therefore (22.5) yields
> `∏_σ T_σ ≤ n exp(R⁷ + O(d log(2d))) √|disc E| N_E 𝔞`.

and its last paragraph uses, for a class `z w_*` that "is in `e^{2R³}𝒦`", that
`|σz| ≤ e^{2R³} T_σ` for every embedding.

Here the generator is the class `w_* = w_{i₀}` of a standard vector, and `M` is any vector of
widths. As in the earlier files, `E_∞` is Mathlib's mixed space of `E`, with one coordinate
for each place, so "equal radii at conjugate embeddings" is built in: `T` is a function of the
place.

* `lineCoeffs`, `lineIdeal`: the fractional ideal `𝔞 = {a ∈ E : a w_* ∈ Λ}`, for `w_* ≠ 0`
  (`isFractional_lineCoeffs` is the argument with a coordinate; `one_mem_lineIdeal`,
  `lineIdeal_ne_zero`). `mem_lattice_inter_longSpan_iff`: `Λ ∩ W₀ = 𝔞 w_*` when `W₀` is a line
  that contains `w_*`.
* `InLine`: the set `𝒞`. `InLine.of_normAtPlace_le`: an element of `E_∞` that is at most, at
  every place, an element of `𝒞` (one for each place) lies in `𝒞`. So `𝒞` is a product of
  discs, one for each place. This uses that `𝒦` is the image of a product over the places and
  that the extended `N_H` is a module over `E_∞` (`diagMixed_mem`); it replaces the
  manuscript's convexity argument and gives the radii `T_σ` instead of `T_σ / d`.
* `exists_bound_of_inLine`: `𝒞` is bounded at every place, by the argument with a coordinate.
  `lineRadius`: `T_σ`, as the supremum of the moduli on `𝒞` (the manuscript takes the maximum
  on the compact set `𝒞`; the supremum is all that is used). `normAtPlace_le_lineRadius`,
  `one_le_lineRadius` (positivity, when `M_{i₀} ≥ 1`), `inLine_of_normAtPlace_lt_lineRadius`
  (`𝒞` contains the open product of intervals and discs of radii `T_σ`).
* `prod_normAtPlace_pow_le`: the volume estimate for arbitrary elements `μ_w ∈ 𝒞`, one for
  each place: if `|Λ ∩ 𝒦| ≤ N` then `∏_w |μ_w|_w^{m_w} ≤ N √|disc E| N𝔞`. The elements of `𝔞`
  in the box with the radii `|μ_w|_w` give distinct elements `a w_*` of `Λ ∩ 𝒦`
  (`smul_wCls_mem_latticeInterBody`), and the count of the file `LatticePoints.lean` applies.
* `prod_lineRadius_pow_le`: the same for the radii, `∏_w T_w^{m_w} ≤ N √|disc E| N𝔞`.
* `prod_lineRadius_le_explicit`: with estimate (22.5) and the parameters of the manuscript,
  `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N_E 𝔞`, the product over all embeddings of `E`
  (`prod_mk_embeddings_eq` passes from places to embeddings). The factor
  `exp(O(d log(2d)))` of the manuscript is not needed, because the radii are `T_σ`.
* `apply_le_mul_lineRadius`: if `z w_* = [x]` with all conjugates of `x_i` at most `s M_i`,
  then `|σ z| ≤ s T_σ` at every embedding.
-/
import ArithmeticRigidity.AssertionB.LatticePoints
import ArithmeticRigidity.AssertionB.LongIndices

open Finset Module NumberField NumberField.mixedEmbedding
open scoped Pointwise nonZeroDivisors

namespace ArithmeticRigidity.AssertionB

/-! ### The mixed space as a product over the places -/

section MixedSpace

variable {E : Type*} [Field E]

/-- The element of `E_∞` whose component at each place `w` is the component at `w` of
`z w`. -/
def diagMixed (z : InfinitePlace E → mixedSpace E) : mixedSpace E :=
  (fun w => (z w.1).1 w, fun w => (z w.1).2 w)

theorem normAtPlace_diagMixed (z : InfinitePlace E → mixedSpace E) (w : InfinitePlace E) :
    normAtPlace w (diagMixed z) = normAtPlace w (z w) := by
  obtain hw | hw := InfinitePlace.isReal_or_isComplex w
  · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
    rfl
  · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
    rfl

open Classical in
/-- The element of `E_∞` with component `1` at the place `v` and `0` at the other places. -/
noncomputable def idemMixed (v : InfinitePlace E) : mixedSpace E :=
  (fun w => if w.1 = v then 1 else 0, fun w => if w.1 = v then 1 else 0)

variable [NumberField E]

theorem diagMixed_eq_sum (z : InfinitePlace E → mixedSpace E) :
    diagMixed z = ∑ v, idemMixed v * z v := by
  classical
  refine Prod.ext ?_ ?_
  · funext w
    simp [diagMixed, idemMixed, Prod.fst_sum, Finset.sum_apply]
  · funext w
    simp [diagMixed, idemMixed, Prod.snd_sum, Finset.sum_apply]

/-- A submodule of `E_∞^r` over `E_∞` is a product over the places: it contains the vector
whose components at each place `w` are those of a member `n w`. -/
theorem diagMixed_mem {ι : Type*} (N : Submodule (mixedSpace E) (ι → mixedSpace E))
    (n : InfinitePlace E → ι → mixedSpace E) (hn : ∀ w, n w ∈ N) :
    (fun i => diagMixed (fun w => n w i)) ∈ N := by
  have e : (fun i => diagMixed (fun w => n w i)) = ∑ v, idemMixed v • n v := by
    funext i
    rw [diagMixed_eq_sum, Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hn v)

end MixedSpace

/-! ### The set `𝒞` -/

section Line

variable {E K ι : Type*} [Field E] [AddCommGroup K] [Module E K] [DecidableEq ι]

/-- `𝒞` of the manuscript, for the generator `w_* = w_{i₀}`: the `c ∈ E_∞` with
`c w_{i₀} ∈ 𝒦`, that is, `c e_{i₀} - y` lies in the extended `N_H` for some `y ∈ E_∞^r` with
`|y_i| ≤ M_i` at every place. -/
def InLine (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (i₀ : ι) (c : mixedSpace E) : Prop :=
  ∃ y : ι → mixedSpace E, (∀ i (w : InfinitePlace E), normAtPlace w (y i) ≤ M i) ∧
    c • (Pi.single i₀ 1 : ι → mixedSpace E) - y ∈ relSpanReal α M H

theorem toMixed_smul_single (a : E) (i₀ : ι) :
    toMixed (a • (Pi.single i₀ 1 : ι → E)) =
      mixedEmbedding E a • (Pi.single i₀ 1 : ι → mixedSpace E) := by
  rw [toMixed_smul]
  congr 1
  funext i
  by_cases h : i = i₀
  · subst h
    simp [toMixed]
  · simp [toMixed, h]

/-- For `a ∈ E`: `a ∈ 𝒞` exactly when the class `a w_{i₀}` lies in the body `𝒦`. -/
theorem inLine_mixedEmbedding_iff (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (i₀ : ι) (a : E) :
    InLine α M H i₀ (mixedEmbedding E a) ↔ InBody α M H (a • (Pi.single i₀ 1 : ι → E)) := by
  unfold InLine InBody
  rw [toMixed_smul_single]

/-- `1 ∈ 𝒞` when `M_{i₀} ≥ 1` ("positivity follows from the defining coordinate of `w_*`"). -/
theorem inLine_one (α : (ι → E) →ₗ[E] K) {M : ι → ℝ} (H : ℝ) {i₀ : ι} (hM : ∀ i, 0 ≤ M i)
    (hi₀ : 1 ≤ M i₀) : InLine α M H i₀ 1 := by
  refine ⟨(1 : mixedSpace E) • (Pi.single i₀ 1 : ι → mixedSpace E), fun i w => ?_, ?_⟩
  · rw [one_smul]
    by_cases h : i = i₀
    · subst h
      simpa using hi₀
    · simpa [h] using hM i
  · rw [sub_self]
    exact Submodule.zero_mem _

omit [DecidableEq ι] in
/-- `[x] = ∑_i x_i w_i`. -/
theorem mk_eq_sum_smul_wCls [DecidableEq ι] [Fintype ι] (α : (ι → E) →ₗ[E] K) (M : ι → ℝ)
    (H : ℝ) (x : ι → E) :
    (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = ∑ i, x i • wCls α M H i := by
  have hx' : x = ∑ i, x i • (Pi.single i 1 : ι → E) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx']
  rw [← Submodule.mkQ_apply, map_sum]
  rfl

/-- When `W₀` is a line that contains `w_{i₀} ≠ 0`, every element of `W₀` is a multiple of
`w_{i₀}`. -/
theorem exists_smul_wCls_eq (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) {Lg : Set ι} {i₀ : ι}
    (hi₀ : i₀ ∈ Lg) (hw : wCls α M H i₀ ≠ 0) (hdim : finrank E (longSpan α M H Lg) = 1)
    {l : (ι → E) ⧸ relSpan α M H} (hl : l ∈ longSpan α M H Lg) :
    ∃ a : E, l = a • wCls α M H i₀ := by
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨wCls α M H i₀, wCls_mem_longSpan α M H hi₀⟩ : longSpan α M H Lg)
    (fun h => hw (congrArg Subtype.val h))).1 hdim ⟨l, hl⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

variable [NumberField E]

/-- **`𝒞` is a product of discs.** If at every place `w` the absolute value of `c` is at most
that of some element of `𝒞` (one for each place), then `c ∈ 𝒞`. The manuscript obtains a
product of discs of radii `T_σ / d` from convexity; here the body `𝒦` is the image of a
product over the places, which gives the radii `T_σ` themselves. -/
theorem InLine.of_normAtPlace_le {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    {c : mixedSpace E} (μ : InfinitePlace E → mixedSpace E)
    (hμ : ∀ w, InLine α M H i₀ (μ w))
    (hc : ∀ w, normAtPlace w c ≤ normAtPlace w (μ w)) : InLine α M H i₀ c := by
  choose Y hY hYmem using hμ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : mixedSpace E,
      ρ = (fun w => c.1 w / (μ w.1).1 w, fun w => c.2 w / (μ w.1).2 w) := ⟨_, rfl⟩
  have hρ1 : ∀ w, normAtPlace w ρ ≤ 1 := by
    intro w
    have h := hc w
    obtain hw | hw := InfinitePlace.isReal_or_isComplex w
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw] at h
      rw [normAtPlace_apply_of_isReal hw, hρ]
      change ‖c.1 ⟨w, hw⟩ / (μ w).1 ⟨w, hw⟩‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw] at h
      rw [normAtPlace_apply_of_isComplex hw, hρ]
      change ‖c.2 ⟨w, hw⟩ / (μ w).2 ⟨w, hw⟩‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
  have hcρ : c = ρ * diagMixed μ := by
    rw [hρ]
    refine Prod.ext ?_ ?_
    · funext w
      change c.1 w = c.1 w / (μ w.1).1 w * (μ w.1).1 w
      by_cases h0 : (μ w.1).1 w = 0
      · have h := hc w.1
        rw [normAtPlace_apply_of_isReal w.2, normAtPlace_apply_of_isReal w.2] at h
        have h' : ‖c.1 w‖ ≤ ‖(μ w.1).1 w‖ := h
        rw [h0, norm_zero] at h'
        rw [norm_le_zero_iff.1 h', h0, zero_div, zero_mul]
      · rw [div_mul_cancel₀ _ h0]
    · funext w
      change c.2 w = c.2 w / (μ w.1).2 w * (μ w.1).2 w
      by_cases h0 : (μ w.1).2 w = 0
      · have h := hc w.1
        rw [normAtPlace_apply_of_isComplex w.2, normAtPlace_apply_of_isComplex w.2] at h
        have h' : ‖c.2 w‖ ≤ ‖(μ w.1).2 w‖ := h
        rw [h0, norm_zero] at h'
        rw [norm_le_zero_iff.1 h', h0, zero_div, zero_mul]
      · rw [div_mul_cancel₀ _ h0]
  refine ⟨fun i => ρ * diagMixed (fun w => Y w i), fun i w => ?_, ?_⟩
  · rw [map_mul, normAtPlace_diagMixed]
    calc normAtPlace w ρ * normAtPlace w (Y w i)
        ≤ 1 * normAtPlace w (Y w i) :=
          mul_le_mul_of_nonneg_right (hρ1 w) (normAtPlace_nonneg _ _)
      _ ≤ M i := by
          rw [one_mul]
          exact hY w i w
  · have e : c • (Pi.single i₀ 1 : ι → mixedSpace E) - (fun i => ρ * diagMixed (fun w => Y w i)) =
        ρ • (fun i => diagMixed
          (fun w => (μ w • (Pi.single i₀ 1 : ι → mixedSpace E) - Y w) i)) := by
      funext i
      change c * (Pi.single i₀ 1 : ι → mixedSpace E) i - ρ * diagMixed (fun w => Y w i) =
        ρ * (diagMixed μ * (Pi.single i₀ 1 : ι → mixedSpace E) i - diagMixed (fun w => Y w i))
      rw [hcρ]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (diagMixed_mem _ _ hYmem)

end Line

/-! ### The fractional ideal `𝔞` -/

section LineIdeal

variable {E K ι : Type*} [Field E] [NumberField E] [AddCommGroup K] [Module E K]
  [DecidableEq ι]

/-- `𝔞` of the manuscript as a set, for the generator `w_* = w_{i₀}`: the `a ∈ E` with
`a w_{i₀} ∈ Λ`. It is a module over `𝒪_E`. -/
def lineCoeffs (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (i₀ : ι) : Submodule (𝓞 E) E where
  carrier := {a | ∃ x : ι → E, (∀ i, IsIntegral ℤ (x i)) ∧
    (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = a • wCls α M H i₀}
  add_mem' := by
    rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    exact ⟨x + y, fun i => (hx i).add (hy i), by
      rw [Submodule.Quotient.mk_add, hxa, hyb, add_smul]⟩
  zero_mem' := ⟨0, fun _ => isIntegral_zero, by rw [zero_smul]; rfl⟩
  smul_mem' := by
    rintro c a ⟨x, hx, hxa⟩
    refine ⟨(c : E) • x, fun i => (RingOfIntegers.isIntegral_coe c).mul (hx i), ?_⟩
    rw [Submodule.Quotient.mk_smul, hxa, smul_smul]
    rfl

omit [NumberField E] in
theorem mem_lineCoeffs {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι} {a : E} :
    a ∈ lineCoeffs α M H i₀ ↔ ∃ x : ι → E, (∀ i, IsIntegral ℤ (x i)) ∧
      (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = a • wCls α M H i₀ := Iff.rfl

omit [NumberField E] in
/-- "It contains 1". -/
theorem one_mem_lineCoeffs (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (i₀ : ι) :
    (1 : E) ∈ lineCoeffs α M H i₀ := by
  refine ⟨Pi.single i₀ 1, fun i => ?_, by rw [one_smul]; rfl⟩
  by_cases h : i = i₀
  · subst h
    simpa using isIntegral_one
  · simpa [h] using isIntegral_zero

variable [Fintype ι]

/-- "It [...] is a submodule of a fixed scalar multiple of `𝒪_E`, as seen by using any
`E`-linear coordinate nonzero at `w_*`": if `w_{i₀} ≠ 0`, some nonzero `b ∈ 𝒪_E` has
`b 𝔞 ⊆ 𝒪_E`. -/
theorem isFractional_lineCoeffs (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) : IsFractional (𝓞 E)⁰ (lineCoeffs α M H i₀) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton E ((ι → E) ⧸ relSpan α M H) (wCls α M H i₀))
    (LinearMap.ker_toSpanSingleton E hw)
  have hg1 : ∀ a : E, g (a • wCls α M H i₀) = a := fun a => LinearMap.congr_fun hg a
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 E)⁰
    (fun i => g (wCls α M H i))
  refine ⟨b, b.2, ?_⟩
  rintro a ⟨x, hx, hxa⟩
  have hsum : a = ∑ i, x i * g (wCls α M H i) := by
    rw [← hg1 a, ← hxa, mk_eq_sum_smul_wCls, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_induction _ (IsLocalization.IsInteger (𝓞 E))
    (fun _ _ => IsLocalization.isInteger_add) IsLocalization.isInteger_zero fun i _ => ?_
  rw [← mul_smul_comm]
  exact IsLocalization.isInteger_mul ⟨⟨x i, hx i⟩, rfl⟩ (hb i)

/-- **The fractional ideal `𝔞` of Section 22.7** for the generator `w_* = w_{i₀} ≠ 0`:
`𝔞 = {a ∈ E : a w_* ∈ Λ}`. -/
def lineIdeal (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) : FractionalIdeal (𝓞 E)⁰ E :=
  ⟨lineCoeffs α M H i₀, isFractional_lineCoeffs α M H hw⟩

theorem mem_lineIdeal {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) {a : E} :
    a ∈ lineIdeal α M H hw ↔ ∃ x : ι → E, (∀ i, IsIntegral ℤ (x i)) ∧
      (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = a • wCls α M H i₀ := Iff.rfl

theorem one_mem_lineIdeal {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) : (1 : E) ∈ lineIdeal α M H hw :=
  one_mem_lineCoeffs α M H i₀

theorem lineIdeal_ne_zero {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) : lineIdeal α M H hw ≠ 0 := by
  intro h
  have h1 := one_mem_lineIdeal hw
  rw [h, FractionalIdeal.mem_zero_iff] at h1
  exact one_ne_zero h1

/-- "Write `Λ ∩ W₀ = 𝔞 w_*`": when `W₀` is a line that contains `w_* = w_{i₀} ≠ 0`, the
elements of `Λ` that lie in `W₀` are the `a w_*` with `a ∈ 𝔞`. -/
theorem mem_lattice_inter_longSpan_iff {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {Lg : Set ι}
    {i₀ : ι} (hi₀ : i₀ ∈ Lg) (hw : wCls α M H i₀ ≠ 0)
    (hdim : finrank E (longSpan α M H Lg) = 1) (l : (ι → E) ⧸ relSpan α M H) :
    ((∃ x : ι → E, (∀ i, IsIntegral ℤ (x i)) ∧ Submodule.Quotient.mk x = l) ∧
        l ∈ longSpan α M H Lg) ↔
      ∃ a ∈ lineIdeal α M H hw, l = a • wCls α M H i₀ := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hl⟩
    obtain ⟨a, ha⟩ := exists_smul_wCls_eq α M H hi₀ hw hdim hl
    exact ⟨a, ⟨x, hx, ha⟩, ha⟩
  · rintro ⟨a, ⟨x, hx, hxa⟩, rfl⟩
    exact ⟨⟨x, hx, hxa⟩, Submodule.smul_mem _ _ (wCls_mem_longSpan α M H hi₀)⟩

end LineIdeal

/-! ### The volume estimate -/

section Volume

variable {E K ι : Type*} [Field E] [NumberField E] [AddCommGroup K] [Module E K]
  [DecidableEq ι]

/-- The product over all embeddings `σ` of a quantity `T` that depends only on the place of
`σ` is `∏_w T_w^{m_w}`, with `m_w = 1` at a real place and `2` at a complex place. -/
theorem prod_mk_embeddings_eq (T : InfinitePlace E → ℝ) :
    ∏ σ : E →+* ℂ, T (InfinitePlace.mk σ) = ∏ w, T w ^ InfinitePlace.mult w := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun σ => T (InfinitePlace.mk σ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

omit [NumberField E] in
/-- For `a ∈ 𝔞 ∩ 𝒞` the class `a w_*` belongs to `Λ ∩ 𝒦`. -/
theorem smul_wCls_mem_latticeInterBody {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    {a : E} (ha : a ∈ lineCoeffs α M H i₀) (hc : InLine α M H i₀ (mixedEmbedding E a)) :
    a • wCls α M H i₀ ∈ latticeInterBody α M H := by
  obtain ⟨x, hx, hxa⟩ := ha
  refine ⟨x, hx, ?_, hxa⟩
  have h1 : InBody α M H (a • (Pi.single i₀ 1 : ι → E)) :=
    (inLine_mixedEmbedding_iff α M H i₀ a).1 hc
  have hxa' : (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) =
      Submodule.Quotient.mk (a • (Pi.single i₀ 1 : ι → E)) := hxa
  exact h1.of_sub_mem ((Submodule.Quotient.eq _).1 hxa')

variable [Fintype ι]

/-- **The volume estimate of Section 22.7, for arbitrary points of `𝒞`.** Let `Λ ∩ 𝒦` have at
most `N` elements (estimate (22.5) gives `N = n e^{R⁷}`), and choose for every place `w` an
element `μ_w` of `𝒞`. Then
`∏_σ |μ_σ|_σ ≤ N √|disc E| N𝔞`,
the product over all embeddings of `E` (written here as a product over the places with the
exponents `m_w`). -/
theorem prod_normAtPlace_pow_le {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) (hfin : (latticeInterBody α M H).Finite) {N : ℝ}
    (hN : ((latticeInterBody α M H).ncard : ℝ) ≤ N)
    (μ : InfinitePlace E → mixedSpace E) (hμ : ∀ w, InLine α M H i₀ (μ w)) :
    ∏ w, normAtPlace w (μ w) ^ InfinitePlace.mult w ≤
      N * Real.sqrt |(discr E : ℝ)| * (FractionalIdeal.absNorm (lineIdeal α M H hw) : ℝ) := by
  classical
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  refine prod_pow_mult_le_of_card_le E (Units.mk0 (lineIdeal α M H hw) (lineIdeal_ne_zero hw))
    (fun w => ⟨normAtPlace w (μ w), normAtPlace_nonneg _ _⟩) hN0 ?_
  intro G hG
  have hsub : ((G.image fun a => a • wCls α M H i₀ : Finset _) : Set _) ⊆
      latticeInterBody α M H := by
    intro l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hl)
    obtain ⟨haI, hlt⟩ := hG a ha
    refine smul_wCls_mem_latticeInterBody haI (InLine.of_normAtPlace_le μ hμ fun w => ?_)
    rw [normAtPlace_apply]
    exact (hlt w).le
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (smul_left_injective E hw)]
    at hcard
  exact le_trans (by exact_mod_cast hcard) hN

omit [NumberField E] in
/-- The triangle inequality at a place, for finite sums. -/
theorem normAtPlace_finset_sum_le {J : Type*} (S : Finset J) (f : J → mixedSpace E)
    (w : InfinitePlace E) :
    normAtPlace w (∑ j ∈ S, f j) ≤ ∑ j ∈ S, normAtPlace w (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (normAtPlace_add_le w _ _).trans (add_le_add le_rfl ih)

omit [NumberField E] in
/-- **`𝒞` is bounded** at every place (the manuscript calls it compact), "using an
`E`-linear coordinate nonzero at `w_*`": extended to `E_∞`, the coordinate vanishes on the
extended `N_H` and recovers `c` from `c w_*`. -/
theorem exists_bound_of_inLine (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) :
    ∃ B : InfinitePlace E → ℝ, ∀ c : mixedSpace E, InLine α M H i₀ c →
      ∀ w, normAtPlace w c ≤ B w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton E ((ι → E) ⧸ relSpan α M H) (wCls α M H i₀))
    (LinearMap.ker_toSpanSingleton E hw)
  have hg1 : ∀ a : E, g (a • wCls α M H i₀) = a := fun a => LinearMap.congr_fun hg a
  obtain ⟨γ, hγ⟩ : ∃ γ : ι → E, γ = fun i => g (wCls α M H i) := ⟨_, rfl⟩
  have hγ₀ : γ i₀ = 1 := by
    have h := hg1 1
    rw [one_smul] at h
    rw [hγ]
    exact h
  have hgx : ∀ x : ι → E, g (Submodule.Quotient.mk x) = ∑ i, x i * γ i := by
    intro x
    rw [mk_eq_sum_smul_wCls, map_sum, hγ]
    simp only [map_smul, smul_eq_mul]
  obtain ⟨G, hG⟩ : ∃ G : (ι → mixedSpace E) →ₗ[mixedSpace E] mixedSpace E,
      ∀ v, G v = ∑ i, v i * mixedEmbedding E (γ i) :=
    ⟨∑ i, mixedEmbedding E (γ i) • LinearMap.proj i, fun v => by
      simp [LinearMap.sum_apply, mul_comm]⟩
  have hker : relSpanReal α M H ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h0 : (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)
    have h1 := hgx x
    rw [h0, map_zero] at h1
    rw [SetLike.mem_coe, LinearMap.mem_ker, hG]
    simp only [toMixed_apply, ← map_mul, ← map_sum, ← h1, map_zero]
  refine ⟨fun w => ∑ i, M i * w (γ i), ?_⟩
  rintro c ⟨y, hy, hmem⟩ w
  have h0 := hker hmem
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hG, hG] at h0
  have hc : ∑ i, (c • (Pi.single i₀ 1 : ι → mixedSpace E)) i * mixedEmbedding E (γ i) = c := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ _) h)]
    simp [hγ₀]
  rw [hc] at h0
  rw [h0]
  calc normAtPlace w (∑ i, y i * mixedEmbedding E (γ i))
      ≤ ∑ i, normAtPlace w (y i * mixedEmbedding E (γ i)) := normAtPlace_finset_sum_le _ _ w
    _ ≤ ∑ i, M i * w (γ i) := Finset.sum_le_sum fun i _ => by
        rw [map_mul, normAtPlace_apply]
        exact mul_le_mul_of_nonneg_right (hy i w) (apply_nonneg w _)

/-- `T_σ` of the manuscript, for the place `w` of `σ`: "the largest modulus of that component
on the compact set `𝒞`", taken here as the supremum. -/
noncomputable def lineRadius (α : (ι → E) →ₗ[E] K) (M : ι → ℝ) (H : ℝ) (i₀ : ι)
    (w : InfinitePlace E) : ℝ :=
  sSup ((fun c : mixedSpace E => normAtPlace w c) '' {c | InLine α M H i₀ c})

omit [NumberField E] in
theorem normAtPlace_le_lineRadius {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) {c : mixedSpace E} (hc : InLine α M H i₀ c)
    (w : InfinitePlace E) : normAtPlace w c ≤ lineRadius α M H i₀ w := by
  obtain ⟨B, hB⟩ := exists_bound_of_inLine α M H hw
  refine le_csSup ⟨B w, ?_⟩ ⟨c, hc, rfl⟩
  rintro _ ⟨c', hc', rfl⟩
  exact hB c' hc' w

omit [NumberField E] in
/-- "Positivity follows from the defining coordinate of `w_*`": `T_σ ≥ 1` when
`M_{i₀} ≥ 1`. -/
theorem one_le_lineRadius {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) (hM : ∀ i, 0 ≤ M i) (hi₀ : 1 ≤ M i₀) (w : InfinitePlace E) :
    1 ≤ lineRadius α M H i₀ w := by
  have h := normAtPlace_le_lineRadius hw (inLine_one α H hM hi₀) w
  rwa [map_one] at h

omit [Fintype ι] in
/-- "Hence `𝒞` contains a product of intervals and disks": every `c ∈ E_∞` with
`|c|_σ < T_σ` at every embedding lies in `𝒞`. (The manuscript has the radii `T_σ / d`.) -/
theorem inLine_of_normAtPlace_lt_lineRadius {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ}
    {i₀ : ι} {c : mixedSpace E}
    (hc : ∀ w, normAtPlace w c < lineRadius α M H i₀ w) : InLine α M H i₀ c := by
  have hex : ∀ w, ∃ μ, InLine α M H i₀ μ ∧ normAtPlace w c ≤ normAtPlace w μ := by
    intro w
    have hne : ((fun c : mixedSpace E => normAtPlace w c) ''
        {c | InLine α M H i₀ c}).Nonempty := by
      by_contra hempty
      have h0 : lineRadius α M H i₀ w = 0 := by
        unfold lineRadius
        rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty]
      have h1 := hc w
      rw [h0] at h1
      exact absurd (normAtPlace_nonneg w c) (not_le.2 h1)
    obtain ⟨_, ⟨μ, hμ, rfl⟩, hμ2⟩ := exists_lt_of_lt_csSup hne (hc w)
    exact ⟨μ, hμ, hμ2.le⟩
  choose μ hμ hμc using hex
  exact InLine.of_normAtPlace_le μ hμ hμc

/-- **The volume estimate of Section 22.7.** If `Λ ∩ 𝒦` has at most `N` elements (estimate
(22.5) gives `N = n e^{R⁷}`), then `∏_σ T_σ ≤ N √|disc E| N𝔞`, the product over all embeddings
of `E` (written as a product over the places with the exponents `m_w`). -/
theorem prod_lineRadius_pow_le {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) (hM : ∀ i, 0 ≤ M i) (hi₀ : 1 ≤ M i₀)
    (hfin : (latticeInterBody α M H).Finite) {N : ℝ}
    (hN : ((latticeInterBody α M H).ncard : ℝ) ≤ N) :
    ∏ w, lineRadius α M H i₀ w ^ InfinitePlace.mult w ≤
      N * Real.sqrt |(discr E : ℝ)| * (FractionalIdeal.absNorm (lineIdeal α M H hw) : ℝ) := by
  have hT1 : ∀ w, 1 ≤ lineRadius α M H i₀ w := one_le_lineRadius hw hM hi₀
  have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t ^ finrank ℚ E * ∏ w, lineRadius α M H i₀ w ^ InfinitePlace.mult w ≤
        N * Real.sqrt |(discr E : ℝ)| *
          (FractionalIdeal.absNorm (lineIdeal α M H hw) : ℝ) := by
    intro t ht
    have hex : ∀ w, ∃ c, InLine α M H i₀ c ∧ t * lineRadius α M H i₀ w < normAtPlace w c := by
      intro w
      have hlt : t * lineRadius α M H i₀ w < lineRadius α M H i₀ w := by
        nlinarith [hT1 w, ht.1, ht.2]
      have hne : ((fun c : mixedSpace E => normAtPlace w c) ''
          {c | InLine α M H i₀ c}).Nonempty := ⟨_, ⟨1, inLine_one α H hM hi₀, rfl⟩⟩
      obtain ⟨_, ⟨c, hc, rfl⟩, hc2⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨c, hc, hc2⟩
    choose μ hμ hμT using hex
    calc t ^ finrank ℚ E * ∏ w, lineRadius α M H i₀ w ^ InfinitePlace.mult w
        = ∏ w, (t * lineRadius α M H i₀ w) ^ InfinitePlace.mult w := by
          rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun w _ => (mul_pow _ _ _).symm
      _ ≤ ∏ w, normAtPlace w (μ w) ^ InfinitePlace.mult w := by
          refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
          · exact pow_nonneg (mul_nonneg ht.1.le (le_trans zero_le_one (hT1 w))) _
          · exact pow_le_pow_left₀ (mul_nonneg ht.1.le (le_trans zero_le_one (hT1 w)))
              (hμT w).le _
      _ ≤ _ := prod_normAtPlace_pow_le hw hfin hN μ hμ
  have hc : Filter.Tendsto
      (fun t : ℝ => t ^ finrank ℚ E * ∏ w, lineRadius α M H i₀ w ^ InfinitePlace.mult w)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (1 ^ finrank ℚ E * ∏ w, lineRadius α M H i₀ w ^ InfinitePlace.mult w)) :=
    ((continuous_pow _).mul continuous_const).continuousWithinAt.tendsto
  have : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
  have h := le_of_tendsto hc (eventually_nhdsWithin_of_forall key)
  rwa [one_pow, one_mul] at h

omit [NumberField E] in
/-- **Points of a multiple of the body.** If `z w_* = [x]` for a vector `x ∈ E^r` all of
whose conjugates are at most `s M_i` in coordinate `i` (so that `z w_* ∈ s𝒦`), then
`|σ z| ≤ s T_σ` at every embedding. -/
theorem apply_le_mul_lineRadius {α : (ι → E) →ₗ[E] K} {M : ι → ℝ} {H : ℝ} {i₀ : ι}
    (hw : wCls α M H i₀ ≠ 0) {s : ℝ} (hs : 0 < s) {x : ι → E} {z : E}
    (hx : ∀ i (σ : E →+* ℂ), ‖σ (x i)‖ ≤ s * M i)
    (hxz : (Submodule.Quotient.mk x : (ι → E) ⧸ relSpan α M H) = z • wCls α M H i₀)
    (w : InfinitePlace E) : w z ≤ s * lineRadius α M H i₀ w := by
  obtain ⟨t, ht⟩ : ∃ t : mixedSpace E, t = (fun _ => s⁻¹, fun _ => ((s⁻¹ : ℝ) : ℂ)) := ⟨_, rfl⟩
  have htn : ∀ v : InfinitePlace E, normAtPlace v t = s⁻¹ := fun v => by
    rw [ht, normAtPlace_real, abs_of_pos (inv_pos.2 hs)]
  have hin : InLine α M H i₀ (t * mixedEmbedding E z) := by
    refine ⟨t • toMixed x, fun i v => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, htn, toMixed_apply]
      have h1 : normAtPlace v (mixedEmbedding E (x i)) ≤ s * M i :=
        normAtPlace_mixedEmbedding_le (hx i) v
      calc s⁻¹ * normAtPlace v (mixedEmbedding E (x i)) ≤ s⁻¹ * (s * M i) :=
            mul_le_mul_of_nonneg_left h1 (inv_pos.2 hs).le
        _ = M i := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    · have hrel : z • (Pi.single i₀ 1 : ι → E) - x ∈ relSpan α M H := by
        have hxz' : (Submodule.Quotient.mk (z • (Pi.single i₀ 1 : ι → E)) :
            (ι → E) ⧸ relSpan α M H) = Submodule.Quotient.mk x := hxz.symm
        exact (Submodule.Quotient.eq _).1 hxz'
      have e : (t * mixedEmbedding E z) • (Pi.single i₀ 1 : ι → mixedSpace E) - t • toMixed x =
          t • toMixed (z • (Pi.single i₀ 1 : ι → E) - x) := by
        rw [toMixed_sub, toMixed_smul_single, smul_sub, mul_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (toMixed_mem_relSpanReal hrel)
  have h := normAtPlace_le_lineRadius hw hin w
  rw [map_mul, htn, normAtPlace_apply] at h
  calc w z = s * (s⁻¹ * w z) := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ ≤ s * lineRadius α M H i₀ w := mul_le_mul_of_nonneg_left h hs.le

end Volume

/-! ### The volume estimate with the parameters of the manuscript -/

section Explicit

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The class `w_i` is not zero when its evaluation `φ(w_i) = α e_i` is not zero. -/
theorem wCls_ne_zero {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    (α : (ι → E) →ₗ[E] W) (M : ι → ℝ) (H : ℝ) {i : ι} (hα : α (Pi.single i 1) ≠ 0) :
    wCls α M H i ≠ 0 := by
  intro h
  apply hα
  have h2 : evalQ α M H (wCls α M H i) = α (Pi.single i 1) := rfl
  rw [← h2, h, map_zero]

/-- **The volume estimate of Section 22.7 in the manuscript's parameters.** In the setting of
estimate (22.5) (`ncard_latticeInterBody_le_explicit`), with `E = ℚ(S)`, for a generator
`w_* = w_{i₀} ≠ 0` with `M_{i₀} ≥ 1`:
`∏_σ T_σ ≤ n e^{R⁷} √|disc E| N_E 𝔞`, the product over all embeddings `σ` of `E`. The
manuscript has the factor `exp(R⁷ + O(d log(2d)))`. -/
theorem prod_lineRadius_le_explicit {P : Finset K} {S : Set K} {κ R : ℝ} {d : ℕ}
    (hP : P.Nonempty) (hd : finrank ℚ (IntermediateField.adjoin ℚ S) ≤ d)
    (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R) (hR : 8 * (d : ℝ) ≤ R) (hκ : κ ≤ R ^ 4)
    (hK₀ : (#(P - P) : ℝ) ≤ Real.exp κ * #P)
    (hS : ∀ u ∈ S, u ≠ 0 ∧ rotHeight K u ≤ R ^ 2 ∧
      ∃ t : K, (#P : ℝ) * Real.exp (-R ^ 4) ≤ #(P ∩ P.image (fun x => u * x + t)))
    (β : ι → K) (M : ι → ℕ) (hB : prog β M ⊆ (P - P) + (P - P)) {H : ℝ}
    (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hstable :
      relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) H =
        relSpan (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) (H * Real.exp (2 * R ^ 3)))
    {i₀ : ι} (hi₀ : 1 ≤ M i₀)
    (hw : wCls (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
      (fun i => (M i : ℝ)) H i₀ ≠ 0) :
    ∏ σ : IntermediateField.adjoin ℚ S →+* ℂ,
        lineRadius (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β)
          (fun i => (M i : ℝ)) H i₀ (InfinitePlace.mk σ) ≤
      #P * Real.exp (R ^ 7) * Real.sqrt |(discr (IntermediateField.adjoin ℚ S) : ℝ)| *
        (FractionalIdeal.absNorm (lineIdeal
          (Fintype.linearCombination (IntermediateField.adjoin ℚ S) β) (fun i => (M i : ℝ)) H
          hw) : ℝ) := by
  obtain ⟨hfin, hN⟩ := ncard_latticeInterBody_le_explicit hP hd hr hR hκ hK₀ hS β M hB hH1 hH2
    hstable
  rw [prod_mk_embeddings_eq]
  exact prod_lineRadius_pow_le hw (fun i => Nat.cast_nonneg _) (by exact_mod_cast hi₀) hfin hN

end Explicit

end ArithmeticRigidity.AssertionB

/-
Parts III and IV of the paper: the constant `κ_K`, the statements of the theorems that the
rigidity theorems use, and the deduction of the Lean inputs `DenseSubsetBound`,
`DenseSubsetBoundGeneral`, `Gap` (`Inputs.lean`, `Price.lean`) from them.

Paper: `arithmetic-rigidity/hexagon/part1.tex` (labels `qr:`), `part4.tex` (labels `nc:`).

* `kappa K`      : the constant `κ_K` of `qr:eq:kappaintro` = `qr:eq:kappaK` = `nc:eq:kappaK`.
* `NcMainAt K`   : the lower bound of Theorem `nc:thm:main` (Part IV, every signature) for `K`.
* `KappaAtQω`, `KappaAtQi`, `CMGap`, `NonCMGap` : Theorem `qr:thm:gap` (a), (b), (c), i.e.
                   the evaluation at the two quadratic fields, Theorem `qr:thm:C` (first
                   sentence) and Theorem `nc:thm:kappa` (first sentence).

Proved here (no `sorry`):

* `msstar_of_ncMainAt`           : Theorem `nc:thm:main` for `K` gives `MS*(K, κ')` for every
                                   `κ' < κ_K` (the first assertion of `qr:thm:MSall`; the
                                   conversion of `δ` in its proof, and `nc:cor:MSstar`).
* `denseSubsetBoundGeneral_of_ncMain`, `gap_of_statements`, `denseSubsetBound_of_general`,
  `paper_inputs_of_partIV`       : the three inputs for the paper's `κ_K`.
* `inputs_of_minimal`            : the *minimal* target. The final theorems (`theoremD`,
                                   `theoremC`, Corollary E) only use
                                   `∃ κ, DenseSubsetBound κ ∧ Gap κ` and
                                   `∃ κ, DenseSubsetBoundGeneral κ ∧ Gap κ`, so `κ` may be
                                   chosen. `MS*` at `ℚ(ω)` below `c_△`, at `ℚ(i)` below `c_□`
                                   and at every other field below `1.066` suffice; the value of
                                   `κ_K` never has to be defined.

ISSUES (modelling choices; each was checked against the paper).

1. `F = K ∩ ℝ` is `realSubfield K.K`, the elements of `K` fixed by complex conjugation.
2. The paper's constant involves the primes of `F`. Here everything is expressed by primes
   of `K`, to avoid an `Algebra F K` structure between two subfields of `ℂ`:
   * a prime `𝔓` of `𝒪_K` lies over a prime of `F` that ramifies in `K` iff conjugation acts
     trivially on `𝒪_K/𝔓`, i.e. `conj x - x ∈ 𝔓` for all `x ∈ 𝒪_K` (the inertia group of `𝔓`
     in the quadratic Galois extension `K/F` is the whole group); there is one such `𝔓` over
     each ramified `𝔭`, and `N𝔓 = N𝔭`. So `r = #{𝔓 : IsRamifiedPrime}`;
   * a prime `𝔓` with `conj 𝔓 = 𝔓` lies over a ramified or an inert `𝔭`, and in the inert
     case `N𝔓 = N𝔭²`. So
     `E = ∏_{𝔭 ram} (1 - N𝔭⁻¹)⁻¹ ∏_{𝔭 inert} (1 - N𝔭⁻²)⁻¹ = ∏_{𝔓 = conj 𝔓} (1 - N𝔓⁻¹)⁻¹`.
     The product is a `tprod` over the conjugation-stable primes; that it converges
     (it does, absolutely) is not proved here.
3. `L(1, χ)` is defined as `ρ_K / ρ_F`, the quotient of the residues of the Dedekind zeta
   functions (the paper's item (CNF): `ζ_K = ζ_F L(·, χ)`), and the residues are Mathlib's
   `NumberField.dedekindZeta_residue`, which is *defined* by the class number formula and
   proved to be the residue (`tendsto_sub_one_mul_dedekindZeta_nhdsGT`). So no Hecke
   character is needed to state `κ_K`.
4. `|d_F| N𝔡` is written `|d_K| / |d_F|` (the paper's `|d_K| = d_F² N𝔡`).
5. The signature `(e, l, s)`: `l = r₁(K)/2`, `s = r₂(F)`, `e = r₁(F) - l` (natural-number
   division and subtraction; `r₁(K) = 2l` and `r₁(F) = e + l` in the paper's notation).
   `K` is CM iff `l = s = 0`, i.e. `r₁(K) = 0` and `r₂(F) = 0`.
6. In `NcMainAt` the radii are indexed by the embeddings `K → ℂ` and equal at conjugate
   embeddings (as in `MSstar`), not by the places; `x(R) = ∏_σ R_σ` over the embeddings, and
   `vol 𝔅(R) / covol(𝔞) = (2π)^{e+2s} 4^l x(R) / (√|d_K| N𝔞)` with `e + 2s = r₂(K)`,
   `4^l = 2^{r₁(K)}` (the formula in the proof of `nc:cor:MSstar`). The assertion that `n₁`
   depends on `𝔞` only through its class is not stated (it is not used by the inputs).
7. `2^{1-r}` is a `zpow` with exponent `1 - r ∈ ℤ`.
-/
import ArithmeticRigidity.Price
import ArithmeticRigidity.Constants
import ArithmeticRigidity.Geometry

open NumberField

namespace ArithmeticRigidity
namespace PartIII

/-! ## The field `F = K ∩ ℝ` -/

/-- `F = K ∩ ℝ`: the elements of `K` fixed by complex conjugation. -/
def realSubfield (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ where
  carrier := {z | z ∈ K ∧ (starRingEnd ℂ) z = z}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [map_mul, ha', hb']⟩
  one_mem' := ⟨one_mem _, map_one _⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [map_add, ha', hb']⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, by simp⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨inv_mem ha, by rw [map_inv₀, ha']⟩

theorem mem_realSubfield {K : IntermediateField ℚ ℂ} {z : ℂ} :
    z ∈ realSubfield K ↔ z ∈ K ∧ (starRingEnd ℂ) z = z := Iff.rfl

theorem realSubfield_le (K : IntermediateField ℚ ℂ) : realSubfield K ≤ K := fun _ h => h.1

/-- The elements of `F` are real. -/
theorem im_eq_zero_of_mem_realSubfield {K : IntermediateField ℚ ℂ} {z : ℂ}
    (h : z ∈ realSubfield K) : z.im = 0 :=
  Complex.conj_eq_iff_im.1 h.2

theorem realSubfield_finite (K : IntermediateField ℚ ℂ) (h : FiniteDimensional ℚ K) :
    FiniteDimensional ℚ (realSubfield K) := by
  have := h
  exact Submodule.finiteDimensional_of_le
    (show (realSubfield K).toSubalgebra.toSubmodule ≤ K.toSubalgebra.toSubmodule from
      realSubfield_le K)

/-- The field `F = K ∩ ℝ` of a `CField`. -/
def _root_.ArithmeticRigidity.CField.F (K : CField) : IntermediateField ℚ ℂ := realSubfield K.K

theorem _root_.ArithmeticRigidity.CField.F_finite (K : CField) : FiniteDimensional ℚ K.F :=
  realSubfield_finite K.K K.finite

/-- A `CField` is a number field (local instance; `NumberField` is a `Prop`, so this agrees
with the instance `numberFieldOfFinite K.K K.finite` used in `Price.lean`). -/
theorem numberField_K (K : CField) : NumberField K.K := numberFieldOfFinite K.K K.finite

/-- `F = K ∩ ℝ` is a number field. -/
theorem numberField_F (K : CField) : NumberField K.F := numberFieldOfFinite K.F K.F_finite

attribute [local instance] numberField_K numberField_F

/-! ## The signature -/

/-- `l`, the number of Lorentzian places of `F` (real places of `F` with two real places of `K`
above): half the number of real places of `K`. -/
noncomputable def sigL (K : CField) : ℕ :=
  InfinitePlace.nrRealPlaces K.K / 2

/-- `s`, the number of complex places of `F`. -/
noncomputable def sigS (K : CField) : ℕ :=
  InfinitePlace.nrComplexPlaces K.F

/-- `e`, the number of Euclidean places of `F` (real places of `F` with a complex place of `K`
above): the number of real places of `F` minus `l`. -/
noncomputable def sigE (K : CField) : ℕ :=
  InfinitePlace.nrRealPlaces K.F - sigL K

/-- `K` is a CM field: `l = s = 0` (`K` has no real place and `F` no complex place). -/
def IsCM (K : CField) : Prop := sigL K = 0 ∧ sigS K = 0

/-! ## Primes -/

/-- The prime `𝔓` of `𝒪_K` is stable under complex conjugation (it lies over a prime of `F`
that is ramified or inert in `K`). -/
def IsConjStablePrime (K : CField)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) : Prop :=
  ∀ x ∈ 𝔓.asIdeal, ∃ y ∈ 𝔓.asIdeal, ((y : K.K) : ℂ) = (starRingEnd ℂ) ((x : K.K) : ℂ)

/-- The prime `𝔓` of `𝒪_K` lies over a prime of `F` that ramifies in `K`: complex conjugation
acts trivially on `𝒪_K / 𝔓`. -/
def IsRamifiedPrime (K : CField)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) : Prop :=
  ∀ x : 𝓞 K.K, ∃ y ∈ 𝔓.asIdeal,
    ((y : K.K) : ℂ) = (starRingEnd ℂ) ((x : K.K) : ℂ) - ((x : K.K) : ℂ)

/-- `r`, the number of finite primes of `F` that ramify in `K`. -/
noncomputable def numRam (K : CField) : ℕ := Set.ncard {𝔓 | IsRamifiedPrime K 𝔓}

/-- `E = ∏_{𝔭 ramified} (1 - N𝔭⁻¹)⁻¹ ∏_{𝔭 inert} (1 - N𝔭⁻²)⁻¹`, written as the product of
`(1 - N𝔓⁻¹)⁻¹` over the primes `𝔓` of `K` that are stable under conjugation (ISSUES 2). -/
noncomputable def eulerE (K : CField) : ℝ :=
  ∏' 𝔓 : {𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K) // IsConjStablePrime K 𝔓},
    (1 - ((Ideal.absNorm 𝔓.1.asIdeal : ℕ) : ℝ)⁻¹)⁻¹

/-! ## The constant `κ_K` -/

/-- `ρ_K`, the residue of `ζ_K` at `1`. -/
noncomputable def residueK (K : CField) : ℝ :=
  dedekindZeta_residue K.K

/-- `ρ_F`, the residue of `ζ_F` at `1`. -/
noncomputable def residueF (K : CField) : ℝ :=
  dedekindZeta_residue K.F

/-- `|d_K|`. -/
noncomputable def absDiscrK (K : CField) : ℝ :=
  |(NumberField.discr K.K : ℝ)|

/-- `|d_F|`. -/
noncomputable def absDiscrF (K : CField) : ℝ :=
  |(NumberField.discr K.F : ℝ)|

/-- `L(1, χ) = ρ_K / ρ_F` for the quadratic character `χ` of `K/F`. -/
noncomputable def LOneChi (K : CField) : ℝ := residueK K / residueF K

/-- `β_K = 2^{1-r} √(L(1,χ) E / (π ρ_F))` (`qr:eq:mK`, `nc:eq:mK`). -/
noncomputable def betaK (K : CField) : ℝ :=
  (2 : ℝ) ^ (1 - (numRam K : ℤ)) * Real.sqrt (LOneChi K * eulerE K / (Real.pi * residueF K))

/-- The constant `κ_K = β_K (2/π)^e (3/π)^s √(|d_F| N𝔡)` of the paper (`qr:eq:kappaintro`,
`qr:eq:kappaK`, `nc:eq:kappaK`), with `|d_F| N𝔡 = |d_K| / |d_F|`. -/
noncomputable def kappa (K : CField) : ℝ :=
  betaK K * (2 / Real.pi) ^ sigE K * (3 / Real.pi) ^ sigS K *
    Real.sqrt (absDiscrK K / absDiscrF K)

theorem betaK_nonneg (K : CField) : 0 ≤ betaK K :=
  mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)

theorem kappa_nonneg (K : CField) : 0 ≤ kappa K := by
  unfold kappa
  have hpi := Real.pi_pos
  have h1 : 0 ≤ (2 / Real.pi) ^ sigE K := by positivity
  have h2 : 0 ≤ (3 / Real.pi) ^ sigS K := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (betaK_nonneg K) h1) h2) (Real.sqrt_nonneg _)

/-! ## The statements of Parts I and IV that the rigidity theorems use -/

/-- The lower bound of **Theorem `nc:thm:main`** (Part IV; for a CM field it is also Theorem
`cm:thm:main` of Part III) for the field `K`: for every fractional ideal `𝔞`, `δ > 0` and
`τ₀ ∈ (0, 1)` there is `n₁` such that for all radii `R` and all `S ⊆ M(𝔞, R)` with
`|S| ≥ max (n₁, δ vol 𝔅(R) / covol(𝔞))` one has `D(S) ≥ (1 - τ₀) κ_K |S| / √(log |S|)`.
Here `vol 𝔅(R) / covol(𝔞) = (2π)^{r₂(K)} 2^{r₁(K)} ∏_σ R_σ / (√|d_K| N𝔞)` (ISSUES 6). -/
def NcMainAt (K : CField) : Prop :=
  ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ∀ δ : ℝ, 0 < δ →
    ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < 1 →
    ∃ n₁ : ℕ, ∀ (R : (K.K →+* ℂ) → ℝ) (S : Finset ℂ), IsRadii K.K R →
      (S : Set ℂ) ⊆ modelSet K.K 𝔞 R → n₁ ≤ S.card →
      δ * ((2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K.K *
            (2 : ℝ) ^ InfinitePlace.nrRealPlaces K.K * ((∏ σ : K.K →+* ℂ, R σ) /
              ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)) / Real.sqrt (absDiscrK K)) ≤ S.card →
      (1 - τ₀) * kappa K * S.card / Real.sqrt (Real.log S.card) ≤ D S

/-- **Theorem `nc:thm:main`**, lower bound, all fields. -/
def NcMain : Prop := ∀ K : CField, NcMainAt K

/-- Theorem `qr:thm:gap` (a), first half: `κ_{ℚ(√-3)} = c_△`. -/
def KappaAtQω : Prop := ∀ K : CField, K.K = Qω → kappa K = cTri

/-- Theorem `qr:thm:gap` (a), second half: `κ_{ℚ(i)} = c_□`. -/
def KappaAtQi : Prop := ∀ K : CField, K.K = Qi → kappa K = cSq

/-- **Theorem `qr:thm:C`**, first sentence (= `qr:thm:gap` (b)): `c_K ≥ 1.066` for every CM
field other than `ℚ(√-3)` and `ℚ(i)`. -/
def CMGap : Prop := ∀ K : CField, IsCM K → K.K ≠ Qω → K.K ≠ Qi → 1.066 ≤ kappa K

/-- Remark `qr:rem:shortgap`: `c_K > 1` for every CM field other than `ℚ(√-3)` and `ℚ(i)`
(no numerical tables; enough for the rigidity theorems, which only need `κ_K ≥ c_□`). -/
def CMGapWeak : Prop := ∀ K : CField, IsCM K → K.K ≠ Qω → K.K ≠ Qi → 1 < kappa K

/-- **Theorem `nc:thm:kappa`**, first sentence (= `qr:thm:gap` (c)): `κ_K² ≥ 1.307` for every
field that is not CM. -/
def NonCMGap : Prop := ∀ K : CField, ¬ IsCM K → 1.307 ≤ kappa K ^ 2

/-! ## Deductions -/

/-- The trivial case of `MS*`: a constant `κ ≤ 0`. -/
theorem msstar_of_nonpos (K : CField) {κ : ℝ} (hκ : κ ≤ 0) : MSstar K κ := by
  intro 𝔞 _ δ' _
  refine ⟨0, fun R S _ _ _ _ => ?_⟩
  have h1 : κ * (S.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ (Nat.cast_nonneg _)
  exact (div_nonpos_of_nonpos_of_nonneg h1 (Real.sqrt_nonneg _)).trans (Nat.cast_nonneg _)

/-- Theorem `nc:thm:main` for `K` gives `MS*(K, κ')` for every `κ' < κ_K`: the first
assertion of Theorem `qr:thm:MSall` (and Corollary `nc:cor:MSstar`). The proof is the paper's:
`τ₀ = 1 - κ'/κ_K` and `δ = δ' √|d_K| (2π)^{-e-2s} 4^{-l}`. -/
theorem msstar_of_ncMainAt (K : CField) (h : NcMainAt K) {κ' : ℝ} (hκ' : κ' < kappa K) :
    MSstar K κ' := by
  rcases le_or_gt κ' 0 with h0 | h0
  · exact msstar_of_nonpos K h0
  have hκ : 0 < kappa K := h0.trans hκ'
  intro 𝔞 h𝔞 δ' hδ'
  set c : ℝ := (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K.K *
    (2 : ℝ) ^ InfinitePlace.nrRealPlaces K.K with hc
  have hcpos : 0 < c := by
    have := Real.pi_pos
    positivity
  have hd : 0 < absDiscrK K := by
    unfold absDiscrK
    exact abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.K))
  have hsd : 0 < Real.sqrt (absDiscrK K) := Real.sqrt_pos.2 hd
  have hτ0 : 0 < 1 - κ' / kappa K := by
    rw [sub_pos, div_lt_one hκ]; exact hκ'
  have hτ1 : 1 - κ' / kappa K < 1 := by
    have : 0 < κ' / kappa K := div_pos h0 hκ
    linarith
  obtain ⟨n₁, hn₁⟩ := h 𝔞 h𝔞 (δ' * Real.sqrt (absDiscrK K) / c)
    (div_pos (mul_pos hδ' hsd) hcpos) (1 - κ' / kappa K) hτ0 hτ1
  refine ⟨n₁, fun R S hR hS hcard hdens => ?_⟩
  have key := hn₁ R S hR hS hcard ?_
  · have e : (1 - (1 - κ' / kappa K)) * kappa K = κ' := by
      field_simp
      ring
    rwa [e] at key
  · have e2 : ∀ q : ℝ, δ' * Real.sqrt (absDiscrK K) / c * (c * q / Real.sqrt (absDiscrK K))
        = δ' * q := by
      intro q
      field_simp
    rw [e2, ← mul_div_assoc]
    exact hdens

/-- **The first assertion of Theorem `qr:thm:MSall`** for the paper's constant, from
Theorem `nc:thm:main`: this is the input `DenseSubsetBoundGeneral`. -/
theorem denseSubsetBoundGeneral_of_ncMain (h : NcMain) : DenseSubsetBoundGeneral kappa :=
  fun K _ hκ' => msstar_of_ncMainAt K (h K) hκ'

/-- **Theorem `qr:thm:gap`** (= Theorem B) from its three parts: this is the input `Gap`. -/
theorem gap_of_statements (hω : KappaAtQω) (hi : KappaAtQi) (hcm : CMGap) (hnc : NonCMGap) :
    Gap kappa := by
  refine ⟨hω, hi, fun K h1 h2 => ?_⟩
  by_cases hK : IsCM K
  · exact hcm K hK h1 h2
  · have h2 := hnc K hK
    have h0 := kappa_nonneg K
    by_contra hlt
    rw [not_le] at hlt
    nlinarith

/-- Theorem A for `𝔞 = 𝒪_K` and equal radii (`DenseSubsetBound`) is a case of the statement for
all ideals and radii (`DenseSubsetBoundGeneral`), for any nonnegative `κ`: take `𝔞 = 𝒪_K`,
`R_σ = R` for all `σ`, `δ' = δ` and `κ' = (1 - τ) κ_K`. -/
theorem denseSubsetBound_of_general {κ : CField → ℝ} (h0 : ∀ K, 0 ≤ κ K)
    (h : DenseSubsetBoundGeneral κ) : DenseSubsetBound κ := by
  intro K δ τ hδ hτ
  have hms : MSstar K ((1 - τ) * κ K) := by
    rcases le_or_gt ((1 - τ) * κ K) 0 with hle | hgt
    · exact msstar_of_nonpos K hle
    · apply h K
      have hκ : 0 < κ K := by
        rcases (h0 K).eq_or_lt with h | h
        · rw [← h] at hgt; simp at hgt
        · exact h
      nlinarith
  obtain ⟨n₁, hn₁⟩ := hms 1 one_ne_zero δ hδ
  refine ⟨n₁, fun R S hR hS hcard hdens => ?_⟩
  refine hn₁ (fun _ => R) S ⟨fun _ => hR, fun _ => rfl⟩ ?_ hcard ?_
  · intro z hz
    obtain ⟨hmem, hint, hσ⟩ := hS hz
    refine ⟨hmem, ?_, hσ⟩
    rw [FractionalIdeal.mem_one_iff]
    have hint' : IsIntegral ℤ (⟨z, hmem⟩ : K.K) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := K.K) (B := ℂ) (x := ⟨z, hmem⟩)).1 hint
    exact ⟨⟨⟨z, hmem⟩, hint'⟩, rfl⟩
  · rw [Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card,
      FractionalIdeal.absNorm_one]
    simpa [CField.degree] using hdens

/-- Every `κ` with the values of `Gap` is positive. -/
theorem pos_of_gap {κ : CField → ℝ} (hB : Gap κ) (K : CField) : 0 < κ K := by
  by_cases h1 : K.K = Qω
  · rw [hB.1 K h1]; exact cTri_pos
  by_cases h2 : K.K = Qi
  · rw [hB.2.1 K h2]; exact cTri_pos.trans cTri_lt_cSq
  · have := hB.2.2 K h1 h2
    linarith

/-- **The three inputs of the rigidity theorems from Part IV and Theorem B**, for the paper's
constant `κ_K`: Theorem `nc:thm:main` (all fields), the evaluation of `κ_K` at `ℚ(√-3)` and
`ℚ(i)`, Theorem `qr:thm:C` and Theorem `nc:thm:kappa` give `DenseSubsetBound κ`,
`DenseSubsetBoundGeneral κ` and `Gap κ`. These replace the `sorry`s
`paper_dense_subsets_and_gap` (`Inputs.lean`) and `paper_dense_subsets_general`
(`Price.lean`). -/
theorem paper_inputs_of_partIV (hmain : NcMain) (hω : KappaAtQω) (hi : KappaAtQi)
    (hcm : CMGap) (hnc : NonCMGap) :
    DenseSubsetBound kappa ∧ DenseSubsetBoundGeneral kappa ∧ Gap kappa :=
  have hG := denseSubsetBoundGeneral_of_ncMain hmain
  ⟨denseSubsetBound_of_general kappa_nonneg hG, hG, gap_of_statements hω hi hcm hnc⟩

/-! ## The minimal target

The final theorems use the inputs only through `∃ κ, DenseSubsetBound κ ∧ Gap κ` and
`∃ κ, DenseSubsetBoundGeneral κ ∧ Gap κ`. So the function `κ` may be chosen, and the exact
constant `κ_K` and its sharpness are not needed: lower bounds with the constants `c_△`, `c_□`
and `1.066` suffice. -/

theorem Qi_ne_Qω : Qi ≠ Qω := by
  intro h
  have hI : Complex.I ∈ Qω := by
    rw [← h]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  obtain ⟨p, q, hpq⟩ := exists_rat_of_mem_Qω hI
  have him := congrArg Complex.im hpq
  simp [ω] at him
  have hirr : Irrational (Real.sqrt 3) := by
    have := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
    simpa using this
  have hq : (q : ℝ) ≠ 0 := by
    rintro hq0
    rw [hq0] at him
    simp at him
  apply hirr
  refine ⟨2 / q, ?_⟩
  push_cast
  field_simp
  linarith

open Classical in
/-- The constant function of the minimal target: `c_△` at `ℚ(ω)`, `c_□` at `ℚ(i)`, `1.066`
at every other field. -/
noncomputable def kappaMin (K : CField) : ℝ :=
  if K.K = Qω then cTri else if K.K = Qi then cSq else 1.066

theorem gap_kappaMin : Gap kappaMin := by
  refine ⟨fun K h => ?_, fun K h => ?_, fun K h1 h2 => ?_⟩
  · simp [kappaMin, h]
  · have : K.K ≠ Qω := fun h' => Qi_ne_Qω (h.symm.trans h')
    unfold kappaMin
    rw [if_neg this, if_pos h]
  · simp [kappaMin, h1, h2]

/-- **The minimal target.** If `MS*(K, κ')` holds for `K = ℚ(ω)` and `κ' < c_△` (Part II for
`ℤ[ω]` and Remark `qr:rem:quadraticMS`), for `K = ℚ(i)` and `κ' < c_□` (Part II for `ℤ[i]`),
and for every other field and `κ' < 1.066` (Theorem `nc:thm:main` with *any* lower bound
`≥ 1.066` for its constant), then the three inputs hold for `kappaMin`, and the `sorry`s
`paper_dense_subsets_and_gap`, `paper_dense_subsets_general` are discharged. -/
theorem inputs_of_minimal
    (hω : ∀ K : CField, K.K = Qω → ∀ κ' : ℝ, κ' < cTri → MSstar K κ')
    (hi : ∀ K : CField, K.K = Qi → ∀ κ' : ℝ, κ' < cSq → MSstar K κ')
    (hother : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ') :
    DenseSubsetBound kappaMin ∧ DenseSubsetBoundGeneral kappaMin ∧ Gap kappaMin := by
  have hG : DenseSubsetBoundGeneral kappaMin := by
    intro K κ' hκ'
    by_cases h1 : K.K = Qω
    · exact hω K h1 κ' (by simpa [kappaMin, h1] using hκ')
    by_cases h2 : K.K = Qi
    · refine hi K h2 κ' ?_
      unfold kappaMin at hκ'
      rwa [if_neg h1, if_pos h2] at hκ'
    · exact hother K h1 h2 κ' (by simpa [kappaMin, h1, h2] using hκ')
  exact ⟨denseSubsetBound_of_general (fun K => (pos_of_gap gap_kappaMin K).le) hG, hG,
    gap_kappaMin⟩

/-- The same with the paper's theorems for the fields other than `ℚ(ω)`, `ℚ(i)`: Theorem
`nc:thm:main` at these fields and the two lower bounds for `κ_K`. The evaluation of `κ_K` at
the two quadratic fields is not needed. -/
theorem inputs_of_partII_and_partIV
    (hω : ∀ K : CField, K.K = Qω → ∀ κ' : ℝ, κ' < cTri → MSstar K κ')
    (hi : ∀ K : CField, K.K = Qi → ∀ κ' : ℝ, κ' < cSq → MSstar K κ')
    (hmain : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → NcMainAt K)
    (hcm : CMGap) (hnc : NonCMGap) :
    DenseSubsetBound kappaMin ∧ DenseSubsetBoundGeneral kappaMin ∧ Gap kappaMin := by
  refine inputs_of_minimal hω hi fun K h1 h2 κ' hκ' => ?_
  refine msstar_of_ncMainAt K (hmain K h1 h2) (lt_of_lt_of_le hκ' ?_)
  by_cases hK : IsCM K
  · exact hcm K hK h1 h2
  · have h2 := hnc K hK
    have h0 := kappa_nonneg K
    by_contra hlt
    rw [not_le] at hlt
    nlinarith

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms paper_inputs_of_partIV
#print axioms inputs_of_partII_and_partIV
end AxiomCheck

/-
# Part IV, general setting: the objects of Theorem `nc:thm:main`

Paper: `arithmetic-rigidity/hexagon/part4.tex` (labels `nc:`), which cites lemmas of
`part3.tex` (`cm:`) and `part2.tex` (`ds:`) "by transfer". Theorem `nc:thm:main` is the
dense-subset theorem for the model sets of every conjugation-stable non-real number field
`K ⊂ ℂ` with real subfield `F = K ∩ ℝ`, in every signature `(e, l, s)`. Its Lean statement is
`PartIII.NcMainAt K` (`PartIII/Statements.lean`); with the gap `κ_K ≥ 1.066` it gives the one
remaining statement `OtherFields` of `Summary.lean`.

## Files (`ArithmeticRigidity/PartIV/Setting*.lean`, namespace `ArithmeticRigidity.PartIV`)

* `Setting.lean` (this file): `K/F`, conjugation `tau`, the relative norm `relNorm : K → F`
  and `relNormO : 𝒪_K → 𝒪_F`, `U1`; the archimedean side (`K_ℝ = mixedSpace K`, `box`,
  `modelSetK`, `normInf : K_ℝ → F_ℝ`, the three kinds of places, types `typeAt`, the sets
  `typeBox = 𝔗_c`, `typeBoxAway = 𝔗_c^{η₀}`, balanced radii); norms and fibres (`normSetA = 𝒩_𝔞`,
  `fibre = Φ_ν`, `rStar = r_*`, `normCount`); finite places (`kindOf`, `localDensity`,
  `levelFactor`: the local factors at level `M` as a `NormFactor`); the pairing, the dual
  lattice, major arcs, truncated fibre sums, cells.
* `SettingAdelic.lean`: `𝔫₀ = N_{K/F}𝔞`, the groups `𝔞̂`, `𝔫̂₀`, `G = K_ℝ × 𝔞̂`, the local norm
  measures `sn`, the fibre measures `sigma` and `Psi`.
* `SettingStatements.lean`: the section-level statements, each a `def … : Prop` tagged with its
  label; and `ncMainAt_of_balanced` (Section `nc:sub:reductions`, proved).
* `SettingMain.lean`: `ncMainBalanced_of_limit` (the last step of the proof of
  `nc:thm:main`, with the constant, proved) and the skeleton `ncMainAt_of_sections`.
* `SettingGauss.lean`: for `K = ℚ(i)` the general definitions are those of Part II.

Proved in this file (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):
`modelSet_eq` (the model set here is `modelSet` of `Price.lean`), `normInf_mixedEmbedding`
(`𝐍(z) = N(z)`), `typeAt_relNorm` (`t_R(N d) = 𝐍(d/R)`), `D_eq_ncard_normsOf` (`nc:eq:DS`),
`exists_ext`, `relNormO_add_mul` (the norm is defined modulo `M`).

## Porting plan (Gaussian file → Part IV file to be written)

| Part II (`ℤ[i]`) | Part IV | what changes |
|---|---|---|
| `Reduction.lean`, `ReductionProofs.lean` (`ds:lem:red`, major arcs) | `PartIV/Reduction.lean`: `ReductionLemma`, `OrbitCount`, the identity `nc:lem:identity` | Fourier analysis on `K_ℝ/𝔞*` (torus of dimension `2g`) instead of `ℂ/ℤ[i]`; fibres are infinite, so the fibre sum is truncated to `𝔅(3R)` and normalised by `r_*`; the factor `L_3(η₀)`; types near `0` at non-Euclidean places are discarded. New: Lemma `nc:lem:U1`, `nc:lem:orbit` (units of infinite order: Dirichlet's theorem for `U¹`, lattice `Λ ⊂ ℝ^k`). `ds:lem:HR` is not used. |
| `NormKneser.lean`, `NormKneserAux.lean`, `BrunnMinkowski.lean` | `PartIV/NormKneser*.lean`: `NormKneserLevel`, `NormKneserInf`; `PartIV/TwoSet*.lean` (in progress elsewhere) | see "Local factors" below; new mathematics: the two-set inequalities with constants `1` and `6/π` (`nc:lem:twoset`(b), (c)), and the induction over several infinite places |
| `LocalGlobal*.lean`, `LocalDensity*.lean`, `GaussDensity.lean` (Theorem P, Landau) | `PartIV/NormsByType*.lean`: `TheoremEQ`, `LemmaT`, `LocalNorms`, `HasseIntegral` | the largest new piece: Hecke `L`-functions of `F` with Grössencharacters, Delange, Hasse; ideal classes of `F` (`h_F > 1`), the compact group `𝕋_F = F¹_ℝ/U` (regulator of `F`), signs and arguments at infinity, the group `𝒢` (`nc:lem:integral`), ramified primes above `2` (the conductor exponent `f_v` of `η_v`) |
| `FibreSums.lean`, `FibreSumsProofs.lean`, `LemmaR*.lean` | `PartIV/FibreSums*.lean`, `PartIV/LemmaR*.lean`: `TheoremE`, `LemmaR`, `CountingBound`, Lemma `nc:lem:X`, `nc:lem:reduced` | ideal lattices instead of `ℤ²`; reduced bases; reduced representatives of `U¹`-orbits; boxes with interval factors; Mertens for `K`; the group `𝒢` in Lemma G |
| `Fibres.lean`, `FibresProofs.lean`, `PropF*.lean` | `PartIV/Fibres*.lean`, `PartIV/PropF*.lean`: `FibrePropsA/B/C`, `PropositionN`, `PropositionF` | the fibre measure at infinity is an infinite Haar measure on `K¹_ℝ` normalised by `U¹` (relative regulator `ℛ`); equidistribution on the compact group `(K¹_ℝ × Γ_f)/U¹`; Stone–Weierstrass instead of Fejér |
| `MainProof.lean`, `MainProofAux.lean`, `MainProofCounting.lean`, `Assembly.lean` | `PartIV/MainProof*.lean`: `Step0`, `BoxCount`, `LimitStep` | lattice `𝔞 ⊂ ℝ^{2g}`, boxes instead of discs; the last step is done (`SettingMain.lean`) |
| `Final.lean` | `PartIV/Final.lean` | the classical hypotheses: Hecke (two forms), Delange, Hasse, Mertens for `K`, Dirichlet (Mathlib), Brunn–Minkowski (proved) |

The constants `2^l 6^s`: they appear only through `cInf = (4/π)^e (6/π)^s` in
`NormKneserInf`/`PropositionN` and the identity `kappa_eq` (`SettingMain.lean`):
`κ_K = (β_K / covol 𝔫₀) · c_∞ · covol 𝔞`.

## Local factors: is `NormFactor` general enough?

* `PartII.NormKneser.NormFactor` (a finite abelian group `Λ`, a finite set `T`, a map `N`,
  weights) **is** general enough for the finite places: `levelFactor K M` below is the factor
  `𝒪_K/M → 𝒪_F/M`, and Theorem `cm:thm:NK` is `NormKneserLevel` (its `OneSet` for all `M`).
  `NormFactor.prod`, `NormFactor.pi`, `OneSet.prod`, `oneSet_pi`, `layerCake` are generic and
  can be used as they are.
* `PartII.NormKneser.LocalFactor` is **not**: it is a quadratic extension of `ℚ_p` given by
  integers `t, n`, with `Λ/p^K = (ℤ/p^K)²` and `T = ℤ/p^K`. For a prime `v` of `F` one needs
  `𝒪_v/𝔭_v^K` (a finite chain ring with residue field of `q_v` elements) in place of
  `ZMod (p^K)`: `zmod_chain`, `zmod_assoc_pow`, `card_fibre_mul`, `lem_local_a/b/c`, `lem_L`
  must be redone with `p` replaced by `q_v` and "integer `t, n`" by a generator of
  `𝒪_{K,v}` over `𝒪_v` (which exists locally). The split case (`mulDiff`, `split_card`) is
  already written for a general finite commutative chain ring `R`.
* For the infinite places `NormFactor` is **not** enough once `F` has two or more infinite
  places (always the case when `K` is not CM, since `e ≥ 1`): `thm_NKinf_level` adds one factor
  `ℂ` to a *finite* factor. The induction of Theorem `nc:thm:NKinf` adds one place at a time to
  `K_{P'} × 𝔞̂_M`, which is no longer finite. What is needed is `layerCake` for a measure space
  `Y` in place of the finite group `Λ` (Fubini and the layer cake formula, as in the paper's
  proof), with the hypothesis "sets of level `M` with compact windows".

## ISSUES (modelling choices, and places where the paper had to be interpreted)

1. **Radii.** The paper indexes radii by the places of `K`; here, as in `MSstar` and
   `NcMainAt`, by the embeddings `K → ℂ`, equal at conjugate embeddings (`IsRadii`).
   `x(R) = ∏_σ R_σ^{n_σ}` is the product over all embeddings (`xR`).
2. **`K_ℝ` and `F_ℝ`** are Mathlib's `mixedSpace` (coordinates indexed by places, one chosen
   embedding at each complex place), with Mathlib's `volume`. This is the paper's Lebesgue
   measure on `ℂ^e × (ℝ²)^l × (ℂ²)^s`: `vol 𝔅(R) = π^{r₂(K)} 2^{r₁(K)} x(R)` and
   `covol 𝔞 = 2^{-r₂(K)} √|d_K| N𝔞` (Mathlib's `covolume_idealLattice`). `volBox`, `covolA`,
   `covolN` are *defined by these formulas*; that they are the volumes is not proved here.
3. **`𝐍 : K_ℝ → F_ℝ`** needs, for each embedding `ρ` of `F`, the two embeddings of `K` above it.
   `extEmb` chooses one (`σ_ρ`), `extEmb'` is `σ_ρ ∘ τ`. `normInf`, `Xrad`, `typeAt` are
   symmetric in the two, so nothing depends on the choice (not proved). At a real place the
   coordinate is the real part of the product (it is real: `normInf_mixedEmbedding`).
4. **Kinds of places** are defined without a choice: `ρ` is Lorentzian if a real place of `K`
   lies above it, Euclidean if it is real and not Lorentzian. `numE`, `numL`, `numS` count
   them; `sigE`, `sigL`, `sigS` of `Statements.lean` are defined by `r₁`, `r₂`. That the two
   agree and `r₁(K) = 2l`, `r₂(K) = e + 2s` is the `Prop` `SignatureAgrees`; it is a hypothesis
   of the skeleton and is proved only for `ℚ(i)` (`SettingGauss.lean`).
5. **The relative norm** is `z · τz` (the paper's definition). Its identification with
   `Algebra.norm F` is not needed and not proved. No `Algebra F K` instance is declared (two
   subfields of `ℂ`); the inclusion is the ring homomorphism `incl`.
6. **Primes** of `F` are split / ramified / inert by the primes of `K` above them and
   `IsConjStablePrime`, `IsRamifiedPrime` of `Statements.lean` (`kindOf`). Not proved: that every
   prime of `F` has a prime of `K` above it and that the three kinds are what they should be.
7. **Balanced radii** depend on a constant `c = c_K`. Statements "uniformly over balanced
   radii" (`TheoremEQ`, `LemmaT`, `BoxCount`, `Step0`, `PropLimit`) take `c` as a parameter and
   are meant for the `c` of `Balancing`. The paper fixes `c_K` once; its proofs do not depend
   on the value.
8. `levelFactor` is stated for `𝔞 = 𝒪_K` (locally every `𝔞_v` is `α_v 𝒪_{K,v}`). The weight
   uses `|densityM|` so that nonnegativity needs no proof; `densityM > 0`.
9. `rStar` is `Set.ncard` of the set of orbits (`0` if infinite; finiteness is `FibreFinite`).
10. `IsCell`: "interval" is an order-connected bounded set; empty intervals are allowed.
-/
import ArithmeticRigidity.PartIII.Statements
import ArithmeticRigidity.PartII.NormKneser
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace ArithmeticRigidity
namespace PartIV

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## 1. The quadratic extension `K / F`, conjugation, relative norm -/

/-- `τ`: complex conjugation restricted to `K` (Section `nc:sub:setting`). -/
def tau (K : CField) : K.K ≃+* K.K where
  toFun z := ⟨(starRingEnd ℂ) z, K.conj_mem z z.2⟩
  invFun z := ⟨(starRingEnd ℂ) z, K.conj_mem z z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem coe_tau (K : CField) (z : K.K) : ((tau K z : K.K) : ℂ) = (starRingEnd ℂ) (z : ℂ) := rfl

@[simp] theorem tau_tau (K : CField) (z : K.K) : tau K (tau K z) = z := Subtype.ext (by simp)

/-- The inclusion `F ⊂ K`. -/
def incl (K : CField) : K.F →+* K.K :=
  (IntermediateField.inclusion (realSubfield_le K.K)).toRingHom

@[simp] theorem coe_incl (K : CField) (x : K.F) : ((incl K x : K.K) : ℂ) = (x : ℂ) := rfl

theorem tau_incl (K : CField) (x : K.F) : tau K (incl K x) = incl K x :=
  Subtype.ext x.2.2

/-- The relative norm `N = N_{K/F} : K → F`, `N(z) = z · τ z` (Section `nc:sub:setting`). -/
def relNorm (K : CField) (z : K.K) : K.F :=
  ⟨(z : ℂ) * (starRingEnd ℂ) (z : ℂ), mul_mem z.2 (K.conj_mem z z.2), by simp [mul_comm]⟩

/-- The relative trace `Tr_{K/F} : K → F`, `z + τ z`. -/
def relTrace (K : CField) (z : K.K) : K.F :=
  ⟨(z : ℂ) + (starRingEnd ℂ) (z : ℂ), add_mem z.2 (K.conj_mem z z.2), by simp [add_comm]⟩

@[simp] theorem coe_relNorm (K : CField) (z : K.K) :
    ((relNorm K z : K.F) : ℂ) = (z : ℂ) * (starRingEnd ℂ) (z : ℂ) := rfl

theorem incl_relNorm (K : CField) (z : K.K) : incl K (relNorm K z) = z * tau K z :=
  Subtype.ext rfl

theorem relNorm_mul (K : CField) (z w : K.K) : relNorm K (z * w) = relNorm K z * relNorm K w :=
  Subtype.ext (by simp; ring)

@[simp] theorem relNorm_one (K : CField) : relNorm K 1 = 1 := Subtype.ext (by simp)

@[simp] theorem relNorm_zero (K : CField) : relNorm K 0 = 0 := Subtype.ext (by simp)

theorem relNorm_tau (K : CField) (z : K.K) : relNorm K (tau K z) = relNorm K z :=
  Subtype.ext (by simp [mul_comm])

/-- `N(z)`, as a complex number, is the real number `|z|²`: the distance formula behind
`nc:eq:DS`. -/
theorem coe_relNorm_eq_normSq (K : CField) (z : K.K) :
    ((relNorm K z : K.F) : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [coe_relNorm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem relNorm_eq_zero (K : CField) {z : K.K} : relNorm K z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := coe_relNorm_eq_normSq K z
    rw [h] at h1
    have h2 : ‖(z : ℂ)‖ ^ 2 = 0 := Complex.ofReal_eq_zero.1 (h1.symm.trans rfl)
    exact Subtype.ext (by simpa using h2)
  · rintro rfl; simp

/-- The relative norm as a monoid homomorphism. -/
def relNormHom (K : CField) : K.K →* K.F where
  toFun := relNorm K
  map_one' := relNorm_one K
  map_mul' := relNorm_mul K

/-- `τ` on the ring of integers. -/
def tauO (K : CField) : 𝓞 K.K →+* 𝓞 K.K := RingOfIntegers.mapRingHom (tau K).toRingHom

/-- The inclusion `𝒪_F ⊂ 𝒪_K`. -/
def inclO (K : CField) : 𝓞 K.F →+* 𝓞 K.K := RingOfIntegers.mapRingHom (incl K)

theorem isIntegral_coe_iff (L : IntermediateField ℚ ℂ) (x : L) :
    IsIntegral ℤ (x : ℂ) ↔ IsIntegral ℤ x :=
  isIntegral_algebraMap_iff (A := L) (B := ℂ)

/-- The relative norm on integers, `N : 𝒪_K → 𝒪_F`. -/
def relNormO (K : CField) (z : 𝓞 K.K) : 𝓞 K.F :=
  ⟨relNorm K z, (isIntegral_coe_iff K.F _).1 (by
    have h1 : IsIntegral ℤ ((z : K.K) : ℂ) := (isIntegral_coe_iff K.K _).2 z.2
    exact h1.mul (h1.map (starRingEnd ℂ).toIntAlgHom))⟩

/-- The relative trace on integers, `Tr : 𝒪_K → 𝒪_F`. -/
def relTraceO (K : CField) (z : 𝓞 K.K) : 𝓞 K.F :=
  ⟨relTrace K z, (isIntegral_coe_iff K.F _).1 (by
    have h1 : IsIntegral ℤ ((z : K.K) : ℂ) := (isIntegral_coe_iff K.K _).2 z.2
    exact h1.add (h1.map (starRingEnd ℂ).toIntAlgHom))⟩

@[simp] theorem coe_relNormO (K : CField) (z : 𝓞 K.K) :
    ((relNormO K z : 𝓞 K.F) : K.F) = relNorm K z := rfl

/-- `U¹ = {u ∈ 𝒪_K^× : u · τu = 1}` (Section `nc:sub:new`), the units of relative norm one. -/
def U1 (K : CField) : Subgroup (𝓞 K.K)ˣ where
  carrier := {u | relNorm K ((u : 𝓞 K.K) : K.K) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [relNorm_mul, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h : relNorm K ((a : 𝓞 K.K) : K.K) * relNorm K (((a⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) = 1 := by
      rw [← relNorm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rwa [ha, one_mul] at h

/-! ## 2. The archimedean side: `K_ℝ`, `F_ℝ`, boxes, the norm at infinity, types

`K_ℝ = K ⊗ ℝ` is Mathlib's `mixedSpace K = ℝ^{real places} × ℂ^{complex places}` with its
`volume` (product Lebesgue measure: this is the paper's measure on
`ℂ^e × (ℝ²)^l × (ℂ²)^s`), and `F_ℝ` is `mixedSpace F`. Radii are indexed by the embeddings
`σ : K → ℂ` and equal at conjugate embeddings (`IsRadii`, as in `MSstar`); the radius at a place
`w` is `R w.embedding`. -/

open Classical in
/-- The value of a point of `L_ℝ` at an embedding `φ : L → ℂ` (its coordinate at the place of
`φ`, conjugated if `φ` is not the chosen embedding of that place). -/
def evalAt (L : Type*) [Field L] [NumberField L] (x : mixedSpace L) (φ : L →+* ℂ) : ℂ :=
  if h : IsReal (mk φ) then ((x.1 ⟨mk φ, h⟩ : ℝ) : ℂ)
  else if (mk φ).embedding = φ then x.2 ⟨mk φ, not_isReal_iff_isComplex.1 h⟩
  else (starRingEnd ℂ) (x.2 ⟨mk φ, not_isReal_iff_isComplex.1 h⟩)

theorem evalAt_mixedEmbedding (L : Type*) [Field L] [NumberField L] (z : L) (φ : L →+* ℂ) :
    evalAt L (mixedEmbedding L z) φ = φ z := by
  unfold evalAt
  split_ifs with h h'
  · rw [mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
    simp only
    rw [embedding_mk_eq_of_isReal (isReal_mk_iff.1 h)]
  · rw [mixedEmbedding_apply_isComplex]
    simp only
    rw [h']
  · rw [mixedEmbedding_apply_isComplex]
    simp only
    rcases embedding_mk_eq φ with h1 | h1
    · exact absurd h1 h'
    · rw [h1, ComplexEmbedding.conjugate_coe_eq]; simp

/-- `‖evalAt x φ‖` is the norm of `x` at the place of `φ`. -/
theorem norm_evalAt (L : Type*) [Field L] [NumberField L] (x : mixedSpace L) (φ : L →+* ℂ) :
    ‖evalAt L x φ‖ = normAtPlace (mk φ) x := by
  unfold evalAt
  split_ifs with h h'
  · rw [normAtPlace_apply_of_isReal h]; simp
  · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 h)]
  · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 h)]; simp

/-- `x(R) = ∏_σ R_σ^{n_σ}` (product over the places of `K`), written as the product over all
embeddings, as in `MSstar` and `NcMainAt`. -/
def xR (K : CField) (R : (K.K →+* ℂ) → ℝ) : ℝ := ∏ σ : K.K →+* ℂ, R σ

/-- The box `𝔅(R) = {w ∈ K_ℝ : |w_σ| ≤ R_σ for all σ}`. -/
def box (K : CField) (R : (K.K →+* ℂ) → ℝ) : Set (mixedSpace K.K) :=
  {x | ∀ w : InfinitePlace K.K, normAtPlace w x ≤ R w.embedding}

/-- `𝔅_c`, the box with all radii equal to `c`. -/
def boxC (K : CField) (c : ℝ) : Set (mixedSpace K.K) := box K fun _ => c

/-- `vol 𝔅(R) = π^{e+2s} 4^l x(R) = π^{r₂(K)} 2^{r₁(K)} x(R)`, by formula. -/
def volBox (K : CField) (R : (K.K →+* ℂ) → ℝ) : ℝ :=
  Real.pi ^ nrComplexPlaces K.K * (2 : ℝ) ^ nrRealPlaces K.K * xR K R

/-- `covol(𝔞) = 2^{-e-2s} √|d_K| N𝔞 = 2^{-r₂(K)} √|d_K| N𝔞`, by formula (Mathlib:
`NumberField.mixedEmbedding.covolume_idealLattice`). -/
def covolA (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : ℝ :=
  (2 : ℝ)⁻¹ ^ nrComplexPlaces K.K * Real.sqrt (absDiscrK K) *
    ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)

/-- The model set `M(𝔞, R) = 𝔞 ∩ 𝔅(R)` as a subset of `K`. -/
def modelSetK (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) : Set K.K :=
  {z | z ∈ 𝔞 ∧ mixedEmbedding K.K z ∈ box K R}

/-- The model set of this file is the model set `modelSet` of `Price.lean` (used in `MSstar`
and `NcMainAt`), for radii that are equal at conjugate embeddings. -/
theorem modelSet_eq (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    modelSet K.K 𝔞 R = (fun z : K.K => (z : ℂ)) '' modelSetK K 𝔞 R := by
  ext z
  constructor
  · rintro ⟨h, h𝔞, hσ⟩
    refine ⟨⟨z, h⟩, ⟨h𝔞, fun w => ?_⟩, rfl⟩
    rw [normAtPlace_apply, ← norm_embedding_eq]
    exact hσ w.embedding
  · rintro ⟨y, ⟨h𝔞, hb⟩, rfl⟩
    refine ⟨y.2, h𝔞, fun σ => ?_⟩
    have h1 := hb (mk σ)
    rw [normAtPlace_apply, ← norm_embedding_eq] at h1
    rcases embedding_mk_eq σ with h2 | h2
    · rw [h2] at h1; exact h1
    · rw [h2, hR.2, ComplexEmbedding.conjugate_coe_eq, RCLike.norm_conj] at h1; exact h1

/-- An extension of an embedding of `F` to `K`. -/
theorem exists_ext (K : CField) (φ : K.F →+* ℂ) : ∃ ψ : K.K →+* ℂ, ψ.comp (incl K) = φ := by
  let _ := (incl K).toAlgebra
  have : IsScalarTower ℚ K.F K.K := IsScalarTower.of_algebraMap_eq fun q => rfl
  have : Algebra.IsAlgebraic K.F K.K := Algebra.IsAlgebraic.tower_top (K := ℚ) K.F
  exact ⟨ComplexEmbedding.lift K.K φ, ComplexEmbedding.lift_comp_algebraMap K.K φ⟩

/-- A chosen extension `σ_ρ` of an embedding `ρ` of `F` to `K`; the other one is
`σ'_ρ = σ_ρ ∘ τ`. Every definition below is symmetric in the two. -/
def extEmb (K : CField) (φ : K.F →+* ℂ) : K.K →+* ℂ := (exists_ext K φ).choose

theorem extEmb_comp (K : CField) (φ : K.F →+* ℂ) : (extEmb K φ).comp (incl K) = φ :=
  (exists_ext K φ).choose_spec

/-- The other extension, `σ'_ρ = σ_ρ ∘ τ`. -/
def extEmb' (K : CField) (φ : K.F →+* ℂ) : K.K →+* ℂ := (extEmb K φ).comp (tau K).toRingHom

/-- A real place of `F` is *Lorentzian* if a real place of `K` lies above it
(`K ⊗_F F_ρ = ℝ × ℝ`). -/
def IsLorentzian (K : CField) (ρ : InfinitePlace K.F) : Prop :=
  ∃ σ : InfinitePlace K.K, σ.IsReal ∧ σ.comap (incl K) = ρ

/-- A real place of `F` is *Euclidean* if the place of `K` above it is complex
(`K ⊗_F F_ρ = ℂ`). -/
def IsEuclidean (K : CField) (ρ : InfinitePlace K.F) : Prop := ρ.IsReal ∧ ¬ IsLorentzian K ρ

/-- `e`, `l`, `s` counted from the places of `F` (the paper's definition). That these agree
with `sigE`, `sigL`, `sigS` of `PartIII/Statements.lean` is `SignatureAgrees` below. -/
def numE (K : CField) : ℕ := Nat.card {ρ : InfinitePlace K.F // IsEuclidean K ρ}
def numL (K : CField) : ℕ := Nat.card {ρ : InfinitePlace K.F // IsLorentzian K ρ}
def numS (K : CField) : ℕ := Nat.card {ρ : InfinitePlace K.F // ρ.IsComplex}

/-- The signature computed from the places of `F` is the signature of `Statements.lean`, and
`r₁(K) = 2l`, `r₂(K) = e + 2s`. (Not proved here; needed for the constant in the last step.) -/
def SignatureAgrees (K : CField) : Prop :=
  numE K = sigE K ∧ numL K = sigL K ∧ numS K = sigS K ∧
    nrRealPlaces K.K = 2 * sigL K ∧ nrComplexPlaces K.K = sigE K + 2 * sigS K

/-- The norm at infinity `𝐍 : K_ℝ → F_ℝ`, `𝐍(w)_ρ = w_{σ_ρ} w_{σ'_ρ}` (`= |w_{σ_ρ}|²` at a
Euclidean place). -/
def normInf (K : CField) (x : mixedSpace K.K) : mixedSpace K.F :=
  (fun ρ => Complex.re
      (evalAt K.K x (extEmb K ρ.1.embedding) * evalAt K.K x (extEmb' K ρ.1.embedding)),
   fun ρ => evalAt K.K x (extEmb K ρ.1.embedding) * evalAt K.K x (extEmb' K ρ.1.embedding))

/-- `𝐍(z) = N(z)` for `z ∈ K`. -/
theorem normInf_mixedEmbedding (K : CField) (z : K.K) :
    normInf K (mixedEmbedding K.K z) = mixedEmbedding K.F (relNorm K z) := by
  have key : ∀ φ : K.F →+* ℂ, evalAt K.K (mixedEmbedding K.K z) (extEmb K φ) *
      evalAt K.K (mixedEmbedding K.K z) (extEmb' K φ) = φ (relNorm K z) := by
    intro φ
    rw [evalAt_mixedEmbedding, evalAt_mixedEmbedding, extEmb', RingHom.comp_apply, ← map_mul]
    conv_rhs => rw [← extEmb_comp K φ]
    rw [RingHom.comp_apply, incl_relNorm]
    rfl
  ext ρ
  · show Complex.re (_ * _) = _
    rw [key, mixedEmbedding_apply_isReal, ← embedding_of_isReal_apply ρ.2]
    exact Complex.ofReal_re _
  · show _ * _ = _
    rw [key, mixedEmbedding_apply_isComplex]

/-- `X_ρ(R) = R_{σ_ρ} R_{σ'_ρ}` (`= R_{σ_ρ}²` at a Euclidean place). -/
def Xrad (K : CField) (R : (K.K →+* ℂ) → ℝ) (ρ : InfinitePlace K.F) : ℝ :=
  R (extEmb K ρ.embedding) * R (extEmb' K ρ.embedding)

/-- `w / R` for `w ∈ K_ℝ`. -/
def divR (K : CField) (R : (K.K →+* ℂ) → ℝ) (x : mixedSpace K.K) : mixedSpace K.K :=
  (fun w => x.1 w / R w.1.embedding, fun w => x.2 w / (R w.1.embedding : ℂ))

/-- The type `t_R(ν) = (ρ(ν) / X_ρ)_ρ ∈ F_ℝ` of `ν ∈ F` at scale `R`. -/
def typeAt (K : CField) (R : (K.K →+* ℂ) → ℝ) (ν : K.F) : mixedSpace K.F :=
  (fun ρ => (mixedEmbedding K.F ν).1 ρ / Xrad K R ρ.1,
   fun ρ => (mixedEmbedding K.F ν).2 ρ / (Xrad K R ρ.1 : ℂ))

/-- `𝔗_c = 𝐍(𝔅_{√c}) = [0,c]^e × [-c,c]^l × {|v| ≤ c}^s`. -/
def typeBox (K : CField) (c : ℝ) : Set (mixedSpace K.F) :=
  {t | (∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ c) ∧
    ∀ (ρ : InfinitePlace K.F) (h : IsEuclidean K ρ), 0 ≤ t.1 ⟨ρ, h.1⟩}

/-- `𝔗_c^{η₀}`: the `t ∈ 𝔗_c` with `|t_ρ| ≥ η₀` at every place that is not Euclidean. -/
def typeBoxAway (K : CField) (c η₀ : ℝ) : Set (mixedSpace K.F) :=
  {t | t ∈ typeBox K c ∧ ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → η₀ ≤ normAtPlace ρ t}

/-- `F_ℝ^∘`: `t_ρ > 0` at Euclidean places, `t_ρ ≠ 0` at the others. -/
def FRopen (K : CField) : Set (mixedSpace K.F) :=
  {t | (∀ (ρ : InfinitePlace K.F) (h : IsEuclidean K ρ), 0 < t.1 ⟨ρ, h.1⟩) ∧
    ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → normAtPlace ρ t ≠ 0}

/-- `F_ℝ^•`: `t_ρ ≥ 0` at Euclidean places, `t_ρ ≠ 0` at the others
(Definition `nc:def:fibre`). -/
def FRbullet (K : CField) : Set (mixedSpace K.F) :=
  {t | (∀ (ρ : InfinitePlace K.F) (h : IsEuclidean K ρ), 0 ≤ t.1 ⟨ρ, h.1⟩) ∧
    ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → normAtPlace ρ t ≠ 0}

theorem evalAt_divR (K : CField) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (x : mixedSpace K.K) (φ : K.K →+* ℂ) :
    evalAt K.K (divR K R x) φ = evalAt K.K x φ / (R φ : ℂ) := by
  unfold evalAt divR
  split_ifs with h h'
  · simp only
    rw [embedding_mk_eq_of_isReal (isReal_mk_iff.1 h)]
    push_cast
    rfl
  · simp only
    rw [h']
  · simp only
    rcases embedding_mk_eq φ with h1 | h1
    · exact absurd h1 h'
    · rw [h1, hR.2, map_div₀, Complex.conj_ofReal]

/-- `t_R(N(d)) = 𝐍(d / R)` for `d ∈ K` (Section `nc:sec:not`, "Types"): the type of a norm is
the norm at infinity of the rescaled point. A consistency check of `typeAt`, `Xrad`, `divR` and
`normInf`. -/
theorem typeAt_relNorm (K : CField) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (d : K.K) :
    typeAt K R (relNorm K d) = normInf K (divR K R (mixedEmbedding K.K d)) := by
  have key : ∀ φ : K.F →+* ℂ, evalAt K.K (mixedEmbedding K.K d) (extEmb K φ) *
      evalAt K.K (mixedEmbedding K.K d) (extEmb' K φ) = φ (relNorm K d) := by
    intro φ
    rw [evalAt_mixedEmbedding, evalAt_mixedEmbedding, extEmb', RingHom.comp_apply, ← map_mul]
    conv_rhs => rw [← extEmb_comp K φ]
    rw [RingHom.comp_apply, incl_relNorm]
    rfl
  have key2 : ∀ φ : K.F →+* ℂ, evalAt K.K (divR K R (mixedEmbedding K.K d)) (extEmb K φ) *
      evalAt K.K (divR K R (mixedEmbedding K.K d)) (extEmb' K φ)
        = φ (relNorm K d) / ((R (extEmb K φ) * R (extEmb' K φ) : ℝ) : ℂ) := by
    intro φ
    rw [evalAt_divR K hR, evalAt_divR K hR, div_mul_div_comm, key]
    push_cast
    rfl
  ext ρ
  · show (mixedEmbedding K.F (relNorm K d)).1 ρ / Xrad K R ρ.1 = Complex.re (_ * _)
    rw [key2, mixedEmbedding_apply_isReal, ← embedding_of_isReal_apply ρ.2, ← Complex.ofReal_div]
    exact (Complex.ofReal_re _).symm
  · show (mixedEmbedding K.F (relNorm K d)).2 ρ / (Xrad K R ρ.1 : ℂ) = _ * _
    rw [key2, mixedEmbedding_apply_isComplex]
    rfl

/-- Balanced radii (`nc:eq:balanced`) with constant `c`: `c⁻¹ ϱ ≤ R_σ ≤ c ϱ` for all `σ`, where
`ϱ = x(R)^{1/2g}` and `2g = [K : ℚ]`. -/
def IsBalanced (K : CField) (c : ℝ) (R : (K.K →+* ℂ) → ℝ) : Prop :=
  ∀ σ, c⁻¹ * xR K R ^ (1 / (K.degree : ℝ)) ≤ R σ ∧ R σ ≤ c * xR K R ^ (1 / (K.degree : ℝ))

/-- `𝒶(x) = x / √(log x)`, the unit in which norms are counted. -/
def sa (x : ℝ) : ℝ := x / Real.sqrt (Real.log x)

/-! ## 3. Norms, fibres, distances -/

/-- `𝒩_𝔞 = {N(y) : y ∈ 𝔞, y ≠ 0}`, the relative norms of the elements of `𝔞`. -/
def normSetA (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : Set K.F :=
  {ν | ∃ y : K.K, y ∈ 𝔞 ∧ y ≠ 0 ∧ relNorm K y = ν}

/-- The fibre `Φ_ν = {d ∈ 𝔞 : N(d) = ν}`. -/
def fibre (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (ν : K.F) : Set K.K :=
  {d | d ∈ 𝔞 ∧ relNorm K d = ν}

/-- The orbit `d U¹`. -/
def orbitU1 (K : CField) (d : K.K) : Set K.K :=
  {y | ∃ u ∈ U1 K, y = ((u : 𝓞 K.K) : K.K) * d}

/-- `r_*(ν) = |Φ_ν / U¹|`, the number of `U¹`-orbits in the fibre (finite by
Lemma `nc:lem:fibre`; `Set.ncard` gives `0` for an infinite set). -/
def rStar (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (ν : K.F) : ℕ :=
  Set.ncard {o : Set K.K | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d}

/-- The set of relative norms of a box: `{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝒟}`, for a set `𝒟 ⊆ F_ℝ` of
types, and its counting function (the quantity of Theorem `nc:thm:EQ` with `M = 1`). -/
def normsOfType (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) (𝒟 : Set (mixedSpace K.F)) : Set K.F :=
  {ν | ν ∈ normSetA K 𝔞 ∧ typeAt K R ν ∈ 𝒟}

def normCount (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) (𝒟 : Set (mixedSpace K.F)) : ℕ :=
  (normsOfType K 𝔞 R 𝒟).ncard

/-- The relative norms `N(z - z')` of the differences of distinct points of `S`. -/
def normsOf (K : CField) (S : Set K.K) : Set K.F :=
  {ν | ∃ z ∈ S, ∃ z' ∈ S, z ≠ z' ∧ relNorm K (z - z') = ν}

/-- `nc:eq:DS`: `D(S)` is the number of relative norms of differences of points of `S`
(`|z - z'|² = ρ₁(N(z - z'))` and `ρ₁`, the inclusion `F ⊂ ℝ`, is injective). -/
theorem D_eq_ncard_normsOf (K : CField) (S : Finset K.K) :
    D (S.image fun z : K.K => (z : ℂ)) = (normsOf K (S : Set K.K)).ncard := by
  set f : K.F → ℝ := fun ν => Real.sqrt ((ν : ℂ).re) with hf
  have hval : ∀ z z' : K.K, f (relNorm K (z - z')) = dist (z : ℂ) (z' : ℂ) := by
    intro z z'
    simp only [hf]
    rw [coe_relNorm_eq_normSq, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    rfl
  have hinj : Set.InjOn f (normsOf K S) := by
    rintro _ ⟨z, _, z', _, _, rfl⟩ _ ⟨w, _, w', _, _, rfl⟩ h
    rw [hval, hval, dist_eq_norm, dist_eq_norm] at h
    apply Subtype.ext
    rw [coe_relNorm_eq_normSq, coe_relNorm_eq_normSq]
    have h' : ‖((z - z' : K.K) : ℂ)‖ = ‖((w - w' : K.K) : ℂ)‖ := h
    rw [h']
  have himg : ((distSet (S.image fun z : K.K => (z : ℂ)) : Finset ℝ) : Set ℝ)
      = f '' normsOf K S := by
    ext d
    simp only [Finset.mem_coe, mem_distSet, Set.mem_image]
    constructor
    · rintro ⟨p, hp, q, hq, hpq, rfl⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨_, ⟨z, hz, z', hz', fun h => hpq (by rw [h]), rfl⟩, hval z z'⟩
    · rintro ⟨_, ⟨z, hz, z', hz', hne, rfl⟩, rfl⟩
      exact ⟨z, Finset.mem_image_of_mem _ hz, z', Finset.mem_image_of_mem _ hz',
        fun h => hne (Subtype.ext h), (hval z z').symm⟩
  unfold D
  rw [← Set.ncard_coe_finset, himg, hinj.ncard_image]

/-! ## 4. Finite places and local factors -/

/-- The finite primes of `F` and of `K`. -/
abbrev PrimeF (K : CField) := IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)
abbrev PrimeK (K : CField) := IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)

/-- The prime `𝔓` of `K` lies over the prime `𝔭` of `F`. -/
def LiesOver (K : CField) (𝔓 : PrimeK K) (𝔭 : PrimeF K) : Prop :=
  𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal

/-- `𝔭` splits in `K`: a prime above it is not stable under `τ`. -/
def IsSplitPrime (K : CField) (𝔭 : PrimeF K) : Prop :=
  ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ ¬ IsConjStablePrime K 𝔓

/-- `𝔭 ∈ Ram`: `𝔭` ramifies in `K` (in the sense of `IsRamifiedPrime` of `Statements.lean`). -/
def IsRamPrime (K : CField) (𝔭 : PrimeF K) : Prop :=
  ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ IsRamifiedPrime K 𝔓

open Classical in
/-- The kind of a prime of `F` in `K` (the type `Kind` of `PartII/NormKneser.lean`). -/
def kindOf (K : CField) (𝔭 : PrimeF K) : PartII.NormKneser.Kind :=
  if IsSplitPrime K 𝔭 then .split else if IsRamPrime K 𝔭 then .ramified else .inert

/-- `q_v = N𝔭`, the cardinality of the residue field. -/
def qv (K : CField) (𝔭 : PrimeF K) : ℕ := Ideal.absNorm 𝔭.asIdeal

/-- The Haar measure of `N(𝔞_v)` in `𝔫_{0,v}` (Lemma `nc:lem:localnorms`): `1`, `q/(q+1)`,
`1/2` for split, inert, ramified `v`. -/
def localDensity (K : CField) (𝔭 : PrimeF K) : ℝ :=
  match kindOf K 𝔭 with
  | .split => 1
  | .inert => (qv K 𝔭 : ℝ) / (qv K 𝔭 + 1)
  | .ramified => 1 / 2

/-- The product of the local densities over the primes of `F` dividing `M`: the Haar measure
of `N(𝔞̂_M)` in `𝔫̂_{0,M}`. -/
def densityM (K : CField) (M : ℕ) : ℝ :=
  ∏ᶠ (𝔭 : PrimeF K) (_ : (M : 𝓞 K.F) ∈ 𝔭.asIdeal), localDensity K 𝔭

/-- `M 𝒪_K` and `M 𝒪_F`. -/
def levelIdealK (K : CField) (M : ℕ) : Ideal (𝓞 K.K) := Ideal.span {(M : 𝓞 K.K)}
def levelIdealF (K : CField) (M : ℕ) : Ideal (𝓞 K.F) := Ideal.span {(M : 𝓞 K.F)}

theorem relNorm_add_mul (K : CField) (M : ℕ) (b c : K.K) :
    relNorm K (b + c * M) =
      relNorm K b + (relTrace K (b * tau K c) + relNorm K c * M) * M := by
  apply Subtype.ext
  simp [relNorm, relTrace]
  ring

@[simp] theorem coe_tauO (K : CField) (z : 𝓞 K.K) : ((tauO K z : 𝓞 K.K) : K.K) = tau K z := rfl

@[simp] theorem coe_relTraceO (K : CField) (z : 𝓞 K.K) :
    ((relTraceO K z : 𝓞 K.F) : K.F) = relTrace K z := rfl

theorem relNormO_add_mul (K : CField) (M : ℕ) (b c : 𝓞 K.K) :
    relNormO K (b + c * M) =
      relNormO K b + (relTraceO K (b * tauO K c) + relNormO K c * M) * M := by
  apply RingOfIntegers.ext
  have h := relNorm_add_mul K M (b : K.K) (c : K.K)
  simpa using h

/-- The norm modulo `M`: `𝒪_K / M → 𝒪_F / M`. -/
def normModM (K : CField) (M : ℕ) : 𝓞 K.K ⧸ levelIdealK K M → 𝓞 K.F ⧸ levelIdealF K M :=
  Quotient.lift (fun z => Ideal.Quotient.mk (levelIdealF K M) (relNormO K z)) (by
    intro a b hab
    have h : a - b ∈ levelIdealK K M := (Submodule.quotientRel_def _).1 hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    have ha : a = b + c * M := by rw [hc]; ring
    show Ideal.Quotient.mk _ (relNormO K a) = Ideal.Quotient.mk _ (relNormO K b)
    rw [ha, relNormO_add_mul, Ideal.Quotient.eq]
    simp only [add_sub_cancel_left]
    exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩)

theorem finite_levelK (K : CField) {M : ℕ} (hM : M ≠ 0) : Finite (𝓞 K.K ⧸ levelIdealK K M) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by
    rw [levelIdealK, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hM)

theorem finite_levelF (K : CField) {M : ℕ} (hM : M ≠ 0) : Finite (𝓞 K.F ⧸ levelIdealF K M) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by
    rw [levelIdealF, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hM)

open Classical in
/-- **The local factors of `K/F` at level `M`, as a `NormFactor` of `PartII/NormKneser.lean`**:
`Λ = 𝒪_K / M`, `T = 𝒪_F / M`, the norm, and the weight `1 / (density · |T|)` on every class.
For `M = p^j` this is the product over the primes `v ∣ p` of `F` of the local factors of
Section `cm:sub:NK` at the level `v(p^j)`. For `K = ℚ(i)` it is `NormFactor.pi` of the factors
`LocalFactor.level` (after the Chinese remainder theorem). -/
def levelFactor (K : CField) (M : ℕ) (hM : M ≠ 0) : PartII.NormKneser.NormFactor :=
  haveI := finite_levelK K hM
  haveI := finite_levelF K hM
  { Λ := 𝓞 K.K ⧸ levelIdealK K M
    T := 𝓞 K.F ⧸ levelIdealF K M
    instFintypeΛ := Fintype.ofFinite _
    instFintypeT := Fintype.ofFinite _
    N := normModM K M
    w := fun _ => 1 / (|densityM K M| * Nat.card (𝓞 K.F ⧸ levelIdealF K M))
    w_nonneg := fun _ => by positivity }

/-! ## 5. Pairing, dual lattice, major arcs, fibre sums, cells -/

open Classical in
/-- The pairing `⟨θ, z⟩ = Tr_{K_ℝ/ℝ}(θ z) = ∑_{σ real} θ_σ z_σ + ∑_{σ complex} 2 Re(θ_σ z_σ)`
(no conjugation, unlike Part III). -/
def pairing (K : CField) (θ z : mixedSpace K.K) : ℝ :=
  ∑ w, θ.1 w * z.1 w + ∑ w, 2 * (θ.2 w * z.2 w).re

/-- `e(t) = e^{2πit}`. -/
def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The dual lattice `𝔞* = {θ ∈ K : Tr_{K/ℚ}(θ z) ∈ ℤ for all z ∈ 𝔞} = (𝔞 𝔇_K)⁻¹`. -/
def dualA (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K :=
  FractionalIdeal.dual ℤ ℚ 𝔞

/-- `𝔣_𝔞(t) = {x ∈ 𝒪_K : x t ∈ 𝔞*}`. -/
def condIdeal (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (t : K.K) :
    Ideal (𝓞 K.K) where
  carrier := {x | (x : K.K) * t ∈ dualA K 𝔞}
  add_mem' := by
    intro a b ha hb
    show ((a : K.K) + (b : K.K)) * t ∈ dualA K 𝔞
    rw [add_mul]
    exact (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).add_mem ha hb
  zero_mem' := by
    show (0 : K.K) * t ∈ dualA K 𝔞
    rw [zero_mul]
    exact (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).zero_mem
  smul_mem' := by
    intro c x hx
    show ((c : K.K) * (x : K.K)) * t ∈ dualA K 𝔞
    rw [mul_assoc]
    have := (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).smul_mem c hx
    rwa [Algebra.smul_def] at this

/-- The major arcs `𝔐_𝔞(Q, 𝒦; Y)` of `nc:eq:major`. -/
def majorArcs (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (Q 𝒦 : ℝ)
    (Y : (K.K →+* ℂ) → ℝ) : Set (mixedSpace K.K) :=
  {θ | ∃ t : K.K, (Ideal.absNorm (condIdeal K 𝔞 t) : ℝ) ≤ Q ∧
    ∀ w : InfinitePlace K.K, normAtPlace w (θ - mixedEmbedding K.K t) ≤ 𝒦 / Y w.embedding}

/-- The truncated fibre `Φ_ν ∩ 𝔅(cR)`. -/
def fibreIn (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) (c : ℝ) (ν : K.F) : Set K.K :=
  {d | d ∈ fibre K 𝔞 ν ∧ mixedEmbedding K.K d ∈ box K fun σ => c * R σ}

/-- The truncated fibre sum `S_ν^R(θ) = ∑_{d ∈ Φ_ν ∩ 𝔅(3R)} e(⟨θ, d⟩)`. -/
def fibreSum (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) (ν : K.F) (θ : mixedSpace K.K) : ℂ :=
  ∑ᶠ d ∈ fibreIn K 𝔞 R 3 ν, eC (pairing K θ (mixedEmbedding K.K d))

/-- A polar rectangle `{v : r₁ < |v| ≤ r₂, α₁ < arg v ≤ α₂}`. -/
def IsPolarRect (P : Set ℂ) : Prop :=
  ∃ r₁ r₂ α₁ α₂ : ℝ, 0 ≤ r₁ ∧ r₁ < r₂ ∧ α₁ < α₂ ∧ α₂ ≤ α₁ + 2 * Real.pi ∧
    P = {v | r₁ < ‖v‖ ∧ ‖v‖ ≤ r₂ ∧ ∃ θ : ℝ, α₁ < θ ∧ θ ≤ α₂ ∧
      v = ‖v‖ * Complex.exp (θ * Complex.I)}

/-- A cell of Section `nc:sec:EQ`: a product over the places `ρ` of `F` of a bounded interval
in `(0, ∞)` (`ρ` Euclidean), a bounded interval in `(0, ∞)` or in `(-∞, 0)` (`ρ` Lorentzian), a
polar rectangle (`ρ` complex). -/
def IsCell (K : CField) (𝒟 : Set (mixedSpace K.F)) : Prop :=
  ∃ (I : {ρ : InfinitePlace K.F // IsReal ρ} → Set ℝ)
    (P : {ρ : InfinitePlace K.F // IsComplex ρ} → Set ℂ),
    (∀ ρ, (I ρ).OrdConnected ∧ Bornology.IsBounded (I ρ) ∧
      (I ρ ⊆ Set.Ioi 0 ∨ (IsLorentzian K ρ.1 ∧ I ρ ⊆ Set.Iio 0))) ∧
    (∀ ρ, IsPolarRect (P ρ)) ∧
    𝒟 = {t | (∀ ρ, t.1 ρ ∈ I ρ) ∧ ∀ ρ, t.2 ρ ∈ P ρ}

end

end PartIV
end ArithmeticRigidity

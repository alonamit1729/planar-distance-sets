/-
# Part IV: windows, and the hypotheses of the proof of Theorem `nc:thm:E`

Definitions for Section `nc:sec:E` (`SieveTheoremE.lean`); nothing is asserted about the
hypotheses.

## Objects

* `Window K`: a window `𝒲` (Section `nc:sec:alg`, "Window primes"): a finite set of split
  primes `𝔭` of `F` with `P₁ ≤ N𝔭 ≤ P₂`, `P₁ ≥ 5`, a generator `ϖ_𝔭` of a prime `𝔓` of `K` above
  each, and `|N_{K/ℚ} ϖ_𝔭| = N𝔭` (true for a split prime, since `N𝔓 = N𝔭`; a field of the
  structure because the theory of splitting is not available in the setting).
  `W.mass = ϰ`, `W.pi 𝔭 = π_𝔭 = N(ϖ_𝔭)`, `W.m T = ∏_{𝔭 ∈ T} π_𝔭`, `W.G = {T ⊆ 𝒲 : ϰ/4 ≤ |T| ≤ 4ϰ}`
  (the index set of `𝒢_𝒲`), `W.nT T = ∏_{𝔭 ∈ T} N𝔭 = |N_{F/ℚ}(m_T)|` (`prod_norm_incl_m`).
* `PrimeTo K 𝔞 W ν₂`: `𝔪_{ν₂}` is prime to `𝒲` (stated on the elements of the fibre).
* `Good K 𝔞 W ν`: `ν₁ ∈ 𝒢_𝒲`, stated as `ν = m_T ν₂` with `T ∈ W.G`, `ν₂ ∈ 𝒩_𝔞`, `𝔪_{ν₂}` prime to
  `𝒲` (equivalent by Lemma `nc:lem:reduced`(a)).
* `LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀`: the conclusion of Lemma `nc:lem:R` for given parameters;
  `lemmaR_iff`.
* The radii `YT` (`Y^m`) and `Yxx` (`Y^{x,x'}`) of the proof of Theorem E.

## Hypotheses

(P) steps of the paper:
* `WindowReduced K 𝔞 C_Λ`: Lemma `nc:lem:reduced`(b), (c) (`nc:eq:21`, `nc:eq:22`).
* `LemmaX K 𝔞 C_Λ`: Lemma `nc:lem:X` (exceptional norms).
* `OrbitGen K 𝔞`: Lemma `nc:lem:orbit` in the form `nc:eq:Lc` for arbitrary radii `Y`:
  `#(Φ_ν ∩ 𝔅(Y)) ≤ L(η) r_*(ν)` if `|t_Y(ν)_ρ| ≥ η` at the places that are not Euclidean.
  (`orbitCount_of_orbitGen`: it implies `SettingStatements.OrbitCount`.)

(L) literature:
* `WindowsExist K`: for every `P₁ ≥ 5` and `ϰ₀` there is a window with mass `≥ ϰ₀`
  (`nc:eq:Ppr`, first formula: Hecke's theorem for the characters of the class group of `K`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveCount
import ArithmeticRigidity.PartIV.SieveReduction

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Windows -/

/-- A window (Section `nc:sec:alg`). -/
structure Window (K : CField) where
  /-- the primes of the window -/
  primes : Finset (PrimeF K)
  /-- `ϖ_𝔭`, a generator of a prime of `K` above `𝔭` -/
  gen : PrimeF K → 𝓞 K.K
  P1 : ℝ
  P2 : ℝ
  hP1 : 5 ≤ P1
  split : ∀ 𝔭 ∈ primes, IsSplitPrime K 𝔭
  principal : ∀ 𝔭 ∈ primes, ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ 𝔓.asIdeal = Ideal.span {gen 𝔭}
  /-- `|N_{K/ℚ} ϖ_𝔭| = N𝔓 = N𝔭` -/
  norm_gen : ∀ 𝔭 ∈ primes, ∏ σ : K.K →+* ℂ, ‖σ ((gen 𝔭 : 𝓞 K.K) : K.K)‖ = (qv K 𝔭 : ℝ)
  le_norm : ∀ 𝔭 ∈ primes, P1 ≤ (qv K 𝔭 : ℝ)
  norm_le : ∀ 𝔭 ∈ primes, (qv K 𝔭 : ℝ) ≤ P2

variable {K : CField} (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

namespace Window

variable (W : Window K)

/-- The mass `ϰ = ∑_{𝔭 ∈ 𝒲} 1/N𝔭`. -/
def mass : ℝ := ∑ 𝔭 ∈ W.primes, 1 / (qv K 𝔭 : ℝ)

/-- `π_𝔭 = N(ϖ_𝔭) ∈ F`. -/
def pi (𝔭 : PrimeF K) : K.F := relNorm K ((W.gen 𝔭 : 𝓞 K.K) : K.K)

/-- `m_T = ∏_{𝔭 ∈ T} π_𝔭`. -/
def m (T : Finset (PrimeF K)) : K.F := ∏ 𝔭 ∈ T, W.pi 𝔭

/-- `|N_{F/ℚ}(m_T)| = ∏_{𝔭 ∈ T} N𝔭`. -/
def nT (_W : Window K) (T : Finset (PrimeF K)) : ℝ := ∏ 𝔭 ∈ T, (qv K 𝔭 : ℝ)

/-- The index set of `𝒢_𝒲`: the `T ⊆ 𝒲` with `ϰ/4 ≤ |T| ≤ 4ϰ`. -/
def G : Finset (Finset (PrimeF K)) :=
  W.primes.powerset.filter fun T => W.mass / 4 ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ 4 * W.mass

theorem mem_G {T : Finset (PrimeF K)} :
    T ∈ W.G ↔ T ⊆ W.primes ∧ W.mass / 4 ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ 4 * W.mass := by
  unfold G; rw [Finset.mem_filter, Finset.mem_powerset]

theorem qv_pos {𝔭 : PrimeF K} (h : 𝔭 ∈ W.primes) : (0 : ℝ) < qv K 𝔭 := by
  have := W.le_norm 𝔭 h; have := W.hP1; linarith

theorem one_le_qv {𝔭 : PrimeF K} (h : 𝔭 ∈ W.primes) : (1 : ℝ) ≤ qv K 𝔭 := by
  have := W.le_norm 𝔭 h; have := W.hP1; linarith

theorem nT_pos {T : Finset (PrimeF K)} (hT : T ⊆ W.primes) : 0 < W.nT T :=
  Finset.prod_pos fun 𝔭 h => W.qv_pos (hT h)

theorem one_le_nT {T : Finset (PrimeF K)} (hT : T ⊆ W.primes) : 1 ≤ W.nT T :=
  Finset.one_le_prod₀ fun 𝔭 h => W.one_le_qv (hT h)

theorem nT_le {T : Finset (PrimeF K)} (hT : T ⊆ W.primes) : W.nT T ≤ W.nT W.primes :=
  Finset.prod_mono_of_subset_of_one_le₀ hT (fun 𝔭 h => (W.qv_pos (hT h)).le)
    (fun _ _ => le_rfl) fun 𝔭 h _ => W.one_le_qv h

theorem norm_incl_pi (σ : K.K →+* ℂ) (𝔭 : PrimeF K) :
    ‖σ (incl K (W.pi 𝔭))‖ = ‖σ ((W.gen 𝔭 : 𝓞 K.K) : K.K)‖ *
      ‖compTau K σ ((W.gen 𝔭 : 𝓞 K.K) : K.K)‖ := by
  unfold pi
  rw [incl_relNorm, map_mul, norm_mul]; rfl

/-- `∏_σ |σ(m_T)| = (∏_{𝔭 ∈ T} N𝔭)²`: `|N_{F/ℚ}(m_T)| = ∏_{𝔭 ∈ T} N𝔭`. -/
theorem prod_norm_incl_m {T : Finset (PrimeF K)} (hT : T ⊆ W.primes) :
    ∏ σ : K.K →+* ℂ, ‖σ (incl K (W.m T))‖ = W.nT T ^ 2 := by
  unfold m nT
  simp_rw [map_prod, norm_prod]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun 𝔭 h𝔭 => ?_
  simp_rw [norm_incl_pi]
  rw [Finset.prod_mul_distrib,
    prod_compTau (fun σ => ‖σ ((W.gen 𝔭 : 𝓞 K.K) : K.K)‖), W.norm_gen 𝔭 (hT h𝔭)]
  ring

theorem norm_incl_m_pos {T : Finset (PrimeF K)} (hT : T ⊆ W.primes) (σ : K.K →+* ℂ) :
    0 < ‖σ (incl K (W.m T))‖ := by
  by_contra h
  have h0 : ‖σ (incl K (W.m T))‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
  have h1 := W.prod_norm_incl_m hT
  rw [Finset.prod_eq_zero (Finset.mem_univ σ) h0] at h1
  have := W.nT_pos hT
  nlinarith

end Window

/-! ## Norms prime to the window, good norms -/

variable (K)

/-- `𝔪_{ν₂}` is prime to `𝒲`: no element of the fibre lies in `𝔓𝔞` for a prime `𝔓` above
`𝒲`. -/
def PrimeTo (W : Window K) (ν₂ : K.F) : Prop :=
  ∀ y : K.K, y ∈ 𝔞 → y ≠ 0 → relNorm K y = ν₂ → sieveInd K 𝔞 W.primes y = 1

/-- `ν₁ ∈ 𝒢_𝒲`: `ν = m_T ν₂` with `T ⊆ 𝒲`, `ϰ/4 ≤ |T| ≤ 4ϰ`, `ν₂ ∈ 𝒩_𝔞`, `𝔪_{ν₂}` prime to `𝒲`. -/
def Good (W : Window K) (ν : K.F) : Prop :=
  ∃ T ∈ W.G, ∃ ν₂ ∈ normSetA K 𝔞, PrimeTo K 𝔞 W ν₂ ∧ ν = W.m T * ν₂

/-! ## Lemma R for given parameters -/

/-- The conclusion of Lemma `nc:lem:R` (`nc:eq:R1` and `nc:eq:R2`) for the parameters
`ε₁, Q₁, 𝒦₁, γ₁, Y₀`. -/
def LemmaRAt (ε₁ Q₁ 𝒦₁ γ₁ Y₀ : ℝ) : Prop :=
  ∀ (Y : (K.K →+* ℂ) → ℝ) (z : ℝ) (𝒬 : Finset (PrimeF K)), IsRadii K.K Y → Y₀ ≤ xR K Y →
    2 ≤ z → z ≤ xR K Y ^ (2 * γ₁) → (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) →
    (∀ 𝔢 : Ideal (𝓞 K.K), 𝔢 ≠ ⊥ → (Ideal.absNorm 𝔢 : ℝ) ≤ Real.log (xR K Y) →
      (∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) → ¬ 𝔢 ≤ 𝔓.asIdeal) →
      ∑ᶠ y ∈ {y : K.K | y ∈ (𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧
          mixedEmbedding K.K y ∈ box K Y}, sieveInd K 𝔞 𝒬 y
        ≤ (1 + ε₁) * sieveV K 𝒬 * (volBox K Y / (Ideal.absNorm 𝔢 * covolA K 𝔞))) ∧
    ∀ φ : mixedSpace K.K, φ ∉ majorArcs K 𝔞 Q₁ 𝒦₁ Y →
      ‖∑ᶠ y ∈ modelSetK K 𝔞 Y,
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (pairing K φ (mixedEmbedding K.K y))‖
        ≤ ε₁ * sieveV K 𝒬 * (volBox K Y / covolA K 𝔞)

theorem lemmaR_iff : LemmaR K 𝔞 ↔
    ∃ cg : ℝ, 0 < cg ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 → ∃ Q₁ 𝒦₁ γ₁ Y₀ : ℝ,
      1 ≤ Q₁ ∧ 1 ≤ 𝒦₁ ∧ 0 < γ₁ ∧ γ₁ < 1 ∧ cg / Real.log (2 / ε₁) ≤ γ₁ ∧
      LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀ := Iff.rfl

/-! ## The hypotheses -/

/-- **(P) Lemma `nc:lem:reduced`(b), (c)**; proved in `SieveWindowProof.lean`
(`windowReduced`, with `C_Λ = 2 · Geo.logConst K`). (Window factorisation with reduced representatives):
for `T ⊆ 𝒲` and `m = m_T` there is a set `𝒳_m ⊂ 𝒪_K` of `2^{|T|}` elements of norm `m`, with
`e^{-C_Λ} √|ρ(m)| ≤ |σ x| ≤ e^{C_Λ} √|ρ(m)|` for all `σ ∣ ρ` (`nc:eq:22`), such that for every
`ν₂ ∈ 𝒩_𝔞` with `𝔪_{ν₂}` prime to `𝒲` the map `(x, y) ↦ xy` is a bijection
`𝒳_m × Φ_{ν₂} → Φ_{mν₂}` and `r_*(mν₂) = 2^{|T|} r_*(ν₂)` (`nc:eq:21`). -/
def WindowReduced (CΛ : ℝ) : Prop :=
  ∀ (W : Window K) (T : Finset (PrimeF K)), T ⊆ W.primes → ∃ X : Finset (𝓞 K.K),
    X.card = 2 ^ T.card ∧
    (∀ x ∈ X, relNorm K ((x : 𝓞 K.K) : K.K) = W.m T ∧ ∀ σ : K.K →+* ℂ,
      Real.exp (-(2 * CΛ)) * ‖σ (incl K (W.m T))‖ ≤ ‖σ ((x : 𝓞 K.K) : K.K)‖ ^ 2 ∧
      ‖σ ((x : 𝓞 K.K) : K.K)‖ ^ 2 ≤ Real.exp (2 * CΛ) * ‖σ (incl K (W.m T))‖) ∧
    ∀ ν₂ ∈ normSetA K 𝔞, PrimeTo K 𝔞 W ν₂ →
      rStar K 𝔞 (W.m T * ν₂) = 2 ^ T.card * rStar K 𝔞 ν₂ ∧
      (∀ d ∈ fibre K 𝔞 (W.m T * ν₂), ∃ x ∈ X, ∃ y ∈ fibre K 𝔞 ν₂,
        ((x : 𝓞 K.K) : K.K) * y = d) ∧
      ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ fibre K 𝔞 ν₂, ∀ y' ∈ fibre K 𝔞 ν₂,
        ((x : 𝓞 K.K) : K.K) * y = ((x' : 𝓞 K.K) : K.K) * y' → x = x'

/-- **(L) Windows of large mass exist** (`nc:eq:Ppr`, first formula; "for every `P₁` and every
`ϰ₀` there is a window with `ϰ ≥ ϰ₀`"). -/
def WindowsExist : Prop :=
  ∀ P₁ : ℝ, 5 ≤ P₁ → ∀ ϰ₀ : ℝ, ∃ W : Window K, W.P1 = P₁ ∧ ϰ₀ ≤ W.mass

/-- **(P) Lemma `nc:lem:X`** (exceptional norms), with `c₁ = 9 e^{2C_Λ}`: there is `C₂` such
that for `ε₁ ∈ (0,1)` and `γ₁, Y₀` as in Lemma R, every window and all radii `R` with
`x ≥ max(Y₀, P₂^{1/γ₁}, exp(P₂²))`,
`#{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝔗_{c₁}, ν₁ ∉ 𝒢_𝒲} ≤ (C₂/√γ₁)(e^{-ϰ/4} + 1/P₁) x/√(log x)`. -/
def LemmaX (CΛ : ℝ) : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ε₁ Q₁ 𝒦₁ γ₁ Y₀ : ℝ, 0 < ε₁ → ε₁ < 1 → 0 < γ₁ → γ₁ < 1 →
    LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀ → ∀ (W : Window K) (R : (K.K →+* ℂ) → ℝ), IsRadii K.K R →
    Y₀ ≤ xR K R → W.P2 ^ (1 / γ₁) ≤ xR K R → Real.exp (W.P2 ^ 2) ≤ xR K R →
    (({ν | ν ∈ normsOfType K 𝔞 R (typeBox K (9 * Real.exp (2 * CΛ))) ∧
        ¬ Good K 𝔞 W ν}.ncard : ℕ) : ℝ)
      ≤ C₂ / Real.sqrt γ₁ * (Real.exp (-(W.mass / 4)) + 1 / W.P1) * sa (xR K R)

/-- **(P) Lemma `nc:lem:orbit`**; proved in `SieveUnits.lean` (`orbitGen`). In the form
`nc:eq:Lc` for arbitrary radii: for `η > 0` there
is `L(η)` (in the paper `w_K C'_Λ (1 + log⁺(1/η))^k`) with
`#(Φ_ν ∩ 𝔅(Y)) ≤ L(η) r_*(ν)` for all radii `Y` and all `ν ∈ 𝒩_𝔞` with `|t_Y(ν)_ρ| ≥ η` at
every place `ρ` that is not Euclidean. -/
def OrbitGen : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : (K.K →+* ℂ) → ℝ, IsRadii K.K Y →
    ∀ ν ∈ normSetA K 𝔞,
      (∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → η ≤ normAtPlace ρ (typeAt K Y ν)) →
      (({d | d ∈ fibre K 𝔞 ν ∧ mixedEmbedding K.K d ∈ box K Y}.ncard : ℕ) : ℝ)
        ≤ L * rStar K 𝔞 ν

variable {K 𝔞}

/-- `X_ρ(cR) = c² X_ρ(R)`. -/
theorem Xrad_smul (c : ℝ) (R : (K.K →+* ℂ) → ℝ) (ρ : InfinitePlace K.F) :
    Xrad K (fun σ => c * R σ) ρ = c ^ 2 * Xrad K R ρ := by
  unfold Xrad; ring

theorem isRadii_smul {c : ℝ} (hc : 0 < c) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    IsRadii K.K fun σ => c * R σ :=
  ⟨fun σ => mul_pos hc (hR.1 σ), fun σ => by simp only [hR.2]⟩

/-- `OrbitGen` implies `nc:eq:Lc` with `c = 3` (`SettingStatements.OrbitCount`). -/
theorem orbitBound_of_orbitGen (h : OrbitGen K 𝔞) {η₀ : ℝ} (hη : 0 < η₀) :
    ∃ L : ℝ, 0 ≤ L ∧ OrbitBound K 𝔞 η₀ L := by
  obtain ⟨L, hL, H⟩ := h (η₀ / 9) (by positivity)
  refine ⟨L, hL, fun R hR ν hν => ⟨fibreIn_finite ν, ?_⟩⟩
  have hR3 := isRadii_smul (c := 3) (by norm_num) hR
  refine H (fun σ => 3 * R σ) hR3 ν hν.1 fun ρ hρ => ?_
  have h1 := hν.2.2 ρ hρ
  rw [normAtPlace_typeAt hR] at h1
  rw [normAtPlace_typeAt hR3, Xrad_smul]
  have hX := Xrad_pos hR ρ
  rw [le_div_iff₀ hX] at h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem orbitCount_of_orbitGen (h : OrbitGen K 𝔞) : OrbitCount K 𝔞 :=
  fun _ hη _ => orbitBound_of_orbitGen h hη

/-! ## The radii of the proof of Theorem E -/

variable (K)

/-- `Y^m_σ = 3 e^{C_Λ} R_σ / √|ρ(m)|` (`σ ∣ ρ`). -/
def YT (CΛ : ℝ) (R : (K.K →+* ℂ) → ℝ) (m : K.F) : (K.K →+* ℂ) → ℝ :=
  fun σ => 3 * Real.exp CΛ * R σ / Real.sqrt ‖σ (incl K m)‖

/-- `Y^{x,x'}_σ = min(3R_σ/|σ x|, 3R_σ/|σ x'|)`. -/
def Yxx (R : (K.K →+* ℂ) → ℝ) (x x' : K.K) : (K.K →+* ℂ) → ℝ :=
  fun σ => min (3 * R σ / ‖σ x‖) (3 * R σ / ‖σ x'‖)

variable {K}

theorem norm_conjugate (σ : K.K →+* ℂ) (z : K.K) :
    ‖ComplexEmbedding.conjugate σ z‖ = ‖σ z‖ := by
  rw [ComplexEmbedding.conjugate_coe_eq, RCLike.norm_conj]

theorem isRadii_YT {CΛ : ℝ} {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {m : K.F}
    (hm : ∀ σ : K.K →+* ℂ, 0 < ‖σ (incl K m)‖) : IsRadii K.K (YT K CΛ R m) := by
  refine ⟨fun σ => ?_, fun σ => ?_⟩
  · unfold YT
    have := hR.1 σ
    have := Real.sqrt_pos.2 (hm σ)
    positivity
  · unfold YT
    rw [hR.2, norm_conjugate]

theorem isRadii_Yxx {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {x x' : K.K} (hx : x ≠ 0)
    (hx' : x' ≠ 0) : IsRadii K.K (Yxx K R x x') := by
  refine ⟨fun σ => ?_, fun σ => ?_⟩
  · unfold Yxx
    have := hR.1 σ
    have h1 : 0 < ‖σ x‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hx)
    have h2 : 0 < ‖σ x'‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hx')
    exact lt_min (by positivity) (by positivity)
  · unfold Yxx
    rw [hR.2, norm_conjugate, norm_conjugate]

end

end Sieve
end PartIV
end ArithmeticRigidity

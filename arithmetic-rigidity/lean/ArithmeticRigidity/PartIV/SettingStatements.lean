/-
# Part IV: the section-level statements of the proof of Theorem `nc:thm:main`

Each statement is a `def … : Prop`, tagged with the label of the paper, for a field `K : CField`
and a fractional ideal `𝔞` of `K`. Nothing is asserted: there is no `sorry` and no `axiom` in
this file. Proved here: `twoSetEuclidean` (from Part II), `volBox_div_covolA`, `xR_unit`,
and `ncMainAt_of_balanced` (the reduction to balanced radii, Section `nc:sub:reductions`).

| `Prop` | label | section |
|---|---|---|
| `Balancing K c` | `nc:eq:balanced` | 2.2 |
| `FibreFinite` | `nc:lem:fibre`(b) | 4 |
| `OrbitBound`, `OrbitCount` | `nc:lem:orbit`, `nc:eq:Lc` | 2.3 |
| `LocalNorms` | `nc:lem:localnorms` | 3.1 |
| `HasseIntegral` | (N), `nc:lem:hasse`(a) | 2.4, 3.3 |
| `TheoremEQ K 𝔞 c` | `nc:thm:EQ` | 3 |
| `LemmaT K 𝔞 c` | `nc:lem:T` | 3.8 |
| `LemmaR` | `nc:lem:R` (`nc:eq:R1`, `nc:eq:R2`) | 5.1 |
| `CountingBound` | `nc:lem:count` (`nc:eq:C4`) | 5.2 |
| `ReductionLemma` | `nc:lem:red` | 6.2 |
| `TheoremE` | `nc:thm:E` | 7 |
| `TwoSetEuclidean`, `TwoSetLorentzian`, `TwoSetComplex` | `nc:lem:twoset`(a), (b), (c) | 8.1 |
| `NormKneserLevel K` | `cm:thm:NK` | 8.2 |
| `NormKneserInf` | `nc:thm:NKinf` | 8.2 |
| `FibrePropsA`, `FibrePropsB`, `FibrePropsC` | `nc:lem:fibreprops`(a), (b), (c) | 8.3 |
| `PropositionN` | `nc:prop:N` | 8.4 |
| `PropositionF` | `nc:prop:F` | 9 |
| `BoxCount K 𝔞 c` | Section `nc:sub:reductions` (`cm:lem:lattice`(c) for boxes) | 10.1 |
| `Step0 K 𝔞 c` | Step 0 of `nc:prop:limit` (`cm:sub:compact`) | 10.2 |
| `PropLimit K 𝔞 c` | `nc:prop:limit` | 10.2 |
| `NcMainBalanced K 𝔞 c` | `nc:thm:main` for balanced radii | 10.3 |

Not stated (internal to the proofs of the statements above): `nc:lem:U1`,
`nc:lem:hasse`(b), (c), `nc:lem:dirichlet`, `nc:lem:weak`, `nc:lem:G0`, `nc:lem:cellmeasure`,
`nc:prop:onecell`, `nc:lem:integral`, `nc:lem:fibre`(a), (c), `nc:lem:reduced`, `nc:lem:X`,
`nc:lem:identity`, `nc:lem:sections`, `nc:lem:line`, `nc:lem:hyp`, `nc:prop:geomean`,
`nc:lem:fibreprops`(d), `cm:lem:transfer`. They need objects that are not defined yet
(Grössencharacters, the group `𝒢`, windows `𝒲`).

## ISSUES

1. **"Uniformly over balanced radii"** (`nc:thm:EQ`, `nc:lem:T`): balanced for a constant `c`,
   which is a parameter here (see `Setting.lean`, ISSUES 7).
2. **`ν ∈ Ω`** for `ν ∈ 𝒩_𝔞` and `Ω ⊆ 𝔫̂₀`: `ν` is an element of `F`; the statements say "there is
   `ν' ∈ 𝔫₀` equal to `ν` whose diagonal image lies in `Ω`" (`normsIn`). This is the paper's
   meaning if `𝒩_𝔞 ⊆ 𝔫₀` (true; not proved here).
3. **`nc:thm:EQ`**: `Ω ⊆ 𝔫̂_{0,M}` compact open is a clopen subset of `𝔫̂₀` of level `M`. The
   second assertion (the same with `N(K^×) ∩ 𝔫₀` in place of `𝒩_𝔞`) is not stated; it is used
   only inside the proof.
4. **`nc:lem:T`**: `𝒱 ⊆ F_ℝ^∘ × 𝔫̂_{0,M}` open and bounded is an open subset of `F_ℝ × 𝔫̂₀` of
   level `M`, contained in `F_ℝ^∘ × 𝔫̂₀`, with bounded first coordinates. The `liminf` is
   stated as: for every `a` below the bound, the count is `≥ a 𝒶(x)` for all balanced `R` with
   `x(R)` large (as in `Fibres.lean`, ISSUES 3).
5. **`nc:lem:R`**: `γ₁ ≥ c_g / log(2/ε₁)` with `c_g` chosen before `ε₁`. "Prime to every prime
   of `K` above `𝒬`" is `¬ 𝔢 ≤ 𝔓`. The condition "`𝔭 ∣ 𝔪_{N(y)}`" is used in the equivalent
   form `y ∈ 𝔓𝔞 ∪ 𝔓̃𝔞` given in the paper, so `𝔪_ν` is not needed.
6. **`nc:lem:count`**: `c₁ = 9 e^{2C_Λ}` depends on the constant `C_Λ` of Section `nc:sub:pos`;
   `CountingBound` is stated for every `c₁ > 0` (equivalent, by rescaling `R`).
7. **`nc:lem:red`**: the constant `L_3(η₀) = w_K C'_Λ (1 + log(9/η₀))^k` is replaced by any
   constant `L` with the property `nc:eq:Lc` (`OrbitBound`), which is all the proof uses.
   `0 ≤ F_μ ≤ 1` is not part of the statement.
8. **`nc:lem:fibreprops`(b)**: the explicit `Λ_3(η₀)` is replaced by "there is `Λ_3`", and
   `H, H'` are continuous (the paper: bounded Borel); this is how it is used in
   `nc:prop:limit`.
9. **`nc:thm:NKinf`** is stated for the set of all infinite places (the form used by
   Proposition N), for subsets of `G = K_ℝ × 𝔞̂` that are compact and of level `M`; these are
   the paper's sets "of level `M` with compact windows". The statement for a subset `P` of the
   places, which the induction needs, is not stated.
10. **`nc:prop:F`**(i): "depends only on the ideal `𝔪_ν`" is stated as invariance under
    multiplication by units of `𝒪_F` (two elements of `𝒩_𝔞` have the same `𝔪_ν` iff they
    differ by a unit of `F`).
11. **`nc:prop:limit`**: weak convergence is tested against all continuous functions on `G`
    (the measures live on the compact set `𝔅_1 × 𝔞̂`). The sets `S_i` are finite subsets of the
    subtype `𝔞`. The `liminf` is stated as in ISSUES 4, with `ENNReal` on the measure side.
12. **`Step0`** (weak compactness, `λ ≤ m`, Radon–Nikodym) is a statement here; for `ℤ[i]` it
    is proved in `MainProof.lean` (`step0_limit`).
-/
import ArithmeticRigidity.PartIV.SettingAdelic
import ArithmeticRigidity.PartII.BrunnMinkowski

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## A. Units, balanced radii, orbits (Part IV, Section 2) -/

/-- **`nc:eq:balanced`** (Section `nc:sub:units`; Dirichlet's unit theorem for `K`): there is a
constant `c ≥ 1` such that every `R` is `ε R'` with `ε ∈ 𝒪_K^×` and `R'` balanced. Stated as:
`(|σ ε| R_σ)_σ` is balanced for a suitable unit `ε`. -/
def Balancing (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R →
    ∃ ε : (𝓞 K.K)ˣ, IsBalanced K c fun σ => ‖σ ((ε : 𝓞 K.K) : K.K)‖ * R σ

/-- **`nc:lem:fibre`(b)**: `Φ_ν` is a finite union of orbits of `U¹`. -/
def FibreFinite : Prop :=
  ∀ ν : K.F, {o : Set K.K | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d}.Finite

/-- The bound `nc:eq:Lc` with `c = 3`, for a constant `L = L_3(η₀)`:
`#(Φ_ν ∩ 𝔅(3R)) ≤ L r_*(ν)` for all `ν ∈ 𝒩_𝔞` with `t_R(ν) ∈ 𝔗_9^{η₀}`. -/
def OrbitBound (η₀ L : ℝ) : Prop :=
  ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R →
    ∀ ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀),
      (fibreIn K 𝔞 R 3 ν).Finite ∧ ((fibreIn K 𝔞 R 3 ν).ncard : ℝ) ≤ L * rStar K 𝔞 ν

/-- **Lemma `nc:lem:orbit`** (orbit count), in the form `nc:eq:Lc` with `c = 3` in which it is
used: for every `η₀ ∈ (0,1)` there is `L_3(η₀)`. -/
def OrbitCount : Prop := ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ L : ℝ, 0 ≤ L ∧ OrbitBound K 𝔞 η₀ L

/-! ## B. Norms by type (Part IV, Section 3) and the local-global theorem -/

/-- **Lemma `nc:lem:localnorms`** (measures): the Haar measure of `N(𝔞_p) = ∏_{v ∣ p} N(𝔞_v)` in
`𝔫_{0,p}` is the product of the local densities `1`, `q_v/(q_v+1)`, `1/2`. -/
def LocalNorms : Prop :=
  ∀ p : Nat.Primes, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) = ENNReal.ofReal (densityM K p)

/-- **The local-global theorem** ((N) of Section `nc:sub:cited`: Hasse's norm theorem, with
Lemma `nc:lem:localnorms`), in the form available in the model: an element of `𝔫₀ ∖ {0}` that
is positive at the Euclidean places and a local norm from `𝔞_p` for every `p` is a norm from
`K^×`. (Lemma `nc:lem:hasse` itself, with the symbols `η_v`, is not stated.) -/
def HasseIntegral : Prop :=
  ∀ ν : n0 K 𝔞, (ν : K.F) ≠ 0 →
    (∀ (ρ : InfinitePlace K.F) (h : IsEuclidean K ρ), 0 < (mixedEmbedding K.F ν).1 ⟨ρ, h.1⟩) →
    (∀ p : Nat.Primes, diagNP K 𝔞 p ν ∈ Set.range (normHatP K 𝔞 p)) →
    ∃ z : K.K, relNorm K z = ν

/-- The norms `ν ∈ 𝒩_𝔞` (as elements of `F`) whose image in `F_ℝ × 𝔫̂₀` at scale `R` lies in
`𝒱`. -/
def normsIn (R : (K.K →+* ℂ) → ℝ) (𝒱 : Set (mixedSpace K.F × NHat K 𝔞)) : Set K.F :=
  {ν | ν ∈ normSetA K 𝔞 ∧ ∃ ν' : n0 K 𝔞, (ν' : K.F) = ν ∧ typeOf K 𝔞 R ν' ∈ 𝒱}

/-- **Theorem `nc:thm:EQ`** (norms by type), for the balancing constant `c`: for `M ≥ 1`,
`Ω ⊆ 𝔫̂_{0,M}` compact open and a cell `𝒟`, as `x = x(R) → ∞`, uniformly over balanced `R`,
`#{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝒟, ν ∈ Ω} = (𝗇_M(Ω) Leb(𝒟) + o(1)) (β_K / covol(𝔫₀)) x / √(log x)`. -/
def TheoremEQ (c : ℝ) : Prop :=
  ∀ (M : ℕ) (Ω : Set (NHat K 𝔞)) (𝒟 : Set (mixedSpace K.F)), 1 ≤ M → IsClopen Ω →
    LevelSetN K 𝔞 M Ω → IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ,
      ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K c R → x₀ ≤ xR K R →
        |((normsIn K 𝔞 R (𝒟 ×ˢ Ω)).ncard : ℝ) -
          (sn K 𝔞 Ω).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) * sa (xR K R)|
          ≤ ε * sa (xR K R)

/-- **Lemma `nc:lem:T`** (types of norms): for `𝒱 ⊆ F_ℝ^∘ × 𝔫̂_{0,M}` open and bounded,
`liminf #{ν ∈ 𝒩_𝔞 : (t_R(ν), ν) ∈ 𝒱} / 𝒶(x) ≥ (β_K / covol(𝔫₀)) (Leb × 𝗇_M)(𝒱)` over balanced
`R`; stated as: for every `a` below the right-hand side, eventually the count is `≥ a 𝒶(x)`. -/
def LemmaT (c : ℝ) : Prop :=
  ∀ (M : ℕ) (𝒱 : Set (mixedSpace K.F × NHat K 𝔞)), 1 ≤ M → IsOpen 𝒱 → LevelSet K 𝔞 M 𝒱 →
    (∀ x ∈ 𝒱, x.1 ∈ FRopen K) → (∃ C : ℝ, ∀ x ∈ 𝒱, ∀ ρ : InfinitePlace K.F, normAtPlace ρ x.1 ≤ C) →
    ∀ a : ℝ, ENNReal.ofReal a < ENNReal.ofReal (betaK K / covolN K 𝔞) * typeMeasure K 𝔞 𝒱 →
      ∃ x₀ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K c R → x₀ ≤ xR K R →
        a * sa (xR K R) ≤ ((normsIn K 𝔞 R 𝒱).ncard : ℝ)

/-! ## C. The sieve (Part IV, Section 5) -/

/-- `ρ_𝒬(y)`: `1` if `y ≠ 0` and no prime of `𝒬` divides `𝔪_{N(y)}`, i.e.
`y ∉ 𝔓𝔞` for every prime `𝔓` of `K` above a prime of `𝒬`; `0` otherwise. -/
def sieveInd (𝒬 : Finset (PrimeF K)) (y : K.K) : ℝ :=
  if y ≠ 0 ∧ ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) →
      y ∉ (𝔓.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 then 1 else 0

/-- `V_𝒬 = ∏_{𝔭 ∈ 𝒬} (1 - 1/N𝔭)²`. -/
def sieveV (𝒬 : Finset (PrimeF K)) : ℝ := ∏ 𝔭 ∈ 𝒬, (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2

/-- **Lemma `nc:lem:R`** (Lemma R, with interval factors): `nc:eq:R1` and `nc:eq:R2`. -/
def LemmaR : Prop :=
  ∃ cg : ℝ, 0 < cg ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 → ∃ Q₁ 𝒦₁ γ₁ Y₀ : ℝ,
    1 ≤ Q₁ ∧ 1 ≤ 𝒦₁ ∧ 0 < γ₁ ∧ γ₁ < 1 ∧ cg / Real.log (2 / ε₁) ≤ γ₁ ∧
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

/-- **`nc:eq:C4`** (Lemma `nc:lem:count`, second statement): the number of norms of type in
`𝔗_{c₁}` is `O(x / √(log x))`, for all radii. -/
def CountingBound : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → ∃ C x₁ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → x₁ ≤ xR K R →
    (normCount K 𝔞 R (typeBox K c₁) : ℝ) ≤ C * sa (xR K R)

/-! ## D. Fibre sums: the reduction (Section 6) and Theorem E (Section 7) -/

/-- The minor-arc quantity `∑_{ν ∈ 𝒩_𝔞, t_R(ν) ∈ 𝔗_9^{η₀}} |S_ν^R(θ)| / r_*(ν)`. -/
def minorSum (R : (K.K →+* ℂ) → ℝ) (η₀ : ℝ) (θ : mixedSpace K.K) : ℝ :=
  ∑ᶠ ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀), ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν

/-- **Theorem `nc:thm:E`** (Theorem E: fibre sums on minor arcs). -/
def TheoremE : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ Q 𝒦 x₀ : ℝ, 1 ≤ Q ∧ 1 ≤ 𝒦 ∧
    ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → x₀ ≤ xR K R →
      ∀ θ : mixedSpace K.K, θ ∉ majorArcs K 𝔞 Q 𝒦 R → minorSum K 𝔞 R η₀ θ ≤ ε * sa (xR K R)

/-- `F_μ = 1_S * μ` for a finitely supported `μ` on `𝔞`. -/
def smooth (S : Finset K.K) (μ : K.K →₀ ℝ) (z : K.K) : ℝ :=
  μ.sum fun u m => if z - u ∈ S then m else 0

/-- `(F_μ * F̃_μ)(d) = ∑_z F_μ(z) F_μ(z - d)`. -/
def smoothConv (S : Finset K.K) (μ : K.K →₀ ℝ) (d : K.K) : ℝ :=
  ∑ᶠ z : K.K, smooth K S μ z * smooth K S μ (z - d)

/-- `μ̂(θ) = ∑_z μ(z) e(-⟨θ, z⟩)`. -/
def muHat (μ : K.K →₀ ℝ) (θ : mixedSpace K.K) : ℂ :=
  μ.sum fun u m => (m : ℂ) * eC (-pairing K θ (mixedEmbedding K.K u))

/-- `T_ν = #{(z, z') ∈ S² : N(z - z') = ν}`. -/
def pairCount (S : Finset K.K) (ν : K.F) : ℕ :=
  ((S ×ˢ S).filter fun zz => relNorm K (zz.1 - zz.2) = ν).card

/-- **Lemma `nc:lem:red`** (the reduction), with `L = L_3(η₀)` a constant satisfying
`nc:eq:Lc` (`OrbitBound`). -/
def ReductionLemma : Prop :=
  ∀ (R : (K.K →+* ℂ) → ℝ) (S : Finset K.K) (μ : K.K →₀ ℝ) (η₀ ε Q 𝒦 L : ℝ), IsRadii K.K R →
    (S : Set K.K) ⊆ modelSetK K 𝔞 R → (∀ u, 0 ≤ μ u) → (μ.sum fun _ m => m) = 1 →
    (∀ u ∈ μ.support, u ∈ modelSetK K 𝔞 fun σ => R σ / 2) →
    0 < η₀ → 0 < ε → 1 ≤ Q → 1 ≤ 𝒦 → OrbitBound K 𝔞 η₀ L →
    (∀ θ ∈ majorArcs K 𝔞 Q 𝒦 R, 1 - ‖muHat K μ θ‖ ^ 2 ≤ ε) →
    (∀ θ : mixedSpace K.K, θ ∉ majorArcs K 𝔞 Q 𝒦 R → minorSum K 𝔞 R η₀ θ ≤ ε * sa (xR K R)) →
    ∃ e : K.F → ℝ, (∀ ν, 0 ≤ e ν) ∧
      ∑ᶠ ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀), e ν / rStar K 𝔞 ν
        ≤ ε * S.card * sa (xR K R) ∧
      ∀ ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀),
        ∑ᶠ d ∈ fibre K 𝔞 ν, smoothConv K S μ d - ε * S.card * L * rStar K 𝔞 ν - e ν
          ≤ pairCount K S ν

/-! ## E. The norm Kneser inequality and the fibre measure (Section 8) -/

/-- **Theorem `nc:lem:twoset`(a)** = Lemma `ds:lem:Linf` (Euclidean place, constant `4/π`). -/
def TwoSetEuclidean : Prop :=
  ∀ W W' : Set ℂ, IsCompact W → IsCompact W' → W.Nonempty → W'.Nonempty →
    4 / Real.pi * min (volume W).toReal (volume W').toReal
      ≤ (volume ((fun z : ℂ × ℂ => ‖z.1 - z.2‖ ^ 2) '' (W ×ˢ W'))).toReal

/-- (a) is proved in Part II, from Brunn–Minkowski in the plane (`PartII.BM.lem_Linf_proved`,
which has no `sorry`; `PartII.NormKneser.lem_Linf_min` still goes through a `sorry`). -/
theorem twoSetEuclidean : TwoSetEuclidean := fun _ _ hW hW' hne hne' =>
  le_trans (PartII.NormKneser.lem_Linf_second ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (PartII.BM.lem_Linf_proved hW hW' hne hne')

/-- **Theorem `nc:lem:twoset`(b)** (Lorentzian place, constant `1`). -/
def TwoSetLorentzian : Prop :=
  ∀ W W' : Set (ℝ × ℝ), IsCompact W → IsCompact W' → W.Nonempty → W'.Nonempty →
    min (volume W).toReal (volume W').toReal
      ≤ (volume ((fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1 - z.2.1) * (z.1.2 - z.2.2)) ''
          (W ×ˢ W'))).toReal

/-- **Theorem `nc:lem:twoset`(c)** (complex place, constant `6/π`). -/
def TwoSetComplex : Prop :=
  ∀ W W' : Set (ℂ × ℂ), IsCompact W → IsCompact W' → W.Nonempty → W'.Nonempty →
    6 / Real.pi * min (volume W).toReal (volume W').toReal
      ≤ (volume ((fun z : (ℂ × ℂ) × (ℂ × ℂ) => (z.1.1 - z.2.1) * (z.1.2 - z.2.2)) ''
          (W ×ˢ W'))).toReal

/-- **Theorem `cm:thm:NK`** (norm Kneser inequality at the finite places), level by level, for
`𝔞 = 𝒪_K`: the `NormFactor` of `K/F` at every level `M` has the one-set property
`Haar(X) ≤ ν(N(X - X))`. -/
def NormKneserLevel : Prop :=
  ∀ (M : ℕ) (hM : M ≠ 0), (levelFactor K M hM).OneSet

/-- `c_∞ = (4/π)^e (6/π)^s` (Theorem `nc:thm:NKinf`). -/
def cInf : ℝ := (4 / Real.pi) ^ numE K * (6 / Real.pi) ^ numS K

/-- **Theorem `nc:thm:NKinf`** (norm Kneser inequality with places of all kinds), for the set
of all infinite places: for `X ⊆ K_ℝ × 𝔞̂` nonempty, compact, of level `M`,
`(Leb × 𝗇)(𝐍(X - X)) ≥ (4/π)^e (6/π)^s m(X)`. -/
def NormKneserInf : Prop :=
  ∀ (M : ℕ) (X : Set (G K 𝔞)), 1 ≤ M → IsCompact X → X.Nonempty → LevelSetG K 𝔞 M X →
    IsCompact (normHat K 𝔞 '' (X - X)) ∧
    ENNReal.ofReal (cInf K) * mG K 𝔞 X ≤ typeMeasure K 𝔞 (normHat K 𝔞 '' (X - X))

/-- **Lemma `nc:lem:fibreprops`(a)**: the support of `σ_{t,δ}` is the whole fibre. -/
def FibrePropsA : Prop :=
  ∀ x ∈ typeDomain K 𝔞, sigma K 𝔞 x (normHat K 𝔞 ⁻¹' {x})ᶜ = 0 ∧
    ∀ d : G K 𝔞, normHat K 𝔞 d = x → ∀ U : Set (G K 𝔞), IsOpen U → d ∈ U → 0 < sigma K 𝔞 x U

/-- **Lemma `nc:lem:fibreprops`(b)**: for `η₀ ∈ (0,1)` there is `Λ_3(η₀)` with
`|Ψ_H - Ψ_{H'}| ≤ Λ_3(η₀) ‖H - H'‖_∞` at the points with `|t_ρ| ≥ η₀` at the places that are
not Euclidean, for bounded continuous `H, H'` vanishing outside `𝔅_3 × 𝔞̂`. -/
def FibrePropsB : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ Λ₃ : ℝ, 0 ≤ Λ₃ ∧
    ∀ (H H' : G K 𝔞 → ℝ) (c : ℝ), Continuous H → Continuous H' → SuppInBox K 𝔞 3 H →
      SuppInBox K 𝔞 3 H' → (∀ x, |H x - H' x| ≤ c) →
      ∀ x : mixedSpace K.F × NHat K 𝔞, x.1 ∈ FRbullet K →
        (∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → η₀ ≤ normAtPlace ρ x.1) →
        |Psi K 𝔞 H x - Psi K 𝔞 H' x| ≤ Λ₃ * c

/-- **Lemma `nc:lem:fibreprops`(c)**: for `H` continuous with compact support and of level `M`,
`Ψ_H(t, δ)` depends only on `t` and `(δ_v)_{v ∣ M}` and is continuous on `Ω_M`; and `Ω_M` is
relatively open in `F_ℝ^• × 𝔫̂_{0,M}`. -/
def FibrePropsC : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    (∃ U : Set (mixedSpace K.F × NHat K 𝔞), IsOpen U ∧
      OmegaM K 𝔞 M = U ∩ {x | x.1 ∈ FRbullet K}) ∧
    ∀ H : G K 𝔞 → ℝ, Continuous H → HasCompactSupport H → LevelFn K 𝔞 M H →
      (∀ (t : mixedSpace K.F) (δ δ' : NHat K 𝔞),
        (∀ p : Nat.Primes, (p : ℕ) ∣ M → δ p = δ' p) → Psi K 𝔞 H (t, δ) = Psi K 𝔞 H (t, δ')) ∧
      ContinuousOn (Psi K 𝔞 H) (OmegaM K 𝔞 M)

/-- **Proposition `nc:prop:N`** (Proposition N). -/
def PropositionN : Prop :=
  ∀ F : G K 𝔞 → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → (∃ c, SuppInBox K 𝔞 c F) →
    ENNReal.ofReal (cInf K) * mG K 𝔞 {x | 0 < F x}
      ≤ typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) ∧
    ENNReal.ofReal (∫ x, F x ∂(mG K 𝔞)) ≤ mG K 𝔞 {x | 0 < F x}

/-! ## F. Equidistribution of the fibres (Section 9) -/

/-- **Proposition `nc:prop:F`** (Proposition F). -/
def PropositionF : Prop :=
  ∀ (M : ℕ) (H : G K 𝔞 → ℝ) (ε η₀ : ℝ), 1 ≤ M → Continuous H → LevelFn K 𝔞 M H →
    SuppInBox K 𝔞 3 H → 0 < ε → 0 < η₀ → η₀ < 1 →
    ∃ E : Set K.F, E ⊆ normSetA K 𝔞 ∧
      (∀ ν ∈ normSetA K 𝔞, ∀ u : (𝓞 K.F)ˣ, (((u : 𝓞 K.F) : K.F) * ν ∈ normSetA K 𝔞) →
        (ν ∈ E ↔ ((u : 𝓞 K.F) : K.F) * ν ∈ E)) ∧
      (∀ ε' : ℝ, 0 < ε' → ∃ x₀ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → x₀ ≤ xR K R →
        (({ν | ν ∈ E ∧ typeAt K R ν ∈ typeBox K 9}.ncard : ℝ)) ≤ ε' * sa (xR K R)) ∧
      ∀ (R : (K.K →+* ℂ) → ℝ) (ν : n0 K 𝔞), IsRadii K.K R → (ν : K.F) ∈ normSetA K 𝔞 →
        (ν : K.F) ∉ E → typeAt K R ν ∈ typeBoxAway K 9 η₀ →
        |(∑ᶠ d ∈ {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν}, H (emb K 𝔞 R d)) / rStar K 𝔞 ν
          - Psi K 𝔞 H (typeOf K 𝔞 R ν)| ≤ ε

/-! ## G. The limit theorem and the proof of Theorem `nc:thm:main` (Section 10) -/

/-- `W_R = x(R) / covol(𝔞)`. -/
def WR (R : (K.K →+* ℂ) → ℝ) : ℝ := xR K R / covolA K 𝔞

/-- `∫ g dλ` for the measure `λ = W_R⁻¹ ∑_{z ∈ S} δ_{(z/R, z)}` on `G`. -/
def lam (R : (K.K →+* ℂ) → ℝ) (S : Finset 𝔞) (g : G K 𝔞 → ℝ) : ℝ :=
  (WR K 𝔞 R)⁻¹ * ∑ z ∈ S, g (emb K 𝔞 R z)

/-- The measures `λ_i` converge weakly to `F dm`. -/
def IsLimit (R : ℕ → (K.K →+* ℂ) → ℝ) (S : ℕ → Finset 𝔞) (F : G K 𝔞 → ℝ) : Prop :=
  ∀ g : G K 𝔞 → ℝ, Continuous g →
    Tendsto (fun i => lam K 𝔞 (R i) (S i) g) atTop (𝓝 (∫ x, g x * F x ∂(mG K 𝔞)))

/-- A sequence of balanced radii with `x(R_i) → ∞` and of subsets `S_i ⊆ M(𝔞, R_i)`. -/
def IsBoxSeq (c : ℝ) (R : ℕ → (K.K →+* ℂ) → ℝ) (S : ℕ → Finset 𝔞) : Prop :=
  (∀ i, IsRadii K.K (R i) ∧ IsBalanced K c (R i)) ∧ Tendsto (fun i => xR K (R i)) atTop atTop ∧
    ∀ i, ∀ z ∈ S i, mixedEmbedding K.K (z : K.K) ∈ box K (R i)

/-- The points of `S ⊆ 𝔞` as points of the plane. -/
def toPlane (S : Finset 𝔞) : Finset ℂ := S.image fun z : 𝔞 => ((z : K.K) : ℂ)

/-- **Section `nc:sub:reductions`** (lattice points in balanced boxes; item 2 of the proof of
Lemma `nc:lem:R`): `|M(𝔞,R)| ≤ C (1 + W_R)`, and `|M(𝔞,R)| = vol(𝔅_1) W_R (1 + o(1))`. -/
def BoxCount (c : ℝ) : Prop :=
  (∃ C : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K c R →
    (modelSetK K 𝔞 R).Finite ∧ ((modelSetK K 𝔞 R).ncard : ℝ) ≤ C * (1 + WR K 𝔞 R)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K c R →
    x₀ ≤ xR K R →
    |((modelSetK K 𝔞 R).ncard : ℝ) - volBox K (fun _ => 1) * WR K 𝔞 R| ≤ ε * WR K 𝔞 R

/-- **Step 0 of the proof of Proposition `nc:prop:limit`** (Section `cm:sub:compact`, Step 0;
weak compactness and `λ ≤ m`): a subsequence has a limit `F dm`, `F : G → [0,1]` measurable and
zero outside `𝔅_1 × 𝔞̂`. -/
def Step0 (c : ℝ) : Prop :=
  ∀ (R : ℕ → (K.K →+* ℂ) → ℝ) (S : ℕ → Finset 𝔞), IsBoxSeq K 𝔞 c R S →
    ∃ (φ : ℕ → ℕ) (F : G K 𝔞 → ℝ), StrictMono φ ∧ Measurable F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      SuppInBox K 𝔞 1 F ∧ IsLimit K 𝔞 (R ∘ φ) (S ∘ φ) F

/-- **Proposition `nc:prop:limit`** (the limit theorem). -/
def PropLimit (c : ℝ) : Prop :=
  ∀ (R : ℕ → (K.K →+* ℂ) → ℝ) (S : ℕ → Finset 𝔞) (F : G K 𝔞 → ℝ), IsBoxSeq K 𝔞 c R S →
    Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → SuppInBox K 𝔞 1 F → IsLimit K 𝔞 R S F →
    Tendsto (fun i => ((S i).card : ℝ) / WR K 𝔞 (R i)) atTop (𝓝 (∫ x, F x ∂(mG K 𝔞))) ∧
    ∀ a : ℝ, ENNReal.ofReal a < ENNReal.ofReal (betaK K / covolN K 𝔞) *
        typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) →
      ∀ᶠ i in atTop, a * sa (xR K (R i)) ≤ (D (toPlane K 𝔞 (S i)) : ℝ)

/-- Theorem `nc:thm:main` for the ideal `𝔞` and balanced radii (constant `c`). -/
def NcMainBalanced (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < 1 →
    ∃ n₁ : ℕ, ∀ (R : (K.K →+* ℂ) → ℝ) (S : Finset ℂ), IsRadii K.K R → IsBalanced K c R →
      (S : Set ℂ) ⊆ modelSet K.K 𝔞 R → n₁ ≤ S.card →
      δ * (volBox K R / covolA K 𝔞) ≤ S.card →
      (1 - τ₀) * kappa K * S.card / Real.sqrt (Real.log S.card) ≤ D S

/-! ## H. The skeleton -/

/-- `vol 𝔅(R) / covol(𝔞)` is the quantity in the hypothesis of `NcMainAt`. -/
theorem volBox_div_covolA (h𝔞 : 𝔞 ≠ 0) (R : (K.K →+* ℂ) → ℝ) :
    volBox K R / covolA K 𝔞 = (2 * Real.pi) ^ nrComplexPlaces K.K *
      (2 : ℝ) ^ nrRealPlaces K.K * (xR K R / ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)) /
        Real.sqrt (absDiscrK K) := by
  unfold volBox covolA
  have hN : ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.2 h𝔞
  have hd : Real.sqrt (absDiscrK K) ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.K)))).ne'
  rw [mul_pow, inv_pow]
  field_simp

/-- `∏_σ |σ α| = |N_{K/ℚ} α|` (as `PartIII.prod_norm_embeddings` in `Quadratic.lean`, which is
not imported here). -/
theorem prod_norm_embeddings' (α : K.K) :
    ∏ σ : K.K →+* ℂ, ‖σ α‖ = ((|Algebra.norm ℚ α| : ℚ) : ℝ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ α
  have h2 : ∏ σ : K.K →+* ℂ, σ α = ∏ σ : K.K →ₐ[ℚ] ℂ, σ α :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom K.K ℂ) _ _ (fun σ => rfl)
  rw [← norm_prod, h2, ← h]
  simp

/-- `x(εR) = x(R)` for a unit `ε` (Section `nc:sub:units`). -/
theorem xR_unit (ε : (𝓞 K.K)ˣ) (R : (K.K →+* ℂ) → ℝ) :
    xR K (fun σ => ‖σ ((ε : 𝓞 K.K) : K.K)‖ * R σ) = xR K R := by
  unfold xR
  rw [Finset.prod_mul_distrib, prod_norm_embeddings', Units.norm]
  simp

/-- **Section `nc:sub:reductions`, "Balanced radii"**: Theorem `nc:thm:main` follows from its
case of balanced radii, because every `R` is `ε R'` with `R'` balanced and multiplication by a
unit is a similarity of the plane that preserves `𝔞`. (The reduction "the ideal class" is not
needed: `NcMainAt` quantifies over all `𝔞`.) -/
theorem ncMainAt_of_balanced {c : ℝ} (hbal : Balancing K c)
    (h : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → NcMainBalanced K 𝔞 c) :
    NcMainAt K := by
  intro 𝔞 h𝔞 δ hδ τ₀ h0 h1
  obtain ⟨n₁, hn₁⟩ := h 𝔞 h𝔞 δ hδ τ₀ h0 h1
  refine ⟨n₁, fun R S hR hS hcard hdens => ?_⟩
  obtain ⟨ε, hε⟩ := hbal.2 R hR
  set e : K.K := ((ε : 𝓞 K.K) : K.K) with he
  have he0 : e ≠ 0 := by
    rw [he]
    exact_mod_cast ε.ne_zero
  have heC : (e : ℂ) ≠ 0 := fun h0 => he0 (Subtype.ext h0)
  have hσe : ∀ σ : K.K →+* ℂ, 0 < ‖σ e‖ := fun σ => norm_pos_iff.2 ((map_ne_zero σ).2 he0)
  have hinj : Function.Injective fun z : ℂ => (e : ℂ) * z + 0 := by
    intro x y hxy
    simpa [heC] using hxy
  have hD : D (S.image fun z => (e : ℂ) * z + 0) = D S := D_image_similarity S _ 0 heC
  have hc : (S.image fun z => (e : ℂ) * z + 0).card = S.card :=
    Finset.card_image_of_injective _ hinj
  have hR' : IsRadii K.K fun σ => ‖σ e‖ * R σ := by
    refine ⟨fun σ => mul_pos (hσe σ) (hR.1 σ), fun σ => ?_⟩
    simp only [hR.2 σ, ComplexEmbedding.conjugate_coe_eq, RCLike.norm_conj]
  have key := hn₁ (fun σ => ‖σ e‖ * R σ) (S.image fun z => (e : ℂ) * z + 0) hR' hε ?_ ?_ ?_
  · rwa [hc, hD] at key
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨hzK, hz𝔞, hσ⟩ := hS hz
    have hmem : e * ⟨z, hzK⟩ ∈ 𝔞 := by
      have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (ε : 𝓞 K.K) hz𝔞
      rwa [Algebra.smul_def] at this
    have hw : (e : ℂ) * z + 0 = ((e * ⟨z, hzK⟩ : K.K) : ℂ) := by simp
    rw [hw]
    refine ⟨(e * ⟨z, hzK⟩ : K.K).2, hmem, fun σ => ?_⟩
    rw [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hσ σ) (norm_nonneg _)
  · rwa [hc]
  · rw [hc, volBox_div_covolA K 𝔞 h𝔞]
    have hx := xR_unit K ε R
    rw [← he] at hx
    rw [hx]
    exact hdens

end

end PartIV
end ArithmeticRigidity

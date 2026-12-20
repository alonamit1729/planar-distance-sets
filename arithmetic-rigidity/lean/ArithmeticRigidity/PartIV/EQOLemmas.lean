/-
# Part IV, Section `nc:sec:EQ`: the statements of the lemmas behind Proposition `nc:prop:onecell`

Paper: `hexagon/part4.tex`, lines 733 to 1060. See the header of `EQOChain.lean`.

Statements only (`def … : Prop`), in the vocabulary of `EQClassical.lean` (`IsIdealChar`,
`IsGrossen`, `IsNormPower`, `IsInfChar`):

* `LemHasseB`, `LemHasseC`: Lemma `nc:lem:hasse`(b), (c);
* `LemChar`: Lemma `nc:lem:char`;
* `LemDirichlet`: Lemma `nc:lem:dirichlet`;
* `LemWeak`: Lemma `nc:lem:weak` for the test functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)` (the first paragraph
  of its proof, `nc:eq:mxi` evaluated); the passage to bounded functions with null set of
  discontinuities, by (SW), belongs to Steps 2 and 3 of the proof of the proposition here.

## Modelling

1. A character of `I_F` is given by its values on the nonzero integral ideals (`IsIdealChar`).
   `χ` is `chiF`: `χ(𝔪) = ∏_{𝔭 inert} (-1)^{v_𝔭(𝔪)}`; at the ramified primes it has the value `1`
   (the paper's `χ` is a character of `I^{Ram}` only; it enters only through `L^{Σ₂}(s, υχ)` with
   `Σ₂ ⊇ Ram`).
2. A local character on a finite set `V'` (`LocalChar`) is a family of continuous characters of
   finite order of the groups `F_v^×`, `v ∈ V'`; its value on `ν ∈ F^×` is `LocalChar.eval`.
3. `𝕋_F = F¹_ℝ/U` is not constructed. A character of `𝕋_F` is a continuous character `ω` of
   `F_ℝ^×` that is trivial on `U = 𝒪_F^×` and on the scalars `ℝ_{>0}` (`IsTorusChar`); for
   `𝔪 ∈ 𝒞` (`𝔪 𝔫₀ = (ν)`), `ω(θ(𝔪)) = ω(ν)` is `thetaChar`. The products `ψ ω̃` of a class character
   and an extension of `(ν) ↦ ω(ν)` are exactly the characters `υ` of `I_F` with
   `υ((ν)) = ω(ν)` for all `ν` (`IsUnramGrossen`).
4. `S` is `EQS.SNorm K` (`𝔪𝒪_K = 𝔅 τ𝔅`), as in `EQS.IntegralB`; `S_a` is `Sa K V a`.
-/
import ArithmeticRigidity.PartIV.EQOLocal

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. The character `χ`, the sets `S_a`, the constants -/

/-- `v` is inert in `K`: neither split nor ramified. -/
def IsInertP (v : PrimeF K) : Prop := ¬ IsSplitPrime K v ∧ ¬ IsRamPrime K v

/-- `v_𝔭(𝔪)` for a nonzero integral ideal `𝔪`. -/
def vcount (v : PrimeF K) (𝔪 : Ideal (𝓞 K.F)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk 𝔪).factors

/-- `χ`, the character of `K/F` on the integral ideals of `F`:
`χ(𝔪) = (-1)^{∑_{𝔭 inert} v_𝔭(𝔪)}` (value `1` at split and at ramified primes). -/
def chiF (𝔪 : Ideal (𝓞 K.F)) : ℂ :=
  ∏ᶠ (v : PrimeF K) (_ : IsInertP K v), (-1 : ℂ) ^ vcount K v 𝔪

/-- `sgn_E(a) = ∏_{ρ Euclidean} sgn ρ(a)` for `a ∈ F^×`. -/
def sgnE (a : K.F) : ℂ := (-1 : ℂ) ^ ({ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ a}).ncard

/-- `sgn_E` on `F_ℝ^×`. -/
def sgnEinf (x : mixedSpace K.F) : ℂ :=
  ∏ᶠ (ρ : {ρ : InfinitePlace K.F // IsReal ρ}) (_ : IsEuclidean K ρ.1),
    ((SignType.sign (x.1 ρ) : ℤ) : ℂ)

/-- `S_a = {𝔪 ∈ S : v(𝔪) = a_v for all v ∈ V}`. -/
def Sa (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) : Set (Ideal (𝓞 K.F)) :=
  {𝔪 | 𝔪 ∈ SNorm K ∧ ∀ v ∈ V, 𝔪 ≤ v.asIdeal ^ a v ∧ ¬ 𝔪 ≤ v.asIdeal ^ (a v + 1)}

/-- `d_a = ∏_{v ∈ V} d_v(a_v)`. -/
def dProd (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) : ℝ := ∏ v ∈ V, dLoc K v (a v)

/-- `b_K = √(ρ_F L(1,χ) E/π)`. -/
def bK : ℝ := Real.sqrt (residueF K * LOneChi K * eulerE K / Real.pi)

/-- `b_K/ρ_F = bRho K`, so `β_K = 2^{1-r} b_K/ρ_F` (`betaK_eq`). -/
theorem bK_div (h : 0 < residueF K) : bK K / residueF K = bRho K := by
  unfold bK bRho
  rw [← Real.sqrt_sq h.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h.le]
  congr 1
  field_simp

/-- The ideals of `F` supported on a finite set `Σ` of primes. -/
def SuppOn (S : Finset (PrimeF K)) (𝔣 : Ideal (𝓞 K.F)) : Prop :=
  𝔣 ≠ ⊥ ∧ ∀ v : PrimeF K, 𝔣 ≤ v.asIdeal → v ∈ S

/-- `∏_{v ∈ Σ} 𝔭_v`: an ideal `𝔠` is prime to `Σ` if it is coprime to this product. -/
def prodP (S : Finset (PrimeF K)) : Ideal (𝓞 K.F) := ∏ v ∈ S, v.asIdeal

/-- The restriction of `υ` to `I^Σ` is a Grössencharacter modulo an ideal supported on `Σ`. -/
def IsGrossenOn (S : Finset (PrimeF K)) (υ : Ideal (𝓞 K.F) → ℂ) : Prop :=
  ∃ 𝔣 : Ideal (𝓞 K.F), SuppOn K S 𝔣 ∧ IsGrossen K.F 𝔣 υ

/-! ## 2. Lemma `nc:lem:hasse`(b), (c) -/

/-- **(P) Lemma `nc:lem:hasse`(b)**: `χ((ν)) = η_Ram(ν) sgn_E(ν)` for `ν ∈ F^×` that is a unit at
every prime of `Ram`; stated for `ν ∈ 𝒪_F` (a general `ν` is a quotient of two such elements,
after multiplying numerator and denominator by an integer prime to `Ram`). -/
def LemHasseB : Prop :=
  ∀ Rf : Finset (PrimeF K), (Rf : Set (PrimeF K)) = Ram K → ∀ a : 𝓞 K.F, a ≠ 0 →
    (∀ v ∈ Rf, a ∉ v.asIdeal) → chiF K (Ideal.span {a}) = etaJ K Rf (a : K.F) * sgnE K (a : K.F)

/-- **(P) Lemma `nc:lem:hasse`(c)**: if `r = 0` then `χ((ν)) = sgn_E(ν)` for all `ν`; `sgn_E` is
trivial on `U` (so `e` is even); `χ = 1` on `S`; and `χ(𝔫₀) = 1` (in the form: for `𝔞 ≠ 0`, `χ(𝔟) = χ((d))` if
`𝔟 = d 𝔫₀` is integral, `d ∈ 𝒪_F`). -/
def LemHasseC : Prop :=
  Ram K = ∅ →
    (∀ a : 𝓞 K.F, a ≠ 0 → chiF K (Ideal.span {a}) = sgnE K (a : K.F)) ∧
    (∀ u : (𝓞 K.F)ˣ, sgnE K ((u : 𝓞 K.F) : K.F) = 1) ∧ Even (numE K) ∧
    (∀ 𝔪 ∈ SNorm K, chiF K 𝔪 = 1) ∧
    (𝔞 ≠ 0 → ∀ (d : 𝓞 K.F) (𝔟 : Ideal (𝓞 K.F)), d ≠ 0 →
      (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞 →
      chiF K 𝔟 = chiF K (Ideal.span {d}))

/-! ## 3. Lemma `nc:lem:char` -/

/-- A local character on a finite set `V'` of primes of `F`: characters `α_v` of `F_v^×`,
`v ∈ V'`, continuous and of finite order. -/
structure LocalChar (V' : Finset (PrimeF K)) where
  comp : ∀ v : PrimeF K, (v.adicCompletion K.F)ˣ →* ℂˣ
  cont : ∀ v ∈ V', Continuous (comp v)
  finOrder : ∀ v ∈ V', ∃ n : ℕ, 0 < n ∧ comp v ^ n = 1

/-- `α(ν) = ∏_{v ∈ V'} α_v(ν)` for `ν ∈ F^×` (diagonal embedding). -/
def LocalChar.eval {V' : Finset (PrimeF K)} (α : LocalChar K V') (ν : K.Fˣ) : ℂ :=
  ∏ v ∈ V', ((α.comp v (Units.map (FinitePlace.embedding v).toMonoidHom ν) : ℂˣ) : ℂ)

/-- `α` is unramified: every `α_v` is trivial on `𝒪_v^×`. -/
def LocalChar.Unramified {V' : Finset (PrimeF K)} (α : LocalChar K V') : Prop :=
  ∀ v ∈ V', ∀ u : (v.adicCompletion K.F)ˣ, Valued.v (u : v.adicCompletion K.F) = 1 →
    α.comp v u = 1

/-- A continuous character of `F_ℝ^×` that is trivial on `ℝ_{>0}`. -/
def IsInfChar0 (ω : mixedSpace K.F → ℂ) : Prop :=
  IsInfChar K.F ω ∧ ∀ (c : ℝ) (x : mixedSpace K.F), 0 < c → mixedEmbedding.norm x ≠ 0 →
    ω (c • x) = ω x

/-- **(P) Lemma `nc:lem:char`** (local characters are Grössencharacters up to a factor at
infinity). (i) For a local character `α` on `V'` there are `α_∞` and a character `ξ` of `I_F`
with `α(ν) = α_∞(ν) ξ((ν))` (stated for `ν ∈ 𝒪_F ∖ {0}`; both sides are multiplicative).
(ii) If `υ((ν)) = α(ν) ω_∞(ν)` for every `ν` that is a unit at all `v ∈ V'`, then the restriction
of `υ` to `I^{V'}` is a Grössencharacter modulo an ideal supported on `V'`; and if this
restriction is of the form `N^{it}`, then it is trivial (`t = 0`), `ω_∞ = 1` and `α` is
unramified. (From (P) and (WA).) -/
def LemChar : Prop :=
  ∀ (V' : Finset (PrimeF K)) (α : LocalChar K V'),
    (∃ (αinf : mixedSpace K.F → ℂ) (ξ : Ideal (𝓞 K.F) → ℂ), IsInfChar0 K αinf ∧ IsIdealChar K.F ξ ∧
      ∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) →
        α.eval K ν = αinf (mixedEmbedding K.F (ν : K.F)) * ξ (Ideal.span {a})) ∧
    ∀ (υ : Ideal (𝓞 K.F) → ℂ) (ωinf : mixedSpace K.F → ℂ), IsIdealChar K.F υ → IsInfChar0 K ωinf →
      (∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) → (∀ v ∈ V', a ∉ v.asIdeal) →
        υ (Ideal.span {a}) = α.eval K ν * ωinf (mixedEmbedding K.F (ν : K.F))) →
      IsGrossenOn K V' υ ∧
      (IsNormPower K.F (prodP K V') υ →
        (∀ 𝔠 : Ideal (𝓞 K.F), 𝔠 ≠ ⊥ → IsCoprime 𝔠 (prodP K V') → υ 𝔠 = 1) ∧
        (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ωinf x = 1) ∧ α.Unramified K)

/-! ## 4. Lemma `nc:lem:dirichlet` -/

/-- `∑_{𝔪 ∈ 𝒜, N𝔪 ≤ y} υ(𝔪)`. -/
def idealSum (𝒜 : Set (Ideal (𝓞 K.F))) (υ : Ideal (𝓞 K.F) → ℂ) (y : ℝ) : ℂ :=
  ∑ᶠ 𝔪 ∈ {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}, υ 𝔪

/-- `f(y) = o(y/√(log y))`. -/
def IsNegl (f : ℝ → ℂ) : Prop :=
  Tendsto (fun y : ℝ => f y * (Real.sqrt (Real.log y) / y : ℝ)) atTop (nhds 0)

/-- **(P) Lemma `nc:lem:dirichlet`** (sums over `S_a`). (a) `#{𝔪 ∈ S_a : N𝔪 ≤ y} =
(d_a b_K + o(1)) y/√(log y)`. (b) If the restrictions of `υ` to `I^{Σ₁}` and of `υχ` to `I^{Σ₂}`
(`Σ₁ ⊇ V`, `Σ₂ ⊇ V ∪ Ram`) are Grössencharacters modulo ideals supported on `Σ₁`, `Σ₂`, neither of
the form `N^{it}`, then `∑_{𝔪 ∈ S_a, N𝔪 ≤ y} υ(𝔪) = o(y/√(log y))`. (c)
`#{𝔪 : N𝔪 ≤ y} = (ρ_F + o(1)) y`, and `∑_{N𝔪 ≤ y} υ(𝔪) = o(y)` for a Grössencharacter `υ` modulo
`(1)` not of the form `N^{it}`. (From (H) and (D).) -/
def LemDirichlet : Prop :=
  (∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ),
    Tendsto (fun y : ℝ => (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) * (Real.sqrt (Real.log y) / y)) atTop
      (nhds (dProd K V a * bK K))) ∧
  (∀ (V S1 S2 : Finset (PrimeF K)) (a : PrimeF K → ℕ) (υ : Ideal (𝓞 K.F) → ℂ),
    V ⊆ S1 → V ⊆ S2 → Ram K ⊆ (S2 : Set (PrimeF K)) →
    IsGrossenOn K S1 υ → IsGrossenOn K S2 (fun 𝔪 => υ 𝔪 * chiF K 𝔪) →
    ¬ IsNormPower K.F (prodP K S1) υ → ¬ IsNormPower K.F (prodP K S2) (fun 𝔪 => υ 𝔪 * chiF K 𝔪) →
    IsNegl (idealSum K (Sa K V a) υ)) ∧
  Tendsto (fun y : ℝ => (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥ ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) / y) atTop (nhds (residueF K)) ∧
  ∀ υ : Ideal (𝓞 K.F) → ℂ, IsGrossen K.F ⊤ υ → ¬ IsNormPower K.F ⊤ υ →
    Tendsto (fun y : ℝ => idealSum K {𝔪 | 𝔪 ≠ ⊥} υ y / (y : ℂ)) atTop (nhds 0)

/-! ## 5. Lemma `nc:lem:weak` on the characters of `𝕋_F` -/

/-- A character of `𝕋_F = F¹_ℝ/U`: a continuous character of `F_ℝ^×` that is trivial on `U` and
on `ℝ_{>0}`. -/
def IsTorusChar (ω : mixedSpace K.F → ℂ) : Prop :=
  IsInfChar0 K ω ∧ ∀ u : (𝓞 K.F)ˣ, ω (mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) = 1

/-- `ω(θ(𝔪))` for `𝔪 ∈ 𝒞` (`𝔪 𝔫₀ = (ν)`, `θ(𝔪) = ν¹ U`), and `0` for `𝔪 ∉ 𝒞`. -/
def thetaChar (ω : mixedSpace K.F → ℂ) (𝔪 : Ideal (𝓞 K.F)) : ℂ :=
  if h : ∃ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν then
    ω (mixedEmbedding K.F h.choose) else 0

/-- A character `υ` of `I_F` of the form `ψ ω̃` (`ψ` a class character, `ω` a character of
`𝕋_F`): `υ((ν)) = ω(ν)` for all `ν ∈ F^×` (a Grössencharacter modulo `(1)`). -/
def IsUnramGrossen (υ : Ideal (𝓞 K.F) → ℂ) : Prop :=
  IsIdealChar K.F υ ∧ ∃ ω : mixedSpace K.F → ℂ, IsTorusChar K ω ∧
    ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F))

/-- **(P) Lemma `nc:lem:weak`** for the functions `f = ω(ϑ) 1_{[0, ζ₀]}(ζ)`, `ω` a character of
`𝕋_F` (the general case of the lemma follows by (SW); `ζ₀` is absorbed in `y`). As `y → ∞`:
(i) `∑_{𝔪 ∈ S_a ∩ 𝒞, N𝔪 ≤ y} ω(θ(𝔪)) = (d_a b_K/h)(1[ω = 1] + 1[r = 0, ω = sgn_E]) y/√(log y)
+ o(y/√(log y))`;
(ii) `∑_{𝔪 ∈ S_a ∩ 𝒞, N𝔪 ≤ y} ξ(𝔪) ω(θ(𝔪)) = o(y/√(log y))` if
`∑_{𝔪 ∈ S_a, N𝔪 ≤ y} (ξ ψ ω̃')(𝔪) = o(y/√(log y))` for every class character `ψ` and every
character `ω'` of `𝕋_F`;
(iii) `∑_{𝔪 ∈ 𝒞, N𝔪 ≤ y} ω(θ(𝔪)) = (ρ_F/h) 1[ω = 1] y + o(y)`.
(From Lemmas `nc:lem:dirichlet`, `nc:lem:char`(ii), `nc:lem:hasse`(b), (c) and (P).) Stated for
`𝔞 ≠ 0` (for `𝔞 = 0`, `𝔫₀ = 0` and `θ` is not defined). -/
def LemWeak : Prop :=
  𝔞 ≠ 0 → (
  (∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (ω : mixedSpace K.F → ℂ), IsTorusChar K ω →
    IsNegl (fun y => idealSum K (Sa K V a) (thetaChar K 𝔞 ω) y -
      ((dProd K V a * bK K / (classNumber K.F : ℝ) *
        ((if ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 then 1 else 0) +
          (if Ram K = ∅ ∧ ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 →
            ω x = sgnEinf K x then 1 else 0)) * (y / Real.sqrt (Real.log y)) : ℝ) : ℂ))) ∧
  (∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (ξ : Ideal (𝓞 K.F) → ℂ), IsIdealChar K.F ξ →
    (∀ υ : Ideal (𝓞 K.F) → ℂ, IsUnramGrossen K υ →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * υ 𝔪)) →
    ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪)) ∧
  ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
    Tendsto (fun y : ℝ => idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaChar K 𝔞 ω) y / (y : ℂ)) atTop
      (nhds (((residueF K / (classNumber K.F : ℝ) *
        (if ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 then 1 else 0) : ℝ) : ℂ))))

end
end EQO
end PartIV
end ArithmeticRigidity

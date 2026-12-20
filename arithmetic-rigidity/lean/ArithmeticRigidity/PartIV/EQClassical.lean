/-
# Part IV, Section `nc:sec:EQ`: the cited theorems (L)

The statements of Section `nc:sub:cited` that Section `nc:sec:EQ` uses, for general `K/F`, as
`def … : Prop`. Nothing is asserted. They are transcribed from the paper's quotations (which
the paper says were not checked at a source); none was compared with a source here either.

ISSUES (modelling).
1. A character of the ideal group is given by its values on the nonzero integral ideals
   (`IsIdealChar`); a Grössencharacter modulo `𝔪` by `ω_f` (a `MulChar` of `𝒪/𝔪`) and `ω_∞`
   (a function on `k_ℝ`, continuous and multiplicative on the invertible elements).
2. `η_v(a) = 1` at a finite place is `IsLocalNorm`: `a = x² + N(δ) y²` with `x, y ∈ F_v`, where
   `K = F(δ)`, `τδ = -δ` (no `Algebra F K` instance and no `K ⊗_F F_v` are needed). `F_v` is
   Mathlib's `adicCompletion`.
3. (LC) is contained in `LocalSymbols` (index two at ramified primes; at inert primes the units
   are norms). (WA) is stated additively (`F` dense in `F_ℝ × ∏ F_v`).
4. `HeckeZeta` uses Mathlib's `dedekindZeta`, which is the Dirichlet series for `Re s > 1`.
-/
import ArithmeticRigidity.PartIV.EQMain
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.MulChar.Basic

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding IsDedekindDomain
open scoped ENNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQ

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## (D) Delange -/

/-- **(D) Delange's Tauberian theorem** (Section `nc:sub:cited`; Delange 1954; for `ϖ = 1` the
Wiener–Ikehara theorem): `a_n ≥ 0`, `∑ a_n n^{-s}` converges for `Re s > 1` and equals
`(s-1)^{-ϖ} g(s) + h(s)` there, `ϖ > 0` real, `g`, `h` holomorphic on an open set containing
`Re s ≥ 1`, `g(1) ≠ 0`. Then `∑_{n ≤ y} a_n = (g(1)/Γ(ϖ) + o(1)) y (log y)^{ϖ-1}`. -/
def Delange : Prop :=
  ∀ (a : ℕ → ℝ) (ϖ : ℝ) (g h : ℂ → ℂ), (∀ n, 0 ≤ a n) → 0 < ϖ →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (a n : ℂ)) s) →
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) → (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ h s) →
    g 1 ≠ 0 →
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (a n : ℂ)) s = (s - 1) ^ (-(ϖ : ℂ)) * g s + h s) →
    Tendsto (fun y : ℝ => (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n) / (y * Real.log y ^ (ϖ - 1))) atTop
      (nhds ((g 1).re / Real.Gamma ϖ))

/-! ## (H) Hecke -/

section Hecke

variable (k : Type) [Field k] [NumberField k]

/-- A character of the group of fractional ideals of `k`, given by its values on the nonzero
integral ideals: multiplicative and of absolute value one. -/
def IsIdealChar (υ : Ideal (𝓞 k) → ℂ) : Prop :=
  (∀ 𝔞 𝔟 : Ideal (𝓞 k), 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → υ (𝔞 * 𝔟) = υ 𝔞 * υ 𝔟) ∧ ∀ 𝔞 : Ideal (𝓞 k), 𝔞 ≠ ⊥ → ‖υ 𝔞‖ = 1

/-- A continuous character of `(k ⊗ ℝ)^×`, as a function on `k_ℝ`. -/
def IsInfChar (ω : mixedSpace k → ℂ) : Prop :=
  ContinuousOn ω {x | mixedEmbedding.norm x ≠ 0} ∧
    (∀ x y : mixedSpace k, mixedEmbedding.norm x ≠ 0 → mixedEmbedding.norm y ≠ 0 →
      ω (x * y) = ω x * ω y) ∧
    ∀ x : mixedSpace k, mixedEmbedding.norm x ≠ 0 → ‖ω x‖ = 1

/-- **Grössencharacter of `k` modulo `𝔪`** ((H) of Section `nc:sub:cited`): the restriction of
`υ` to the ideals prime to `𝔪` satisfies `υ((α)) = ω_f(α) ω_∞(α)` for all integers `α` prime to
`𝔪`, with `ω_f` a character of `(𝒪/𝔪)^×` and `ω_∞` a continuous character of `(k ⊗ ℝ)^×`. -/
def IsGrossen (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ) : Prop :=
  IsIdealChar k υ ∧ ∃ (ωf : MulChar (𝓞 k ⧸ 𝔪) ℂ) (ωinf : mixedSpace k → ℂ), IsInfChar k ωinf ∧
    ∀ α : 𝓞 k, α ≠ 0 → IsCoprime (Ideal.span {α}) 𝔪 →
      υ (Ideal.span {α}) = ωf (Ideal.Quotient.mk 𝔪 α) * ωinf (mixedEmbedding k (α : k))

/-- `υ` is of the form `𝔠 ↦ N𝔠^{it}` on the ideals prime to `𝔪`. -/
def IsNormPower (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ) : Prop :=
  ∃ t : ℝ, ∀ 𝔠 : Ideal (𝓞 k), 𝔠 ≠ ⊥ → IsCoprime 𝔠 𝔪 →
    υ 𝔠 = ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)

/-- The Dirichlet series `L(s, υ) = ∑ υ(𝔠) N𝔠^{-s}` over the integral ideals prime to `𝔪`. -/
def heckeSeries (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ) (s : ℂ) : ℂ :=
  ∑' 𝔠 : Ideal (𝓞 k), if 𝔠 ≠ ⊥ ∧ IsCoprime 𝔠 𝔪 then
    υ 𝔠 * ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) else 0

/-- **(H) Hecke**, first part: for a Grössencharacter `υ` modulo `𝔪` that is not of the form
`N^{it}`, `L(s, υ)` extends to an entire function without zeros on `Re s = 1`. -/
def HeckeL : Prop :=
  ∀ (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ), 𝔪 ≠ ⊥ → IsGrossen k 𝔪 υ → ¬ IsNormPower k 𝔪 υ →
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → L s = heckeSeries k 𝔪 υ s) ∧
      ∀ s : ℂ, s.re = 1 → L s ≠ 0

/-- **(H) Hecke**, second part: `ζ_k` is meromorphic with a single simple pole at `1`, with
residue `ρ_k`, and has no zero on `Re s = 1`. -/
def HeckeZeta : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → dedekindZeta k s = dedekindZeta_residue k / (s - 1) + g s) ∧
    ∀ s : ℂ, s.re = 1 → s ≠ 1 → (dedekindZeta_residue k : ℂ) / (s - 1) + g s ≠ 0

/-- **`nc:eq:PIT`** (the consequence of (H) quoted in Section `nc:sub:cited`): the prime ideal
theorem, and `∑_{N𝔓 ≤ y, 𝔓 ∤ 𝔪} ω(𝔓) = o(y / log y)` for a Grössencharacter `ω ≠ N^{it}`. -/
def HeckePIT : Prop :=
  Tendsto (fun y : ℝ =>
      (Nat.card {𝔓 : HeightOneSpectrum (𝓞 k) // (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y} : ℝ)
        * Real.log y / y) atTop (nhds 1) ∧
  ∀ (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ), 𝔪 ≠ ⊥ → IsGrossen k 𝔪 υ → ¬ IsNormPower k 𝔪 υ →
    Tendsto (fun y : ℝ =>
      (∑ᶠ 𝔓 ∈ {𝔓 : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y ∧
        ¬ 𝔪 ≤ 𝔓.asIdeal}, υ 𝔓.asIdeal) * Real.log y / y) atTop (nhds 0)

end Hecke

/-! ## (N) Hasse's norm theorem and the local symbols -/

variable (K : CField)

/-- `a ∈ F_v^×` is a norm from `K ⊗_F F_v` (`η_v(a) = 1`): with `K = F(δ)`, `τδ = -δ`,
`δ² = -N(δ) ∈ F`, the norm form is `N(x + yδ) = x² + N(δ) y²`. -/
def IsLocalNorm (v : PrimeF K) (a : v.adicCompletion K.F) : Prop :=
  ∃ δ : K.K, δ ≠ 0 ∧ tau K δ = -δ ∧
    ∃ x y : v.adicCompletion K.F, x ^ 2 + ((relNorm K δ : K.F) : v.adicCompletion K.F) * y ^ 2 = a

/-- `η_ρ(a) = 1` at an infinite place `ρ` of `F`: always at Lorentzian and complex places, and
for `ρ(a) > 0` at Euclidean places (`η_ρ = sgn`). -/
def IsNormAtInf (ρ : InfinitePlace K.F) (a : K.F) : Prop :=
  ∀ h : IsEuclidean K ρ, 0 < (mixedEmbedding K.F a).1 ⟨ρ, h.1⟩

/-- **(N) Hasse's norm theorem** for the quadratic extension `K/F`: `a ∈ F^×` is a norm from
`K^×` if and only if it is a norm at every place of `F`. -/
def HasseNormTheorem : Prop :=
  ∀ a : K.F, a ≠ 0 → (a ∈ normK K ↔
    (∀ v : PrimeF K, IsLocalNorm K v (a : v.adicCompletion K.F)) ∧
      ∀ ρ : InfinitePlace K.F, IsNormAtInf K ρ a)

/-- **(N), the local symbols at the finite places** (with (LC)): `η_v = 1` at split primes;
`η_v(a) = (-1)^{v(a)}` at inert primes; at a ramified prime the norms form a subgroup of index
two of `F_v^×` that does not contain all units and contains `1 + 𝔭_v^{f_v}` for some `f_v ≥ 1`
(stated: `η_v(a) = 1` if `|a - 1|_v ≤ c` for some `c > 0`). -/
def LocalSymbols : Prop :=
  ∀ v : PrimeF K,
    (IsSplitPrime K v → ∀ a : v.adicCompletion K.F, a ≠ 0 → IsLocalNorm K v a) ∧
    (¬ IsSplitPrime K v → ¬ IsRamPrime K v → ∀ a : v.adicCompletion K.F, a ≠ 0 →
      (IsLocalNorm K v a ↔ ∃ b : v.adicCompletion K.F, Valued.v a = Valued.v b ^ 2)) ∧
    (IsRamPrime K v →
      (∃ u : v.adicCompletion K.F, Valued.v u = 1 ∧ ¬ IsLocalNorm K v u) ∧
      (∀ a b : v.adicCompletion K.F, a ≠ 0 → b ≠ 0 →
        (IsLocalNorm K v (a * b) ↔ (IsLocalNorm K v a ↔ IsLocalNorm K v b))) ∧
      ∃ c : WithZero (Multiplicative ℤ), c ≠ 0 ∧
        ∀ a : v.adicCompletion K.F, Valued.v (a - 1) ≤ c → IsLocalNorm K v a)

/-- **(N), the product formula** `∏_v η_v(a) = 1` for `a ∈ F^×`: the places of `F` at which `a`
is not a local norm are finite in number, and their number is even. -/
def SymbolProductFormula : Prop :=
  ∀ a : K.F, a ≠ 0 →
    {v : PrimeF K | ¬ IsLocalNorm K v (a : v.adicCompletion K.F)}.Finite ∧
    Even ({v : PrimeF K | ¬ IsLocalNorm K v (a : v.adicCompletion K.F)}.ncard +
      {ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ a}.ncard)

/-! ## (WA), (P), (SW) -/

/-- **(WA) Weak approximation** for `F`: `F` is dense in `F_ℝ × ∏_{v ∈ Σ} F_v` for every finite
set `Σ` of finite places (hence `F^×` is dense in the product of the unit groups, which is
open). -/
def WeakApproximation : Prop :=
  ∀ S : Finset (PrimeF K), DenseRange fun a : K.F =>
    (mixedEmbedding K.F a, fun v : S => (a : v.1.adicCompletion K.F))

/-- **(P) Pontryagin duality, extension of characters**: a continuous character of a closed
subgroup of a locally compact abelian group extends to a continuous character of the group. (For
discrete groups: a character of a subgroup extends.) -/
def CharacterExtension : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] (H : Subgroup G), IsClosed (H : Set G) → ∀ χ : H →* Circle, Continuous χ →
      ∃ χ' : G →* Circle, Continuous χ' ∧ ∀ h : H, χ' h = χ h

/-- **(SW)**: on a compact abelian group the finite linear combinations of continuous
characters are dense in the continuous functions, for the supremum norm. -/
def CharactersDense : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (f : G → ℂ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset (G →* Circle)) (c : (G →* Circle) → ℂ), (∀ χ ∈ s, Continuous χ) ∧
        ∀ x : G, ‖f x - ∑ χ ∈ s, c χ * (χ x : ℂ)‖ ≤ ε

end

end EQ
end PartIV
end ArithmeticRigidity

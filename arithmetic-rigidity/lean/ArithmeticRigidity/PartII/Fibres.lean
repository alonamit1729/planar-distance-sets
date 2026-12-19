import ArithmeticRigidity.PartII.Reduction

/-!
# Part II, Section 6: fibres at a fixed level

Statements of `\section{Fibres at a fixed level}` (label `ds:sec:F`) of `hexagon/part2.tex`, for
`𝒪 = ℤ[i]`: the group `G = ℂ × Ô` with its Haar measure, the norm map, the fibre measures
`σ_{t,ν}` and the fibre averages `Ψ_H` (Definition `ds:def:fibre`), Lemma `ds:lem:fibreprops`,
Proposition `ds:prop:F` (Proposition F), Lemma `ds:lem:T` (Lemma T) and Proposition `ds:prop:N`
(Proposition N, the norm Kneser inequality for measurable functions).

Every numbered statement is a `def … : Prop` in the form in which Section 7 (`MainProof.lean`) uses
it, followed by a theorem asserting it with `sorry`, tagged `PART-II`. Nothing is proved here.

## Model

Unlike `NormKneser.lean` and `LocalGlobal.lean`, which work level by level in finite quotients,
this file uses the `p`-adic integers of Mathlib, because the limit function `F` of Section 7 and
Proposition N live on the whole group.

* `𝒪_p = ℤ_p[i]` is `Op p = ℤ_[p] × ℤ_[p]` (`(a, b)` is `a + bi`), for every prime `p`, split or
  not; the product is `gm`, the norm is `Np (a, b) = a² + b²`. No square root of `-1` is chosen.
* `Ô = ∏_p 𝒪_p` is `Ohat`, `Ẑ = ∏_p ℤ_p` is `Zhat`, `G = ℂ × Ô` is `G`. The Haar measure of `Ô` of
  mass one is `haarOhat`, and `m = Leb × Haar` is `mG`.
* `𝒪 ⊂ ℂ` is `gaussLattice` (`Reduction.lean`); the diagonal embedding `𝒪 → Ô` is `diag` (it
  rounds the coordinates, so it is defined on all of `ℂ`), and `ℕ → Ẑ` is `diagZ`.
* `ν_p` (`nuP`) is the Haar measure of `ℤ_p` restricted to `N(𝒪_p)` and normalised; `ν = ∏_p ν_p`
  is `nuHat` (`Measure.infinitePi`); `Leb × ν` on `ℝ × Ẑ` is `typeMeasure`. The relation with the
  level-by-level `nuNorm` of `NormKneser.lean` (`ν(N(X̃))` for `X` a set of classes) is not
  formalized.
* `σ_{p,t}` is `sigmaP p t`: the equal-weight average, over the orbits of `𝒪_p¹ = {u : N(u) = 1}`
  in `N⁻¹(t)`, of the invariant probability measure of the orbit. The invariant probability
  measure of an orbit is characterised (`IsInvProb`), not constructed; existence and uniqueness
  are part of what the paper asserts before Definition `ds:def:fibre`.
* `σ_{t,ν} = σ_{∞,t} × ∏_p σ_{p,ν_p}` is `sigma (t, ν)`, and
  `Ψ_H(t, ν) = ∫ H dσ_{t,ν}` is `Psi H (t, ν)`, written as the iterated integral
  `∫_0^1 ∫ H(√t e(s), y) d(∏_p σ_{p,ν_p})(y) ds`.
* A function `H` on `G` "has level `M`" (`LevelFn M H`) if it is invariant under `{0} × MÔ`; these
  are the functions on `ℂ × 𝒪/M`. A subset of `ℝ × Ẑ` "has level `M`" (`LevelSet M V`) if it
  depends only on the components at the primes dividing `M`; these are the subsets of `ℝ × Ẑ_M`.

## ISSUES

1. Definition `ds:def:fibre` defines `σ_{t,ν}` only when `ν_p ∈ N(𝒪_p) ∖ {0}` for all `p`
   (`typeDomain`). But Lemma `ds:lem:fibreprops`(c) and Proposition F use `Ψ_H(t, ν)` for `H` of
   level `M` at points where only the components at `p ∣ M` are in `N(𝒪_p) ∖ {0}` (the set `Ω_M`;
   for example at `ν = n` an integer, where every component is, so Proposition F itself is fine).
   Here `sigmaP p t` is a probability measure for every `t` (the Dirac measure at `0` when the
   paper's measure is not defined), so that `Psi H` is defined everywhere and, for `H` of level
   `M`, does not depend on the components away from `M`.
2. Proposition N and Step 2 of Section 7 measure the set `{Ψ_H > 0}`. It must be read inside the
   domain of definition (`t ≥ 0` and `ν_p ∈ N(𝒪_p) ∖ {0}` for all `p`): this is `PsiPos H c`.
3. Lemma T is stated in the paper for an open subset `V` of `[0,4] × Ẑ_M`. Here: `V ⊂ ℝ × Ẑ` of
   level `M` with `V = U ∩ ([0,4] × Ẑ)` for an open `U`. The `liminf` is stated as: for every
   `a < ¼ (Leb × ν)(V)`, eventually `#{…} ≥ a 𝒩(4R²)`.
4. Proposition F: `#{n ≤ X : n ∈ ℰ} = o(𝒩(X))` is the convergence to `0` of the quotient. The
   inequality is required for all real `R > 0`, as in the paper; the type of `n` is
   `(n/R², n)` with `n ∈ Ẑ` diagonal.
5. Lemma `ds:lem:fibreprops`(d) (measurability of `Ψ_H`) is stated on `typeDomain`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.Fibres

noncomputable section

/-! ## The groups -/

instance instFactPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The Borel σ-algebra of `ℤ_p`. -/
instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] := borel _

instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- `𝒪_p = ℤ_p[i]`; `(a, b)` is `a + bi`. -/
abbrev Op (p : ℕ) [Fact p.Prime] : Type := ℤ_[p] × ℤ_[p]

/-- `Ô = ∏_p 𝒪_p`. -/
abbrev Ohat : Type := ∀ p : Nat.Primes, Op p

/-- `Ẑ = ∏_p ℤ_p`. -/
abbrev Zhat : Type := ∀ p : Nat.Primes, ℤ_[p]

/-- `G = ℂ × Ô`. -/
abbrev G : Type := ℂ × Ohat

/-- The Haar measure of `Ô` of mass one. -/
def haarOhat : Measure Ohat := Measure.addHaarMeasure ⊤

/-- `m = Leb × Haar`, the Haar measure of `G`. -/
def mG : Measure G := (volume : Measure ℂ).prod haarOhat

/-- The diagonal embedding `𝒪 → Ô` (extended to `ℂ` by rounding the coordinates). -/
def diag (z : ℂ) : Ohat := fun _ => (((round z.re : ℤ) : ℤ_[_]), ((round z.im : ℤ) : ℤ_[_]))

/-- The diagonal embedding `ℕ → Ẑ`. -/
def diagZ (n : ℕ) : Zhat := fun _ => (n : ℤ_[_])

/-- The embedding `𝒪 → G`, `d ↦ (d/R, d)`. -/
def emb (R : ℝ) (d : ℂ) : G := (d / R, diag d)

section Local

variable {p : ℕ} [Fact p.Prime]

/-- The norm of `𝒪_p`. -/
def Np (x : Op p) : ℤ_[p] := x.1 ^ 2 + x.2 ^ 2

/-- The product of `𝒪_p`. -/
def gm (u x : Op p) : Op p := (u.1 * x.1 - u.2 * x.2, u.1 * x.2 + u.2 * x.1)

/-- The orbit of `x` under `𝒪_p¹`, the group of units of norm `1`. -/
def orbitP (x : Op p) : Set (Op p) := {y | ∃ u : Op p, Np u = 1 ∧ y = gm u x}

/-- The orbits of `𝒪_p¹` in the fibre `N⁻¹(t)`. -/
def orbitsP (t : ℤ_[p]) : Set (Set (Op p)) := {o | ∃ x : Op p, Np x = t ∧ o = orbitP x}

/-- `μ` is an `𝒪_p¹`-invariant probability measure carried by `o`. -/
def IsInvProb (o : Set (Op p)) (μ : Measure (Op p)) : Prop :=
  IsProbabilityMeasure μ ∧ μ oᶜ = 0 ∧ ∀ u : Op p, Np u = 1 → μ.map (gm u) = μ

open Classical in
/-- The invariant probability measure of an orbit (unique; `0` if there is none). -/
def orbitMeasure (o : Set (Op p)) : Measure (Op p) :=
  if h : ∃ μ, IsInvProb o μ then h.choose else 0

end Local

open Classical in
/-- `μ` if it is a probability measure, the Dirac measure at `0` otherwise. -/
def toProb {α : Type*} [MeasurableSpace α] [Zero α] (μ : Measure α) : Measure α :=
  if IsProbabilityMeasure μ then μ else Measure.dirac 0

instance {α : Type*} [MeasurableSpace α] [Zero α] (μ : Measure α) :
    IsProbabilityMeasure (toProb μ) := by
  unfold toProb
  split_ifs with h
  · exact h
  · infer_instance

/-- `σ_{p,t}` (Definition `ds:def:fibre`): the average, with equal weights, of the invariant
probability measures of the orbits of `𝒪_p¹` in `N⁻¹(t)`, for `t ∈ N(𝒪_p) ∖ {0}`. -/
def sigmaP (p : ℕ) [Fact p.Prime] (t : ℤ_[p]) : Measure (Op p) :=
  toProb (((orbitsP t).ncard : ℝ≥0∞)⁻¹ • ∑ᶠ o ∈ orbitsP t, orbitMeasure o)

/-- `∏_p σ_{p,ν_p}`, a probability measure on `Ô`. -/
def sigmaFin (ν : Zhat) : Measure Ohat := Measure.infinitePi fun p : Nat.Primes => sigmaP p (ν p)

/-- `σ_{∞,t}`: the uniform probability measure on the circle `|w| = √t` (`δ_0` for `t = 0`). -/
def sigmaInf (t : ℝ) : Measure ℂ :=
  Measure.map (fun s : ℝ => (Real.sqrt t : ℂ) * e s) (volume.restrict (Set.Ioc 0 1))

/-- `σ_{t,ν} = σ_{∞,t} × ∏_p σ_{p,ν_p}` (Definition `ds:def:fibre`). -/
def sigma (x : ℝ × Zhat) : Measure G := (sigmaInf x.1).prod (sigmaFin x.2)

/-- `Ψ_H(t, ν) = ∫_G H dσ_{t,ν}` (Definition `ds:def:fibre`), as an iterated integral. -/
def Psi (H : G → ℝ) (x : ℝ × Zhat) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ y, H ((Real.sqrt x.1 : ℂ) * e s, y) ∂(sigmaFin x.2)

/-- The norm map `𝐍 : G → ℝ_{≥0} × Ẑ`, `𝐍(w, x) = (|w|², (N(x_p))_p)`. -/
def normHat (x : G) : ℝ × Zhat := (N x.1, fun p => Np (x.2 p))

/-- The type of the positive integer `n` at scale `R`: `(n/R², n)`. -/
def type (R : ℝ) (n : ℕ) : ℝ × Zhat := ((n : ℝ) / R ^ 2, diagZ n)

/-- The Haar measure of `ℤ_p` of mass one. -/
def haarZp (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] := Measure.addHaarMeasure ⊤

/-- `ν_p`: the Haar measure of `ℤ_p` restricted to `N(𝒪_p)`, normalised to mass one. -/
def nuP (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] :=
  toProb ((haarZp p (Set.range (Np (p := p))))⁻¹ • (haarZp p).restrict (Set.range (Np (p := p))))

/-- `ν = ∏_p ν_p` on `Ẑ`. -/
def nuHat : Measure Zhat := Measure.infinitePi fun p : Nat.Primes => nuP p

instance (p : ℕ) [Fact p.Prime] (t : ℤ_[p]) : IsProbabilityMeasure (sigmaP p t) := by
  unfold sigmaP; infer_instance

instance (ν : Zhat) : IsProbabilityMeasure (sigmaFin ν) := by
  unfold sigmaFin; infer_instance

instance (p : ℕ) [Fact p.Prime] : IsProbabilityMeasure (nuP p) := by
  unfold nuP; infer_instance

instance : IsProbabilityMeasure nuHat := by
  unfold nuHat; infer_instance

instance : IsProbabilityMeasure haarOhat := by
  unfold haarOhat
  exact ⟨Measure.addHaarMeasure_self⟩

/-- `Leb × ν` on `ℝ × Ẑ`. -/
def typeMeasure : Measure (ℝ × Zhat) := (volume : Measure ℝ).prod nuHat

/-- The set of `(t, ν) ∈ ℝ_{≥0} × Ẑ` at which `σ_{t,ν}` is defined:
`ν_p ∈ N(𝒪_p) ∖ {0}` for all `p`. Its complement in `ℝ_{≥0} × Ẑ` is a null set. -/
def typeDomain : Set (ℝ × Zhat) :=
  {x | 0 ≤ x.1 ∧ ∀ p : Nat.Primes, x.2 p ∈ Set.range (Np (p := p)) ∧ x.2 p ≠ 0}

/-- `Ω_M = {(t, ν) ∈ ℝ_{≥0} × Ẑ_M : ν_p ∈ N(𝒪_p) ∖ {0} for all p ∣ M}`
(Lemma `ds:lem:fibreprops`(c)), as a subset of `ℝ × Ẑ` of level `M`. -/
def OmegaM (M : ℕ) : Set (ℝ × Zhat) :=
  {x | 0 ≤ x.1 ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ M → x.2 p ∈ Set.range (Np (p := p)) ∧ x.2 p ≠ 0}

/-- `{Ψ_H > c}`, inside the domain of definition of `σ`. -/
def PsiPos (H : G → ℝ) (c : ℝ) : Set (ℝ × Zhat) := {x | x ∈ typeDomain ∧ c < Psi H x}

/-- `H` has level `M`: it is a function on `ℂ × 𝒪/M`. -/
def LevelFn (M : ℕ) (H : G → ℝ) : Prop := ∀ (w : ℂ) (x y : Ohat), H (w, x + M • y) = H (w, x)

/-- `V ⊂ ℝ × Ẑ` has level `M`: it is the preimage of a subset of `ℝ × Ẑ_M`. -/
def LevelSet (M : ℕ) (V : Set (ℝ × Zhat)) : Prop :=
  ∀ (t : ℝ) (ν ν' : Zhat), (∀ p : Nat.Primes, (p : ℕ) ∣ M → ν p = ν' p) → ((t, ν) ∈ V ↔ (t, ν') ∈ V)

/-- `(F ⋆ F̃)(d) = ∫_G F(u) F(u - d) dm(u)`. -/
def starConv (F : G → ℝ) (d : G) : ℝ := ∫ u, F u * F (u - d) ∂mG

/-! ## Lemma `ds:lem:fibreprops` -/

/-- Lemma `ds:lem:fibreprops`(a): the support of `σ_{t,ν}` is the whole fibre `𝐍⁻¹(t, ν)`. -/
def FibrePropsA : Prop :=
  ∀ x ∈ typeDomain, sigma x (normHat ⁻¹' {x})ᶜ = 0 ∧
    ∀ d : G, normHat d = x → ∀ U : Set G, IsOpen U → d ∈ U → 0 < sigma x U

/-- Lemma `ds:lem:fibreprops`(b): `|Ψ_H - Ψ_{H'}| ≤ ‖H - H'‖_∞` (bounded continuous `H, H'`). -/
def FibrePropsB : Prop :=
  ∀ (H H' : G → ℝ) (c : ℝ), Continuous H → Continuous H' → (∃ C, ∀ x, |H x| ≤ C) →
    (∃ C, ∀ x, |H' x| ≤ C) → (∀ x, |H x - H' x| ≤ c) → ∀ x, |Psi H x - Psi H' x| ≤ c

/-- Lemma `ds:lem:fibreprops`(c): for `H` of level `M`, continuous with compact support,
`Ψ_H(t, ν)` depends only on `t` and `(ν_p)_{p ∣ M}`, and it is continuous on `Ω_M`, which is open
in `ℝ_{≥0} × Ẑ_M` and whose complement there is a null set for `Leb × ν_M`. -/
def FibrePropsC : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    (∃ U : Set (ℝ × Zhat), IsOpen U ∧ OmegaM M = U ∩ {x | 0 ≤ x.1}) ∧
    typeMeasure ({x | 0 ≤ x.1} \ OmegaM M) = 0 ∧
    ∀ H : G → ℝ, Continuous H → HasCompactSupport H → LevelFn M H →
      (∀ (t : ℝ) (ν ν' : Zhat), (∀ p : Nat.Primes, (p : ℕ) ∣ M → ν p = ν' p) →
        Psi H (t, ν) = Psi H (t, ν')) ∧
      ContinuousOn (Psi H) (OmegaM M)

/-- Lemma `ds:lem:fibreprops`(d): for bounded uniformly continuous `H`, `Ψ_H` is measurable. -/
def FibrePropsD : Prop :=
  ∀ H : G → ℝ, UniformContinuous H → (∃ C, ∀ x, |H x| ≤ C) →
    Measurable fun x : typeDomain => Psi H x

theorem lem_fibreprops_a : FibrePropsA := by
  sorry -- PART-II: ds:lem:fibreprops (a); needs existence of the invariant measures on the orbits
        -- (Haar measure of `𝒪_p¹`), finiteness of the set of orbits, supports of product measures

theorem lem_fibreprops_b : FibrePropsB := by
  sorry -- PART-II: ds:lem:fibreprops (b); `σ_{t,ν}` is a probability measure (integrability of
        -- bounded continuous functions for `Measure.infinitePi`)

theorem lem_fibreprops_c : FibrePropsC := by
  sorry -- PART-II: ds:lem:fibreprops (c); needs: `N(𝒪_p) ∖ {0}` is open (Lemma ds:lem:Tboundary),
        -- `N(1 + p^k 𝒪_p)` is open in `ℤ_p^×`, `ν_p({0}) = 0`

theorem lem_fibreprops_d : FibrePropsD := by
  sorry -- PART-II: ds:lem:fibreprops (d); from (b), (c) by uniform approximation by functions of
        -- finite level

/-! ## Proposition F -/

/-- **Proposition `ds:prop:F` (Proposition F).** Let `M ≥ 1`, `H : ℂ × 𝒪/M → ℝ` continuous with
compact support, `ε > 0`. There is a set `ℰ = ℰ(M, H, ε)` of positive integers with
`#{n ≤ X : n ∈ ℰ} = o(𝒩(X))` such that for all `R > 0` and all `n ∈ 𝒩 ∖ ℰ` with `n ≤ 4R²`,
`|r(n)⁻¹ ∑_{d ∈ Φ_n} H(d/R, d mod M) - Ψ_H(n/R², n)| ≤ ε`. -/
def PropositionF : Prop :=
  ∀ (M : ℕ) (H : G → ℝ) (ε : ℝ), 1 ≤ M → Continuous H → HasCompactSupport H → LevelFn M H →
    0 < ε →
    ∃ E : Set ℕ, (∀ n ∈ E, 0 < n) ∧
      Tendsto (fun X : ℝ => (({n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.ncard : ℝ)) / normCount gaussLattice X)
        atTop (𝓝 0) ∧
      ∀ (R : ℝ) (n : ℕ), 0 < R → n ∈ normSet gaussLattice → n ∉ E → (n : ℝ) ≤ 4 * R ^ 2 →
        |(∑ᶠ d ∈ Phi gaussLattice n, H (emb R d)) / r gaussLattice n - Psi H (type R n)| ≤ ε

theorem prop_F : PropositionF := by
  sorry -- PART-II: ds:prop:F; needs Hecke's equidistribution theorem for Grössencharacters of
        -- `ℚ(i)` modulo `M` (`∑_{N𝔓 ≤ x} ψ(𝔓) = o(x / log x)`), Lemma ds:lem:HR
        -- (`HalberstamRichertLemma`), Lemma ds:lem:units and the parametrisation of the fibre in
        -- the proof of Theorem ds:thm:LG (a), Fejér means

/-! ## Lemma T -/

/-- **Lemma `ds:lem:T` (types of norms; Lemma T).** Let `M ≥ 1` and let `V ⊂ [0,4] × Ẑ_M` be open.
Then `liminf_{R → ∞} #{n ≤ 4R² : n ∈ 𝒩, (n/R², n) ∈ V} / 𝒩(4R²) ≥ ¼ (Leb × ν_M)(V)`. -/
def LemmaT : Prop :=
  ∀ (M : ℕ) (V U : Set (ℝ × Zhat)), 1 ≤ M → IsOpen U → V = U ∩ {x | 0 ≤ x.1 ∧ x.1 ≤ 4} →
    LevelSet M V →
    ∀ a : ℝ, a < 1 / 4 * (typeMeasure V).toReal → ∀ᶠ R : ℝ in atTop,
      a * normCount gaussLattice (4 * R ^ 2)
        ≤ ({n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 4 * R ^ 2 ∧ type R n ∈ V}.ncard : ℝ)

theorem lem_T : LemmaT := by
  sorry -- PART-II: ds:lem:T; from Theorem ds:thm:LG (c) (`Modulus.thm_LG_c`, norms in residue
        -- classes) and `𝒩(tX) ∼ t 𝒩(X)` (ds:eq:Nbounds), by inner approximation of `V` by boxes

/-! ## The norm Kneser inequality for measurable functions -/

/-- **Proposition `ds:prop:N` (Proposition N).** Let `F : G → [0,1]` be measurable with
`m({F > 0}) < ∞`, and `H = F ⋆ F̃`. Then
`(Leb × ν){Ψ_H > 0} ≥ (4/π) m({F > 0}) ≥ (4/π) ∫_G F dm`. -/
def PropositionN : Prop :=
  ∀ F : G → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → mG {x | 0 < F x} < ⊤ →
    ENNReal.ofReal (4 / Real.pi) * mG {x | 0 < F x} ≤ typeMeasure (PsiPos (starConv F) 0) ∧
    ENNReal.ofReal (∫ x, F x ∂mG) ≤ mG {x | 0 < F x}

theorem prop_N : PropositionN := by
  sorry -- PART-II: ds:prop:N; needs Theorem ds:thm:NKinf (`NormKneser.thm_NKinf`, itself from
        -- Brunn–Minkowski) transported to `ℂ × Ô`, the Lebesgue differentiation theorem for the
        -- family `U_k(x)`, inner regularity of `m`, and Lemma ds:lem:fibreprops (a)

end

end ArithmeticRigidity.PartII.Fibres

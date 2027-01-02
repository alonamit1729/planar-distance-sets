import ArithmeticRigidity.PartII.Eis.Reduction

/-!
# Part II, Section 5 for `ℤ[ω]`: statements

The statements of `PartII/FibreSums.lean` for the Eisenstein integers, with the changes of
`ds:sec:eis`: split primes are `p ≡ 1 (mod 3)`, windows start at `P₁ ≥ 7`, the factor `1/4` of
the window factorisation and of the majorant is `1/6`, `r₀ = 6 · 2^{κ/4}`, the constant `π` of
Lemma R (i) is `2π/√3`, and the major arcs are those of the dual lattice
(`Eis.RedProof.majorArcs`). Every statement is a `def … : Prop`; nothing is asserted here.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.FibreSums

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.RedProof (dualTri)

open _root_.Classical

noncomputable section

/-! ## Theorem E -/

/-- **Theorem `ds:thm:E` (Theorem E).** For every `ε > 0` there are `Q, K ≥ 1` and `X₀` such that
for all `X ≥ X₀` and all `θ ∈ ℂ ∖ 𝔐(Q, K; X)`,
`∑_{n ≤ X, n ∈ 𝒩} |S_n(θ)| / r(n) ≤ ε 𝒩(X)`. -/
def TheoremE : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q K X₀ : ℝ, 1 ≤ Q ∧ 1 ≤ K ∧ ∀ X : ℝ, X₀ ≤ X → ∀ θ : ℂ,
    θ ∉ Eis.RedProof.majorArcs Q K X →
      ∑ n ∈ normsUpTo triLattice X, ‖Sn triLattice n θ‖ / r triLattice n
        ≤ ε * normCount triLattice X

/-! ## The window factorisation -/

/-- A rational prime is split in `ℤ[ω]`: `p ≡ 1 (mod 3)`. -/
def IsSplit (p : ℕ) : Prop := p.Prime ∧ p % 3 = 1

/-- The window `𝒲`: the split primes in `[P₁, P₂]`. -/
def window (P₁ P₂ : ℝ) : Finset ℕ :=
  (Finset.range (⌊P₂⌋₊ + 1)).filter fun p => IsSplit p ∧ P₁ ≤ p

/-- `κ = ∑_{p ∈ 𝒲} 1/p`. -/
def kappa (W : Finset ℕ) : ℝ := ∑ p ∈ W, 1 / (p : ℝ)

/-- `n₁(n) = ∏_{p ∈ 𝒲} p^{v_p(n)}`. -/
def n1 (W : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ W, p ^ n.factorization p

/-- `n₂ = n / n₁`. -/
def n2 (W : Finset ℕ) (n : ℕ) : ℕ := n / n1 W n

/-- `G_m = S_m / r(m)`. -/
def Gm (m : ℕ) (φ : ℂ) : ℂ := Sn triLattice m φ / r triLattice m

/-- `𝒢`: the squarefree integers all of whose prime factors lie in `𝒲`, with
`κ/4 ≤ ω(m) ≤ 4κ`. -/
def calG (W : Finset ℕ) : Set ℕ :=
  {m | Squarefree m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ∈ W) ∧
    kappa W / 4 ≤ m.primeFactors.card ∧ (m.primeFactors.card : ℝ) ≤ 4 * kappa W}

/-- `r₀ = 6 · 2^{κ/4}` (`ds:eq:r0N0`). -/
def r0 (W : Finset ℕ) : ℝ := 6 * (2 : ℝ) ^ (kappa W / 4)

/-- `N₀ = P₂^{4κ}` (`ds:eq:r0N0`). -/
def N0 (P₂ : ℝ) (W : Finset ℕ) : ℝ := P₂ ^ (4 * kappa W)

/-- The norm of a Eisenstein integer as a natural number. -/
def natNorm (y : ℂ) : ℕ := ⌊N y⌋₊

/-- The Eisenstein integers `y` with `0 < N(y) ≤ Y`. -/
def triBall (Y : ℝ) : Set ℂ := {y | y ∈ triLattice ∧ 0 < N y ∧ N y ≤ Y}

/-- `w_𝒲(y) = 1 / r(N(y))` if `N(y)` has no prime factor in `𝒲`, and `0` otherwise. -/
def wW (W : Finset ℕ) (y : ℂ) : ℝ :=
  if ∀ p ∈ W, ¬ p ∣ natNorm y then 1 / (r triLattice (natNorm y) : ℝ) else 0

/-- **Lemma `ds:lem:window`.** For `n ∈ 𝒩` and `θ ∈ ℂ`:
`S_n(θ) = ⅙ ∑_{y ∈ Φ_{n₂}} S_{n₁}(θ ȳ)`, `r(n) = r(n₁) r(n₂) / 6`,
`|S_n(θ)| / r(n) ≤ r(n₂)⁻¹ ∑_{y ∈ Φ_{n₂}} |G_{n₁}(θ ȳ)|`; and for every `m ∈ 𝒩`,
`|G_m(φ)|² = r(m)⁻² ∑_{x, x' ∈ Φ_m} e(⟨φ, x - x'⟩)` (`ds:eq:Gsquare`), where all frequencies
`b = x - x'` satisfy `|b| ≤ 2√m`. The window is any finite set of split primes. -/
def LemmaWindow : Prop :=
  ∀ W : Finset ℕ, (∀ p ∈ W, IsSplit p) →
    (∀ n ∈ normSet triLattice, ∀ θ : ℂ,
      n1 W n ∈ normSet triLattice ∧ n2 W n ∈ normSet triLattice ∧
      (n1 W n).Coprime (n2 W n) ∧ n = n1 W n * n2 W n ∧
      Sn triLattice n θ = 1 / 6 * ∑ᶠ y ∈ Phi triLattice (n2 W n),
        Sn triLattice (n1 W n) (θ * (starRingEnd ℂ) y) ∧
      (r triLattice n : ℝ) = r triLattice (n1 W n) * r triLattice (n2 W n) / 6 ∧
      ‖Sn triLattice n θ‖ / r triLattice n ≤ 1 / (r triLattice (n2 W n) : ℝ) *
        ∑ᶠ y ∈ Phi triLattice (n2 W n), ‖Gm (n1 W n) (θ * (starRingEnd ℂ) y)‖) ∧
    (∀ m ∈ normSet triLattice, ∀ φ : ℂ,
      ((‖Gm m φ‖ ^ 2 : ℝ) : ℂ) = 1 / (r triLattice m : ℂ) ^ 2 *
        ∑ᶠ x ∈ Phi triLattice m, ∑ᶠ x' ∈ Phi triLattice m, e (ip φ (x - x')) ∧
      ∀ x ∈ Phi triLattice m, ∀ x' ∈ Phi triLattice m, ‖x - x'‖ ≤ 2 * Real.sqrt m)


/-- Inequality `ds:eq:CS`: for a window `𝒲` (any finite set of split primes), `X ≥ 0`, `θ ∈ ℂ`,
`∑_{n ≤ X, n ∈ 𝒩, n₁(n) ∈ 𝒢} |S_n(θ)|/r(n) ≤ ∑_{m ∈ 𝒢} ∑_{0 < N(y) ≤ X/m} w_𝒲(y) |G_m(θ ȳ)|
≤ 𝒩(X)^{1/2} (∑_{m ∈ 𝒢} ∑_{0 < N(y) ≤ X/m} w_𝒲(y) |G_m(θ ȳ)|²)^{1/2}`. -/
def InequalityCS : Prop :=
  ∀ W : Finset ℕ, (∀ p ∈ W, IsSplit p) → ∀ (X : ℝ) (θ : ℂ), 0 ≤ X →
    (∑ n ∈ (normsUpTo triLattice X).filter (fun n => n1 W n ∈ calG W),
        ‖Sn triLattice n θ‖ / r triLattice n
      ≤ ∑ᶠ m ∈ calG W, ∑ᶠ y ∈ triBall (X / m), wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖) ∧
    (∑ᶠ m ∈ calG W, ∑ᶠ y ∈ triBall (X / m), wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖
      ≤ Real.sqrt (normCount triLattice X) * Real.sqrt
        (∑ᶠ m ∈ calG W, ∑ᶠ y ∈ triBall (X / m),
          wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2))


/-! ## The sieve majorant -/

/-- `ρ_𝒬(y) = 1` if `N(y)` has no prime factor in `𝒬`, and `0` otherwise. -/
def rho (Q : Finset ℕ) (y : ℂ) : ℝ := if ∀ p ∈ Q, ¬ p ∣ natNorm y then 1 else 0

/-- `V_𝒬 = ∏_{p ∈ 𝒬} (1 - 1/p)²`. -/
def VQ (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2

/-- The split primes less than `z`. -/
def splitBelow (z : ℝ) : Finset ℕ := (Finset.range (⌈z⌉₊ + 1)).filter fun p => IsSplit p ∧ (p : ℝ) < z

/-- The values of the random set `𝐐`: the sets `𝒲 ∪ 𝒜`, `𝒜 ⊂ {p < z split, p ∉ 𝒲}`, each with
probability `2^{-#{p < z split, p ∉ 𝒲}}`. `E W z f` is the expectation `𝔼 f(𝐐)`. -/
def E (W : Finset ℕ) (z : ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  (∑ A ∈ (splitBelow z \ W).powerset, f (W ∪ A)) / 2 ^ (splitBelow z \ W).card

/-- Inequality `ds:eq:majorant`: for `z > P₂` and every `y ≠ 0`,
`w_𝒲(y) ≤ ⅙ 𝔼 ρ_𝐐(y)` (a pointwise inequality without constants). -/
def Majorant : Prop :=
  ∀ (P₁ P₂ z : ℝ), 7 ≤ P₁ → P₁ < P₂ → P₂ < z → ∀ y ∈ triLattice, y ≠ 0 →
    wW (window P₁ P₂) y ≤ 1 / 6 * E (window P₁ P₂) z (fun Q => rho Q y)


/-- Inequality `ds:eq:EV`: there is an absolute constant `C₀` with
`(∑_{m ∈ 𝒢} 1/m) 𝔼 V_𝐐 ≤ ∏_{p < z split} (1 - 1/p + 1/(2p²)) ≤ C₀ / √(log z)`. -/
def InequalityEV : Prop :=
  ∃ C₀ : ℝ, ∀ (P₁ P₂ z : ℝ), 7 ≤ P₁ → P₁ < P₂ → P₂ < z →
    (∑ᶠ m ∈ calG (window P₁ P₂), 1 / (m : ℝ)) * E (window P₁ P₂) z VQ
        ≤ ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)) ∧
    ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)) ≤ C₀ / Real.sqrt (Real.log z)


/-! ## Exponential sums over sifted Eisenstein integers -/

/-- **Lemma `ds:lem:R` (Lemma R).** There is an absolute constant `C₃` with the following
property. Let `0 < γ ≤ 1/560` and `Q₁, K₁ ≥ 1`. There is `Y₀ = Y₀(γ)` such that for all `Y ≥ Y₀`,
all `2 ≤ z ≤ Y^{2γ}`, all sets `𝒬` of split primes less than `z` and all `φ ∈ ℂ`:

* (i) `∑_{0 < N(y) ≤ Y} ρ_𝒬(y) ≤ (2π/√3) (1 + C₃ e^{-1/(20γ)}) V_𝒬 Y`;
* (ii) if `φ ∉ 𝔐(Q₁, K₁; Y)` then
  `|∑_{0 < N(y) ≤ Y} ρ_𝒬(y) e(⟨φ, y⟩)| ≤ C₃ (e^{-1/(20γ)} + Q₁^{-1/2} + K₁^{-3/2}) V_𝒬 Y`. -/
def LemmaR : Prop :=
  ∃ C₃ : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∃ Y₀ : ℝ, ∀ Q₁ K₁ : ℝ, 1 ≤ Q₁ → 1 ≤ K₁ →
    ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ : ℂ,
      (∑ᶠ y ∈ triBall Y, rho Q y
        ≤ 2 * Real.pi / Real.sqrt 3 * (1 + C₃ * Real.exp (-1 / (20 * γ))) * VQ Q * Y) ∧
      (φ ∉ Eis.RedProof.majorArcs Q₁ K₁ Y →
        ‖∑ᶠ y ∈ triBall Y, (rho Q y : ℂ) * e (ip φ y)‖
          ≤ C₃ * (Real.exp (-1 / (20 * γ)) + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ)))
            * VQ Q * Y)


/-! ## The exceptional norms -/

/-- **Lemma `ds:lem:X`.** There is an absolute constant `C₂` such that for every window and all
`X ≥ P₂⁴`, `#{n ≤ X : n ∈ 𝒩, n₁(n) ∉ 𝒢} ≤ C₂ (e^{-κ/4} + P₁⁻¹) 𝒩(X)`. -/
def LemmaX : Prop :=
  ∃ C₂ : ℝ, ∀ P₁ P₂ X : ℝ, 7 ≤ P₁ → P₁ < P₂ → P₂ ^ 4 ≤ X →
    (((normsUpTo triLattice X).filter
        (fun n => n1 (window P₁ P₂) n ∉ calG (window P₁ P₂))).card : ℝ)
      ≤ C₂ * (Real.exp (-kappa (window P₁ P₂) / 4) + P₁⁻¹) * normCount triLattice X


/-! ## Theorem E, given Lemma R -/

/-- The bounds `ds:eq:Nbounds` for the counting function of the norms that the proof of
Theorem E uses: `¼ X/√(log X) ≤ 𝒩(X)` for `X ≥ X₁`. (A consequence of Landau's theorem.) -/
def NormCountLower : Prop :=
  ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → 1 / 4 * (X / Real.sqrt (Real.log X)) ≤ normCount triLattice X

end

end ArithmeticRigidity.PartII.Eis.FibreSums

import ArithmeticRigidity.PartII.Reduction

/-!
# Part II, Section 5: fibre sums on minor arcs

Statements of `\section{Fibre sums on minor arcs}` (label `ds:sec:E`) of `hexagon/part2.tex`, for
`𝒪 = ℤ[i]`: Theorem `ds:thm:E` (Theorem E), Lemma `ds:lem:window` (the window factorisation),
Lemma `ds:lem:R` (Lemma R, exponential sums over sifted Gaussian integers), Lemma `ds:lem:X` (the
exceptional norms), the three displayed inequalities `ds:eq:CS`, `ds:eq:majorant`, `ds:eq:EV`
that the proof of Theorem E quotes, and the deduction of Theorem E from Lemma R.

Every statement is a `def … : Prop`, followed by a theorem asserting it with `sorry`, tagged
`PART-II`. Nothing is proved here. `S_n(θ)`, `r(n)`, `𝒩`, `𝒩(X)`, `𝔐(Q, K; X)` are `Sn`, `r`,
`normSet`, `normCount`, `majorArcs` of `Reduction.lean` at `gaussLattice`; the sum over the
norms `n ≤ X` is over `normsUpTo gaussLattice X`. `TheoremE` is literally the hypothesis
`ds:eq:Ehyp` of `ReductionLemma` for all `X ≥ X₀`.

## ISSUES

1. Lemma R: "Let `0 < γ ≤ 1/20` and `Q₁, K₁ ≥ 1`. There is `Y₀ = Y₀(γ)` such that …". The range of
   `γ` is `γ ≤ 1/560` here since 2 January 2027, because the fundamental lemma of the sieve holds
   only when the level is a large enough power of `z` (`SieveFundamentalLemma.lean`); the proof of
   Theorem E takes `γ` as small as it likes, so nothing else changes. The notation
   says that `Y₀` depends on `γ` only, and `LemmaR` is stated so (`∃ Y₀` before `∀ Q₁ K₁`). The
   proof of Theorem E uses only the weaker form in which `Y₀` may depend on `Q₁, K₁` as well
   (`X₀` is chosen last). If the proof of Lemma R gives only the weaker form, weaken `LemmaR`
   accordingly; `thmE_of_lemR` is not affected.
2. Lemma R, "all `2 ≤ z ≤ Y^{2γ}`, all sets `𝒬` of split primes less than `z`": `z` is real.
3. Lemma `ds:lem:X`, "for every window and all `X ≥ P₂⁴`": a window is a pair of reals
   `5 ≤ P₁ < P₂`; the window may contain no prime (then `κ = 0`, `𝒢 = {1}`, and the bound holds
   with `C₂ ≥ 1`).
4. In `ds:eq:r0N0`, `𝒢` is defined with `κ/4 ≤ ω(m) ≤ 4κ` and the proof of Lemma `ds:lem:X` bounds
   the sets `ω_𝒲(n) ≤ κ/4` and `ω_𝒲(n) ≥ 4κ` (closed), which is more than needed. No issue.
5. The sums `∑_{0 < N(y) ≤ Y}` are over `y ∈ ℤ[i]`; `ρ_𝒬(y)`, `w_𝒲(y)` are defined through the
   integer `N(y)` (`natNorm`).
-/

open Finset

namespace ArithmeticRigidity.PartII.FibreSums

open Classical

noncomputable section

/-! ## Theorem E -/

/-- **Theorem `ds:thm:E` (Theorem E).** For every `ε > 0` there are `Q, K ≥ 1` and `X₀` such that
for all `X ≥ X₀` and all `θ ∈ ℂ ∖ 𝔐(Q, K; X)`,
`∑_{n ≤ X, n ∈ 𝒩} |S_n(θ)| / r(n) ≤ ε 𝒩(X)`. -/
def TheoremE : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q K X₀ : ℝ, 1 ≤ Q ∧ 1 ≤ K ∧ ∀ X : ℝ, X₀ ≤ X → ∀ θ : ℂ,
    θ ∉ majorArcs Q K X →
      ∑ n ∈ normsUpTo gaussLattice X, ‖Sn gaussLattice n θ‖ / r gaussLattice n
        ≤ ε * normCount gaussLattice X

/-! ## The window factorisation -/

/-- A rational prime is split in `ℤ[i]`: `p ≡ 1 (mod 4)`. -/
def IsSplit (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1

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
def Gm (m : ℕ) (φ : ℂ) : ℂ := Sn gaussLattice m φ / r gaussLattice m

/-- `𝒢`: the squarefree integers all of whose prime factors lie in `𝒲`, with
`κ/4 ≤ ω(m) ≤ 4κ`. -/
def calG (W : Finset ℕ) : Set ℕ :=
  {m | Squarefree m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ∈ W) ∧
    kappa W / 4 ≤ m.primeFactors.card ∧ (m.primeFactors.card : ℝ) ≤ 4 * kappa W}

/-- `r₀ = 4 · 2^{κ/4}` (`ds:eq:r0N0`). -/
def r0 (W : Finset ℕ) : ℝ := 4 * (2 : ℝ) ^ (kappa W / 4)

/-- `N₀ = P₂^{4κ}` (`ds:eq:r0N0`). -/
def N0 (P₂ : ℝ) (W : Finset ℕ) : ℝ := P₂ ^ (4 * kappa W)

/-- The norm of a Gaussian integer as a natural number. -/
def natNorm (y : ℂ) : ℕ := ⌊N y⌋₊

/-- The Gaussian integers `y` with `0 < N(y) ≤ Y`. -/
def gaussBall (Y : ℝ) : Set ℂ := {y | y ∈ gaussLattice ∧ 0 < N y ∧ N y ≤ Y}

/-- `w_𝒲(y) = 1 / r(N(y))` if `N(y)` has no prime factor in `𝒲`, and `0` otherwise. -/
def wW (W : Finset ℕ) (y : ℂ) : ℝ :=
  if ∀ p ∈ W, ¬ p ∣ natNorm y then 1 / (r gaussLattice (natNorm y) : ℝ) else 0

/-- **Lemma `ds:lem:window`.** For `n ∈ 𝒩` and `θ ∈ ℂ`:
`S_n(θ) = ¼ ∑_{y ∈ Φ_{n₂}} S_{n₁}(θ ȳ)`, `r(n) = r(n₁) r(n₂) / 4`,
`|S_n(θ)| / r(n) ≤ r(n₂)⁻¹ ∑_{y ∈ Φ_{n₂}} |G_{n₁}(θ ȳ)|`; and for every `m ∈ 𝒩`,
`|G_m(φ)|² = r(m)⁻² ∑_{x, x' ∈ Φ_m} e(⟨φ, x - x'⟩)` (`ds:eq:Gsquare`), where all frequencies
`b = x - x'` satisfy `|b| ≤ 2√m`. The window is any finite set of split primes. -/
def LemmaWindow : Prop :=
  ∀ W : Finset ℕ, (∀ p ∈ W, IsSplit p) →
    (∀ n ∈ normSet gaussLattice, ∀ θ : ℂ,
      n1 W n ∈ normSet gaussLattice ∧ n2 W n ∈ normSet gaussLattice ∧
      (n1 W n).Coprime (n2 W n) ∧ n = n1 W n * n2 W n ∧
      Sn gaussLattice n θ = 1 / 4 * ∑ᶠ y ∈ Phi gaussLattice (n2 W n),
        Sn gaussLattice (n1 W n) (θ * (starRingEnd ℂ) y) ∧
      (r gaussLattice n : ℝ) = r gaussLattice (n1 W n) * r gaussLattice (n2 W n) / 4 ∧
      ‖Sn gaussLattice n θ‖ / r gaussLattice n ≤ 1 / (r gaussLattice (n2 W n) : ℝ) *
        ∑ᶠ y ∈ Phi gaussLattice (n2 W n), ‖Gm (n1 W n) (θ * (starRingEnd ℂ) y)‖) ∧
    (∀ m ∈ normSet gaussLattice, ∀ φ : ℂ,
      ((‖Gm m φ‖ ^ 2 : ℝ) : ℂ) = 1 / (r gaussLattice m : ℂ) ^ 2 *
        ∑ᶠ x ∈ Phi gaussLattice m, ∑ᶠ x' ∈ Phi gaussLattice m, e (ip φ (x - x')) ∧
      ∀ x ∈ Phi gaussLattice m, ∀ x' ∈ Phi gaussLattice m, ‖x - x'‖ ≤ 2 * Real.sqrt m)

theorem lem_window : LemmaWindow := by
  sorry -- PART-II: ds:lem:window; needs unique factorisation in ℤ[i] (every `z ∈ Φ_n` is `xy`,
        -- `x ∈ Φ_{n₁}`, `y ∈ Φ_{n₂}`, in exactly four ways when `gcd(n₁, n₂) = 1`)

/-- Inequality `ds:eq:CS`: for a window `𝒲` (any finite set of split primes), `X ≥ 0`, `θ ∈ ℂ`,
`∑_{n ≤ X, n ∈ 𝒩, n₁(n) ∈ 𝒢} |S_n(θ)|/r(n) ≤ ∑_{m ∈ 𝒢} ∑_{0 < N(y) ≤ X/m} w_𝒲(y) |G_m(θ ȳ)|
≤ 𝒩(X)^{1/2} (∑_{m ∈ 𝒢} ∑_{0 < N(y) ≤ X/m} w_𝒲(y) |G_m(θ ȳ)|²)^{1/2}`. -/
def InequalityCS : Prop :=
  ∀ W : Finset ℕ, (∀ p ∈ W, IsSplit p) → ∀ (X : ℝ) (θ : ℂ), 0 ≤ X →
    (∑ n ∈ (normsUpTo gaussLattice X).filter (fun n => n1 W n ∈ calG W),
        ‖Sn gaussLattice n θ‖ / r gaussLattice n
      ≤ ∑ᶠ m ∈ calG W, ∑ᶠ y ∈ gaussBall (X / m), wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖) ∧
    (∑ᶠ m ∈ calG W, ∑ᶠ y ∈ gaussBall (X / m), wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖
      ≤ Real.sqrt (normCount gaussLattice X) * Real.sqrt
        (∑ᶠ m ∈ calG W, ∑ᶠ y ∈ gaussBall (X / m),
          wW W y * ‖Gm m (θ * (starRingEnd ℂ) y)‖ ^ 2))

theorem eq_CS : InequalityCS := by
  sorry -- PART-II: ds:eq:CS; from Lemma ds:lem:window, the bijection `n ↦ (n₁, n₂)` and the
        -- Cauchy–Schwarz inequality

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
`w_𝒲(y) ≤ ¼ 𝔼 ρ_𝐐(y)` (a pointwise inequality without constants). -/
def Majorant : Prop :=
  ∀ (P₁ P₂ z : ℝ), 5 ≤ P₁ → P₁ < P₂ → P₂ < z → ∀ y ∈ gaussLattice, y ≠ 0 →
    wW (window P₁ P₂) y ≤ 1 / 4 * E (window P₁ P₂) z (fun Q => rho Q y)

theorem eq_majorant : Majorant := by
  sorry -- PART-II: ds:eq:majorant; from `r(n) ≥ 4 · 2^{ω_s(n)}` (ds:eq:rn)

/-- Inequality `ds:eq:EV`: there is an absolute constant `C₀` with
`(∑_{m ∈ 𝒢} 1/m) 𝔼 V_𝐐 ≤ ∏_{p < z split} (1 - 1/p + 1/(2p²)) ≤ C₀ / √(log z)`. -/
def InequalityEV : Prop :=
  ∃ C₀ : ℝ, ∀ (P₁ P₂ z : ℝ), 5 ≤ P₁ → P₁ < P₂ → P₂ < z →
    (∑ᶠ m ∈ calG (window P₁ P₂), 1 / (m : ℝ)) * E (window P₁ P₂) z VQ
        ≤ ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)) ∧
    ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ) + 1 / (2 * (p : ℝ) ^ 2)) ≤ C₀ / Real.sqrt (Real.log z)

theorem eq_EV : InequalityEV := by
  sorry -- PART-II: ds:eq:EV; needs Mertens' theorem for the primes `≡ 1 (mod 4)`

/-! ## Exponential sums over sifted Gaussian integers -/

/-- **Lemma `ds:lem:R` (Lemma R).** There is an absolute constant `C₃` with the following
property. Let `0 < γ ≤ 1/560` and `Q₁, K₁ ≥ 1`. There is `Y₀ = Y₀(γ)` such that for all `Y ≥ Y₀`,
all `2 ≤ z ≤ Y^{2γ}`, all sets `𝒬` of split primes less than `z` and all `φ ∈ ℂ`:

* (i) `∑_{0 < N(y) ≤ Y} ρ_𝒬(y) ≤ π (1 + C₃ e^{-1/(20γ)}) V_𝒬 Y`;
* (ii) if `φ ∉ 𝔐(Q₁, K₁; Y)` then
  `|∑_{0 < N(y) ≤ Y} ρ_𝒬(y) e(⟨φ, y⟩)| ≤ C₃ (e^{-1/(20γ)} + Q₁^{-1/2} + K₁^{-3/2}) V_𝒬 Y`.

The paper (`ds:lem:R`, versions up to 2 January 2027) has the range `γ ≤ 1/20` (ISSUES 1). -/
def LemmaR : Prop :=
  ∃ C₃ : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∃ Y₀ : ℝ, ∀ Q₁ K₁ : ℝ, 1 ≤ Q₁ → 1 ≤ K₁ →
    ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ : ℂ,
      (∑ᶠ y ∈ gaussBall Y, rho Q y
        ≤ Real.pi * (1 + C₃ * Real.exp (-1 / (20 * γ))) * VQ Q * Y) ∧
      (φ ∉ majorArcs Q₁ K₁ Y →
        ‖∑ᶠ y ∈ gaussBall Y, (rho Q y : ℂ) * e (ip φ y)‖
          ≤ C₃ * (Real.exp (-1 / (20 * γ)) + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ)))
            * VQ Q * Y)

theorem lem_R : LemmaR := by
  sorry -- PART-II: ds:lem:R; needs the fundamental lemma of sieve theory
        -- (Iwaniec–Kowalski, Lemma 6.3) for the ideals of ℤ[i], sums of type I (lattice point
        -- counts and linear exponential sums over Gaussian integers in a disc), Dirichlet
        -- approximation in ℚ(i)

/-! ## The exceptional norms -/

/-- **Lemma `ds:lem:X`.** There is an absolute constant `C₂` such that for every window and all
`X ≥ P₂⁴`, `#{n ≤ X : n ∈ 𝒩, n₁(n) ∉ 𝒢} ≤ C₂ (e^{-κ/4} + P₁⁻¹) 𝒩(X)`. -/
def LemmaX : Prop :=
  ∃ C₂ : ℝ, ∀ P₁ P₂ X : ℝ, 5 ≤ P₁ → P₁ < P₂ → P₂ ^ 4 ≤ X →
    (((normsUpTo gaussLattice X).filter
        (fun n => n1 (window P₁ P₂) n ∉ calG (window P₁ P₂))).card : ℝ)
      ≤ C₂ * (Real.exp (-kappa (window P₁ P₂) / 4) + P₁⁻¹) * normCount gaussLattice X

theorem lem_X : LemmaX := by
  sorry -- PART-II: ds:lem:X; from Lemma ds:lem:HR (`HalberstamRichertLemma`) with `y = 1/2` and
        -- `y = 2`, and the bounds ds:eq:Nbounds for `𝒩(X)` (Landau)

/-! ## Theorem E, given Lemma R -/

/-- The bounds `ds:eq:Nbounds` for the counting function of the norms that the proof of
Theorem E uses: `¼ X/√(log X) ≤ 𝒩(X)` for `X ≥ X₁`. (A consequence of Landau's theorem.) -/
def NormCountLower : Prop :=
  ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → 1 / 4 * (X / Real.sqrt (Real.log X)) ≤ normCount gaussLattice X

/-- Section "Proof of Theorem `ds:thm:E`, given Lemma `ds:lem:R`": Theorem E follows from
Lemma R, Lemma `ds:lem:X`, `ds:eq:CS`, `ds:eq:majorant`, `ds:eq:EV`, `ds:eq:Gsquare` and the lower
bound for `𝒩(X)`. -/
theorem thmE_of_lemR (hR : LemmaR) (hX : LemmaX) (hW : LemmaWindow) (hCS : InequalityCS)
    (hMaj : Majorant) (hEV : InequalityEV) (hN : NormCountLower) : TheoremE := by
  sorry -- PART-II: ds:sec:E, proof of Theorem E given Lemma R (choice of the parameters
        -- `γ, Q₁, K₁, P₁, P₂, Q, K, X₀`); elementary, needs divergence of `∑_{p ≡ 1 (4)} 1/p`

theorem thm_E : TheoremE := by
  sorry -- PART-II: ds:thm:E; `thmE_of_lemR` applied to Lemma R (fundamental lemma of the sieve),
        -- Lemma ds:lem:X (Halberstam–Richert), Mertens in progressions, Landau

end

end ArithmeticRigidity.PartII.FibreSums

import ArithmeticRigidity.PartII.FibreSumsProofs
import ArithmeticRigidity.PartII.ReductionProofs

/-!
# Part II, Section 5: Lemma R (`ds:lem:R`) from the fundamental lemma of the sieve

`FibreSums.LemmaR` is the one statement of Section 5 that `FibreSumsProofs.lean` does not prove.
This file follows the paper's proof (`ds:sec:proofR`). Headline:

```lean
theorem lemmaR_of_classical (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModFour) (hT : TypeIBound) (hSm : SmallTypeI)
    (hB : BesselDecay) : FibreSums.LemmaR
```

No `sorry`, no `axiom`; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.
Everything in the paper's proof that involves the sieve is proved. What is left are two
sieve-free estimates for exponential sums over Gaussian integers (`TypeIBound`, `SmallTypeI`)
and four classical statements.

## Hypotheses (`def … : Prop`, nothing asserted)

Classical literature:

* `FundamentalLemma`: Iwaniec–Kowalski, *Analytic Number Theory*, Lemma 6.3, transcribed from the
  paper's quotation (not compared with the book), with one correction: the sign condition is
  required only for `n ∣ P(Δ)` (ISSUES 2). Used with `κ = 2`, level `Δ = Y^{1/10}`, and for all
  `s = log Δ/log z ≥ 1`.
* `MertensProduct`: `∏_{w ≤ p < z} (1 - 1/p)⁻¹ ≤ (log z/log w)(1 + K/log w)` for `2 ≤ w < z`
  (Mertens' product formula; the dimension condition for the primes).
* `HRProof.MertensOneModFour` (already a hypothesis of `Final.lean`):
  `∑_{p ≤ x, p ≡ 1 (4)} 1/p ≤ ½ log log x + C`. Used through `MertensSplitProduct`
  (`∏_{p < z, p ≡ 1 (4)} (1 - 1/p)² ≥ c/log z`), which is proved from it
  (`mertensSplitProduct_of`).
* `BesselDecay`: `|J(β, Y)| ≤ Y (|β| √Y)^{-3/2}` for `β ≠ 0`, `Y > 0`, where
  `J(β, Y) = ∫_{|u|² ≤ Y} e(⟨β, u⟩) du = Y J₁(2πt)/t`, `t = |β|√Y`; this is `|J₁(x)| ≤ x^{-1/2}`
  (Watson, *Theory of Bessel functions*; the supremum of `√x |J₁(x)|` is about `0.83`, so the
  stated inequality has a factor `√(2π)/0.83 ≈ 3` to spare). Mathlib has no Bessel functions.

Steps of the paper's proof that are not formalized (both without any sieve):

* `TypeIBound` (`ds:eq:rows`, the spacing and packing argument, the dyadic summation
  `ds:eq:typeI`): for arbitrary coefficients `|λ_d| ≤ 1` supported on `d < Y^{1/10}`,
  `|∑_{d ∣ P_𝒬} λ_d ∑_{0 < N(y) ≤ Y, d ∣ N(y)} e(⟨φ, y⟩)| ≤ C Y/(log Y)²` when `φ = a/q + β` as
  in `ds:eq:dirichlet` and `N(q) > (log Y)³`.
* `SmallTypeI` (`ds:eq:classes`, `ds:eq:classmain`, the complete sum `c_𝓡(a/q)`): the same
  kind of sum for `N(q) ≤ (log Y)³`, with the main term bounded by
  `V_{𝒬₁} N(q)^{-1/2} |J(β, Y)| |∑_d λ_d g(d)|` and error `C Y^{49/50}`.

Both need the factorization of `d ∣ N(y)` into the ideals `α ∈ A(d)` (Gaussian primes above the
split primes), which is not in this file.

## What is proved

* `dirichlet_gauss` (`ds:eq:dirichlet`): Dirichlet approximation in `ℤ[i]` with a coprime
  fraction (pigeonhole on the `(L+1)²` points `qφ`; descent on `N(q)` for coprimality).
* `gauss_circle`: `|#{g ∈ ℤ[i] : |g - w| ≤ ρ} - πρ²| ≤ π(2ρ + 1)` for every centre `w` (unit
  squares); `class_count`: the points of a disc in a residue class modulo `d`.
* `localNormCount`: `#{(r, s) mod d : d ∣ r² + s²} = ∏_{p ∣ d} (2p - 1)` for `d` a squarefree
  product of primes `≡ 1 (4)` (`i² = -1` in `ℤ/p`, Chinese remainder theorem).
* `normDivisorCount_of localNormCount`: `#{0 < N(y) ≤ Y : d ∣ N(y)} = πY g(d) + O(√Y d + d²)`.
  The paper counts through the ideals `α ∈ A(d)`; here the count is taken through the residue
  classes modulo `d`, which gives the same main term and avoids the Gaussian primes.
* `rho_sandwich`, `theta_sandwich`: `ϑ^- ≤ ρ_𝒬 ≤ ϑ^+`.
* `dim_cond`: the dimension condition with `κ = 2` for `g(p) = 2/p - 1/p²` on `𝒬`.
* `sieveUpperBound_of`: part (i) of Lemma R, from `FundamentalLemma` and `MertensProduct`.
* `sieve_remainder` (`ds:eq:Vpm`, `ds:eq:thetasum`): `∑ (ϑ^+ - ϑ^-) ≤ C e^{-1/(20γ)} V_𝒬 Y`.
* `largeDenominatorBound_of` (`ds:eq:rhoT`, `ds:eq:caseI`), from these and `TypeIBound`.
* `weighted_count2`, `smallDenominatorBound_of` (`ds:eq:smallq`): the primes of `𝒬` dividing
  `ℓ = N(q)` are not sieved; `ρ_{𝒬₁}` is expanded by inclusion and exclusion over the subsets
  of `𝒬₁` (the paper uses the residue classes `𝓡` modulo `ℓ`; same main term `V_{𝒬₁}`).
* `J_norm_le`: `|J(β, Y)| ≤ πY`.
* `lemmaR_of` (subsection "Conclusion"): the three cases `N(q) > (log Y)³`,
  `Q₁ < N(q) ≤ (log Y)³`, `N(q) ≤ Q₁`; then `lemmaR_of_fundamental`, `lemmaR_of_classical`.

## ISSUES

1. No gap was found in the paper's proof of Lemma R, and `LemmaR` as stated in `FibreSums.lean`
   is faithful to the paper. `Y₀` depends on `γ` only (here: on `γ` and the absolute constants),
   as the statement says. The parts not formalized (`TypeIBound`, `SmallTypeI`) were checked by
   hand: `ds:eq:rows` with its constants, the spacing `‖(ᾱ - ᾱ')φ‖ ≥ 1/(2|q|)`, the packing
   bound, the dyadic summation, the period `ℓ = N(q)`, `V_𝒬 = V_{𝒬'}|𝓡|/ℓ²`, the error terms
   of `ds:eq:classmain` (`≤ Y^{0.98}`), the complete sum and `|c_𝓡/|𝓡|| ≤ N(q)^{-1/2}`.
2. **The fundamental lemma as quoted in the paper is false as it stands.** The paper says
   "`∑_{d ∣ n} λ_d^- ≤ 0 ≤ ∑_{d ∣ n} λ_d^+` for all integers `n > 1`". For a prime `n ≥ Δ` the
   only divisors are `1` and `n`, and `λ_1^- = 1`, `λ_n^- = 0`, so the left sum is `1 > 0`. The
   inequality holds for the `n > 1` all of whose prime factors are less than `Δ` (for the beta
   sieve: `n ∣ P(z)`, `z ≤ Δ`), and `FundamentalLemma` is stated with `n ∣ P(Δ)`. The paper's
   proof uses it only for `n = gcd(N(y), P_𝒬)`, which divides `P(z)` with `z ≤ Δ`, so the proof
   is not affected; the quotation should be corrected (and compared with the book).
   The fundamental lemma is used, as the paper quotes it, for every `s = log Δ/log z ≥ 1`
   (when `γ` is near `1/20`, `s` is near `1`). If the book's statement turned out to need
   `s ≥ 9κ + 1 = 19`, the lemma would still follow: for `γ ≥ 1/380` the factor
   `e^{-1/(20γ)} ≥ e^{-19}` is an absolute constant, and both parts follow from an upper bound
   `∑ ρ_𝒬 ≪ V_𝒬 Y`, obtained by sifting only with the primes below `Δ^{1/19}`. Not done here.
3. "By Mertens' theorem `V_𝒬 ≫ 1/log z`" (after `ds:eq:thetasum`) needs Mertens for the primes
   `≡ 1 (4)` (upper bound for `∑ 1/p`), not only for all primes, which gives `1/log² z`. The
   bound `1/log z` is needed in `ds:eq:caseI` (`Y/(log Y)² ≪ V_𝒬 Y/log Y`). The same theorem
   is quoted elsewhere in the paper, so this is a matter of wording only.
4. `ds:eq:dirichlet`: after division by the greatest common divisor the proof gives
   `|β| ≤ √2/(L|q₀|) ≤ √2/(L|q|)`; the paper states the second bound, correctly.
5. `|J₁(x)| ≤ x^{-1/2}` is stated in the paper without reference; it is true (see above).
6. Error terms here are cruder than in the paper where this costs nothing: `O(Δ²√Y + Δ³)` for
   `∑ ϑ^±` instead of `O(Δ√Y)`, and `O(Δ⁷ℓ³)` in the small-denominator remainder.
7. Modelling: `Approx Y φ a q` is `ds:eq:dirichlet` with `L = ⌊Y^{1/8}⌋`; coprimality of `a, q`
   is "every common divisor in `ℤ[i]` has norm `1`". `theta lam Q y = ∑_{d ∣ P_𝒬, d ∣ N(y)} λ_d`.
   `TypeIBound` and `SmallTypeI` are stated for arbitrary bounded coefficients, as the paper's
   argument gives them; `SmallTypeI` has the error `Y^{49/50}` for the paper's `O(Y^{0.98})`.
-/

open Finset MeasureTheory

namespace ArithmeticRigidity.PartII.LemmaRProof

open _root_.Classical FibreSums

noncomputable section

/-! ## The fundamental lemma of the sieve -/

/-- The primes `p` with `w ≤ p < z`. -/
def primesIn (w z : ℝ) : Finset ℕ :=
  (Finset.range (⌈z⌉₊ + 1)).filter fun p => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z

/-- `P(z)`, the product of the primes less than `z`. -/
def primorialBelow (z : ℝ) : ℕ := ∏ p ∈ primesIn 0 z, p

/-- The multiplicative function with values `g p` at the primes, on squarefree arguments. -/
def gMul (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

/-- **The fundamental lemma of sieve theory** (Iwaniec–Kowalski, Lemma 6.3), as quoted in
`ds:sec:proofR`: for `κ > 0` and `Δ > 1` there are real numbers `λ_d^±`, depending only on `κ`
and `Δ`, with `λ_1^± = 1`, `|λ_d^±| ≤ 1`, `λ_d^± = 0` for `d ≥ Δ`, and
`∑_{d ∣ n} λ_d^- ≤ 0 ≤ ∑_{d ∣ n} λ_d^+` for all integers `n > 1` **that divide `P(Δ)`**
(ISSUES 2: without this restriction the statement is false), such that for every
multiplicative `g` with `0 ≤ g(p) < 1` and
`∏_{w ≤ p < z} (1 - g(p))⁻¹ ≤ (log z/log w)^κ (1 + K/log w)` for `2 ≤ w < z ≤ Δ` one has
`∑_{d ∣ P(z)} λ_d^± g(d) = (1 + O(e^{-s} (1 + K/log z)^{10})) ∏_{p < z} (1 - g(p))`,
`s = log Δ/log z`, the implied constant `C` depending only on `κ`. -/
def FundamentalLemma : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∃ lamP lamM : ℕ → ℝ,
    lamP 1 = 1 ∧ lamM 1 = 1 ∧ (∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1) ∧
    (∀ d : ℕ, D ≤ d → lamP d = 0 ∧ lamM d = 0) ∧
    (∀ n : ℕ, 1 < n → n ∣ primorialBelow D →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d) ∧
    ∀ (g : ℕ → ℝ) (K : ℝ), 0 ≤ K → (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1) →
      (∀ w z : ℝ, 2 ≤ w → w < z → z ≤ D →
        ∏ p ∈ primesIn w z, (1 - g p)⁻¹
          ≤ (Real.log z / Real.log w) ^ κ * (1 + K / Real.log w)) →
      ∀ z : ℝ, 2 ≤ z → z ≤ D →
        |∑ d ∈ (primorialBelow z).divisors, lamP d * gMul g d - ∏ p ∈ primesIn 0 z, (1 - g p)|
          ≤ C * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
            * ∏ p ∈ primesIn 0 z, (1 - g p) ∧
        |∑ d ∈ (primorialBelow z).divisors, lamM d * gMul g d - ∏ p ∈ primesIn 0 z, (1 - g p)|
          ≤ C * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
            * ∏ p ∈ primesIn 0 z, (1 - g p)

/-- `ϑ^-(y) ≤ ρ_𝒬(y) ≤ ϑ^+(y)` for `y` with `N(y) ≥ 1`, where
`ϑ^±(y) = ∑_{d ∣ gcd(N(y), P_𝒬)} λ_d^±` and `λ^±` have the sign properties of the fundamental
lemma. -/
theorem rho_sandwich (lamP lamM : ℕ → ℝ) (h1 : lamP 1 = 1 ∧ lamM 1 = 1) (Q : Finset ℕ)
    (hs : ∀ n : ℕ, 1 < n → n ∣ ∏ p ∈ Q, p →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hQ : ∀ p ∈ Q, p.Prime) (y : ℂ) (hy : 0 < natNorm y) :
    ∑ d ∈ (Nat.gcd (natNorm y) (∏ p ∈ Q, p)).divisors, lamM d ≤ rho Q y ∧
    rho Q y ≤ ∑ d ∈ (Nat.gcd (natNorm y) (∏ p ∈ Q, p)).divisors, lamP d := by
  have hP : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).pos
  set n := Nat.gcd (natNorm y) (∏ p ∈ Q, p) with hn
  have hnpos : 0 < n := Nat.gcd_pos_of_pos_left _ hy
  by_cases hcop : ∀ p ∈ Q, ¬ p ∣ natNorm y
  · have hn1 : n = 1 := by
      rw [hn]
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hQ p hp)).mpr (hcop p hp))))
    have hr : rho Q y = 1 := by unfold rho; split_ifs; rfl
    rw [hr, hn1]; simp [h1.1, h1.2]
  · have hn1 : 1 < n := by
      push Not at hcop
      obtain ⟨p, hp, hdvd⟩ := hcop
      have : p ∣ n := Nat.dvd_gcd hdvd (Finset.dvd_prod_of_mem _ hp)
      exact lt_of_lt_of_le (hQ p hp).one_lt (Nat.le_of_dvd hnpos this)
    have := hs n hn1 (Nat.gcd_dvd_right _ _)
    have hr : rho Q y = 0 := by unfold rho; split_ifs; rfl
    rw [hr]; exact this

/-! ## Rational approximation -/

/-- `L = ⌊Y^{1/8}⌋`. -/
def Lpar (Y : ℝ) : ℕ := ⌊Y ^ (1 / 8 : ℝ)⌋₊

/-- `a, q ∈ ℤ[i]` have only units as common divisors. -/
def GaussCoprime (a q : ℂ) : Prop :=
  ∀ g ∈ gaussLattice, (∃ a' ∈ gaussLattice, a = g * a') → (∃ q' ∈ gaussLattice, q = g * q') →
    N g = 1

/-- `ds:eq:dirichlet` with parameter `L`: `φ = a/q + β`, `a, q ∈ ℤ[i]` coprime,
`0 < |q| ≤ √2 L`, `|β| ≤ √2/(L|q|)`. -/
def ApproxL (L : ℕ) (φ a q : ℂ) : Prop :=
  a ∈ gaussLattice ∧ q ∈ gaussLattice ∧ q ≠ 0 ∧ GaussCoprime a q ∧
    ‖q‖ ≤ Real.sqrt 2 * L ∧ ‖φ - a / q‖ ≤ Real.sqrt 2 / (L * ‖q‖)

/-- `ds:eq:dirichlet` at the scale `Y`. -/
def Approx (Y : ℝ) (φ a q : ℂ) : Prop := ApproxL (Lpar Y) φ a q

/-- Dirichlet approximation in `ℤ[i]` (`dirichlet_gauss` below). -/
def DirichletGauss : Prop := ∀ (L : ℕ) (φ : ℂ), 1 ≤ L → ∃ a q : ℂ, ApproxL L φ a q

/-! ## The integral `J(β, Y)` -/

/-- `J(β, Y) = ∫_{|u|² ≤ Y} e(⟨β, u⟩) du`. -/
def J (β : ℂ) (Y : ℝ) : ℂ := ∫ u in {u : ℂ | N u ≤ Y}, e (ip β u)

/-- `|J(β, Y)| ≤ Y t^{-3/2}`, `t = |β| √Y`: from `J(β, Y) = Y J₁(2πt)/t` and
`|J₁(x)| ≤ x^{-1/2}`. -/
def BesselDecay : Prop :=
  ∀ (β : ℂ) (Y : ℝ), β ≠ 0 → 0 < Y → ‖J β Y‖ ≤ Y * (‖β‖ * Real.sqrt Y) ^ (-(3 / 2 : ℝ))

/-- `|J(β, Y)| ≤ π Y` (`J_norm_le` below). -/
def JTrivial : Prop := ∀ (β : ℂ) (Y : ℝ), 0 ≤ Y → ‖J β Y‖ ≤ Real.pi * Y

/-! ## The three steps of the paper's proof -/

/-- Part (i) of Lemma R. -/
def SieveUpperBound : Prop :=
  ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 20 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) →
      ∑ᶠ y ∈ gaussBall Y, rho Q y ≤ Real.pi * (1 + C * Real.exp (-1 / (20 * γ))) * VQ Q * Y

/-- `ds:eq:caseI`: if `φ = a/q + β` as in `ds:eq:dirichlet` and `N(q) > (log Y)³`, then
`|∑_{0 < N(y) ≤ Y} ρ_𝒬(y) e(⟨φ, y⟩)| ≤ C e^{-1/(20γ)} V_𝒬 Y` (for `Y ≥ Y₀(γ)`, when
`1/log Y ≤ e^{-1/(20γ)}`). -/
def LargeDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 20 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ a q : ℂ, Approx Y φ a q →
      Real.log Y ^ 3 < N q →
      ‖∑ᶠ y ∈ gaussBall Y, (rho Q y : ℂ) * e (ip φ y)‖
        ≤ C * Real.exp (-1 / (20 * γ)) * VQ Q * Y

/-- `ds:eq:smallq` together with `|c_𝓡(a/q)|/|𝓡| ≤ N(q)^{-1/2}`: if `φ = a/q + β` as in
`ds:eq:dirichlet` and `N(q) ≤ (log Y)³`, then
`|∑_{0 < N(y) ≤ Y} ρ_𝒬(y) e(⟨φ, y⟩)| ≤ V_𝒬 |J(β, Y)| N(q)^{-1/2} + C e^{-1/(20γ)} V_𝒬 Y`. -/
def SmallDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 20 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ a q : ℂ, Approx Y φ a q →
      N q ≤ Real.log Y ^ 3 →
      ‖∑ᶠ y ∈ gaussBall Y, (rho Q y : ℂ) * e (ip φ y)‖
        ≤ VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          + C * Real.exp (-1 / (20 * γ)) * VQ Q * Y

/-! ## The conclusion of the proof -/

theorem VQ_nonneg (Q : Finset ℕ) : 0 ≤ VQ Q :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- The subsection "Conclusion" of `ds:sec:proofR`, with Dirichlet approximation and the trivial
bound for `J` as hypotheses. -/
theorem lemmaR_of_aux (hD : DirichletGauss) (hJ : JTrivial) (hI : SieveUpperBound)
    (hL : LargeDenominatorBound) (hS : SmallDenominatorBound) (hB : BesselDecay) : LemmaR := by
  obtain ⟨Ci, hI⟩ := hI
  obtain ⟨Cl, hL⟩ := hL
  obtain ⟨Cs, hS⟩ := hS
  set C := max (max |Ci| |Cl|) (max |Cs| Real.pi) with hC
  have hCi : Ci ≤ C := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCl : Cl ≤ C := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCs : Cs ≤ C := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCpi : Real.pi ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := by have := Real.pi_gt_three; linarith
  refine ⟨C, fun γ hγ hγ' => ?_⟩
  obtain ⟨Yi, hI⟩ := hI γ hγ hγ'
  obtain ⟨Yl, hL⟩ := hL γ hγ hγ'
  obtain ⟨Ys, hS⟩ := hS γ hγ hγ'
  refine ⟨max (max Yi Yl) (max Ys 1), fun Q₁ K₁ hQ₁ hK₁ Y hY z hz hzY Q hQ φ => ?_⟩
  have hYi : Yi ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hYl : Yl ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hYs : Ys ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY1 : 1 ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY0 : 0 < Y := by linarith
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hV := VQ_nonneg Q
  have hVY : 0 ≤ VQ Q * Y := mul_nonneg hV hY0.le
  have hQpow : 0 < Q₁ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hKpow : 0 < K₁ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨?_, fun hφ => ?_⟩
  · -- part (i)
    refine (hI Y hYi z hz hzY Q hQ).trans ?_
    have : Real.pi * (1 + Ci * δ) ≤ Real.pi * (1 + C * δ) := by
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have := mul_le_mul_of_nonneg_right hCi hδ0.le
      linarith
    calc Real.pi * (1 + Ci * δ) * VQ Q * Y = Real.pi * (1 + Ci * δ) * (VQ Q * Y) := by ring
      _ ≤ Real.pi * (1 + C * δ) * (VQ Q * Y) := mul_le_mul_of_nonneg_right this hVY
      _ = _ := by ring
  · -- part (ii)
    have hLpos : 1 ≤ Lpar Y := by
      unfold Lpar
      rw [Nat.one_le_floor_iff]
      exact Real.one_le_rpow hY1 (by norm_num)
    obtain ⟨a, q, hap⟩ := hD (Lpar Y) φ hLpos
    have hap' : Approx Y φ a q := hap
    obtain ⟨ha, hq, hq0, -, -, -⟩ := hap
    have hNq : 1 ≤ N q := gauss_one_le_N hq hq0
    by_cases hbig : Real.log Y ^ 3 < N q
    · -- large denominators
      refine (hL Y hYl z hz hzY Q hQ φ a q hap' hbig).trans ?_
      have h1 : Cl * δ ≤ C * (δ + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hCl hδ0.le
        nlinarith
      calc Cl * δ * VQ Q * Y = Cl * δ * (VQ Q * Y) := by ring
        _ ≤ C * (δ + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * (VQ Q * Y) :=
          mul_le_mul_of_nonneg_right h1 hVY
        _ = _ := by ring
    · -- small denominators
      push Not at hbig
      refine (hS Y hYs z hz hzY Q hQ φ a q hap' hbig).trans ?_
      have hmain : ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          ≤ C * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
        by_cases hqQ : N q ≤ Q₁
        · -- `N(q) ≤ Q₁`: then `|β| > K₁/√Y`
          have hβ : K₁ / Real.sqrt Y < ‖φ - a / q‖ := by
            by_contra hcon
            push Not at hcon
            exact hφ ⟨a, ha, q, hq, by linarith, hqQ, hcon⟩
          have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
          have hβ0 : φ - a / q ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hβ
            have : 0 < K₁ / Real.sqrt Y := div_pos (by linarith) hsY
            linarith
          have ht : K₁ < ‖φ - a / q‖ * Real.sqrt Y := by
            rwa [div_lt_iff₀ hsY] at hβ
          have h1 := hB (φ - a / q) Y hβ0 hY0
          have h2 : (‖φ - a / q‖ * Real.sqrt Y) ^ (-(3 / 2 : ℝ)) ≤ K₁ ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) ht.le (by norm_num)
          have h3 : (N q) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hNq (by norm_num)
          have h4 : ‖J (φ - a / q) Y‖ ≤ Y * K₁ ^ (-(3 / 2 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hY0.le)
          have h5 : 0 ≤ (N q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
          calc ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
              ≤ (Y * K₁ ^ (-(3 / 2 : ℝ))) * 1 :=
                mul_le_mul h4 h3 h5 (mul_nonneg hY0.le hKpow.le)
            _ ≤ C * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
                have : 0 ≤ Y * K₁ ^ (-(3 / 2 : ℝ)) := mul_nonneg hY0.le hKpow.le
                have h6 : 0 ≤ Y * Q₁ ^ (-(1 / 2 : ℝ)) := mul_nonneg hY0.le hQpow.le
                nlinarith
        · -- `Q₁ < N(q)`
          push Not at hqQ
          have h1 := hJ (φ - a / q) Y hY0.le
          have h3 : (N q) ^ (-(1 / 2 : ℝ)) ≤ Q₁ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hqQ.le (by norm_num)
          have h5 : 0 ≤ (N q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
          calc ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
              ≤ (Real.pi * Y) * Q₁ ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul h1 h3 h5 (mul_nonneg Real.pi_pos.le hY0.le)
            _ ≤ C * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
                have h6 : 0 ≤ Y * Q₁ ^ (-(1 / 2 : ℝ)) := mul_nonneg hY0.le hQpow.le
                have h7 : 0 ≤ Y * K₁ ^ (-(3 / 2 : ℝ)) := mul_nonneg hY0.le hKpow.le
                nlinarith
      have h2 : Cs * δ ≤ C * δ := mul_le_mul_of_nonneg_right hCs hδ0.le
      calc VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)) + Cs * δ * VQ Q * Y
          = VQ Q * (‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))) + Cs * δ * (VQ Q * Y) := by ring
        _ ≤ VQ Q * (C * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y)
            + C * δ * (VQ Q * Y) :=
          add_le_add (mul_le_mul_of_nonneg_left hmain hV) (mul_le_mul_of_nonneg_right h2 hVY)
        _ = _ := by ring

/-! ## Dirichlet approximation in `ℤ[i]` and the trivial bound for `J` -/

theorem fract_close (L : ℕ) (hL : 1 ≤ L) (x y : ℝ)
    (h : ⌊(L : ℝ) * Int.fract x⌋₊ = ⌊(L : ℝ) * Int.fract y⌋₊) :
    |Int.fract x - Int.fract y| ≤ 1 / L := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hx0 : 0 ≤ (L : ℝ) * Int.fract x := mul_nonneg hLp.le (Int.fract_nonneg x)
  have hy0 : 0 ≤ (L : ℝ) * Int.fract y := mul_nonneg hLp.le (Int.fract_nonneg y)
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((L : ℝ) * Int.fract x)
  have b1 := Nat.floor_le hy0
  have b2 := Nat.lt_floor_add_one ((L : ℝ) * Int.fract y)
  rw [h] at a1 a2
  have h1 : |(L : ℝ) * Int.fract x - L * Int.fract y| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [le_div_iff₀ hLp]
  calc |Int.fract x - Int.fract y| * L = |(L : ℝ) * Int.fract x - L * Int.fract y| := by
        rw [← mul_sub, abs_mul, abs_of_pos hLp]; ring
    _ ≤ 1 := h1

/-- The pigeonhole step: `q₀ ≠ 0` with `|q₀| ≤ √2 L` and `|q₀ φ - a₀| ≤ √2/L`. -/
theorem dirichlet_pigeon (L : ℕ) (φ : ℂ) (hL : 1 ≤ L) :
    ∃ a q : ℂ, a ∈ gaussLattice ∧ q ∈ gaussLattice ∧ q ≠ 0 ∧ ‖q‖ ≤ Real.sqrt 2 * L ∧
      ‖q * φ - a‖ ≤ Real.sqrt 2 / L := by
  set w : ℕ × ℕ → ℂ := fun uv => ((uv.1 : ℂ) + (uv.2 : ℂ) * Complex.I) * φ with hw
  set f : ℕ × ℕ → ℕ × ℕ := fun uv =>
    (⌊(L : ℝ) * Int.fract (w uv).re⌋₊, ⌊(L : ℝ) * Int.fract (w uv).im⌋₊) with hf
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : (Finset.range L ×ˢ Finset.range L).card
      < (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).card := by
    simp only [Finset.card_product, Finset.card_range]; nlinarith
  have hmaps : Set.MapsTo f ↑(Finset.range (L + 1) ×ˢ Finset.range (L + 1))
      ↑(Finset.range L ×ˢ Finset.range L) := by
    intro uv _
    have key : ∀ x : ℝ, ⌊(L : ℝ) * Int.fract x⌋₊ < L := fun x => by
      rw [Nat.floor_lt (mul_nonneg hLp.le (Int.fract_nonneg x))]
      calc (L : ℝ) * Int.fract x < L * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one x) hLp
        _ = L := mul_one _
    simp only [hf, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    exact ⟨key _, key _⟩
  obtain ⟨⟨u1, v1⟩, hp1, ⟨u2, v2⟩, hp2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
  simp only [hf, Prod.mk.injEq] at heq
  have hre := fract_close L hL _ _ heq.1
  have him := fract_close L hL _ _ heq.2
  have hu1 : (u1 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.1
  have hu2 : (u2 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.1
  have hv1 : (v1 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.2
  have hv2 : (v2 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.2
  have hu1' : (0 : ℝ) ≤ u1 := Nat.cast_nonneg _
  have hu2' : (0 : ℝ) ≤ u2 := Nat.cast_nonneg _
  have hv1' : (0 : ℝ) ≤ v1 := Nat.cast_nonneg _
  have hv2' : (0 : ℝ) ≤ v2 := Nat.cast_nonneg _
  set a : ℂ := ((⌊(w (u1, v1)).re⌋ - ⌊(w (u2, v2)).re⌋ : ℤ) : ℂ)
    + ((⌊(w (u1, v1)).im⌋ - ⌊(w (u2, v2)).im⌋ : ℤ) : ℂ) * Complex.I with ha
  set q : ℂ := (((u1 : ℤ) - u2 : ℤ) : ℂ) + (((v1 : ℤ) - v2 : ℤ) : ℂ) * Complex.I with hq
  have hqre : q.re = (u1 : ℝ) - u2 := by simp [hq]
  have hqim : q.im = (v1 : ℝ) - v2 := by simp [hq]
  have hqφ : q * φ = w (u1, v1) - w (u2, v2) := by
    simp only [hq, hw]; push_cast; ring
  refine ⟨a, q, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ?_, ?_, ?_⟩
  · intro h0
    have h1 : (u1 : ℝ) - u2 = 0 := by rw [← hqre, h0]; simp
    have h2 : (v1 : ℝ) - v2 = 0 := by rw [← hqim, h0]; simp
    have e1 : u1 = u2 := by exact_mod_cast sub_eq_zero.mp h1
    have e2 : v1 = v2 := by exact_mod_cast sub_eq_zero.mp h2
    exact hne (by rw [e1, e2])
  · refine (Complex.norm_le_sqrt_two_mul_max _).trans
      (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.sqrt_nonneg 2))
    · rw [hqre, abs_le]; constructor <;> linarith
    · rw [hqim, abs_le]; constructor <;> linarith
  · have e1 : (q * φ - a).re = Int.fract (w (u1, v1)).re - Int.fract (w (u2, v2)).re := by
      rw [hqφ, ha]; simp; unfold Int.fract; ring
    have e2 : (q * φ - a).im = Int.fract (w (u1, v1)).im - Int.fract (w (u2, v2)).im := by
      rw [hqφ, ha]; simp; unfold Int.fract; ring
    refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.sqrt_nonneg 2)
    · rw [e1]; exact hre
    · rw [e2]; exact him

/-- **Dirichlet approximation in `ℤ[i]`** (`ds:eq:dirichlet`). -/
theorem dirichlet_gauss : DirichletGauss := by
  intro L φ hL
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  let P : ℂ → ℂ → Prop := fun a q => a ∈ gaussLattice ∧ q ∈ gaussLattice ∧ q ≠ 0 ∧
    ‖q‖ ≤ Real.sqrt 2 * L ∧ ‖φ - a / q‖ ≤ Real.sqrt 2 / (L * ‖q‖)
  have hex : ∃ n : ℕ, ∃ a q, P a q ∧ natNorm q = n := by
    obtain ⟨a, q, ha, hq, hq0, hqL, h⟩ := dirichlet_pigeon L φ hL
    refine ⟨_, a, q, ⟨ha, hq, hq0, hqL, ?_⟩, rfl⟩
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have e1 : φ - a / q = (q * φ - a) / q := by field_simp
    rw [e1, norm_div, div_le_div_iff₀ hqn (mul_pos hLp hqn)]
    have h' := (le_div_iff₀ hLp).mp h
    nlinarith
  obtain ⟨a, q, ⟨ha, hq, hq0, hqL, hβ⟩, hmin⟩ := Nat.find_spec hex
  refine ⟨a, q, ha, hq, hq0, ?_, hqL, hβ⟩
  rintro g hg ⟨a', ha', rfl⟩ ⟨q', hq', rfl⟩
  by_contra hN1
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hq0
  have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
  have hNg : 2 ≤ N g := by
    have h1 := gauss_one_le_N hg hg0
    rw [← natNorm_eq hg] at h1 hN1 ⊢
    have h2 : 1 ≤ natNorm g := by exact_mod_cast h1
    have h3 : natNorm g ≠ 1 := by intro h; apply hN1; rw [h]; simp
    have h4 : 2 ≤ natNorm g := by omega
    exact_mod_cast h4
  have hNq' := gauss_one_le_N hq' hq'0
  have hlt : natNorm q' < natNorm (g * q') := by
    have : (natNorm q' : ℝ) < natNorm (g * q') := by
      rw [natNorm_eq hq', natNorm_eq (gauss_mul hg hq'), N_mul]; nlinarith
    exact_mod_cast this
  have hg1 : 1 ≤ ‖g‖ := by
    rw [N_eq] at hNg
    nlinarith [norm_nonneg g]
  have hq'n : 0 < ‖q'‖ := norm_pos_iff.mpr hq'0
  have hle : ‖q'‖ ≤ ‖g * q'‖ := by
    rw [norm_mul]; nlinarith
  refine Nat.find_min hex (by rw [← hmin]; exact hlt) ⟨a', q', ⟨ha', hq', hq'0, ?_, ?_⟩, rfl⟩
  · exact hle.trans hqL
  · rw [mul_div_mul_left _ _ hg0] at hβ
    refine hβ.trans ?_
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (mul_pos hLp hq'n)
      (mul_le_mul_of_nonneg_left hle hLp.le)

/-- `|J(β, Y)| ≤ π Y`. -/
theorem J_norm_le : JTrivial := by
  intro β Y hY
  have hset : {u : ℂ | N u ≤ Y} = Metric.closedBall (0 : ℂ) (Real.sqrt Y) := by
    ext u
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, N_eq]
    exact (Real.le_sqrt (norm_nonneg u) hY).symm
  have hvol : MeasureTheory.volume (Metric.closedBall (0 : ℂ) (Real.sqrt Y)) < ⊤ :=
    MeasureTheory.measure_closedBall_lt_top
  have h1 := MeasureTheory.norm_setIntegral_le_of_norm_le_const (f := fun u => e (ip β u))
    hvol (fun u _ => (norm_e _).le)
  have h2 : MeasureTheory.volume.real (Metric.closedBall (0 : ℂ) (Real.sqrt Y)) = Real.pi * Y := by
    rw [MeasureTheory.measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg Y), Real.sq_sqrt hY]
    simp [mul_comm]
  unfold J
  rw [hset]
  rw [h2, one_mul] at h1
  exact h1

/-! ## Lattice points in a disc -/

/-- The half-open unit square centred at `g`. -/
def usq (g : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico (g.re - 1 / 2) (g.re + 1 / 2) ×ˢ Set.Ico (g.im - 1 / 2) (g.im + 1 / 2))

theorem mem_usq {g u : ℂ} : u ∈ usq g ↔
    (g.re - 1 / 2 ≤ u.re ∧ u.re < g.re + 1 / 2) ∧ (g.im - 1 / 2 ≤ u.im ∧ u.im < g.im + 1 / 2) := by
  simp only [usq, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
    Complex.measurableEquivRealProd_apply]

theorem usq_measurable (g : ℂ) : MeasurableSet (usq g) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem volume_usq (g : ℂ) : volume (usq g) = 1 := by
  rw [usq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  norm_num

theorem norm_le_one_of_mem_usq {g u : ℂ} (h : u ∈ usq g) : ‖u - g‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_usq.mp h
  refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
  have hm : max |(u - g).re| |(u - g).im| ≤ 1 / 2 := by
    refine max_le ?_ ?_
    · rw [Complex.sub_re, abs_le]; constructor <;> linarith
    · rw [Complex.sub_im, abs_le]; constructor <;> linarith
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc Real.sqrt 2 * max |(u - g).re| |(u - g).im| ≤ 2 * (1 / 2) :=
        mul_le_mul hs hm (le_max_of_le_left (abs_nonneg _)) (by norm_num)
    _ = 1 := by norm_num

theorem usq_disjoint {g g' : ℂ} (hg : g ∈ gaussLattice) (hg' : g' ∈ gaussLattice) (hne : g ≠ g') :
    Disjoint (usq g) (usq g') := by
  rw [Set.disjoint_left]
  intro u hu hu'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_usq.mp hu
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := mem_usq.mp hu'
  obtain ⟨a, b, rfl⟩ := hg
  obtain ⟨a', b', rfl⟩ := hg'
  simp at h1 h2 h3 h4 h1' h2' h3' h4'
  have ha : a = a' := by
    have e1 : (a : ℝ) < a' + 1 := by linarith
    have e2 : (a' : ℝ) < a + 1 := by linarith
    have e1' : a < a' + 1 := by exact_mod_cast e1
    have e2' : a' < a + 1 := by exact_mod_cast e2
    omega
  have hb : b = b' := by
    have e1 : (b : ℝ) < b' + 1 := by linarith
    have e2 : (b' : ℝ) < b + 1 := by linarith
    have e1' : b < b' + 1 := by exact_mod_cast e1
    have e2' : b' < b + 1 := by exact_mod_cast e2
    omega
  exact hne (by rw [ha, hb])

/-- Every point lies in the square of a Gaussian integer. -/
theorem exists_usq (u : ℂ) : ∃ g ∈ gaussLattice, u ∈ usq g := by
  refine ⟨(⌊u.re + 1 / 2⌋ : ℂ) + (⌊u.im + 1 / 2⌋ : ℂ) * Complex.I, ⟨_, _, rfl⟩, ?_⟩
  rw [mem_usq]
  have h1 := Int.floor_le (u.re + 1 / 2)
  have h2 := Int.lt_floor_add_one (u.re + 1 / 2)
  have h3 := Int.floor_le (u.im + 1 / 2)
  have h4 := Int.lt_floor_add_one (u.im + 1 / 2)
  simp
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Lattice points in a disc**: `|#{g ∈ ℤ[i] : |g - w| ≤ ρ} - π ρ²| ≤ π (2ρ + 1)`, for every
centre `w`. -/
theorem gauss_circle (w : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Finset ℂ)
    (hT : ∀ g, g ∈ T ↔ g ∈ gaussLattice ∧ ‖g - w‖ ≤ ρ) :
    |(T.card : ℝ) - Real.pi * ρ ^ 2| ≤ Real.pi * (2 * ρ + 1) := by
  have hvol : volume (⋃ g ∈ T, usq g) = T.card := by
    rw [measure_biUnion_finset (fun g hg g' hg' hne =>
      usq_disjoint ((hT g).mp hg).1 ((hT g').mp hg').1 hne) (fun g _ => usq_measurable g)]
    simp [volume_usq]
  have hup : (⋃ g ∈ T, usq g) ⊆ Metric.closedBall w (ρ + 1) := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    obtain ⟨g, hg, hug⟩ := hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := norm_le_one_of_mem_usq hug
    have h2 := ((hT g).mp hg).2
    calc ‖u - w‖ = ‖(u - g) + (g - w)‖ := by ring_nf
      _ ≤ ‖u - g‖ + ‖g - w‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hlow : Metric.closedBall w (ρ - 1) ⊆ ⋃ g ∈ T, usq g := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    obtain ⟨g, hg, hug⟩ := exists_usq u
    simp only [Set.mem_iUnion]
    refine ⟨g, (hT g).mpr ⟨hg, ?_⟩, hug⟩
    have h1 := norm_le_one_of_mem_usq hug
    calc ‖g - w‖ = ‖(u - w) - (u - g)‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖u - g‖ := norm_sub_le _ _
      _ ≤ ρ := by linarith
  have h1 : (T.card : ℝ) ≤ Real.pi * (ρ + 1) ^ 2 := by
    have := measure_mono (μ := volume) hup
    rw [hvol, Complex.volume_closedBall] at this
    have h := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) this
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith)] at h
    simpa [mul_comm] using h
  have h2 : Real.pi * (ρ - 1) ^ 2 ≤ (T.card : ℝ) ∨ ρ < 1 := by
    by_cases hρ1 : ρ < 1
    · exact Or.inr hρ1
    · left
      push Not at hρ1
      have := measure_mono (μ := volume) hlow
      rw [hvol, Complex.volume_closedBall] at this
      have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) this
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by linarith)] at h
      simpa [mul_comm] using h
  have hpi := Real.pi_pos
  rw [abs_le]
  constructor
  · rcases h2 with h2 | h2
    · nlinarith
    · have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      nlinarith
  · nlinarith

/-! ## Lattice points with `d ∣ N(y)` -/

/-- The Gaussian integers `y` with `0 < N(y) ≤ Y`, as a finite set. -/
def ballFin (Y : ℝ) : Finset ℂ := (gaussBall_fin Y).toFinset

/-- The residue class of a Gaussian integer modulo `d`, as a pair in `{0, …, d-1}²`. -/
def cls (d : ℕ) (y : ℂ) : ℕ × ℕ := ((⌊y.re⌋ % (d : ℤ)).toNat, (⌊y.im⌋ % (d : ℤ)).toNat)

theorem cls_mem {d : ℕ} (hd : 1 ≤ d) (y : ℂ) : cls d y ∈ Finset.range d ×ˢ Finset.range d := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdp : (0 : ℤ) < d := by exact_mod_cast hd
  have h1 := Int.emod_nonneg ⌊y.re⌋ hd0
  have h2 := Int.emod_lt_of_pos ⌊y.re⌋ hdp
  have h3 := Int.emod_nonneg ⌊y.im⌋ hd0
  have h4 := Int.emod_lt_of_pos ⌊y.im⌋ hdp
  simp only [cls, Finset.mem_product, Finset.mem_range]
  omega

theorem dvd_natNorm_iff {d : ℕ} (hd : 1 ≤ d) {y : ℂ} (hy : y ∈ gaussLattice) :
    d ∣ natNorm y ↔ d ∣ (cls d y).1 ^ 2 + (cls d y).2 ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hy
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn : (natNorm ((a : ℂ) + b * Complex.I) : ℤ) = a ^ 2 + b ^ 2 := by
    have h := natNorm_eq (y := (a : ℂ) + b * Complex.I) ⟨a, b, rfl⟩
    rw [N_gauss] at h
    exact_mod_cast h
  have hr : (((a % (d : ℤ)).toNat : ℕ) : ℤ) = a % d := Int.toNat_of_nonneg (Int.emod_nonneg a hd0)
  have hs : (((b % (d : ℤ)).toNat : ℕ) : ℤ) = b % d := Int.toNat_of_nonneg (Int.emod_nonneg b hd0)
  have hcls : cls d ((a : ℂ) + b * Complex.I) = ((a % (d : ℤ)).toNat, (b % (d : ℤ)).toNat) := by
    simp [cls]
  rw [hcls]
  have hmod : (a % d) ^ 2 + (b % d) ^ 2 ≡ a ^ 2 + b ^ 2 [ZMOD d] :=
    ((Int.mod_modEq a d).pow 2).add ((Int.mod_modEq b d).pow 2)
  rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m := d), hn]
  push_cast
  rw [hr, hs, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h => hmod.trans h, fun h => hmod.symm.trans h⟩

/-- The points of the disc in one residue class modulo `d`:
`πY/d² + O(√Y/d + 1)`. -/
theorem class_count {d : ℕ} (hd : 1 ≤ d) {Y : ℝ} (hY : 0 ≤ Y) (r s : ℕ) (hr : r < d)
    (hs : s < d) :
    |(((ballFin Y).filter fun y => cls d y = (r, s)).card : ℝ) - Real.pi * Y / (d : ℝ) ^ 2|
      ≤ Real.pi * (2 * (Real.sqrt Y / d) + 1) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set c0 : ℂ := (r : ℂ) + (s : ℂ) * Complex.I with hc0
  set w : ℂ := -c0 / d with hw
  set ρ : ℝ := Real.sqrt Y / d with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Real.sqrt_nonneg _) hdR.le
  let φ : ℂ → ℂ := fun g => c0 + d * g
  have hφ : ∀ g, φ g = d * (g - w) := fun g => by simp only [φ, hw]; field_simp; ring
  have hφn : ∀ g, ‖φ g‖ = d * ‖g - w‖ := fun g => by
    rw [hφ, norm_mul]; simp
  have hφinj : Function.Injective φ := fun g g' h => by
    have : (d : ℂ) * g = d * g' := add_left_cancel h
    exact mul_left_cancel₀ hdC this
  have hfin : {g : ℂ | g ∈ gaussLattice ∧ ‖g - w‖ ≤ ρ}.Finite := by
    refine (latticeDisc_gauss_finite (ρ + ‖w‖)).subset ?_
    rintro g ⟨hg, h⟩
    refine ⟨hg, ?_⟩
    calc ‖g‖ = ‖(g - w) + w‖ := by ring_nf
      _ ≤ ‖g - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ρ + ‖w‖ := by linarith
  set T := hfin.toFinset with hTdef
  have hT : ∀ g, g ∈ T ↔ g ∈ gaussLattice ∧ ‖g - w‖ ≤ ρ := fun g => Set.Finite.mem_toFinset _
  have hcirc := gauss_circle w hρ0 T hT
  have hρ2 : ρ ^ 2 = Y / (d : ℝ) ^ 2 := by rw [hρ, div_pow, Real.sq_sqrt hY]
  have himage : ((ballFin Y).filter fun y => cls d y = (r, s))
      = (T.filter fun g => φ g ≠ 0).image φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hyB, hcls⟩
      obtain ⟨hyL, hy0, hyY⟩ := (Set.Finite.mem_toFinset _).mp hyB
      obtain ⟨a, b, rfl⟩ := hyL
      have hcls' : ((a % (d : ℤ)).toNat, (b % (d : ℤ)).toNat) = (r, s) := by
        rw [← hcls]; simp [cls]
      rw [Prod.mk.injEq] at hcls'
      have hra : a % (d : ℤ) = r := by
        have := Int.toNat_of_nonneg (Int.emod_nonneg a hdZ)
        rw [hcls'.1] at this; exact this.symm
      have hsb : b % (d : ℤ) = s := by
        have := Int.toNat_of_nonneg (Int.emod_nonneg b hdZ)
        rw [hcls'.2] at this; exact this.symm
      have ha' : (a : ℂ) = (r : ℂ) + (d : ℂ) * ((a / (d : ℤ) : ℤ) : ℂ) := by
        have h := Int.mul_ediv_add_emod a d
        rw [hra] at h
        have h2 := congrArg (Int.cast : ℤ → ℂ) h
        push_cast at h2
        linear_combination (-1 : ℂ) * h2
      have hb' : (b : ℂ) = (s : ℂ) + (d : ℂ) * ((b / (d : ℤ) : ℤ) : ℂ) := by
        have h := Int.mul_ediv_add_emod b d
        rw [hsb] at h
        have h2 := congrArg (Int.cast : ℤ → ℂ) h
        push_cast at h2
        linear_combination (-1 : ℂ) * h2
      set g : ℂ := ((a / (d : ℤ) : ℤ) : ℂ) + ((b / (d : ℤ) : ℤ) : ℂ) * Complex.I with hg
      have hφg : φ g = (a : ℂ) + b * Complex.I := by
        simp only [φ, hg, hc0]
        linear_combination (-1 : ℂ) * ha' - Complex.I * hb'
      have hyne : (a : ℂ) + b * Complex.I ≠ 0 := fun h0 => by
        rw [h0] at hy0; simp [N] at hy0
      refine ⟨g, ⟨(hT g).mpr ⟨⟨_, _, rfl⟩, ?_⟩, by rw [hφg]; exact hyne⟩, hφg⟩
      have h1 : (d : ℝ) * ‖g - w‖ ≤ Real.sqrt Y := by
        rw [← hφn, hφg]
        rw [N_eq] at hyY
        exact Real.le_sqrt_of_sq_le hyY
      rw [hρ, le_div_iff₀ hdR]; linarith
    · rintro ⟨g, ⟨hgT, hg0⟩, rfl⟩
      obtain ⟨⟨m, n, rfl⟩, hgw⟩ := (hT g).mp hgT
      have hre : (φ ((m : ℂ) + n * Complex.I)).re = (((r : ℤ) + d * m : ℤ) : ℝ) := by
        simp [φ, hc0]
      have him : (φ ((m : ℂ) + n * Complex.I)).im = (((s : ℤ) + d * n : ℤ) : ℝ) := by
        simp [φ, hc0]
      refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨(r : ℤ) + d * m, (s : ℤ) + d * n, by
        simp only [φ, hc0]; push_cast; ring⟩, ?_, ?_⟩, ?_⟩
      · exact lt_of_le_of_ne (by rw [N_eq]; positivity) (fun h => hg0 (N_eq_zero.mp h.symm))
      · rw [N_eq, hφn]
        have : (d : ℝ) * ‖(m : ℂ) + n * Complex.I - w‖ ≤ d * ρ :=
          mul_le_mul_of_nonneg_left hgw hdR.le
        have h2 : (d * ρ) ^ 2 = Y := by rw [mul_pow, hρ2]; field_simp
        rw [← h2]
        exact pow_le_pow_left₀ (by positivity) this 2
      · simp only [cls, hre, him, Int.floor_intCast]
        rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs)]
        simp
  rw [himage, Finset.card_image_of_injective _ hφinj]
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun g => φ g ≠ 0)
  have hle1 : (T.filter fun g => ¬ φ g ≠ 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro g hg g' hg'
    have h1 := (Finset.mem_filter.mp hg).2
    have h2 := (Finset.mem_filter.mp hg').2
    push Not at h1 h2
    exact hφinj (h1.trans h2.symm)
  have hA : ((T.filter fun g => φ g ≠ 0).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hB : (T.card : ℝ) - 1 ≤ ((T.filter fun g => φ g ≠ 0).card : ℝ) := by
    have h1 : T.card ≤ (T.filter fun g => φ g ≠ 0).card + 1 := by omega
    have h2 : (T.card : ℝ) ≤ ((T.filter fun g => φ g ≠ 0).card : ℝ) + 1 := by exact_mod_cast h1
    linarith
  rw [hρ2] at hcirc
  have hc := abs_le.mp hcirc
  rw [abs_le]
  have e1 : Real.pi * (Y / (d : ℝ) ^ 2) = Real.pi * Y / (d : ℝ) ^ 2 := by ring
  constructor <;> linarith [hc.1, hc.2]

/-! ## The count of the residue classes with `d ∣ r² + s²` -/

/-- `#{(r, s) ∈ {0, …, d-1}² : d ∣ r² + s²}`. -/
def Zc (d : ℕ) : ℕ :=
  ((Finset.range d ×ˢ Finset.range d).filter fun rs : ℕ × ℕ => d ∣ rs.1 ^ 2 + rs.2 ^ 2).card

/-- `#{(x, y) ∈ (ℤ/d)² : x² + y² = 0}`. -/
def Zm (d : ℕ) [NeZero d] : ℕ :=
  (Finset.univ.filter fun xy : ZMod d × ZMod d => xy.1 ^ 2 + xy.2 ^ 2 = 0).card

theorem Zc_eq_Zm (d : ℕ) [NeZero d] : Zc d = Zm d := by
  unfold Zc Zm
  refine Finset.card_bij' (fun rs _ => ((rs.1 : ZMod d), (rs.2 : ZMod d)))
    (fun xy _ => (xy.1.val, xy.2.val)) ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (ZMod.natCast_eq_zero_iff (r ^ 2 + s ^ 2) d).mpr h.2
    push_cast at this
    exact this
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt x, ZMod.val_lt y⟩, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact h
  · rintro ⟨r, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt h.1.1, Nat.mod_eq_of_lt h.1.2]
  · rintro ⟨x, y⟩ _
    simp

theorem Zm_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n) :
    Zm (m * n) = Zm m * Zm n := by
  unfold Zm
  rw [← Finset.card_product]
  refine Finset.card_equiv (((ZMod.chineseRemainder h).toEquiv.prodCongr
    (ZMod.chineseRemainder h).toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)) ?_
  rintro ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, Prod.map, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  have h0 : x ^ 2 + y ^ 2 = 0 ↔ (ZMod.chineseRemainder h) (x ^ 2 + y ^ 2) = 0 :=
    (map_eq_zero_iff _ (RingEquiv.injective _)).symm
  rw [h0, map_add, map_pow, map_pow, Prod.ext_iff]
  simp

theorem Zm_prime {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) : Zm p = 2 * p - 1 := by
  obtain ⟨i, hi⟩ : ∃ i : ZMod p, i ^ 2 = -1 := by
    obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    exact ⟨i, by rw [sq]; exact hi.symm⟩
  have hpp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have := hpp.two_le
    omega
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hi
    have : (1 : ZMod p) = 0 := by linear_combination hi
    exact one_ne_zero this
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun xy => (xy.1 + i * xy.2, xy.1 - i * xy.2)
      invFun := fun uv => ((uv.1 + uv.2) / 2, (uv.1 - uv.2) / (2 * i))
      left_inv := by
        rintro ⟨x, y⟩
        ext
        · simp only; field_simp; ring
        · simp only; field_simp; ring
      right_inv := by
        rintro ⟨u, v⟩
        ext
        · simp only; field_simp; ring
        · simp only; field_simp; ring }
  unfold Zm
  have hcard : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.1 ^ 2 + xy.2 ^ 2 = 0).card
      = (Finset.univ.filter fun uv : ZMod p × ZMod p => uv.1 = 0 ∨ uv.2 = 0).card := by
    refine Finset.card_equiv e ?_
    rintro ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
    rw [← mul_eq_zero]
    have : (x + i * y) * (x - i * y) = x ^ 2 + y ^ 2 := by linear_combination (-(y ^ 2)) * hi
    rw [this]
  rw [hcard]
  have hset : (Finset.univ.filter fun uv : ZMod p × ZMod p => uv.1 = 0 ∨ uv.2 = 0)
      = (({0} : Finset (ZMod p)) ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ ({0} : Finset (ZMod p))) := by
    ext ⟨u, v⟩; simp [eq_comm]
  have hinter : ((({0} : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)))
      ∩ (Finset.univ ×ˢ ({0} : Finset (ZMod p)))) = {(0, 0)} := by
    ext ⟨u, v⟩; simp [eq_comm]
  have := Finset.card_union_add_card_inter (({0} : Finset (ZMod p)) ×ˢ
    (Finset.univ : Finset (ZMod p))) (Finset.univ ×ˢ ({0} : Finset (ZMod p)))
  rw [hinter, ← hset] at this
  simp [ZMod.card] at this
  omega

theorem Zc_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    Zc (m * n) = Zc m * Zc n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [Zc_eq_Zm, Zc_eq_Zm, Zc_eq_Zm, Zm_mul h]

theorem Zc_prime {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) : Zc p = 2 * p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Zc_eq_Zm, Zm_prime h4]

theorem Zc_one : Zc 1 = 1 := by decide

theorem Zc_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) :
    (Zc (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, (2 * (p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [Zc_one]
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ q % 4 = 1 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Zc_mul hp.1.ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).1.ne_zero)
        (Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp.1 (hS' q hq).1).mpr (fun h => hpS (h ▸ hq))),
      Nat.cast_mul, ih hS', Zc_prime hp.1 hp.2]
    congr 1
    have := hp.1.two_le
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

/-- The number of residue classes `(r, s)` modulo `d` with `d ∣ r² + s²` is `∏_{p ∣ d} (2p - 1)`,
for `d` a squarefree product of primes `≡ 1 (mod 4)`. -/
def LocalNormCount : Prop :=
  ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) →
    (((Finset.range d ×ˢ Finset.range d).filter
        fun rs : ℕ × ℕ => d ∣ rs.1 ^ 2 + rs.2 ^ 2).card : ℝ)
      = ∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1)

/-- For a prime `p ≡ 1 (4)`, with `i² = -1` in `ℤ/p`: `x² + y² = (x + iy)(x - iy)`, so there are
`2p - 1` solutions; then the Chinese remainder theorem. -/
theorem localNormCount : LocalNormCount := by
  intro d hsq hsplit
  have h := Zc_prod d.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      hsplit p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h
  exact h

/-- Lattice points with `d ∣ N(y)`: for `d` a squarefree product of split primes,
`#{0 < N(y) ≤ Y : d ∣ N(y)} = π Y g(d) + O(√Y d + d²)`, `g(d) = ∏_{p ∣ d} (2/p - 1/p²)`. -/
def NormDivisorCount : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) →
    |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
      ≤ C * (Real.sqrt Y * d + (d : ℝ) ^ 2)

/-- `NormDivisorCount` from the count of the residue classes, by `class_count`. -/
theorem normDivisorCount_of (h : LocalNormCount) : NormDivisorCount := by
  refine ⟨2 * Real.pi + 1, fun Y hY d hsq hsplit => ?_⟩
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Z := (Finset.range d ×ˢ Finset.range d).filter
    fun rs : ℕ × ℕ => d ∣ rs.1 ^ 2 + rs.2 ^ 2 with hZ
  set F := (ballFin Y).filter fun y => d ∣ natNorm y with hF
  have hball : ∀ y ∈ ballFin Y, y ∈ gaussLattice := fun y hy =>
    ((Set.Finite.mem_toFinset _).mp hy).1
  have hmaps : ∀ y ∈ F, cls d y ∈ Z := by
    intro y hy
    obtain ⟨hyB, hdvd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨cls_mem hd y, (dvd_natNorm_iff hd (hball y hyB)).mp hdvd⟩
  have hcard : F.card = ∑ c ∈ Z, ((ballFin Y).filter fun y => cls d y = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1
    rw [hF, Finset.filter_filter]
    refine Finset.filter_congr fun y hy => ?_
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [dvd_natNorm_iff hd (hball y hy), h]
      exact (Finset.mem_filter.mp hc).2
  have hY0 : 0 ≤ Y := by linarith
  set e := Real.pi * (2 * (Real.sqrt Y / d) + 1) + 1 with he
  have hclass : ∀ c ∈ Z,
      |(((ballFin Y).filter fun y => cls d y = c).card : ℝ) - Real.pi * Y / (d : ℝ) ^ 2| ≤ e := by
    intro c hc
    obtain ⟨hc1, -⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc1
    exact class_count hd hY0 c.1 c.2 hc1.1 hc1.2
  have hsumabs : |(F.card : ℝ) - Z.card * (Real.pi * Y / (d : ℝ) ^ 2)| ≤ Z.card * e := by
    have e1 : (Z.card : ℝ) * (Real.pi * Y / (d : ℝ) ^ 2)
        = ∑ _c ∈ Z, Real.pi * Y / (d : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : (Z.card : ℝ) * e = ∑ _c ∈ Z, e := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, e1, e2]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hclass)
  have hZcard : (Z.card : ℝ) = ∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1) := h d hsq hsplit
  have hZle : (Z.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have := Finset.card_filter_le (Finset.range d ×ˢ Finset.range d)
      (fun rs : ℕ × ℕ => d ∣ rs.1 ^ 2 + rs.2 ^ 2)
    rw [Finset.card_product, Finset.card_range] at this
    have h' : (Z.card : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast this
    rw [sq]; push_cast at h'; exact h'
  have hmain : (Z.card : ℝ) * (Real.pi * Y / (d : ℝ) ^ 2)
      = Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by
    have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      have := Nat.prod_primeFactors_of_squarefree hsq
      calc (d : ℝ) = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by rw [this]
        _ = _ := Nat.cast_prod _ _
    have hg : ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)
        = (∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1)) / (d : ℝ) ^ 2 := by
      rw [hdprod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
    rw [hg, hZcard]; ring
  rw [← hmain]
  refine hsumabs.trans ?_
  have hsY := Real.sqrt_nonneg Y
  have he0 : 0 ≤ e := by positivity
  have hpi := Real.pi_pos
  calc (Z.card : ℝ) * e ≤ (d : ℝ) ^ 2 * e := mul_le_mul_of_nonneg_right hZle he0
    _ = 2 * Real.pi * (Real.sqrt Y * d) + (Real.pi + 1) * (d : ℝ) ^ 2 := by
        rw [he]; field_simp; ring
    _ ≤ (2 * Real.pi + 1) * (Real.sqrt Y * d + (d : ℝ) ^ 2) := by
        have h1 : 0 ≤ Real.sqrt Y * d := mul_nonneg hsY (by linarith)
        have h2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
        nlinarith

/-! ## Part (i) from the fundamental lemma

`sieveUpperBound_of`: part (i) of Lemma R follows from the fundamental lemma, Mertens' product
formula (for the dimension condition and the lower bound for `V_𝒬`) and the count
`NormDivisorCount` of the Gaussian integers in a disc with `d ∣ N(y)`. The paper counts through
the ideals `α ∈ A(d)`; here the same count is taken through the residue classes modulo `d`,
which avoids the Gaussian primes `ϖ_p` (the main term `π Y g(d)` is the same). -/

/-- Mertens' product formula in the form of the dimension condition for the primes (dimension
`1`): `∏_{w ≤ p < z} (1 - 1/p)⁻¹ ≤ (log z/log w)(1 + K/log w)` for `2 ≤ w < z`
(the shape of Iwaniec–Kowalski (6.35), (6.47) with `κ = 1` for `g(p) = 1/p`; it follows from Mertens' third theorem
`∏_{p < x} (1 - 1/p)⁻¹ = e^γ log x (1 + O(1/log x))`). -/
def MertensProduct : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ w z : ℝ, 2 ≤ w → w < z →
    ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.log z / Real.log w * (1 + K / Real.log w)

/-- `g(p) = 2/p - 1/p²` on `𝒬`, `0` elsewhere. -/
def gQ (Q : Finset ℕ) (p : ℕ) : ℝ := if p ∈ Q then 2 / (p : ℝ) - 1 / (p : ℝ) ^ 2 else 0

theorem one_sub_gQ_mem {Q : Finset ℕ} {p : ℕ} (hp : p ∈ Q) :
    1 - gQ Q p = (1 - 1 / (p : ℝ)) ^ 2 := by
  have : gQ Q p = 2 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by unfold gQ; split_ifs; rfl
  rw [this]; ring

theorem one_sub_gQ_not_mem {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) : 1 - gQ Q p = 1 := by
  simp [gQ, hp]

theorem one_sub_inv_prime {p : ℕ} (hp : 2 ≤ p) :
    1 / 2 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h3 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : 0 < 1 / (p : ℝ) := by positivity
  constructor <;> linarith

theorem gQ_bounds (Q : Finset ℕ) (p : ℕ) (hp : p.Prime) : 0 ≤ gQ Q p ∧ gQ Q p < 1 := by
  by_cases h : p ∈ Q
  · have h1 := one_sub_gQ_mem h
    obtain ⟨h2, h3⟩ := one_sub_inv_prime hp.two_le
    constructor <;> nlinarith
  · simp [gQ, h]

theorem prod_gQ {Q S : Finset ℕ} (hsub : Q ⊆ S) : ∏ p ∈ S, (1 - gQ Q p) = VQ Q := by
  rw [← Finset.prod_subset hsub (fun p _ hp => one_sub_gQ_not_mem hp)]
  exact Finset.prod_congr rfl fun p hp => one_sub_gQ_mem hp

theorem Q_sub_primesIn {Q : Finset ℕ} {w z : ℝ} (hw : w ≤ 2)
    (hQ : ∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) : Q ⊆ primesIn w z := by
  intro p hp
  obtain ⟨hs, hz⟩ := hQ p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hs.1.two_le
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs.1, by linarith, hz⟩
  have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hz
  omega

/-- The dimension condition with `κ = 2` for `g = gQ Q`, from Mertens' product formula. -/
theorem dim_cond {K : ℝ}
    (hM : ∀ w z : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.log z / Real.log w * (1 + K / Real.log w))
    (Q : Finset ℕ) (w z : ℝ) (hw : 2 ≤ w) (hwz : w < z) :
    ∏ p ∈ primesIn w z, (1 - gQ Q p)⁻¹
      ≤ (Real.log z / Real.log w) ^ (2 : ℝ)
        * (1 + (2 * K + K ^ 2 / Real.log 2) / Real.log w) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hlw0 : 0 < Real.log w := by linarith
  have h1 : ∏ p ∈ primesIn w z, (1 - gQ Q p)⁻¹
      ≤ ∏ p ∈ primesIn w z, ((1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hpp := (Finset.mem_filter.mp hp).2.1
      exact inv_nonneg.mpr (by have := (gQ_bounds Q p hpp).2; linarith)
    · have hpp := (Finset.mem_filter.mp hp).2.1
      obtain ⟨h2, h3⟩ := one_sub_inv_prime hpp.two_le
      by_cases h : p ∈ Q
      · rw [one_sub_gQ_mem h, inv_pow]
      · rw [one_sub_gQ_not_mem h, inv_one]
        have : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := (one_le_inv₀ (by linarith)).mpr h3
        nlinarith
  rw [Finset.prod_pow] at h1
  have h0 : 0 ≤ ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      have hpp := (Finset.mem_filter.mp hp).2.1
      obtain ⟨h2, h3⟩ := one_sub_inv_prime hpp.two_le
      exact inv_nonneg.mpr (by linarith)
  have h2 := pow_le_pow_left₀ h0 (hM w z hw hwz) 2
  refine (h1.trans h2).trans ?_
  rw [Real.rpow_two, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h3 : K ^ 2 / Real.log w ≤ K ^ 2 / Real.log 2 :=
    div_le_div_of_nonneg_left (sq_nonneg K) hl2 hlw
  have h4 : (1 + K / Real.log w) ^ 2 = 1 + (2 * K + K ^ 2 / Real.log w) / Real.log w := by
    field_simp; ring
  rw [h4]
  have := div_le_div_of_nonneg_right
    (show 2 * K + K ^ 2 / Real.log w ≤ 2 * K + K ^ 2 / Real.log 2 by linarith) hlw0.le
  linarith

/-- `V_𝒬 ≥ c/(log D)²` for `z ≤ D`, from Mertens' product formula. -/
theorem VQ_lower {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ w z : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.log z / Real.log w * (1 + K / Real.log w))
    {Q : Finset ℕ} {z D : ℝ} (hQ : ∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) (hzD : z ≤ D)
    (hD : 2 < D) :
    (Real.log 2 / (1 + K / Real.log 2)) ^ 2 / (Real.log D) ^ 2 ≤ VQ Q := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlD : Real.log 2 < Real.log D := Real.log_lt_log (by norm_num) hD
  have hsub : Q ⊆ primesIn 2 D :=
    Q_sub_primesIn le_rfl (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.trans_le hzD⟩)
  have hfac : ∀ p ∈ primesIn 2 D, 1 / 2 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp =>
    one_sub_inv_prime (Finset.mem_filter.mp hp).2.1.two_le
  have h1 : ∏ p ∈ primesIn 2 D, (1 - 1 / (p : ℝ)) ^ 2 ≤ VQ Q := by
    unfold VQ
    rw [← Finset.prod_sdiff hsub]
    have hQnn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hle : ∏ p ∈ primesIn 2 D \ Q, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun p hp => by
        obtain ⟨h2, h3⟩ := hfac p (Finset.mem_sdiff.mp hp).1
        nlinarith)
    nlinarith
  have hpos : 0 < ∏ p ∈ primesIn 2 D, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
    have := (hfac p hp).1; linarith
  have h2 := hM 2 D le_rfl hD
  rw [Finset.prod_inv_distrib] at h2
  set B := Real.log D / Real.log 2 * (1 + K / Real.log 2) with hB
  have hBpos : 0 < B :=
    mul_pos (div_pos (by linarith) hl2) (add_pos_of_pos_of_nonneg one_pos (div_nonneg hK hl2.le))
  have h3 : B⁻¹ ≤ ∏ p ∈ primesIn 2 D, (1 - 1 / (p : ℝ)) := by
    rw [inv_le_comm₀ hBpos hpos]; exact h2
  have h4 : (Real.log 2 / (1 + K / Real.log 2)) / Real.log D = B⁻¹ := by
    have : 0 < 1 + K / Real.log 2 := add_pos_of_pos_of_nonneg one_pos (div_nonneg hK hl2.le)
    have hlD0 : 0 < Real.log D := by linarith
    rw [hB]; field_simp
  rw [Finset.prod_pow] at h1
  refine le_trans ?_ h1
  rw [← div_pow, h4]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hBpos.le) h3 2

/-- `∑_{0 < N(y) ≤ Y} ρ_𝒬(y) ≤ ∑_{d ∣ P_𝒬} λ_d^+ #{0 < N(y) ≤ Y : d ∣ N(y)}`. -/
theorem sum_rho_le (lamP lamM : ℕ → ℝ) (h1 : lamP 1 = 1 ∧ lamM 1 = 1) (Q : Finset ℕ)
    (hs : ∀ n : ℕ, 1 < n → n ∣ ∏ p ∈ Q, p →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hQ : ∀ p ∈ Q, p.Prime) (Y : ℝ) :
    ∑ᶠ y ∈ gaussBall Y, rho Q y
      ≤ ∑ d ∈ (∏ p ∈ Q, p).divisors,
          lamP d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ) := by
  have hP : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).pos
  rw [finsum_mem_eq_finite_toFinset_sum _ (gaussBall_fin Y)]
  have step : ∀ y ∈ (gaussBall_fin Y).toFinset, rho Q y ≤
      ∑ d ∈ (∏ p ∈ Q, p).divisors, if d ∣ natNorm y then lamP d else 0 := by
    intro y hy
    obtain ⟨hyL, hy0, -⟩ := (Set.Finite.mem_toFinset _).mp hy
    have hpos : 0 < natNorm y := by
      have : (0 : ℝ) < natNorm y := by rw [natNorm_eq hyL]; exact hy0
      exact_mod_cast this
    refine (rho_sandwich lamP lamM h1 Q hs hQ y hpos).2.trans (le_of_eq ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hP.ne'⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, fun h => hP.ne' h.2⟩
  refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- `∑_{d ∣ P(z)} λ_d g(d) = ∑_{d ∣ P_𝒬} λ_d g(d)`, because `g` vanishes at the primes outside
`𝒬`. -/
theorem sum_gQ (lam : ℕ → ℝ) {Q : Finset ℕ} {z : ℝ} (hQ : ∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) :
    ∑ d ∈ (primorialBelow z).divisors, lam d * gMul (gQ Q) d
      = ∑ d ∈ (∏ p ∈ Q, p).divisors, lam d * gMul (gQ Q) d := by
  have hprime : ∀ p ∈ primesIn 0 z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPz : primorialBelow z ≠ 0 := (Finset.prod_pos fun p hp => (hprime p hp).pos).ne'
  have hsq : Squarefree (primorialBelow z) := by
    have := Nat.squarefree_prod_primeFactors (primorialBelow z)
    rwa [show (primorialBelow z).primeFactors = primesIn 0 z from
      Nat.primeFactors_prod hprime] at this
  have hdvd : (∏ p ∈ Q, p) ∣ primorialBelow z :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Q_sub_primesIn (by norm_num) hQ)
  symm
  refine Finset.sum_subset (Nat.divisors_subset_of_dvd hPz hdvd) fun d hd hd' => ?_
  have hd1 := (Nat.mem_divisors.mp hd).1
  have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hd1 hsq
  have : ∃ p ∈ d.primeFactors, p ∉ Q := by
    by_contra hcon
    push Not at hcon
    apply hd'
    rw [Nat.mem_divisors]
    refine ⟨?_, (Finset.prod_pos fun p hp => (hQ p hp).1.1.pos).ne'⟩
    rw [← Nat.prod_primeFactors_of_squarefree hdsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hcon
  obtain ⟨p, hp, hpQ⟩ := this
  have : gMul (gQ Q) d = 0 := Finset.prod_eq_zero hp (by simp [gQ, hpQ])
  rw [this, mul_zero]

set_option maxHeartbeats 1000000 in
/-- **Part (i) of Lemma R** from the fundamental lemma of the sieve, Mertens' product formula
and the count of the lattice points with `d ∣ N(y)`. The paper's argument: `ρ_𝒬 ≤ ϑ^+`,
`∑ ϑ^+ = π Y V^+ + O(Δ² √Y + Δ³)` (the paper has `O(Δ √Y)`; any power saving suffices),
`V^+ = (1 + O(e^{-s})) V_𝒬`, `V_𝒬 ≫ (log Y)^{-2}`, `s ≥ 1/(20γ)`. -/
theorem sieveUpperBound_of (hF : FundamentalLemma) (hM : MertensProduct)
    (hN : NormDivisorCount) : SieveUpperBound := by
  obtain ⟨CF, hF⟩ := hF 2 (by norm_num)
  obtain ⟨K, hK, hM⟩ := hM
  obtain ⟨CN0, hN⟩ := hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CN := |CN0| + 1 with hCN
  have hCNpos : 0 < CN := by have := abs_nonneg CN0; linarith
  have hCN0 : CN0 ≤ CN := by have := le_abs_self CN0; linarith
  set K' := 2 * K + K ^ 2 / Real.log 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set M := (1 + K' / Real.log 2) ^ 10 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set c := (Real.log 2 / (1 + K / Real.log 2)) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨|CF| * M + 1, fun γ hγ hγ' => ?_⟩
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  refine ⟨max ((3 : ℝ) ^ 10) ((4 * CN / (δ * c)) ^ 10), fun Y hY z hz hzY Q hQ => ?_⟩
  have hY3 : (3 : ℝ) ^ 10 ≤ Y := (le_max_left _ _).trans hY
  have hYb : (4 * CN / (δ * c)) ^ 10 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := by linarith [show (1 : ℝ) ≤ 3 ^ 10 by norm_num]
  have hY0 : 0 < Y := by linarith
  set D := Y ^ (1 / 10 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hD10 : D ^ 10 = Y := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD3 : 3 ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < 3 ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hDb : 4 * CN / (δ * c) ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < (4 * CN / (δ * c)) ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hsqrt : Real.sqrt Y = D ^ 5 := by
    rw [← hD10, show D ^ 10 = (D ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hzD : z ≤ D := hzY.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1.1
  obtain ⟨lamP, lamM, h1P, h1M, hbd, hsupp, hsign, hmain⟩ := hF D (by linarith)
  -- the fundamental lemma for `g`
  have hfl := (hmain (gQ Q) K' hK'0 (gQ_bounds Q)
    (fun w z' hw hwz _ => dim_cond hM Q w z' hw hwz) z hz hzD).1
  rw [sum_gQ lamP hQ, prod_gQ (Q_sub_primesIn (by norm_num) hQ)] at hfl
  have hV := VQ_nonneg Q
  have hexp : Real.exp (-(Real.log D / Real.log z)) ≤ δ := by
    rw [hδ]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log D = 1 / 10 * Real.log Y := Real.log_rpow hY0 _
    have h2 : Real.log z ≤ 2 * γ * Real.log Y := by
      rw [← Real.log_rpow hY0]; exact Real.log_le_log (by linarith) hzY
    have h3 : 1 / (20 * γ) ≤ Real.log D / Real.log z := by
      rw [le_div_iff₀ hlz0, h1]
      calc 1 / (20 * γ) * Real.log z ≤ 1 / (20 * γ) * (2 * γ * Real.log Y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 10 * Real.log Y := by field_simp; ring
    have : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    rw [this]; linarith
  have hMle : (1 + K' / Real.log z) ^ 10 ≤ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) (by
      have := div_le_div_of_nonneg_left hK'0 hl2 hlz; linarith) 10
  set Sg := ∑ d ∈ (∏ p ∈ Q, p).divisors, lamP d * gMul (gQ Q) d with hSg
  have hSgle : Sg ≤ VQ Q * (1 + |CF| * M * δ) := by
    have h1 := (abs_le.mp hfl).2
    have h2 : CF * Real.exp (-(Real.log D / Real.log z)) * (1 + K' / Real.log z) ^ 10 * VQ Q
        ≤ |CF| * δ * M * VQ Q := by
      refine mul_le_mul_of_nonneg_right ?_ hV
      refine mul_le_mul ?_ hMle (pow_nonneg (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) _)
        (mul_nonneg (abs_nonneg _) hδ0.le)
      exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
    linarith
  -- counting
  have hPQD : (∏ p ∈ Q, p) ∣ primorialBelow D :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Q_sub_primesIn (by norm_num)
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.trans_le hzD⟩))
  have hcount := sum_rho_le lamP lamM ⟨h1P, h1M⟩ Q
    (fun n hn hd => hsign n hn (hd.trans hPQD)) hQp Y
  set E := CN * (D ^ 5 * D + D ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hPF : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
  have hsqP : Squarefree (∏ p ∈ Q, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q, p)
    rwa [hPF] at this
  have hterm : ∀ d ∈ (∏ p ∈ Q, p).divisors,
      lamP d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        ≤ Real.pi * Y * (lamP d * gMul (gQ Q) d) + (if (d : ℝ) < D then E else 0) := by
    intro d hd
    by_cases hdD : (d : ℝ) < D
    · rw [if_pos hdD]
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmemQ : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q := fun p hp hpd => by
        rw [← hPF]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdvd, (Nat.mem_divisors.mp hd).2⟩
      have hcnt := hN Y hY1 d (Squarefree.squarefree_of_dvd hdvd hsqP)
        (fun p hp hpd => (hQ p (hmemQ p hp hpd)).1.2)
      have hgm : gMul (gQ Q) d = ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun p hp => by
          have := hmemQ p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          simp [gQ, this]
      rw [hgm]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hbound : |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)| ≤ E := by
        refine hcnt.trans ?_
        rw [hsqrt, hE]
        have h1 : D ^ 5 * d + (d : ℝ) ^ 2 ≤ D ^ 5 * D + D ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdD.le (show 0 ≤ D ^ 5 by positivity)
          nlinarith
        have h2 : 0 ≤ D ^ 5 * d + (d : ℝ) ^ 2 := by positivity
        exact (mul_le_mul_of_nonneg_right hCN0 h2).trans
          (mul_le_mul_of_nonneg_left h1 hCNpos.le)
      have hl := (hbd d).1
      have h3 := abs_le.mp ((abs_mul (lamP d) _).le.trans
        (mul_le_mul hl hbound (abs_nonneg _) zero_le_one))
      have := h3.2
      linarith
    · rw [if_neg hdD]
      have := (hsupp d (not_lt.mp hdD)).1
      rw [this]; simp
  have hsum : ∑ d ∈ (∏ p ∈ Q, p).divisors, (if (d : ℝ) < D then E else 0) ≤ 2 * D * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have hsub : ((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D)
        ⊆ Finset.range ⌈D⌉₊ := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌈D⌉₊ : ℕ) : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0.le
    have h3 : (((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D).card : ℝ) ≤ ⌈D⌉₊ := by
      exact_mod_cast h1
    linarith
  have htotal : ∑ᶠ y ∈ gaussBall Y, rho Q y ≤ Real.pi * Y * Sg + 2 * D * E := by
    refine hcount.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hVlow := VQ_lower hK hM hQ hzD (by linarith : (2 : ℝ) < D)
  have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlogD0 : 0 < Real.log D := Real.log_pos (by linarith)
  have hVlow' : c ≤ VQ Q * D ^ 2 := by
    have h1 : c ≤ VQ Q * (Real.log D) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hVlow; exact hVlow
    have h2 : (Real.log D) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hlogD0.le hlogD 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  have herr : 2 * D * E ≤ δ * VQ Q * Y := by
    have h1 : 4 * CN ≤ D * (δ * c) := by
      rwa [div_le_iff₀ (mul_pos hδ0 hcpos)] at hDb
    have h2 : 2 * D * E ≤ 4 * CN * D ^ 7 := by
      rw [hE]
      have h37 : D ^ 3 ≤ D ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_left h37 hCNpos.le
      have e : 2 * D * (CN * (D ^ 5 * D + D ^ 2)) = 2 * (CN * D ^ 7) + 2 * (CN * D ^ 3) := by ring
      rw [e]; linarith
    have h3 : 4 * CN * D ^ 7 ≤ δ * c * D ^ 8 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D ^ 7 by positivity)
      calc 4 * CN * D ^ 7 ≤ D * (δ * c) * D ^ 7 := this
        _ = δ * c * D ^ 8 := by ring
    have h4 : δ * c * D ^ 8 ≤ δ * (VQ Q * D ^ 2) * D ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVlow' hδ0.le) (by positivity)
    calc 2 * D * E ≤ δ * (VQ Q * D ^ 2) * D ^ 8 := h2.trans (h3.trans h4)
      _ = δ * VQ Q * D ^ 10 := by ring
      _ = δ * VQ Q * Y := by rw [hD10]
  have hpi : 1 ≤ Real.pi := by have := Real.pi_gt_three; linarith
  have h0 : 0 ≤ δ * VQ Q * Y := mul_nonneg (mul_nonneg hδ0.le hV) hY0.le
  calc ∑ᶠ y ∈ gaussBall Y, rho Q y ≤ Real.pi * Y * Sg + 2 * D * E := htotal
    _ ≤ Real.pi * Y * (VQ Q * (1 + |CF| * M * δ)) + δ * VQ Q * Y :=
        add_le_add (mul_le_mul_of_nonneg_left hSgle (mul_nonneg Real.pi_pos.le hY0.le)) herr
    _ ≤ Real.pi * (1 + (|CF| * M + 1) * δ) * VQ Q * Y := by
        have : δ * VQ Q * Y ≤ Real.pi * (δ * VQ Q * Y) := by nlinarith
        linarith

/-! ## The remainder of the sieve, and the case of large denominators -/

/-- `ϑ(y) = ∑_{d ∣ gcd(N(y), P_𝒬)} λ_d`. -/
def theta (lam : ℕ → ℝ) (Q : Finset ℕ) (y : ℂ) : ℝ :=
  ∑ d ∈ (∏ p ∈ Q, p).divisors, if d ∣ natNorm y then lam d else 0

theorem theta_sandwich (lamP lamM : ℕ → ℝ) (h1 : lamP 1 = 1 ∧ lamM 1 = 1) (Q : Finset ℕ)
    (hs : ∀ n : ℕ, 1 < n → n ∣ ∏ p ∈ Q, p →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hQ : ∀ p ∈ Q, p.Prime) {Y : ℝ} {y : ℂ} (hy : y ∈ ballFin Y) :
    theta lamM Q y ≤ rho Q y ∧ rho Q y ≤ theta lamP Q y := by
  have hP : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).pos
  obtain ⟨hyL, hy0, -⟩ := (Set.Finite.mem_toFinset _).mp hy
  have hpos : 0 < natNorm y := by
    have : (0 : ℝ) < natNorm y := by rw [natNorm_eq hyL]; exact hy0
    exact_mod_cast this
  have key : ∀ lam : ℕ → ℝ,
      theta lam Q y = ∑ d ∈ (Nat.gcd (natNorm y) (∏ p ∈ Q, p)).divisors, lam d := by
    intro lam
    unfold theta
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, fun h => hP.ne' h.2⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hP.ne'⟩, h1⟩
  rw [key, key]
  exact rho_sandwich lamP lamM h1 Q hs hQ y hpos

theorem sum_theta (lam : ℕ → ℝ) (Q : Finset ℕ) (Y : ℝ) :
    ∑ y ∈ ballFin Y, theta lam Q y = ∑ d ∈ (∏ p ∈ Q, p).divisors,
      lam d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ) := by
  unfold theta
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sum_theta_e (lam : ℕ → ℝ) (Q : Finset ℕ) (Y : ℝ) (φ : ℂ) :
    ∑ y ∈ ballFin Y, (theta lam Q y : ℂ) * e (ip φ y)
      = ∑ d ∈ (∏ p ∈ Q, p).divisors, (lam d : ℂ) *
          ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y) := by
  unfold theta
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- `∑_{d ∣ P_𝒬} λ_d #{0 < N(y) ≤ Y : d ∣ N(y)} = π Y ∑_d λ_d g(d) + O(Δ⁷)`, `Y = Δ^{10}`, for
weights `|λ_d| ≤ 1` supported on `d < Δ`. -/
theorem weighted_count {CN : ℝ} (hCN : 0 ≤ CN)
    (hN : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2))
    {Y D : ℝ} (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hD10 : D ^ 10 = Y) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, IsSplit p) (lam : ℕ → ℝ) (hbd : ∀ d, |lam d| ≤ 1)
    (hsupp : ∀ d : ℕ, D ≤ d → lam d = 0) :
    |∑ d ∈ (∏ p ∈ Q, p).divisors,
          lam d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        - Real.pi * Y * ∑ d ∈ (∏ p ∈ Q, p).divisors, lam d * gMul (gQ Q) d|
      ≤ 4 * CN * D ^ 7 := by
  have hD0 : 0 < D := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hsqrt : Real.sqrt Y = D ^ 5 := by
    rw [← hD10, show D ^ 10 = (D ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set E := CN * (D ^ 5 * D + D ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hPF : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
  have hsqP : Squarefree (∏ p ∈ Q, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q, p)
    rwa [hPF] at this
  have hterm : ∀ d ∈ (∏ p ∈ Q, p).divisors,
      |lam d * (((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        - Real.pi * Y * (lam d * gMul (gQ Q) d)| ≤ (if (d : ℝ) < D then E else 0) := by
    intro d hd
    by_cases hdD : (d : ℝ) < D
    · rw [if_pos hdD]
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmemQ : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q := fun p hp hpd => by
        rw [← hPF]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdvd, (Nat.mem_divisors.mp hd).2⟩
      have hcnt := hN Y hY1 d (Squarefree.squarefree_of_dvd hdvd hsqP)
        (fun p hp hpd => (hQ p (hmemQ p hp hpd)).2)
      have hgm : gMul (gQ Q) d = ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun p hp => by
          have := hmemQ p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          simp [gQ, this]
      rw [hgm]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hbound : |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)| ≤ E := by
        refine hcnt.trans ?_
        rw [hsqrt, hE]
        have h1 : D ^ 5 * d + (d : ℝ) ^ 2 ≤ D ^ 5 * D + D ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdD.le (show 0 ≤ D ^ 5 by positivity)
          nlinarith
        exact mul_le_mul_of_nonneg_left h1 hCN
      have h3 := (abs_mul (lam d) _).le.trans
        (mul_le_mul (hbd d) hbound (abs_nonneg _) zero_le_one)
      rw [one_mul] at h3
      refine le_trans (le_of_eq ?_) h3
      congr 1; ring
    · rw [if_neg hdD, hsupp d (not_lt.mp hdD)]; simp
  have hsum : ∑ d ∈ (∏ p ∈ Q, p).divisors, (if (d : ℝ) < D then E else 0) ≤ 2 * D * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have hsub : ((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D)
        ⊆ Finset.range ⌈D⌉₊ := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌈D⌉₊ : ℕ) : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0.le
    have h3 : (((∏ p ∈ Q, p).divisors.filter fun d : ℕ => (d : ℝ) < D).card : ℝ) ≤ ⌈D⌉₊ := by
      exact_mod_cast h1
    linarith
  have h2 : 2 * D * E ≤ 4 * CN * D ^ 7 := by
    rw [hE]
    have h37 : D ^ 3 ≤ D ^ 7 := pow_le_pow_right₀ hD1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h37 hCN
    have e : 2 * D * (CN * (D ^ 5 * D + D ^ 2)) = 2 * (CN * D ^ 7) + 2 * (CN * D ^ 3) := by ring
    rw [e]; linarith
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans (hsum.trans h2)

set_option maxHeartbeats 1000000 in
/-- **The sieve weights and their remainder** (`ds:eq:Vpm`, `ds:eq:thetasum`): for `Y ≥ Y₀(γ)`
the weights `λ^±` of the fundamental lemma of level `Δ = Y^{1/10}` satisfy
`ϑ^- ≤ ρ_𝒬 ≤ ϑ^+` on the disc and `∑_{0 < N(y) ≤ Y} (ϑ^+ - ϑ^-)(y) ≤ C e^{-1/(20γ)} V_𝒬 Y`. -/
theorem sieve_remainder (hF : FundamentalLemma) (hM : MertensProduct) (hN : NormDivisorCount) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 20 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∃ lamP lamM : ℕ → ℝ,
        (∀ d, |lamP d| ≤ 1) ∧ (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lamP d = 0) ∧
        (∀ y ∈ ballFin Y, theta lamM Q y ≤ rho Q y ∧ rho Q y ≤ theta lamP Q y) ∧
        ∑ y ∈ ballFin Y, (theta lamP Q y - theta lamM Q y)
          ≤ C * Real.exp (-1 / (20 * γ)) * VQ Q * Y := by
  obtain ⟨CF, hF⟩ := hF 2 (by norm_num)
  obtain ⟨K, hK, hM⟩ := hM
  obtain ⟨CN0, hN⟩ := hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CN := |CN0| + 1 with hCN
  have hCNpos : 0 < CN := by have := abs_nonneg CN0; linarith
  have hCN0 : CN0 ≤ CN := by have := le_abs_self CN0; linarith
  have hN' : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2) := fun Y hY d hd hp =>
    (hN Y hY d hd hp).trans (mul_le_mul_of_nonneg_right hCN0
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  set K' := 2 * K + K ^ 2 / Real.log 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set M := (1 + K' / Real.log 2) ^ 10 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set c := (Real.log 2 / (1 + K / Real.log 2)) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hpi := Real.pi_pos
  refine ⟨2 * Real.pi * |CF| * M + 2, by positivity, fun γ hγ hγ' => ?_⟩
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  refine ⟨max ((3 : ℝ) ^ 10) ((4 * CN / (δ * c)) ^ 10), fun Y hY z hz hzY Q hQ => ?_⟩
  have hY3 : (3 : ℝ) ^ 10 ≤ Y := (le_max_left _ _).trans hY
  have hYb : (4 * CN / (δ * c)) ^ 10 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := by linarith [show (1 : ℝ) ≤ 3 ^ 10 by norm_num]
  have hY0 : 0 < Y := by linarith
  set D := Y ^ (1 / 10 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hD10 : D ^ 10 = Y := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD3 : 3 ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < 3 ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hDb : 4 * CN / (δ * c) ≤ D := by
    by_contra h
    push Not at h
    have : D ^ 10 < (4 * CN / (δ * c)) ^ 10 := pow_lt_pow_left₀ h hD0.le (by norm_num)
    linarith
  have hzD : z ≤ D := hzY.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1.1
  have hQs : ∀ p ∈ Q, IsSplit p := fun p hp => (hQ p hp).1
  obtain ⟨lamP, lamM, h1P, h1M, hbd, hsupp, hsign, hmain⟩ := hF D (by linarith)
  have hfl := hmain (gQ Q) K' hK'0 (gQ_bounds Q)
    (fun w z' hw hwz _ => dim_cond hM Q w z' hw hwz) z hz hzD
  rw [sum_gQ lamP hQ, sum_gQ lamM hQ, prod_gQ (Q_sub_primesIn (by norm_num) hQ)] at hfl
  have hV := VQ_nonneg Q
  have hexp : Real.exp (-(Real.log D / Real.log z)) ≤ δ := by
    rw [hδ]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log D = 1 / 10 * Real.log Y := Real.log_rpow hY0 _
    have h2 : Real.log z ≤ 2 * γ * Real.log Y := by
      rw [← Real.log_rpow hY0]; exact Real.log_le_log (by linarith) hzY
    have h3 : 1 / (20 * γ) ≤ Real.log D / Real.log z := by
      rw [le_div_iff₀ hlz0, h1]
      calc 1 / (20 * γ) * Real.log z ≤ 1 / (20 * γ) * (2 * γ * Real.log Y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 10 * Real.log Y := by field_simp; ring
    have : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    rw [this]; linarith
  have hMle : (1 + K' / Real.log z) ^ 10 ≤ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) (by
      have := div_le_div_of_nonneg_left hK'0 hl2 hlz; linarith) 10
  have hbnd : CF * Real.exp (-(Real.log D / Real.log z)) * (1 + K' / Real.log z) ^ 10 * VQ Q
      ≤ |CF| * δ * M * VQ Q := by
    refine mul_le_mul_of_nonneg_right ?_ hV
    refine mul_le_mul ?_ hMle (pow_nonneg (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) _)
      (mul_nonneg (abs_nonneg _) hδ0.le)
    exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
  set SgP := ∑ d ∈ (∏ p ∈ Q, p).divisors, lamP d * gMul (gQ Q) d with hSgP
  set SgM := ∑ d ∈ (∏ p ∈ Q, p).divisors, lamM d * gMul (gQ Q) d with hSgM
  have hSg : SgP - SgM ≤ 2 * (|CF| * δ * M * VQ Q) := by
    have h1 := (abs_le.mp hfl.1).2
    have h2 := (abs_le.mp hfl.2).1
    linarith
  have hD1 : 1 ≤ D := by linarith
  have hcP := abs_le.mp (weighted_count hCNpos.le hN' hY1 hD1 hD10 hQs lamP
    (fun d => (hbd d).1) (fun d hd => (hsupp d hd).1))
  have hcM := abs_le.mp (weighted_count hCNpos.le hN' hY1 hD1 hD10 hQs lamM
    (fun d => (hbd d).2) (fun d hd => (hsupp d hd).2))
  have hVlow := VQ_lower hK hM hQ hzD (by linarith : (2 : ℝ) < D)
  have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlogD0 : 0 < Real.log D := Real.log_pos (by linarith)
  have hVlow' : c ≤ VQ Q * D ^ 2 := by
    have h1 : c ≤ VQ Q * (Real.log D) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hVlow; exact hVlow
    have h2 : (Real.log D) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hlogD0.le hlogD 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  have herr : 4 * CN * D ^ 7 ≤ δ * VQ Q * Y := by
    have h1 : 4 * CN ≤ D * (δ * c) := by
      rwa [div_le_iff₀ (mul_pos hδ0 hcpos)] at hDb
    have h3 : 4 * CN * D ^ 7 ≤ δ * c * D ^ 8 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D ^ 7 by positivity)
      calc 4 * CN * D ^ 7 ≤ D * (δ * c) * D ^ 7 := this
        _ = δ * c * D ^ 8 := by ring
    have h4 : δ * c * D ^ 8 ≤ δ * (VQ Q * D ^ 2) * D ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVlow' hδ0.le) (by positivity)
    calc 4 * CN * D ^ 7 ≤ δ * (VQ Q * D ^ 2) * D ^ 8 := h3.trans h4
      _ = δ * VQ Q * D ^ 10 := by ring
      _ = δ * VQ Q * Y := by rw [hD10]
  have hPQD : (∏ p ∈ Q, p) ∣ primorialBelow D :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Q_sub_primesIn (by norm_num)
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.trans_le hzD⟩))
  refine ⟨lamP, lamM, fun d => (hbd d).1, fun d hd => (hsupp d hd).1,
    fun y hy => theta_sandwich lamP lamM ⟨h1P, h1M⟩ Q
      (fun n hn hd => hsign n hn (hd.trans hPQD)) hQp hy, ?_⟩
  rw [Finset.sum_sub_distrib, sum_theta, sum_theta]
  have hfin : Real.pi * Y * (SgP - SgM) ≤ Real.pi * Y * (2 * (|CF| * δ * M * VQ Q)) :=
    mul_le_mul_of_nonneg_left hSg (mul_nonneg hpi.le hY0.le)
  have h1 := hcP.2
  have h2 := hcM.1
  nlinarith

/-- Mertens' theorem for the split primes, in product form:
`∏_{p < z, p ≡ 1 (4)} (1 - 1/p)² ≥ c/log z` for `z ≥ 2` (the paper: "by Mertens' theorem
`V_𝒬 ≥ ∏_{p < z, p ≡ 1 (4)} (1 - 1/p)² ≫ 1/log z`"). It follows from the upper bound
`∑_{p ≤ x, p ≡ 1 (4)} 1/p ≤ ½ log log x + C` (`HRProof.MertensOneModFour`), see
`mertensSplitProduct_of` below. -/
def MertensSplitProduct : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 2 ≤ z →
    c / Real.log z ≤ ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ)) ^ 2

theorem log_one_sub_ge {t : ℝ} (h1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  rw [← sub_nonneg]
  have : 1 - (1 - t)⁻¹ - (-t - 2 * t ^ 2) = t ^ 2 * (1 - 2 * t) / (1 - t) := by
    field_simp; ring
  rw [this]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hpos.le

/-- `MertensSplitProduct` from Mertens' theorem for the primes `≡ 1 (mod 4)` (upper bound),
the classical hypothesis `HRProof.MertensOneModFour` of `ReductionProofs.lean`. -/
theorem mertensSplitProduct_of (h : HRProof.MertensOneModFour) : MertensSplitProduct := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Real.exp (-2 * C - 4), Real.exp_pos _, fun z hz => ?_⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hmem : ∀ p ∈ splitBelow z, IsSplit p ∧ (p : ℝ) < z := fun p hp =>
    (Finset.mem_filter.mp hp).2
  have hfac : ∀ p ∈ splitBelow z,
      Real.exp (-2 * (1 / (p : ℝ)) - 4 * ((p : ℝ) ^ 2)⁻¹) ≤ (1 - 1 / (p : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨h2, h3⟩ := one_sub_inv_prime (hmem p hp).1.1.two_le
    have ht0 : 0 ≤ 1 / (p : ℝ) := by positivity
    have hlog := log_one_sub_ge (t := 1 / (p : ℝ)) (by linarith)
    have hpos : 0 < (1 - 1 / (p : ℝ)) ^ 2 := by positivity
    rw [← Real.exp_log hpos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have e1 : ((p : ℝ) ^ 2)⁻¹ = (1 / (p : ℝ)) ^ 2 := by rw [one_div, inv_pow]
    rw [e1]
    push_cast
    linarith
  have hprod := Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) hfac
  rw [← Real.exp_sum] at hprod
  refine le_trans ?_ hprod
  have h1 : ∑ p ∈ splitBelow z, 1 / (p : ℝ) ≤ 1 / 2 * Real.log (Real.log z) + C := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (hC z hz)
    intro p hp
    obtain ⟨hs, hpz⟩ := hmem p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hpz.le⟩, hs.1, hs.2⟩
  have h2 : ∑ p ∈ splitBelow z, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hsub : splitBelow z ⊆ Finset.Ioc 1 (⌈z⌉₊ + 1) := by
      intro p hp
      have h5 := (hmem p hp).1.1.two_le
      have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
    have := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := ⌈z⌉₊ + 1) one_ne_zero (by omega)
    have hinv : (0 : ℝ) ≤ ((⌈z⌉₊ + 1 : ℕ) : ℝ)⁻¹ := by positivity
    simp only [Nat.cast_one, inv_one] at this
    linarith
  have hsum : -2 * C - 4 - Real.log (Real.log z)
      ≤ ∑ p ∈ splitBelow z, (-2 * (1 / (p : ℝ)) - 4 * ((p : ℝ) ^ 2)⁻¹) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  calc Real.exp (-2 * C - 4) / Real.log z
      = Real.exp (-2 * C - 4 - Real.log (Real.log z)) := by
        conv_rhs => rw [Real.exp_sub, Real.exp_log hlz]
    _ ≤ _ := Real.exp_le_exp.mpr hsum

/-- **Sums of type I** (`ds:eq:typeI` with `N(q) > (log Y)³`): for coefficients `|λ_d| ≤ 1`
supported on `d < Δ = Y^{1/10}`, a set `𝒬` of split primes, and `φ = a/q + β` as in
`ds:eq:dirichlet` with `N(q) > (log Y)³`,
`|∑_{d ∣ P_𝒬} λ_d ∑_{0 < N(y) ≤ Y, d ∣ N(y)} e(⟨φ, y⟩)| ≤ C Y/(log Y)²`.
In the paper the inner sum is `∑_{α ∈ A(d)} ε_α T_α(φ)` and the left side is at most
`∑_{N(α) < Δ²} |T_α(φ)| ≪ Y log Y/N(q) + Y^{3/4}`. No sieve enters. Not proved here. -/
def TypeIBound : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam : ℕ → ℝ, (∀ d, |lam d| ≤ 1) →
    (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lam d = 0) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∀ φ a q : ℂ, Approx Y φ a q →
      Real.log Y ^ 3 < N q →
      ‖∑ d ∈ (∏ p ∈ Q, p).divisors, (lam d : ℂ) *
          ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y)‖
        ≤ C * (Y / Real.log Y ^ 2)

set_option maxHeartbeats 1000000 in
/-- **The case of large denominators** (`ds:eq:rhoT`, `ds:eq:caseI`) from the fundamental
lemma, Mertens' theorem and the bound for the sums of type I. -/
theorem largeDenominatorBound_of (hF : FundamentalLemma) (hM : MertensProduct)
    (hMs : MertensSplitProduct) (hT : TypeIBound) : LargeDenominatorBound := by
  obtain ⟨CR, hCR0, hR⟩ := sieve_remainder hF hM (normDivisorCount_of localNormCount)
  obtain ⟨c, hc, hMs⟩ := hMs
  obtain ⟨CT, YT, hT⟩ := hT
  refine ⟨CR + |CT|, fun γ hγ hγ' => ?_⟩
  obtain ⟨YR, hR⟩ := hR γ hγ hγ'
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  refine ⟨max (max YR YT) (max 3 (Real.exp (1 / (c * δ)))),
    fun Y hY z hz hzY Q hQ φ a q hap hbig => ?_⟩
  have hYR : YR ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hYT : YT ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hY3 : 3 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hYe : Real.exp (1 / (c * δ)) ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY0 : 0 < Y := by linarith
  have hlogY : 1 / (c * δ) ≤ Real.log Y := by
    rw [← Real.log_exp (1 / (c * δ))]; exact Real.log_le_log (Real.exp_pos _) hYe
  have hlogY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  obtain ⟨lamP, lamM, hbd, hsupp, hsand, hrem⟩ := hR Y hYR z hz hzY Q hQ
  have hV := VQ_nonneg Q
  have hVlow : c / Real.log Y ≤ VQ Q := by
    have hsub : Q ⊆ splitBelow z := by
      intro p hp
      obtain ⟨hs, hz'⟩ := hQ p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs, hz'⟩
      have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hz'
      omega
    have h1 : ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ)) ^ 2 ≤ VQ Q := by
      unfold VQ
      rw [← Finset.prod_sdiff hsub]
      have hQnn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
      have hle : ∏ p ∈ splitBelow z \ Q, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun p hp => by
          have hs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
          obtain ⟨h2, h3⟩ := one_sub_inv_prime hs.1.two_le
          nlinarith)
      nlinarith
    have hzY' : z ≤ Y := hzY.trans (by
      calc Y ^ (2 * γ) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Y := Real.rpow_one Y)
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    have h2 : c / Real.log Y ≤ c / Real.log z :=
      div_le_div_of_nonneg_left hc.le hlz (Real.log_le_log (by linarith) hzY')
    exact h2.trans ((hMs z hz).trans h1)
  rw [finsum_mem_eq_finite_toFinset_sum _ (gaussBall_fin Y)]
  change ‖∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)‖ ≤ _
  have hsplit : ∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)
      = ∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast; ring
  have h2 : ‖∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y)‖
      ≤ CR * δ * VQ Q * Y := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun y hy => ?_) hrem)
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(hsand y hy).2])]
    linarith [(hsand y hy).1]
  have h1 : ‖∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)‖ ≤ |CT| * δ * VQ Q * Y := by
    rw [sum_theta_e]
    refine (hT Y hYT lamP hbd hsupp Q (fun p hp => (hQ p hp).1) φ a q hap hbig).trans ?_
    have hkey : Y / Real.log Y ^ 2 ≤ δ * VQ Q * Y := by
      have ha : 1 / Real.log Y ≤ δ * c := by
        rw [div_le_iff₀ hlogY0]
        have := (div_le_iff₀ (mul_pos hc hδ0)).mp hlogY
        linarith
      have hb : 1 / Real.log Y ^ 2 ≤ δ * VQ Q := by
        calc 1 / Real.log Y ^ 2 = (1 / Real.log Y) * (1 / Real.log Y) := by ring
          _ ≤ (δ * c) * (1 / Real.log Y) :=
              mul_le_mul_of_nonneg_right ha (one_div_pos.mpr hlogY0).le
          _ = δ * (c / Real.log Y) := by ring
          _ ≤ δ * VQ Q := mul_le_mul_of_nonneg_left hVlow hδ0.le
      calc Y / Real.log Y ^ 2 = (1 / Real.log Y ^ 2) * Y := by ring
        _ ≤ δ * VQ Q * Y := mul_le_mul_of_nonneg_right hb hY0.le
    calc CT * (Y / Real.log Y ^ 2) ≤ |CT| * (Y / Real.log Y ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (div_nonneg hY0.le (sq_nonneg _))
      _ ≤ |CT| * (δ * VQ Q * Y) := mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
      _ = |CT| * δ * VQ Q * Y := by ring
  rw [hsplit]
  calc ‖∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y)‖
      ≤ ‖∑ y ∈ ballFin Y, (theta lamP Q y : ℂ) * e (ip φ y)‖
        + ‖∑ y ∈ ballFin Y, ((theta lamP Q y - rho Q y : ℝ) : ℂ) * e (ip φ y)‖ := norm_sub_le _ _
    _ ≤ |CT| * δ * VQ Q * Y + CR * δ * VQ Q * Y := add_le_add h1 h2
    _ = (CR + |CT|) * δ * VQ Q * Y := by ring

/-! ## The case of small denominators: the sieve part

The primes of `𝒬` that divide `ℓ = N(q)` are not sieved (`𝒬₁`); the sieve is applied to
`𝒬' = 𝒬 ∖ 𝒬₁`. The paper treats `ρ_{𝒬₁}` through the residue classes `𝓡` modulo `ℓ`; here
`ρ_{𝒬₁}` is expanded by inclusion and exclusion over the subsets of `𝒬₁`, which gives the same
main term `V_{𝒬₁}` and an error `O(Δ⁷ ℓ³)`. -/

theorem prod_one_sub_eq (s : Finset ℕ) (x : ℕ → ℝ) :
    ∏ i ∈ s, (1 - x i) = ∑ t ∈ s.powerset, (-1) ^ t.card * ∏ i ∈ t, x i := by
  rw [Finset.prod_sub]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp

theorem prod_ite_dvd (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) (n : ℕ) :
    ∏ p ∈ t, (if p ∣ n then (1 : ℝ) else 0) = if (∏ p ∈ t, p) ∣ n then 1 else 0 := by
  by_cases h : ∀ p ∈ t, p ∣ n
  · rw [if_pos (Finset.prod_primes_dvd n (fun p hp => (ht p hp).prime) h)]
    exact Finset.prod_eq_one fun p hp => if_pos (h p hp)
  · push Not at h
    obtain ⟨p, hp, hpn⟩ := h
    rw [if_neg (fun hd => hpn ((Finset.dvd_prod_of_mem _ hp).trans hd))]
    exact Finset.prod_eq_zero hp (if_neg hpn)

/-- `ρ_𝒬(y) = ∑_{t ⊆ 𝒬} (-1)^{|t|} 1_{∏ t ∣ N(y)}`. -/
theorem rho_expand (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (y : ℂ) :
    rho Q y = ∑ t ∈ Q.powerset,
      (-1) ^ t.card * (if (∏ p ∈ t, p) ∣ natNorm y then (1 : ℝ) else 0) := by
  have h1 : rho Q y = ∏ p ∈ Q, (1 - (if p ∣ natNorm y then (1 : ℝ) else 0)) := by
    unfold rho
    by_cases h : ∀ p ∈ Q, ¬ p ∣ natNorm y
    · rw [if_pos h]
      exact (Finset.prod_eq_one fun p hp => by rw [if_neg (h p hp)]; ring).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      exact (Finset.prod_eq_zero hp (by rw [if_pos hpn]; ring)).symm
  rw [h1, prod_one_sub_eq]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [prod_ite_dvd t (fun p hp => hQ p (Finset.mem_powerset.mp ht hp))]

theorem rho_nonneg (Q : Finset ℕ) (y : ℂ) : 0 ≤ rho Q y := by
  unfold rho; split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
/-- `∑_y ρ_{𝒬₁}(y) ϑ_{λ,𝒬'}(y) = π Y V_{𝒬₁} ∑_{d ∣ P_{𝒬'}} λ_d g(d) + O(Δ⁷ ℓ³)`, for weights
`|λ_d| ≤ 1` supported on `d < Δ`, `Y = Δ^{10}`, when the products of the subsets of `𝒬₁` and
the number of these subsets are at most `ℓ`. -/
theorem weighted_count2 {CN : ℝ} (hCN : 0 ≤ CN)
    (hN : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2))
    {Y D ℓ : ℝ} (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hD10 : D ^ 10 = Y) (hℓ1 : 1 ≤ ℓ)
    {Q' Q₁ : Finset ℕ} (hQ' : ∀ p ∈ Q', IsSplit p) (hQ₁ : ∀ p ∈ Q₁, IsSplit p)
    (hdisj : Disjoint Q' Q₁) (hℓ : ∀ t ⊆ Q₁, ((∏ p ∈ t, p : ℕ) : ℝ) ≤ ℓ)
    (hcard : ((Q₁.powerset.card : ℕ) : ℝ) ≤ ℓ)
    (lam : ℕ → ℝ) (hbd : ∀ d, |lam d| ≤ 1) (hsupp : ∀ d : ℕ, D ≤ d → lam d = 0) :
    |∑ y ∈ ballFin Y, rho Q₁ y * theta lam Q' y
        - Real.pi * Y * (VQ Q₁ * ∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d)|
      ≤ 4 * CN * D ^ 7 * ℓ ^ 3 := by
  have hD0 : 0 < D := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hQ'p : ∀ p ∈ Q', p.Prime := fun p hp => (hQ' p hp).1
  have hQ₁p : ∀ p ∈ Q₁, p.Prime := fun p hp => (hQ₁ p hp).1
  have hsqrt : Real.sqrt Y = D ^ 5 := by
    rw [← hD10, show D ^ 10 = (D ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hPF : (∏ p ∈ Q', p).primeFactors = Q' := Nat.primeFactors_prod hQ'p
  have hsqP : Squarefree (∏ p ∈ Q', p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q', p)
    rwa [hPF] at this
  set E := CN * (D ^ 5 * (D * ℓ) + (D * ℓ) ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hmemQ : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∀ p : ℕ, p.Prime → p ∣ d → p ∈ Q' :=
    fun d hd p hp hpd => by
      rw [← hPF]
      exact Nat.mem_primeFactors.mpr
        ⟨hp, hpd.trans (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩
  have hcop : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∀ t ∈ Q₁.powerset,
      Nat.Coprime d (∏ p ∈ t, p) := by
    intro d hd t ht
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpQ₁ := Finset.mem_powerset.mp ht hp
    have hpp := hQ₁p p hpQ₁
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro hpd
    exact Finset.disjoint_left.mp hdisj (hmemQ d hd p hpp hpd) hpQ₁
  have hstepa : ∑ y ∈ ballFin Y, rho Q₁ y * theta lam Q' y
      = ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset, lam d * ((-1) ^ t.card *
          (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ)) := by
    have hpt : ∀ y ∈ ballFin Y, rho Q₁ y * theta lam Q' y
        = ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
            (if (d * ∏ p ∈ t, p) ∣ natNorm y then lam d * (-1) ^ t.card else 0) := by
      intro y _
      rw [rho_expand Q₁ hQ₁p y]
      unfold theta
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun t ht => ?_
      have hc := hcop d hd t ht
      by_cases h1 : d ∣ natNorm y
      · by_cases h2 : (∏ p ∈ t, p) ∣ natNorm y
        · rw [if_pos h1, if_pos h2, if_pos (hc.mul_dvd_of_dvd_of_dvd h1 h2)]; ring
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((dvd_mul_left _ _).trans h))]; ring
      · rw [if_neg h1, if_neg (fun h => h1 ((dvd_mul_right _ _).trans h))]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hterm : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∀ t ∈ Q₁.powerset,
      |lam d * ((-1) ^ t.card *
            (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ))
          - Real.pi * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))|
        ≤ (if (d : ℝ) < D then E else 0) := by
    intro d hd t ht
    by_cases hdD : (d : ℝ) < D
    · rw [if_pos hdD]
      have hdvd := (Nat.mem_divisors.mp hd).1
      have htQ := Finset.mem_powerset.mp ht
      have htp : ∀ p ∈ t, p.Prime := fun p hp => hQ₁p p (htQ hp)
      have hc := hcop d hd t ht
      have hsqd : Squarefree d := Squarefree.squarefree_of_dvd hdvd hsqP
      have hPFt : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod htp
      have hsqt : Squarefree (∏ p ∈ t, p) := by
        have := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
        rwa [hPFt] at this
      have hsq : Squarefree (d * ∏ p ∈ t, p) := (Nat.squarefree_mul hc).mpr ⟨hsqd, hsqt⟩
      have hsplit : ∀ p : ℕ, p.Prime → p ∣ d * ∏ p ∈ t, p → p % 4 = 1 := by
        intro p hp hpd
        rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
        · exact (hQ' p (hmemQ d hd p hp h)).2
        · have hmem : p ∈ (∏ p ∈ t, p).primeFactors := Nat.mem_primeFactors.mpr
            ⟨hp, h, (Finset.prod_pos fun q hq => (htp q hq).pos).ne'⟩
          rw [hPFt] at hmem
          exact (hQ₁ p (htQ hmem)).2
      have hcnt := hN Y hY1 _ hsq hsplit
      have hgm : ∏ p ∈ (d * ∏ p ∈ t, p).primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)
          = gMul (gQ Q') d * ∏ p ∈ t, gQ Q₁ p := by
        rw [hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors, hPFt]
        congr 1
        · unfold gMul
          exact (Finset.prod_congr rfl fun p hp => by
            have := hmemQ d hd p (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp)
            simp [gQ, this]).symm
        · exact (Finset.prod_congr rfl fun p hp => by simp [gQ, htQ hp]).symm
      rw [hgm] at hcnt
      have h0 : (0 : ℝ) ≤ ((d * ∏ p ∈ t, p : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdm : ((d * ∏ p ∈ t, p : ℕ) : ℝ) ≤ D * ℓ := by
        have h1 := hℓ t htQ
        rw [Nat.cast_mul]
        exact mul_le_mul hdD.le h1 (Nat.cast_nonneg _) hD0.le
      have hbound : |(((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ)
          - Real.pi * Y * (gMul (gQ Q') d * ∏ p ∈ t, gQ Q₁ p)| ≤ E := by
        refine hcnt.trans ?_
        rw [hsqrt, hE]
        have h1 : D ^ 5 * ((d * ∏ p ∈ t, p : ℕ) : ℝ) + ((d * ∏ p ∈ t, p : ℕ) : ℝ) ^ 2
            ≤ D ^ 5 * (D * ℓ) + (D * ℓ) ^ 2 := by
          have a1 := mul_le_mul_of_nonneg_left hdm (show 0 ≤ D ^ 5 by positivity)
          have a2 := pow_le_pow_left₀ h0 hdm 2
          linarith
        exact mul_le_mul_of_nonneg_left h1 hCN
      have habs : |lam d * (-1) ^ t.card| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact hbd d
      have h3 := (abs_mul (lam d * (-1) ^ t.card) _).le.trans
        (mul_le_mul habs hbound (abs_nonneg _) zero_le_one)
      rw [one_mul] at h3
      refine le_trans (le_of_eq ?_) h3
      congr 1; ring
    · rw [if_neg hdD, hsupp d (not_lt.mp hdD)]; simp
  have hmainsum : ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
        Real.pi * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))
      = Real.pi * Y * (VQ Q₁ * ∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d) := by
    have hV : VQ Q₁ = ∑ t ∈ Q₁.powerset, (-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p := by
      rw [← prod_gQ (Q := Q₁) (S := Q₁) (Finset.Subset.refl _), prod_one_sub_eq]
    calc ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
          Real.pi * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))
        = Real.pi * Y * ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
            (lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p) := by
          simp only [Finset.mul_sum]
      _ = Real.pi * Y * ((∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d)
            * ∑ t ∈ Q₁.powerset, (-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p) := by
          rw [Finset.sum_mul_sum]
      _ = _ := by rw [hV]; ring
  have hsum : ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) < D then E else 0) ≤ 2 * D * E := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have hsub : ((∏ p ∈ Q', p).divisors.filter fun d : ℕ => (d : ℝ) < D)
        ⊆ Finset.range ⌈D⌉₊ := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌈D⌉₊ : ℕ) : ℝ) < D + 1 := Nat.ceil_lt_add_one hD0.le
    have h3 : (((∏ p ∈ Q', p).divisors.filter fun d : ℕ => (d : ℝ) < D).card : ℝ) ≤ ⌈D⌉₊ := by
      exact_mod_cast h1
    linarith
  have hsumE : ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ _t ∈ Q₁.powerset,
      (if (d : ℝ) < D then E else 0) ≤ 2 * D * ℓ * E := by
    have h1 : ∀ d ∈ (∏ p ∈ Q', p).divisors, ∑ _t ∈ Q₁.powerset, (if (d : ℝ) < D then E else 0)
        = (Q₁.powerset.card : ℝ) * (if (d : ℝ) < D then E else 0) := fun d _ => by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) < D then E else 0) :=
      Finset.sum_nonneg fun d _ => by split_ifs <;> [exact hE0; exact le_rfl]
    calc (Q₁.powerset.card : ℝ) * ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) < D then E else 0)
        ≤ ℓ * (2 * D * E) := mul_le_mul hcard hsum hnn hℓ0.le
      _ = 2 * D * ℓ * E := by ring
  have key : (∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset, lam d * ((-1) ^ t.card *
          (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ)))
      - (∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset,
          Real.pi * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p)))
      = ∑ d ∈ (∏ p ∈ Q', p).divisors, ∑ t ∈ Q₁.powerset, (lam d * ((-1) ^ t.card *
          (((ballFin Y).filter fun y => (d * ∏ p ∈ t, p) ∣ natNorm y).card : ℝ))
          - Real.pi * Y * ((lam d * gMul (gQ Q') d) * ((-1) ^ t.card * ∏ p ∈ t, gQ Q₁ p))) := by
    simp only [Finset.sum_sub_distrib]
  rw [hstepa, ← hmainsum, key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d hd => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t ht => hterm d hd t ht)).trans ?_
  refine hsumE.trans ?_
  rw [hE]
  have h37 : D ^ 3 ≤ D ^ 7 := pow_le_pow_right₀ hD1 (by norm_num)
  have hl23 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have e : 2 * D * ℓ * (CN * (D ^ 5 * (D * ℓ) + (D * ℓ) ^ 2))
      = 2 * (CN * (D ^ 7 * ℓ ^ 2)) + 2 * (CN * (D ^ 3 * ℓ ^ 3)) := by ring
  rw [e]
  have a1 : D ^ 7 * ℓ ^ 2 ≤ D ^ 7 * ℓ ^ 3 := mul_le_mul_of_nonneg_left hl23 (by positivity)
  have a2 : D ^ 3 * ℓ ^ 3 ≤ D ^ 7 * ℓ ^ 3 := mul_le_mul_of_nonneg_right h37 (by positivity)
  have b1 := mul_le_mul_of_nonneg_left a1 hCN
  have b2 := mul_le_mul_of_nonneg_left a2 hCN
  linarith

/-- **The case of small denominators without the sieve** (`ds:eq:classes`, `ds:eq:classmain`,
the complete sum `c_𝓡(a/q)`): for coefficients `|λ_d| ≤ 1` supported on `d < Δ = Y^{1/10}`, a
set `𝒬` of split primes and `φ = a/q + β` as in `ds:eq:dirichlet` with `ℓ = N(q) ≤ (log Y)³`,
with `𝒬₁ = {p ∈ 𝒬 : p ∣ ℓ}` and `𝒬' = 𝒬 ∖ 𝒬₁`,
`|∑_{0 < N(y) ≤ Y} ρ_{𝒬₁}(y) ϑ_{λ,𝒬'}(y) e(⟨φ, y⟩)| ≤
V_{𝒬₁} N(q)^{-1/2} |J(β, Y)| |∑_{d ∣ P_{𝒬'}} λ_d g(d)| + C Y^{49/50}`.
In the paper the left side is `∑_{ξ ∈ 𝓡} e(⟨a/q, ξ⟩) ∑_{y ≡ ξ (ℓ)} ϑ(y) e(⟨β, y⟩)`, each inner sum
is `J(β, Y) ℓ⁻² ∑_d λ_d g(d) + O(Δ(√Y + Y|β|)/ℓ + Δ²)`, `|𝓡|/ℓ² = V_{𝒬₁}` and
`|c_𝓡(a/q)|/|𝓡| ≤ N(q)^{-1/2}`. No sieve enters. Not proved here. -/
def SmallTypeI : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam : ℕ → ℝ, (∀ d, |lam d| ≤ 1) →
    (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lam d = 0) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∀ φ a q : ℂ, Approx Y φ a q →
      N q ≤ Real.log Y ^ 3 →
      ‖∑ y ∈ ballFin Y, ((rho (Q.filter fun p => p ∣ natNorm q) y
            * theta lam (Q.filter fun p => ¬ p ∣ natNorm q) y : ℝ) : ℂ) * e (ip φ y)‖
        ≤ VQ (Q.filter fun p => p ∣ natNorm q) * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖
            * |∑ d ∈ (∏ p ∈ Q.filter fun p => ¬ p ∣ natNorm q, p).divisors,
                lam d * gMul (gQ (Q.filter fun p => ¬ p ∣ natNorm q)) d|
          + C * Y ^ (49 / 50 : ℝ)

set_option maxHeartbeats 2000000 in
/-- **The case of small denominators** (`ds:eq:smallq` with the bound for the complete sum) from
the fundamental lemma, Mertens' theorem and the sieve-free estimate `SmallTypeI`. -/
theorem smallDenominatorBound_of (hF : FundamentalLemma) (hM : MertensProduct)
    (hMs : MertensSplitProduct) (hSm : SmallTypeI) : SmallDenominatorBound := by
  obtain ⟨CF, hF⟩ := hF 2 (by norm_num)
  obtain ⟨K, hK, hM⟩ := hM
  obtain ⟨CN0, hN⟩ := normDivisorCount_of localNormCount
  obtain ⟨c₂, hc₂, hMs⟩ := hMs
  obtain ⟨CS, YS, hSm⟩ := hSm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CN := |CN0| + 1 with hCN
  have hCNpos : 0 < CN := by have := abs_nonneg CN0; linarith
  have hCN0 : CN0 ≤ CN := by have := le_abs_self CN0; linarith
  have hN' : ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) →
      |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
          - Real.pi * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
        ≤ CN * (Real.sqrt Y * d + (d : ℝ) ^ 2) := fun Y hY d hd hp =>
    (hN Y hY d hd hp).trans (mul_le_mul_of_nonneg_right hCN0
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  set K' := 2 * K + K ^ 2 / Real.log 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set M := (1 + K' / Real.log 2) ^ 10 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hpi := Real.pi_pos
  refine ⟨3 * Real.pi * |CF| * M + 3, fun γ hγ hγ' => ?_⟩
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδc : 0 < δ * c₂ := mul_pos hδ0 hc₂
  set B := (4 * 10 ^ 20 * CN + 100 * |CS|) / (δ * c₂) + 3 with hB
  have hB3 : 3 ≤ B := by
    have : 0 ≤ (4 * 10 ^ 20 * CN + 100 * |CS|) / (δ * c₂) := by positivity
    linarith
  refine ⟨max YS (B ^ 100), fun Y hY z hz hzY Q hQ φ a q hap hsmall => ?_⟩
  have hYS : YS ≤ Y := (le_max_left _ _).trans hY
  have hYB : B ^ 100 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := (one_le_pow₀ (by linarith)).trans hYB
  have hY0 : 0 < Y := by linarith
  set W := Y ^ (1 / 100 : ℝ) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hY0 _
  have hW100 : W ^ 100 = Y := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hWB : B ≤ W := by
    have hB0 : 0 ≤ B := by linarith
    have h1 : (B ^ 100) ^ (1 / 100 : ℝ) ≤ Y ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hB0 _) hYB (by norm_num)
    have h2 : (B ^ 100) ^ (1 / 100 : ℝ) = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    rw [h2] at h1
    exact h1
  have hW3 : 3 ≤ W := hB3.trans hWB
  have hW1 : 1 ≤ W := by linarith
  set D := Y ^ (1 / 10 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hD10 : D ^ 10 = Y := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hDW : D = W ^ 10 := by
    rw [hD, hW, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD3 : 3 ≤ D := by
    rw [hDW]; exact hW3.trans (le_self_pow₀ hW1 (by norm_num))
  have hD1 : 1 ≤ D := by linarith
  have hY49 : Y ^ (49 / 50 : ℝ) = W ^ 98 := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hzD : z ≤ D := hzY.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hlz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hY3 : 3 ≤ Y := by
    rw [← hW100]; exact hW3.trans (le_self_pow₀ hW1 (by norm_num))
  have hlogY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogY : Real.log Y ≤ 100 * W := by
    have e1 : Real.log Y = 100 * Real.log W := by
      rw [hW, Real.log_rpow hY0]; ring
    rw [e1]
    have := Real.log_le_sub_one_of_pos hW0
    linarith
  have hV := VQ_nonneg Q
  -- the lower bound for `V_𝒬`
  have hVlow : c₂ / Real.log Y ≤ VQ Q := by
    have hsub : Q ⊆ splitBelow z := by
      intro p hp
      obtain ⟨hs, hz'⟩ := hQ p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs, hz'⟩
      have : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hz'
      omega
    have h1 : ∏ p ∈ splitBelow z, (1 - 1 / (p : ℝ)) ^ 2 ≤ VQ Q := by
      unfold VQ
      rw [← Finset.prod_sdiff hsub]
      have hQnn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
      have hle : ∏ p ∈ splitBelow z \ Q, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun p hp => by
          have hs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
          obtain ⟨h2, h3⟩ := one_sub_inv_prime hs.1.two_le
          nlinarith)
      nlinarith
    have hzY' : z ≤ Y := hzY.trans (by
      calc Y ^ (2 * γ) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Y := Real.rpow_one Y)
    have h2 : c₂ / Real.log Y ≤ c₂ / Real.log z :=
      div_le_div_of_nonneg_left hc₂.le hlz0 (Real.log_le_log (by linarith) hzY')
    exact h2.trans ((hMs z hz).trans h1)
  have hV100 : c₂ ≤ VQ Q * (100 * W) := by
    have h1 : c₂ ≤ VQ Q * Real.log Y := by rwa [div_le_iff₀ hlogY0] at hVlow
    exact h1.trans (mul_le_mul_of_nonneg_left hlogY hV)
  -- `δ c₂ W⁹⁹ ≤ 100 δ V_𝒬 Y`
  have hbase : δ * c₂ * W ^ 99 ≤ δ * VQ Q * Y * 100 := by
    calc δ * c₂ * W ^ 99 ≤ δ * (VQ Q * (100 * W)) * W ^ 99 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV100 hδ0.le) (by positivity)
      _ = δ * VQ Q * W ^ 100 * 100 := by ring
      _ = δ * VQ Q * Y * 100 := by rw [hW100]
  have hBW1 : 4 * 10 ^ 20 * CN ≤ W * (δ * c₂) := by
    have h1 : (4 * 10 ^ 20 * CN) / (δ * c₂) ≤ B := by
      rw [hB, add_div]
      have : 0 ≤ 100 * |CS| / (δ * c₂) := by positivity
      linarith
    have h2 := h1.trans hWB
    rwa [div_le_iff₀ hδc] at h2
  have hBW2 : 100 * |CS| ≤ W * (δ * c₂) := by
    have h1 : (100 * |CS|) / (δ * c₂) ≤ B := by
      rw [hB, add_div]
      have : 0 ≤ 4 * 10 ^ 20 * CN / (δ * c₂) := by positivity
      linarith
    have h2 := h1.trans hWB
    rwa [div_le_iff₀ hδc] at h2
  -- the denominator
  have hap' : Approx Y φ a q := hap
  obtain ⟨ha, hq, hq0, -, -, -⟩ := hap
  have hℓN : (natNorm q : ℝ) = N q := natNorm_eq hq
  have hNq1 : 1 ≤ N q := gauss_one_le_N hq hq0
  have hℓpos : 0 < natNorm q := by
    have : (0 : ℝ) < natNorm q := by rw [hℓN]; linarith
    exact_mod_cast this
  set Q₁ := Q.filter fun p => p ∣ natNorm q with hQ₁
  set Q' := Q.filter fun p => ¬ p ∣ natNorm q with hQ'
  have hQ₁s : ∀ p ∈ Q₁, IsSplit p := fun p hp => (hQ p (Finset.mem_filter.mp hp).1).1
  have hQ's : ∀ p ∈ Q', IsSplit p := fun p hp => (hQ p (Finset.mem_filter.mp hp).1).1
  have hQ'z : ∀ p ∈ Q', IsSplit p ∧ (p : ℝ) < z := fun p hp => hQ p (Finset.mem_filter.mp hp).1
  have hQ'p : ∀ p ∈ Q', p.Prime := fun p hp => (hQ's p hp).1
  have hdisj : Disjoint Q' Q₁ := by
    rw [Finset.disjoint_left]
    intro p hp hp1
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp1).2
  have hVsplit : VQ Q₁ * VQ Q' = VQ Q := by
    unfold VQ
    exact Finset.prod_filter_mul_prod_filter_not Q _ _
  have hV1 := VQ_nonneg Q₁
  have hV' := VQ_nonneg Q'
  have hρsplit : ∀ y, rho Q y = rho Q₁ y * rho Q' y := by
    intro y
    by_cases h : ∀ p ∈ Q, ¬ p ∣ natNorm y
    · have e0 : rho Q y = 1 := if_pos h
      have e1 : rho Q₁ y = 1 := if_pos (fun p hp => h p (Finset.mem_filter.mp hp).1)
      have e2 : rho Q' y = 1 := if_pos (fun p hp => h p (Finset.mem_filter.mp hp).1)
      rw [e0, e1, e2]; ring
    · have e0 : rho Q y = 0 := if_neg h
      push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      by_cases hpl : p ∣ natNorm q
      · have e1 : rho Q₁ y = 0 :=
          if_neg (fun h' => h' p (Finset.mem_filter.mpr ⟨hp, hpl⟩) hpn)
        rw [e0, e1]; ring
      · have e2 : rho Q' y = 0 :=
          if_neg (fun h' => h' p (Finset.mem_filter.mpr ⟨hp, hpl⟩) hpn)
        rw [e0, e2]; ring
  have hℓt : ∀ t ⊆ Q₁, ((∏ p ∈ t, p : ℕ) : ℝ) ≤ N q := by
    intro t ht
    have hdvd : (∏ p ∈ t, p) ∣ natNorm q :=
      Finset.prod_primes_dvd (natNorm q) (fun p hp => (hQ₁s p (ht hp)).1.prime)
        (fun p hp => (Finset.mem_filter.mp (ht hp)).2)
    rw [← hℓN]
    exact_mod_cast Nat.le_of_dvd hℓpos hdvd
  have hcardℓ : ((Q₁.powerset.card : ℕ) : ℝ) ≤ N q := by
    rw [Finset.card_powerset]
    have h1 : 2 ^ Q₁.card ≤ ∏ p ∈ Q₁, p :=
      Finset.pow_card_le_prod Q₁ (fun p => p) 2 (fun p hp => (hQ₁s p hp).1.two_le)
    have h2 := hℓt Q₁ (Finset.Subset.refl _)
    have h3 : ((2 ^ Q₁.card : ℕ) : ℝ) ≤ ((∏ p ∈ Q₁, p : ℕ) : ℝ) := by exact_mod_cast h1
    exact h3.trans h2
  -- the fundamental lemma for `𝒬'`
  obtain ⟨lamP, lamM, h1P, h1M, hbd, hsupp, hsign, hmain⟩ := hF D (by linarith)
  have hfl := hmain (gQ Q') K' hK'0 (gQ_bounds Q')
    (fun w z' hw hwz _ => dim_cond hM Q' w z' hw hwz) z hz hzD
  rw [sum_gQ lamP hQ'z, sum_gQ lamM hQ'z, prod_gQ (Q_sub_primesIn (by norm_num) hQ'z)] at hfl
  have hexp : Real.exp (-(Real.log D / Real.log z)) ≤ δ := by
    rw [hδ]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log D = 1 / 10 * Real.log Y := Real.log_rpow hY0 _
    have h2 : Real.log z ≤ 2 * γ * Real.log Y := by
      rw [← Real.log_rpow hY0]; exact Real.log_le_log (by linarith) hzY
    have h3 : 1 / (20 * γ) ≤ Real.log D / Real.log z := by
      rw [le_div_iff₀ hlz0, h1]
      calc 1 / (20 * γ) * Real.log z ≤ 1 / (20 * γ) * (2 * γ * Real.log Y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 10 * Real.log Y := by field_simp; ring
    have : -1 / (20 * γ) = -(1 / (20 * γ)) := by ring
    rw [this]; linarith
  have hMle : (1 + K' / Real.log z) ^ 10 ≤ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) (by
      have := div_le_div_of_nonneg_left hK'0 hl2 hlz; linarith) 10
  have hbnd : CF * Real.exp (-(Real.log D / Real.log z)) * (1 + K' / Real.log z) ^ 10 * VQ Q'
      ≤ |CF| * δ * M * VQ Q' := by
    refine mul_le_mul_of_nonneg_right ?_ hV'
    refine mul_le_mul ?_ hMle (pow_nonneg (add_nonneg zero_le_one (div_nonneg hK'0 hlz0.le)) _)
      (mul_nonneg (abs_nonneg _) hδ0.le)
    exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
  set SgP := ∑ d ∈ (∏ p ∈ Q', p).divisors, lamP d * gMul (gQ Q') d with hSgP
  set SgM := ∑ d ∈ (∏ p ∈ Q', p).divisors, lamM d * gMul (gQ Q') d with hSgM
  have hX0 : 0 ≤ |CF| * δ * M * VQ Q' := by positivity
  have hSgPabs : |SgP| ≤ VQ Q' * (1 + |CF| * M * δ) := by
    have h1 := abs_le.mp hfl.1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hSg : SgP - SgM ≤ 2 * (|CF| * δ * M * VQ Q') := by
    have h1 := (abs_le.mp hfl.1).2
    have h2 := (abs_le.mp hfl.2).1
    linarith
  -- the remainder
  set Err := 4 * CN * D ^ 7 * (N q) ^ 3 with hErrdef
  have hcP := abs_le.mp (weighted_count2 hCNpos.le hN' hY1 hD1 hD10 hNq1 hQ's hQ₁s hdisj hℓt
    hcardℓ lamP (fun d => (hbd d).1) (fun d hd => (hsupp d hd).1))
  have hcM := abs_le.mp (weighted_count2 hCNpos.le hN' hY1 hD1 hD10 hNq1 hQ's hQ₁s hdisj hℓt
    hcardℓ lamM (fun d => (hbd d).2) (fun d hd => (hsupp d hd).2))
  have hNq : N q ≤ (100 * W) ^ 3 := hsmall.trans (pow_le_pow_left₀ hlogY0.le hlogY 3)
  have hErr : Err ≤ δ * VQ Q * Y := by
    have h1 : (N q) ^ 3 ≤ ((100 * W) ^ 3) ^ 3 := pow_le_pow_left₀ (by linarith) hNq 3
    have h2 : Err ≤ 4 * 10 ^ 18 * CN * W ^ 79 := by
      rw [hErrdef, hDW]
      calc 4 * CN * (W ^ 10) ^ 7 * (N q) ^ 3 ≤ 4 * CN * (W ^ 10) ^ 7 * ((100 * W) ^ 3) ^ 3 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * 10 ^ 18 * CN * W ^ 79 := by ring
    have h4 : 4 * 10 ^ 18 * CN * W ^ 79 * 100 ≤ δ * c₂ * W ^ 99 := by
      have h8099 : W ^ 80 ≤ W ^ 99 := pow_le_pow_right₀ hW1 (by norm_num)
      have a1 := mul_le_mul_of_nonneg_right hBW1 (show 0 ≤ W ^ 79 by positivity)
      have a2 := mul_le_mul_of_nonneg_left h8099 hδc.le
      calc 4 * 10 ^ 18 * CN * W ^ 79 * 100 = 4 * 10 ^ 20 * CN * W ^ 79 := by ring
        _ ≤ W * (δ * c₂) * W ^ 79 := a1
        _ = δ * c₂ * W ^ 80 := by ring
        _ ≤ δ * c₂ * W ^ 99 := a2
    linarith
  have hCSerr : CS * Y ^ (49 / 50 : ℝ) ≤ δ * VQ Q * Y := by
    rw [hY49]
    have a1 := mul_le_mul_of_nonneg_right hBW2 (show 0 ≤ W ^ 98 by positivity)
    have a2 : CS * W ^ 98 ≤ |CS| * W ^ 98 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have a3 : 100 * |CS| * W ^ 98 ≤ δ * c₂ * W ^ 99 := by
      calc 100 * |CS| * W ^ 98 ≤ W * (δ * c₂) * W ^ 98 := a1
        _ = δ * c₂ * W ^ 99 := by ring
    linarith
  have hsand : ∀ y ∈ ballFin Y, theta lamM Q' y ≤ rho Q' y ∧ rho Q' y ≤ theta lamP Q' y :=
    fun y hy => theta_sandwich lamP lamM ⟨h1P, h1M⟩ Q'
      (fun n hn hd => hsign n hn (hd.trans (Finset.prod_dvd_prod_of_subset _ _ _
        (Q_sub_primesIn (by norm_num)
          (fun p hp => ⟨(hQ'z p hp).1, (hQ'z p hp).2.trans_le hzD⟩))))) hQ'p hy
  have hrem : ∑ y ∈ ballFin Y, rho Q₁ y * (theta lamP Q' y - rho Q' y)
      ≤ (2 * Real.pi * |CF| * M + 2) * δ * VQ Q * Y := by
    have h1 : ∑ y ∈ ballFin Y, rho Q₁ y * (theta lamP Q' y - rho Q' y)
        ≤ ∑ y ∈ ballFin Y, rho Q₁ y * theta lamP Q' y
          - ∑ y ∈ ballFin Y, rho Q₁ y * theta lamM Q' y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y hy => ?_
      have := mul_le_mul_of_nonneg_left (hsand y hy).1 (rho_nonneg Q₁ y)
      linarith
    have h2 : Real.pi * Y * (VQ Q₁ * (SgP - SgM))
        ≤ Real.pi * Y * (VQ Q₁ * (2 * (|CF| * δ * M * VQ Q'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSg hV1)
        (mul_nonneg hpi.le hY0.le)
    have h3 := hcP.2
    have h4 := hcM.1
    have e : Real.pi * Y * (VQ Q₁ * (2 * (|CF| * δ * M * VQ Q')))
        = 2 * Real.pi * |CF| * M * δ * (VQ Q₁ * VQ Q') * Y := by ring
    rw [e, hVsplit] at h2
    have e2 : Real.pi * Y * (VQ Q₁ * (SgP - SgM))
        = Real.pi * Y * (VQ Q₁ * SgP) - Real.pi * Y * (VQ Q₁ * SgM) := by ring
    rw [e2] at h2
    linarith
  -- the decomposition
  rw [finsum_mem_eq_finite_toFinset_sum _ (gaussBall_fin Y)]
  change ‖∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)‖ ≤ _
  have hsplit : ∑ y ∈ ballFin Y, (rho Q y : ℂ) * e (ip φ y)
      = ∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ)
            * e (ip φ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hρsplit y]
    push_cast; ring
  have h2 : ‖∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ)
      * e (ip φ y)‖ ≤ (2 * Real.pi * |CF| * M + 2) * δ * VQ Q * Y := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun y hy => ?_) hrem)
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (rho_nonneg Q₁ y) (by linarith [(hsand y hy).2]))]
  have hr1 : (N q) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNq1 (by norm_num)
  have hr0 : 0 ≤ (N q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hJ := J_norm_le (φ - a / q) Y hY0.le
  have hJ0 := norm_nonneg (J (φ - a / q) Y)
  have h1 : ‖∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)‖
      ≤ VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
        + (Real.pi * |CF| * M + 1) * δ * VQ Q * Y := by
    refine (hSm Y hYS lamP (fun d => (hbd d).1) (fun d hd => (hsupp d hd).1) Q
      (fun p hp => (hQ p hp).1) φ a q hap' hsmall).trans ?_
    have a1 : VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ * |SgP|
        ≤ VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ * (VQ Q' * (1 + |CF| * M * δ)) :=
      mul_le_mul_of_nonneg_left hSgPabs (mul_nonneg (mul_nonneg hV1 hr0) hJ0)
    have a2 : VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ * (VQ Q' * (1 + |CF| * M * δ))
        = VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          + |CF| * M * δ * VQ Q * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖) := by
      rw [← hVsplit]; ring
    have a3 : (N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖ ≤ 1 * (Real.pi * Y) :=
      mul_le_mul hr1 hJ hJ0 zero_le_one
    have a4 : |CF| * M * δ * VQ Q * ((N q) ^ (-(1 / 2 : ℝ)) * ‖J (φ - a / q) Y‖)
        ≤ |CF| * M * δ * VQ Q * (1 * (Real.pi * Y)) :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    linarith
  rw [hsplit]
  calc ‖∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)
        - ∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ) * e (ip φ y)‖
      ≤ ‖∑ y ∈ ballFin Y, ((rho Q₁ y * theta lamP Q' y : ℝ) : ℂ) * e (ip φ y)‖
        + ‖∑ y ∈ ballFin Y, ((rho Q₁ y * (theta lamP Q' y - rho Q' y) : ℝ) : ℂ)
            * e (ip φ y)‖ := norm_sub_le _ _
    _ ≤ (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          + (Real.pi * |CF| * M + 1) * δ * VQ Q * Y)
        + (2 * Real.pi * |CF| * M + 2) * δ * VQ Q * Y := add_le_add h1 h2
    _ = VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
        + (3 * Real.pi * |CF| * M + 3) * δ * VQ Q * Y := by ring

/-- **Lemma R from its ingredients**: the paper's proof of `ds:lem:R`, subsection "Conclusion",
with Dirichlet approximation in `ℤ[i]` and the trivial bound for `J` proved. -/
theorem lemmaR_of (hI : SieveUpperBound) (hL : LargeDenominatorBound)
    (hS : SmallDenominatorBound) (hB : BesselDecay) : LemmaR :=
  lemmaR_of_aux dirichlet_gauss J_norm_le hI hL hS hB

/-- The weak form, which is what Theorem E uses. -/
theorem lemmaRWeak_of (hI : SieveUpperBound) (hL : LargeDenominatorBound)
    (hS : SmallDenominatorBound) (hB : BesselDecay) : LemmaRWeak :=
  lemRWeak_of_lemR (lemmaR_of hI hL hS hB)

/-- **Lemma R from the fundamental lemma of the sieve.** Everything in the paper's proof that
involves the sieve is proved here; what remains are two classical statements about the primes
(`MertensProduct`, `MertensSplitProduct`), the Bessel bound, and the two sieve-free estimates
for exponential sums over Gaussian integers (`TypeIBound`, `SmallTypeI`). -/
theorem lemmaR_of_fundamental (hF : FundamentalLemma) (hM : MertensProduct)
    (hMs : MertensSplitProduct) (hT : TypeIBound) (hSm : SmallTypeI) (hB : BesselDecay) :
    LemmaR :=
  lemmaR_of (sieveUpperBound_of hF hM (normDivisorCount_of localNormCount))
    (largeDenominatorBound_of hF hM hMs hT) (smallDenominatorBound_of hF hM hMs hSm) hB

/-- The same with the split-prime Mertens product taken from `HRProof.MertensOneModFour`, a
classical hypothesis that `Final.lean` already uses. -/
theorem lemmaR_of_classical (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModFour) (hT : TypeIBound) (hSm : SmallTypeI)
    (hB : BesselDecay) : LemmaR :=
  lemmaR_of_fundamental hF hM (mertensSplitProduct_of hM4) hT hSm hB

/-- The weak form `LemmaRWeak`, which is what Theorem E uses. -/
theorem lemmaRWeak_of_classical (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModFour) (hT : TypeIBound) (hSm : SmallTypeI)
    (hB : BesselDecay) : LemmaRWeak :=
  lemRWeak_of_lemR (lemmaR_of_classical hF hM hM4 hT hSm hB)

end

end ArithmeticRigidity.PartII.LemmaRProof

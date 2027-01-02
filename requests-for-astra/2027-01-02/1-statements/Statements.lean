import Mathlib

/-!
# The 30 classical statements that our Lean project assumes

Our Lean project `arithmetic-rigidity/lean` (Lean 4.37.1, Mathlib v4.37.1) proves Theorem D and
Corollary E from a list of classical theorems that it states and does not prove. This file states all of
them with Mathlib alone. Each definition below is a copy of a definition of the project. `Check.lean`
proves, inside the project, that `Assumed.All` is equivalent to the list that the project assumes, so
nothing was lost or changed in the copy.

Each statement is a `def … : Prop`. Nothing is asserted here. To refute a statement `S`, prove `¬ S`.

The numbers S1 to S30 are those of `STATEMENTS.md`, which gives each statement in words, its source, and the
ends of its range.
-/

namespace Assumed

/-! ## Statements that do not mention a ring -/

section Common

open Finset MeasureTheory Complex

/-- **S1. The Halberstam–Richert inequality**, in the form of Hall and Tenenbaum, *Divisors*,
Theorem 01: if `f ≥ 0` is multiplicative, `Σ_{p ≤ y} f(p) log p ≤ A y` for all `y ≥ 0`, and
`Σ_p Σ_{ν ≥ 2} f(p^ν) log(p^ν) / p^ν ≤ B`, then
`Σ_{n ≤ x} f(n) ≤ (A + B + 1) (x / log x) Σ_{n ≤ x} f(n)/n` for `x > 1`. -/
def HalberstamRichertInequality : Prop :=
  ∀ (f : ℕ → ℝ) (A B : ℝ), (∀ n, 0 ≤ f n) → f 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
    (∀ y : ℝ, 0 ≤ y → ∑ p ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, f p * Real.log p ≤ A * y) →
    (∀ F : Finset (ℕ × ℕ), (∀ q ∈ F, q.1.Prime ∧ 2 ≤ q.2) →
      ∑ q ∈ F, f (q.1 ^ q.2) * Real.log ((q.1 : ℝ) ^ q.2) / (q.1 : ℝ) ^ q.2 ≤ B) →
    ∀ x : ℝ, 1 < x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, f n ≤ (A + B + 1) * (x / Real.log x) * ∑ n ∈ Icc 1 ⌊x⌋₊, f n / n

/-- The primes `p` with `w ≤ p < z`. -/
noncomputable def primesIn (w z : ℝ) : Finset ℕ :=
  (Finset.range (⌈z⌉₊ + 1)).filter fun p => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z

/-- **S2. Mertens' product formula** as the dimension condition for the primes:
`∏_{w ≤ p < z} (1 - 1/p)⁻¹ ≤ (log z/log w)(1 + K/log w)` for `2 ≤ w < z`. -/
def MertensProduct : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ w z : ℝ, 2 ≤ w → w < z →
    ∏ p ∈ primesIn w z, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.log z / Real.log w * (1 + K / Real.log w)

/-- The norm `N(z) = |z|²`. -/
noncomputable def N (z : ℂ) : ℝ := Complex.normSq z

/-- `e(t) = e^{2πit}`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * I)

/-- The real scalar product `⟨θ, z⟩ = Re(θ z̄)`. -/
noncomputable def ip (θ z : ℂ) : ℝ := (θ * (starRingEnd ℂ) z).re

/-- `J(β, Y) = ∫_{|u|² ≤ Y} e(⟨β, u⟩) du`. -/
noncomputable def J (β : ℂ) (Y : ℝ) : ℂ := ∫ u in {u : ℂ | N u ≤ Y}, e (ip β u)

/-- **S3. The decay of `J`**: `|J(β, Y)| ≤ Y t^{-3/2}` with `t = |β| √Y`. -/
def BesselDecay : Prop :=
  ∀ (β : ℂ) (Y : ℝ), β ≠ 0 → 0 < Y → ‖J β Y‖ ≤ Y * (‖β‖ * Real.sqrt Y) ^ (-(3 / 2 : ℝ))

end Common

/-! ## The two lattices, their norms and the two constants -/

section Lattices

open Complex

/-- `ω = e^{2πi/3}`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The square lattice `ℤ[i]`. -/
def gaussLattice : Set ℂ := {z | ∃ a b : ℤ, z = a + b * I}

/-- The triangular lattice `ℤ[ω]`. -/
def triLattice : Set ℂ := {z | ∃ a b : ℤ, z = a + b * ω}

/-- The set of norms `𝒩 = {N(z) : z ∈ 𝒪, z ≠ 0}`. -/
def normSet (L : Set ℂ) : Set ℕ := {n | ∃ z ∈ L, z ≠ 0 ∧ N z = n}

/-- The counting function `𝒩(X) = #{n ≤ X : n ∈ 𝒩}`. -/
noncomputable def normCount (L : Set ℂ) (X : ℝ) : ℕ := {n : ℕ | n ∈ normSet L ∧ (n : ℝ) ≤ X}.ncard

/-- The Euler product `∏ (1 - p⁻²)⁻¹` over the primes `p ≡ r (mod m)`. -/
noncomputable def eulerProd (m r : ℕ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ p % m = r}, (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ))⁻¹

/-- The constant of the triangular lattice, `c_△ = 0.70449843…`. -/
noncomputable def cTri : ℝ :=
  Real.sqrt (2 * Real.sqrt 3 / Real.pi ^ 2 * eulerProd 3 2)

/-- The constant of the square lattice, `c_□ = 0.97303977…`. -/
noncomputable def cSq : ℝ :=
  Real.sqrt (8 / Real.pi ^ 2 * eulerProd 4 3)

end Lattices

/-! ## Statements about `ℤ[i]` -/

namespace Gauss

open Filter Topology Finset

/-- **S4. Landau's theorem**: the number `𝒩(X)` of sums of two squares `1 ≤ n ≤ X` satisfies
`𝒩(X) ∼ b X / √(log X)` with `b = (π/4) c_□`, the Landau–Ramanujan constant. -/
def LandauTheorem : Prop :=
  Tendsto (fun X : ℝ => (normCount gaussLattice X : ℝ) * Real.sqrt (Real.log X) / X) atTop
    (nhds (Real.pi / 4 * cSq))

/-- **S5. Prachar's theorem**: for `M ≥ 1` and `c` prime to `M`, the proportion of the sums of two
squares that are `≡ c (mod M)` tends to `δ`, where `δ = 0` if `4 ∣ M` and `c ≢ 1 (mod 4)`, and otherwise
`δ = (4, M) / ((2, M) M) · ∏_{p ∣ M, p ≡ 3 (4)} (1 + 1/p)`. -/
def PracharTheorem : Prop :=
  ∀ (M : ℕ) (c : ℤ), 0 < M → IsCoprime c (M : ℤ) →
    Tendsto (fun X : ℝ =>
        ({n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ ((n : ℤ) : ZMod M) = (c : ZMod M)}.ncard : ℝ)
          / normCount gaussLattice X) atTop
      (nhds (if 4 ∣ M ∧ ¬ (4 : ℤ) ∣ c - 1 then 0 else
        (Nat.gcd 4 M : ℝ) / (Nat.gcd 2 M * M)
          * ∏ p ∈ M.primeFactors.filter (fun p => p % 4 = 3), (1 + 1 / (p : ℝ))))

/-- **S6. Primes in ray classes, in Mertens' form**, stated for elements and only as a lower bound: for
`w` with `w₁² + w₂²` a unit modulo `m`,
`∑_{q ≤ x, q ≡ 1 (4) prime} #{(a, b) ∈ ℤ² : a² + b² = q, (a, b) ≡ w (mod m)} / q
  ≥ (4 / φ) log log x - C`, where `φ = |(ℤ[i]/m)^×|`. -/
def HeckeMertensRayClasses : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : ZMod m × ZMod m), IsUnit (w.1 ^ 2 + w.2 ^ 2) →
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      4 / (((Finset.univ : Finset (ZMod m × ZMod m)).filter
          fun z => IsUnit (z.1 ^ 2 + z.2 ^ 2)).card : ℝ) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ q % 4 = 1),
          ({z : ℤ × ℤ | z.1 ^ 2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q

/-- **S7. Mertens' theorem for the primes `≡ 1 (mod 4)`**, upper bound:
`Σ_{p ≤ x, p ≡ 1 (4)} 1/p ≤ ½ log log x + C`. -/
def MertensOneModFour : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Icc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 4 = 1), 1 / (p : ℝ)
      ≤ 1 / 2 * Real.log (Real.log x) + C

/-- The data `(χ, ℓ)` of a Grössencharacter modulo `M` of `ℚ(i)`: `χ` is a character of `(ℤ[i]/M)^×`
extended by zero, `ℓ ∈ ℤ`, and `χ(u) u^ℓ = 1` for the units `u` of `ℤ[i]`. -/
structure IsGrossen (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ) : Prop where
  mul : ∀ a b, χ (a * b) = χ a * χ b
  periodic : ∀ a b, χ (a + (M : GaussianInt) * b) = χ a
  norm_one : ∀ a, IsCoprime a (M : GaussianInt) → ‖χ a‖ = 1
  zero : ∀ a, ¬ IsCoprime a (M : GaussianInt) → χ a = 0
  units : ∀ u : GaussianInt, IsUnit u → χ u * (GaussianInt.toComplex u) ^ ℓ = 1

/-- `ψ((α)) = χ(α) (α/|α|)^ℓ`, as a function of the generator `α`. -/
noncomputable def psi (χ : GaussianInt → ℂ) (ℓ : ℤ) (a : GaussianInt) : ℂ :=
  χ a * (GaussianInt.toComplex a / (‖GaussianInt.toComplex a‖ : ℂ)) ^ ℓ

/-- `ψ` is not the trivial character. -/
def GrossenNontrivial (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ) : Prop :=
  ∃ a : GaussianInt, IsCoprime a (M : GaussianInt) ∧ psi χ ℓ a ≠ 1

/-- The prime elements of `ℤ[i]` of norm at most `x` (four generators for each prime ideal). -/
def PiSet (x : ℝ) : Set GaussianInt := {π | Prime π ∧ ((Zsqrtd.norm π : ℤ) : ℝ) ≤ x}

/-- **S8. Hecke's equidistribution theorem for `ℚ(i)`**: if `ψ` is not trivial, the sum of `ψ(π)` over
the prime elements `π` with `N π ≤ x` is `o(x / log x)`. -/
def HeckeEquidistribution : Prop :=
  ∀ (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ), 1 ≤ M → IsGrossen M χ ℓ → GrossenNontrivial M χ ℓ →
    Tendsto (fun x : ℝ => (∑ᶠ π ∈ PiSet x, psi χ ℓ π) * (Real.log x / x)) atTop (𝓝 0)

/-- **S9. The prime ideal theorem for `ℚ(i)`**: the number of prime elements of norm at most `x` is
`∼ 4 x / log x`. -/
def GaussPrimeIdealTheorem : Prop :=
  Tendsto (fun x : ℝ => ((PiSet x).ncard : ℝ) * (Real.log x / x)) atTop (𝓝 4)

end Gauss

/-! ## Statements about `ℤ[ω]` -/

namespace Eis

open Filter Topology Finset

/-- **S10. Bernays' theorem for `a² + ab + b²`, which is Landau's theorem for `ℤ[ω]`**: the number of
integers `1 ≤ n ≤ X` of this form is `∼ b_ω X / √(log X)` with `b_ω = π c_△/(2√3)`. -/
def BernaysTheorem : Prop :=
  Tendsto (fun X : ℝ => (normCount triLattice X : ℝ) * Real.sqrt (Real.log X) / X) atTop
    (nhds (Real.pi / (2 * Real.sqrt 3) * cTri))

/-- **S11. Prachar's theorem for `ℤ[ω]`**: for `M ≥ 1` and `c` prime to `M`, the proportion of the
Loeschian numbers that are `≡ c (mod M)` tends to `δ`, where `δ = 0` if `3 ∣ M` and `c ≢ 1 (mod 3)`, and
otherwise `δ = [3 ∣ M ? 2 : 1] / M · ∏_{p ∣ M, p ≡ 2 (3)} (1 + 1/p)`. -/
def PracharTheorem : Prop :=
  ∀ (M : ℕ) (c : ℤ), 0 < M → IsCoprime c (M : ℤ) →
    Tendsto (fun X : ℝ =>
        ({n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X ∧ ((n : ℤ) : ZMod M) = (c : ZMod M)}.ncard : ℝ)
          / normCount triLattice X) atTop
      (nhds (if 3 ∣ M ∧ ¬ (3 : ℤ) ∣ c - 1 then 0 else
        (if 3 ∣ M then 2 else 1 : ℝ) / M
          * ∏ p ∈ M.primeFactors.filter (fun p => p % 3 = 2), (1 + 1 / (p : ℝ))))

/-- **S12. Primes in ray classes, in Mertens' form**, for `ℤ[ω]`: for `w` with `w₁² - w₁w₂ + w₂²` a
unit modulo `m`,
`∑_{q ≤ x, q ≡ 1 (3) prime} #{(a, b) ∈ ℤ² : a² - ab + b² = q, (a, b) ≡ w (mod m)} / q
  ≥ (6 / φ) log log x - C`, where `φ = |(ℤ[ω]/m)^×|`. -/
def HeckeMertensRayClasses : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : ZMod m × ZMod m), IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) →
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      6 / (((Finset.univ : Finset (ZMod m × ZMod m)).filter
          fun z => IsUnit (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2)).card : ℝ) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ q % 3 = 1),
          ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q

/-- **S13. Mertens' theorem for the primes `≡ 1 (mod 3)`**, upper bound:
`Σ_{p ≤ x, p ≡ 1 (3)} 1/p ≤ ½ log log x + C`. -/
def MertensOneModThree : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Icc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 3 = 1), 1 / (p : ℝ)
      ≤ 1 / 2 * Real.log (Real.log x) + C

/-- The Eisenstein integers `ℤ[ω]`, `ω² + ω + 1 = 0`; `⟨x, y⟩` is `x + yω`. -/
abbrev EisInt : Type := QuadraticAlgebra ℤ (-1) (-1)

theorem omega_mul_self : (ω : ℂ) * ω = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • ω := by
  have h3 : (Real.sqrt 3 : ℝ) * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω]; nlinarith
  · simp [ω]; ring

/-- The embedding `ℤ[ω] → ℂ`, `x + yω ↦ x + y·ω`. -/
noncomputable def toComplex : EisInt →+* ℂ :=
  (QuadraticAlgebra.lift ⟨ω, omega_mul_self⟩ : EisInt →ₐ[ℤ] ℂ).toRingHom

/-- The data `(χ, ℓ)` of a Grössencharacter modulo `M` of `ℚ(ω)`, as for `ℚ(i)`. -/
structure IsGrossen (M : ℕ) (χ : EisInt → ℂ) (ℓ : ℤ) : Prop where
  mul : ∀ a b, χ (a * b) = χ a * χ b
  periodic : ∀ a b, χ (a + (M : EisInt) * b) = χ a
  norm_one : ∀ a, IsCoprime a (M : EisInt) → ‖χ a‖ = 1
  zero : ∀ a, ¬ IsCoprime a (M : EisInt) → χ a = 0
  units : ∀ u : EisInt, IsUnit u → χ u * (toComplex u) ^ ℓ = 1

/-- `ψ((α)) = χ(α) (α/|α|)^ℓ`, as a function of the generator `α`. -/
noncomputable def psi (χ : EisInt → ℂ) (ℓ : ℤ) (a : EisInt) : ℂ :=
  χ a * (toComplex a / (‖toComplex a‖ : ℂ)) ^ ℓ

/-- `ψ` is not the trivial character. -/
def GrossenNontrivial (M : ℕ) (χ : EisInt → ℂ) (ℓ : ℤ) : Prop :=
  ∃ a : EisInt, IsCoprime a (M : EisInt) ∧ psi χ ℓ a ≠ 1

/-- The prime elements of `ℤ[ω]` of norm at most `x` (six generators for each prime ideal). -/
def PiSet (x : ℝ) : Set EisInt := {π | Prime π ∧ ((QuadraticAlgebra.norm π : ℤ) : ℝ) ≤ x}

/-- **S14. Hecke's equidistribution theorem for `ℚ(ω)`**: if `ψ` is not trivial, the sum of `ψ(π)` over
the prime elements `π` with `N π ≤ x` is `o(x / log x)`. -/
def HeckeEquidistribution : Prop :=
  ∀ (M : ℕ) (χ : EisInt → ℂ) (ℓ : ℤ), 1 ≤ M → IsGrossen M χ ℓ → GrossenNontrivial M χ ℓ →
    Tendsto (fun x : ℝ => (∑ᶠ π ∈ PiSet x, psi χ ℓ π) * (Real.log x / x)) atTop (𝓝 0)

/-- **S15. The prime ideal theorem for `ℚ(ω)`**: the number of prime elements of norm at most `x` is
`∼ 6 x / log x`. -/
def EisPrimeIdealTheorem : Prop :=
  Tendsto (fun x : ℝ => ((PiSet x).ncard : ℝ) * (Real.log x / x)) atTop (𝓝 6)

end Eis

/-! ## The fields `K` and `F = K ∩ ℝ` -/

section Fields

open NumberField

/-- A number field inside `ℂ` that is stable under complex conjugation and not contained in `ℝ`. -/
structure CField where
  K : IntermediateField ℚ ℂ
  finite : FiniteDimensional ℚ K
  conj_mem : ∀ z ∈ K, (starRingEnd ℂ) z ∈ K
  not_real : ∃ z ∈ K, z.im ≠ 0

/-- The field `ℚ(ω) = ℚ(√-3)` inside `ℂ`. -/
noncomputable def Qω : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}

/-- The field `ℚ(i)` inside `ℂ`. -/
noncomputable def Qi : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Complex.I}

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

theorem realSubfield_le (K : IntermediateField ℚ ℂ) : realSubfield K ≤ K := fun _ h => h.1

theorem realSubfield_finite (K : IntermediateField ℚ ℂ) (h : FiniteDimensional ℚ K) :
    FiniteDimensional ℚ (realSubfield K) := by
  have := h
  exact Submodule.finiteDimensional_of_le
    (show (realSubfield K).toSubalgebra.toSubmodule ≤ K.toSubalgebra.toSubmodule from
      realSubfield_le K)

/-- The field `F = K ∩ ℝ` of a `CField`. -/
def CField.F (K : CField) : IntermediateField ℚ ℂ := realSubfield K.K

theorem numberFieldOfFinite (K : IntermediateField ℚ ℂ) (h : FiniteDimensional ℚ K) :
    NumberField K :=
  { to_charZero := inferInstance, to_finiteDimensional := h }

theorem numberField_K (K : CField) : NumberField K.K := numberFieldOfFinite K.K K.finite

theorem numberField_F (K : CField) : NumberField K.F :=
  numberFieldOfFinite K.F (realSubfield_finite K.K K.finite)

attribute [local instance] numberField_K numberField_F

/-- `l`, the number of real places of `F` with two real places of `K` above: half the number of real
places of `K`. -/
noncomputable def sigL (K : CField) : ℕ :=
  InfinitePlace.nrRealPlaces K.K / 2

/-- `e`, the number of real places of `F` with a complex place of `K` above. -/
noncomputable def sigE (K : CField) : ℕ :=
  InfinitePlace.nrRealPlaces K.F - sigL K

/-- The prime `𝔓` of `𝒪_K` is stable under complex conjugation. -/
def IsConjStablePrime (K : CField)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) : Prop :=
  ∀ x ∈ 𝔓.asIdeal, ∃ y ∈ 𝔓.asIdeal, ((y : K.K) : ℂ) = (starRingEnd ℂ) ((x : K.K) : ℂ)

/-- The prime `𝔓` of `𝒪_K` lies over a prime of `F` that ramifies in `K`: complex conjugation acts
trivially on `𝒪_K / 𝔓`. -/
def IsRamifiedPrime (K : CField)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) : Prop :=
  ∀ x : 𝓞 K.K, ∃ y ∈ 𝔓.asIdeal,
    ((y : K.K) : ℂ) = (starRingEnd ℂ) ((x : K.K) : ℂ) - ((x : K.K) : ℂ)

/-- The primes of `K` over the primes of `F` that ramify in `K`. -/
def ramSet (K : CField) : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) :=
  {𝔓 | IsRamifiedPrime K 𝔓}

/-- `r`, the number of finite primes of `F` that ramify in `K`. -/
noncomputable def numRam (K : CField) : ℕ := Set.ncard {𝔓 | IsRamifiedPrime K 𝔓}

/-- `|d_K|`. -/
noncomputable def absDiscrK (K : CField) : ℝ :=
  |(NumberField.discr K.K : ℝ)|

/-- `|d_F|`. -/
noncomputable def absDiscrF (K : CField) : ℝ :=
  |(NumberField.discr K.F : ℝ)|

end Fields

/-! ## Class numbers, zeta values and discriminants -/

namespace Gap

open NumberField Real

attribute [local instance] numberField_K numberField_F

/-- The inclusion `𝒪_Fˣ → ℂˣ`. -/
noncomputable def unitsFToComplex (K : CField) : (𝓞 K.F)ˣ →* ℂˣ :=
  Units.map (((algebraMap K.F ℂ).comp (algebraMap (𝓞 K.F) K.F) : 𝓞 K.F →+* ℂ) : 𝓞 K.F →* ℂ)

/-- The relative norm `x ↦ x · conj x` on `Kˣ`, with values in `ℂˣ`. -/
noncomputable def relNorm (K : CField) : K.Kˣ →* ℂˣ :=
  Units.map ((algebraMap K.K ℂ : K.K →+* ℂ) : K.K →* ℂ) *
    (Units.map ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ)).comp
      (Units.map ((algebraMap K.K ℂ : K.K →+* ℂ) : K.K →* ℂ))

/-- `𝒪_F^× ∩ N_{K/F}(K^×)`. -/
noncomputable def normFieldUnits (K : CField) : Subgroup (𝓞 K.F)ˣ :=
  (relNorm K).range.comap (unitsFToComplex K)

/-- **S16. Chevalley's ambiguous class number formula** for `K/F`, as an inequality:
`h_F 2^{r+e} ≤ 2 h_K [𝒪_F^× : 𝒪_F^× ∩ N K^×]`. -/
def ChevalleyAmbiguous : Prop :=
  ∀ K : CField, classNumber K.F * 2 ^ (numRam K + sigE K) ≤
    2 * classNumber K.K * (normFieldUnits K).index

/-- **S17.** `ξ_F(1) ≤ ξ_F(2)` for the completed zeta function of a number field `F`, where
`ξ_F(1) = √|d_F| (2π)^{-r₂} ρ_F` and `ξ_F(2) = 2 |d_F| π^{-r₁} (2π)^{-2r₂} ζ_F(2)`. -/
def XiMonotone : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    Real.sqrt |(discr F : ℝ)| * dedekindZeta_residue F / (2 * π) ^ InfinitePlace.nrComplexPlaces F ≤
      2 * |(discr F : ℝ)| * (dedekindZeta F 2).re /
        (π ^ InfinitePlace.nrRealPlaces F * (2 * π) ^ (2 * InfinitePlace.nrComplexPlaces F))

/-- **S18.** `ζ_F(2) ≤ ζ(2)^{[F:ℚ]}`, with `ζ(2) = π²/6`. -/
def DedekindZetaTwoLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (dedekindZeta F 2).re ≤ (π ^ 2 / 6) ^ Module.finrank ℚ F

/-- **S19. Ramified primes divide the relative discriminant**: the product of the norms of the primes
of `K` over the primes of `F` that ramify in `K` is at most `|d_K| / d_F²`. -/
def DedekindRamified : Prop :=
  ∀ K : CField,
    ∏ᶠ 𝔓 ∈ ramSet K, ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) ≤ absDiscrK K / absDiscrF K ^ 2

end Gap

/-! ## Statements for the other fields `K` -/

section Other

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding IsDedekindDomain
open scoped ENNReal Classical

noncomputable section

attribute [local instance] numberField_K numberField_F

/-- **S20. Delange's Tauberian theorem**: if `a_n ≥ 0` and `∑ a_n n^{-s}` converges for `Re s > 1` and
equals `(s-1)^{-ϖ} g(s) + h(s)` there, with `ϖ > 0`, with `g`, `h` holomorphic at every point of
`Re s ≥ 1`, and with `g(1) ≠ 0`, then `∑_{n ≤ y} a_n = (g(1)/Γ(ϖ) + o(1)) y (log y)^{ϖ-1}`. -/
def Delange : Prop :=
  ∀ (a : ℕ → ℝ) (ϖ : ℝ) (g h : ℂ → ℂ), (∀ n, 0 ≤ a n) → 0 < ϖ →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (a n : ℂ)) s) →
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) → (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ h s) →
    g 1 ≠ 0 →
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (a n : ℂ)) s = (s - 1) ^ (-(ϖ : ℂ)) * g s + h s) →
    Tendsto (fun y : ℝ => (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n) / (y * Real.log y ^ (ϖ - 1))) atTop
      (nhds ((g 1).re / Real.Gamma ϖ))

section Hecke

variable (k : Type) [Field k] [NumberField k]

/-- A character of the group of fractional ideals of `k`, given by its values on the nonzero integral
ideals: multiplicative and of absolute value one. -/
def IsIdealChar (υ : Ideal (𝓞 k) → ℂ) : Prop :=
  (∀ 𝔞 𝔟 : Ideal (𝓞 k), 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → υ (𝔞 * 𝔟) = υ 𝔞 * υ 𝔟) ∧ ∀ 𝔞 : Ideal (𝓞 k), 𝔞 ≠ ⊥ → ‖υ 𝔞‖ = 1

/-- A continuous character of `(k ⊗ ℝ)^×`, as a function on `k_ℝ`. -/
def IsInfChar (ω : mixedSpace k → ℂ) : Prop :=
  ContinuousOn ω {x | mixedEmbedding.norm x ≠ 0} ∧
    (∀ x y : mixedSpace k, mixedEmbedding.norm x ≠ 0 → mixedEmbedding.norm y ≠ 0 →
      ω (x * y) = ω x * ω y) ∧
    ∀ x : mixedSpace k, mixedEmbedding.norm x ≠ 0 → ‖ω x‖ = 1

/-- **Grössencharacter of `k` modulo `𝔪`**: `υ((α)) = ω_f(α) ω_∞(α)` for all integers `α ≠ 0` prime to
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

/-- **S21. Hecke's theorem on `L(s, υ)`**: for a Grössencharacter `υ` modulo `𝔪` that is not of the form
`N^{it}`, `L(s, υ)` extends to an entire function without zeros on `Re s = 1`. The project assumes it for
`k = K` and for `k = F`. -/
def HeckeL : Prop :=
  ∀ (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ), 𝔪 ≠ ⊥ → IsGrossen k 𝔪 υ → ¬ IsNormPower k 𝔪 υ →
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → L s = heckeSeries k 𝔪 υ s) ∧
      ∀ s : ℂ, s.re = 1 → L s ≠ 0

/-- **S22. Hecke's theorem on `ζ_k`**: `ζ_k` is meromorphic with a single simple pole at `1`, with
residue `ρ_k`, and has no zero on `Re s = 1`. The project assumes it for `k = K` and for `k = F`. -/
def HeckeZeta : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → dedekindZeta k s = dedekindZeta_residue k / (s - 1) + g s) ∧
    ∀ s : ℂ, s.re = 1 → s ≠ 1 → (dedekindZeta_residue k : ℂ) / (s - 1) + g s ≠ 0

end Hecke

variable (K : CField)

/-- `τ`: complex conjugation restricted to `K`. -/
def tau (K : CField) : K.K ≃+* K.K where
  toFun z := ⟨(starRingEnd ℂ) z, K.conj_mem z z.2⟩
  invFun z := ⟨(starRingEnd ℂ) z, K.conj_mem z z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- The inclusion `F ⊂ K`. -/
def incl (K : CField) : K.F →+* K.K :=
  (IntermediateField.inclusion (realSubfield_le K.K)).toRingHom

/-- The inclusion `𝒪_F ⊂ 𝒪_K`. -/
def inclO (K : CField) : 𝓞 K.F →+* 𝓞 K.K := RingOfIntegers.mapRingHom (incl K)

/-- The relative norm `N = N_{K/F} : K → F`, `N(z) = z · τ z`. -/
def relNorm (K : CField) (z : K.K) : K.F :=
  ⟨(z : ℂ) * (starRingEnd ℂ) (z : ℂ), mul_mem z.2 (K.conj_mem z z.2), by simp [mul_comm]⟩

/-- `N(K^×)`. -/
def normK : Set K.F := {ν | ∃ z : K.K, z ≠ 0 ∧ relNorm K z = ν}

/-- A real place of `F` is *Lorentzian* if a real place of `K` lies above it. -/
def IsLorentzian (K : CField) (ρ : InfinitePlace K.F) : Prop :=
  ∃ σ : InfinitePlace K.K, σ.IsReal ∧ σ.comap (incl K) = ρ

/-- A real place of `F` is *Euclidean* if the place of `K` above it is complex. -/
def IsEuclidean (K : CField) (ρ : InfinitePlace K.F) : Prop := ρ.IsReal ∧ ¬ IsLorentzian K ρ

/-- The finite primes of `F` and of `K`. -/
abbrev PrimeF (K : CField) := IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)
abbrev PrimeK (K : CField) := IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)

/-- The prime `𝔓` of `K` lies over the prime `𝔭` of `F`. -/
def LiesOver (K : CField) (𝔓 : PrimeK K) (𝔭 : PrimeF K) : Prop :=
  𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal

/-- `𝔭` splits in `K`: a prime above it is not stable under `τ`. -/
def IsSplitPrime (K : CField) (𝔭 : PrimeF K) : Prop :=
  ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ ¬ IsConjStablePrime K 𝔓

/-- `𝔭` ramifies in `K` (in the sense of `IsRamifiedPrime`). -/
def IsRamPrime (K : CField) (𝔭 : PrimeF K) : Prop :=
  ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ IsRamifiedPrime K 𝔓

/-- `a ∈ F_v` is a value of the norm form of `K ⊗_F F_v`: with `K = F(δ)`, `τδ = -δ`, the norm form is
`N(x + yδ) = x² + N(δ) y²`. -/
def IsLocalNorm (v : PrimeF K) (a : v.adicCompletion K.F) : Prop :=
  ∃ δ : K.K, δ ≠ 0 ∧ tau K δ = -δ ∧
    ∃ x y : v.adicCompletion K.F, x ^ 2 + ((relNorm K δ : K.F) : v.adicCompletion K.F) * y ^ 2 = a

/-- `a` is a local norm at the infinite place `ρ` of `F`: always at Lorentzian and complex places, and
for `ρ(a) > 0` at Euclidean places. -/
def IsNormAtInf (ρ : InfinitePlace K.F) (a : K.F) : Prop :=
  ∀ h : IsEuclidean K ρ, 0 < (mixedEmbedding K.F a).1 ⟨ρ, h.1⟩

/-- **S23. Hasse's norm theorem** for the quadratic extension `K/F`: `a ∈ F^×` is a norm from `K^×` if
and only if it is a norm at every place of `F`. -/
def HasseNormTheorem : Prop :=
  ∀ a : K.F, a ≠ 0 → (a ∈ normK K ↔
    (∀ v : PrimeF K, IsLocalNorm K v (a : v.adicCompletion K.F)) ∧
      ∀ ρ : InfinitePlace K.F, IsNormAtInf K ρ a)

/-- **S24. The local norms at the finite places**: at a split prime every `a ≠ 0` is a local norm; at an
inert prime `a ≠ 0` is a local norm if and only if `v(a)` is even; at a ramified prime some unit is not a
local norm, `ab` is a local norm if and only if `a` and `b` are both local norms or both not, and all `a`
close to `1` are local norms. -/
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

/-- **S25. The product formula**: for `a ∈ F^×` the places of `F` at which `a` is not a local norm are
finite in number, and their number is even. -/
def SymbolProductFormula : Prop :=
  ∀ a : K.F, a ≠ 0 →
    {v : PrimeF K | ¬ IsLocalNorm K v (a : v.adicCompletion K.F)}.Finite ∧
    Even ({v : PrimeF K | ¬ IsLocalNorm K v (a : v.adicCompletion K.F)}.ncard +
      {ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ a}.ncard)

/-- **S26. Weak approximation** for `F`: `F` is dense in `F_ℝ × ∏_{v ∈ S} F_v` for every finite set `S`
of finite places. -/
def WeakApproximation : Prop :=
  ∀ S : Finset (PrimeF K), DenseRange fun a : K.F =>
    (mixedEmbedding K.F a, fun v : S => (a : v.1.adicCompletion K.F))

/-- **S27. Extension of characters**: a continuous character of a closed subgroup of a locally compact
Hausdorff abelian group extends to a continuous character of the group. -/
def CharacterExtension : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] (H : Subgroup G), IsClosed (H : Set G) → ∀ χ : H →* Circle, Continuous χ →
      ∃ χ' : G →* Circle, Continuous χ' ∧ ∀ h : H, χ' h = χ h

/-- **S28. Density of the characters**: on a compact Hausdorff abelian group the finite linear
combinations of continuous characters are uniformly dense in the continuous functions. -/
def CharactersDense : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (f : G → ℂ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset (G →* Circle)) (c : (G →* Circle) → ℂ), (∀ χ ∈ s, Continuous χ) ∧
        ∀ x : G, ‖f x - ∑ χ ∈ s, c χ * (χ x : ℂ)‖ ≤ ε

/-- **S29. Separation of points**: the continuous characters of a compact Hausdorff abelian group
separate its points. The group is a `Group`, and commutativity is a hypothesis. -/
def CompactAbelianSeparates : Prop :=
  ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [T2Space A], (∀ a b : A, a * b = b * a) → ∀ a : A, a ≠ 1 → ∃ χ : A →ₜ* Circle, χ a ≠ 1

section Primes

variable (k : Type) [Field k] [NumberField k]

theorem finite_primes_le (y : ℝ) :
    {𝔓 : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ y}.Finite := by
  have h := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 k) ⌊y⌋₊
  refine (h.preimage (f := fun 𝔓 : HeightOneSpectrum (𝓞 k) => 𝔓.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro 𝔓 h𝔓
    exact Nat.le_floor h𝔓

/-- The primes of `k` of norm at most `y`. -/
def primesUpTo (y : ℝ) : Finset (HeightOneSpectrum (𝓞 k)) := (finite_primes_le k y).toFinset

/-- **S30. Mertens' theorem for the number field `k`, with Grössencharacters**:
(i) `∑_{N𝔓 ≤ y} 1/N𝔓 = log log y + O(1)` for `y ≥ 3`;
(ii) for every Grössencharacter `υ` modulo `𝔪` that is not of the form `N^{it}` on the ideals prime to `𝔪`
and for every `ε > 0`, the sum of `υ(𝔓)/N𝔓` over the primes `𝔓 ∤ 𝔪` with `N𝔓 ≤ y` is at most
`ε log log y + C_ε` in absolute value, for `y ≥ 3`. The project assumes it for `k = K`. -/
def HeckeMertensWeak : Prop :=
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    |∑ 𝔓 ∈ primesUpTo k y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) - Real.log (Real.log y)| ≤ C) ∧
  ∀ (𝔪 : Ideal (𝓞 k)) (υ : Ideal (𝓞 k) → ℂ), 𝔪 ≠ ⊥ → IsGrossen k 𝔪 υ →
    ¬ IsNormPower k 𝔪 υ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
      ‖∑ 𝔓 ∈ (primesUpTo k y).filter (fun 𝔓 => ¬ 𝔪 ≤ 𝔓.asIdeal),
        υ 𝔓.asIdeal / ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℂ)‖ ≤ ε * Real.log (Real.log y) + C

end Primes

end

end Other

/-! ## The whole list -/

section List

attribute [local instance] numberField_K numberField_F

/-- The statements that depend on a field `K`, for one field. -/
structure ForField (K : CField) : Prop where
  s21K : HeckeL K.K
  s21F : HeckeL K.F
  s22K : HeckeZeta K.K
  s22F : HeckeZeta K.F
  s23 : HasseNormTheorem K
  s24 : LocalSymbols K
  s25 : SymbolProductFormula K
  s26 : WeakApproximation K
  s30 : HeckeMertensWeak K.K

/-- Everything that Theorem D and Corollary E assume of the classical literature. -/
structure All : Prop where
  s1 : HalberstamRichertInequality
  s2 : MertensProduct
  s3 : BesselDecay
  s4 : Gauss.LandauTheorem
  s5 : Gauss.PracharTheorem
  s6 : Gauss.HeckeMertensRayClasses
  s7 : Gauss.MertensOneModFour
  s8 : Gauss.HeckeEquidistribution
  s9 : Gauss.GaussPrimeIdealTheorem
  s10 : Eis.BernaysTheorem
  s11 : Eis.PracharTheorem
  s12 : Eis.HeckeMertensRayClasses
  s13 : Eis.MertensOneModThree
  s14 : Eis.HeckeEquidistribution
  s15 : Eis.EisPrimeIdealTheorem
  s16 : Gap.ChevalleyAmbiguous
  s17 : Gap.XiMonotone
  s18 : Gap.DedekindZetaTwoLe
  s19 : Gap.DedekindRamified
  s20 : Delange
  s27 : CharacterExtension
  s28 : CharactersDense
  s29 : CompactAbelianSeparates
  fields : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ForField K

end List

end Assumed

/-
# Part IV, Proposition `nc:prop:F`: `nc:eq:patterns` (`PF.PatternCount`) from the thickness of
the sets `𝒫_χ`

Paper: `hexagon/part4.tex`, lines 2585-2636 (Steps 2, 3) and 2703-2711 (Step 5).

## Result

  `PFC.patternCount_of_thickChar : ThickChar K → PF.PatternCount K 𝔞`

`PatternCount` is the (P) hypothesis of `PF.propFTypical_of_steps`, `PF.propositionF_of_steps`
(`PFTypical.lean`), as stated there (no change of statement was needed).

## The one hypothesis, (L)

`ThickChar K`: for `M ≥ 1` and every character `χ ≠ 1` of the finite group `𝒢^{(M)}` (`GM K M`),
the set `𝒫_χ` (`Pchi K M χ`) of split primes `𝔭 ∤ M` of `F` with `Re χ([τ𝔓/𝔓]) ≤ 1/2` is thick:
`∑_{𝔭 ∈ 𝒫_χ, N𝔭 ≤ y} 1/N𝔭 ≥ (1/7) log log y - C_χ` (`FibF.IsThick`). This is the first statement
of `nc:eq:Ppsi` for `ψ = χ` (line 2635), which the paper derives from Hecke's theorem
`nc:eq:PIT`: `χ'(𝔠) = χ(τ𝔠/𝔠)` is a character of the ideal class group of `K` on the ideals
prime to `M` (trivial on principal ideals, because `χ` is trivial on `𝒫^{1,(M)}`), it is not
trivial, so `∑_{N𝔓 ≤ y} χ'(𝔓) = o(y/log y)`. Only class group characters occur here: the
Grössencharacters with a component at infinity are needed for `WithinPattern`, not for
`PatternCount`.

## What is proved (no other hypotheses)

* `PFCChar.lean`: orthogonality, the product structure of the character sum over the box
  (`nc:eq:orth` for `ξ̃ = 1`), the bound `|E_𝔭| ≤ √3/2`, and the passage from counts to
  proportions.
* `PFCGroup.lean`: `𝒥^{(M)}`, `𝒢^{(M)}` (finite), the ideals `τ𝔓/𝔓`.
* `PFCFibre.lean`: Step 2, the bijection between `Φ^π_ν/U¹` and the exponent vectors of the box
  with trivial class.
* here: `eExp` (`e_𝔭 = v_𝔭(𝔪_ν)`, computed in `K`), `aExp_add` (`a_𝔓 + a_{τ𝔓} = e_𝔭`),
  `eExp_pos_of_dvdM` (`𝔭 ∣ 𝔪_ν`, in the form `ν ∈ 𝔭𝔫₀` of `FibF.dvdM`, gives `e_𝔭 ≥ 1` for `𝔓`
  over `𝔭`), `exists_index` (a set of representatives of the pairs `{𝔓, τ𝔓}` over the split
  `𝔭 ∤ M` with `e_𝔭 ≥ 1`), `exists_many` (typical `ν`: at least `k₁` of the representatives have
  `Re χ ≤ 1/2`), `pattern_count` (`nc:eq:patterns`, first half, for every pattern that occurs).

## ISSUES

1. **The second claim of Step 1 is not needed for `nc:eq:patterns`, and where it is needed it
   does not need weak approximation.** For a pattern `π` that occurs, with `d_π ∈ Φ^π_ν`, the
   bijection of Step 2 holds with `g_π = 1` and the box written relative to `d_π`
   (`nOrb_eq_card`); its size `∏(e_𝔭 + 1)` does not depend on `π` (`aExp_add`). So the first
   half of `nc:eq:patterns` holds for all patterns that occur, and the second half follows with
   `n_π` = the number of patterns that occur, which is how `PatternCount` is stated. That every
   pattern of the box occurs (line 2711, "In particular every pattern occurs") does need the
   existence of `s ∈ K¹` with prescribed valuations at the split `v ∣ M` (lines 2572-2573,
   2583), which is elementary: take `u ∈ 𝒪_K` with prescribed valuations at the primes above
   `M` (Chinese remainder theorem) and `s = τu/u`. It is used in `PatternAverage`, not here; it
   is proved in `PFCOccur.lean` (`exists_K1_counts`, `pattern_occurs`,
   `patternsOccur_of_thickChar`). So (WA) and local (H90) are not needed for the second claim of
   Step 1; they remain needed for the first claim (density of `κ`), which `WithinPattern` uses.
2. Line 2709: the constant. From `|N_π - B/|𝒢|| ≤ η B/|𝒢|` for all `π` the proof gives
   `|N_π/r_* - 1/n_π| ≤ 2η/((1-η) n_π) ≤ 4η/n_π` for `η ≤ 1/2`, as the paper says
   (`ratio_bound`). Here `η_paper = |𝒢^{(M)}|(√3/2)^{k₁}` is chosen `≤ min(η/4, 1/2)`.
3. Line 2633-2635: `𝒫_ψ` is a set of primes `𝔭` of `F`, defined by a condition on
   `ψ(τ𝔓/𝔓)` for a prime `𝔓` over `𝔭`; the two choices of `𝔓` give conjugate values, so the
   condition `Re ≤ 1/2` does not depend on the choice (`re_gOf_tau`). Fine, but worth a word.
4. No step of Steps 2, 3 (second and third statements of `nc:eq:Ppsi`), 5 (`nc:eq:patterns`)
   fails. `|E_𝔭(ψ)| ≤ √3/2` needs `e_𝔭 ≥ 1` (for `e_𝔭 = 0`, `E_𝔭 = 1`); the paper says
   "`𝔭 ∣ 𝔪_ν`", which is that.

5. `ThickChar` is reduced in `PFCThick.lean` to `Sieve.SplitMertens K` and `CharMertens K`
   (Mertens' theorem twisted by the class character), by the elementary argument behind the
   constant `1/7 < 1/6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFCFibre

open NumberField
open scoped nonZeroDivisors Classical

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

open PartIII PF IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} (𝔞 : FI K) {M : ℕ}

/-! ## The exponents `e_𝔭` -/

/-- `e_𝔭 = v_𝔭(𝔪_ν)`, computed at a prime `𝔓` of `K` over a split `𝔭`:
`v_𝔓(ν) - v_𝔓(𝔞) - v_{τ𝔓}(𝔞)`. -/
def eExp (ν : K.F) (𝔓 : PrimeK K) : ℤ :=
  count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ (incl K ν)) - count K.K 𝔓 𝔞 - count K.K (tauPrime K 𝔓) 𝔞

theorem count_tau_span (𝔓 : PrimeK K) {x : K.K} (hx : x ≠ 0) :
    count K.K (tauPrime K 𝔓) (spanSingleton (𝓞 K.K)⁰ x)
      = count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ (tau K x)) := by
  rw [← tauI_spanSingleton, count_tauI K 𝔓 (spanSingleton_ne_zero_iff.2 hx)]

/-- `a_𝔓 + a_{τ𝔓} = e_𝔭` for `d ∈ Φ_ν`. -/
theorem aExp_add {ν : K.F} (hν : ν ≠ 0) {d : K.K} (hd : d ∈ fibre K 𝔞 ν) (𝔓 : PrimeK K) :
    aExp 𝔞 d 𝔓 + aExp 𝔞 d (tauPrime K 𝔓) = eExp 𝔞 ν 𝔓 := by
  have h0 : d ≠ 0 := fun h => hν (by rw [← hd.2, h, relNorm_zero])
  have hτ : tau K d ≠ 0 := fun h => h0 (by simpa using congrArg (tau K) h)
  unfold aExp eExp
  rw [← hd.2, incl_relNorm, count_span_mul h0 hτ, count_tau_span 𝔓 h0]
  ring

theorem eExp_tau (ν : K.F) (hν : ν ≠ 0) (𝔓 : PrimeK K) :
    eExp 𝔞 ν (tauPrime K 𝔓) = eExp 𝔞 ν 𝔓 := by
  have h0 : incl K ν ≠ 0 := fun h => hν ((incl K).injective (by rw [h, map_zero]))
  unfold eExp
  rw [count_tau_span 𝔓 h0, tau_incl, tauPrime_tauPrime]
  ring

/-! ## `𝔭 ∣ 𝔪_ν` gives `e_𝔭 ≥ 1` -/

theorem incl_mem_of_n0 {x : K.F} (hx : x ∈ n0 K 𝔞) : incl K x ∈ 𝔞 * tauI K 𝔞 := by
  obtain ⟨dn, hdn⟩ : ∃ dn : K.K, dn = ((𝔞.den : 𝓞 K.K) : K.K) := ⟨_, rfl⟩
  have hden : dn ≠ 0 := by
    have := nonZeroDivisors.coe_ne_zero 𝔞.den
    rw [hdn]
    exact_mod_cast this
  have hsm : ∀ (z : 𝓞 K.F) (y : K.K), y ∈ 𝔞 * tauI K 𝔞 →
      incl K (z : K.F) * y ∈ 𝔞 * tauI K 𝔞 := by
    intro z y hy
    have := (↑(𝔞 * tauI K 𝔞) : Submodule (𝓞 K.K) K.K).smul_mem (inclO K z) hy
    rwa [Algebra.smul_def] at this
  -- the generators
  have hgen : ∀ b : 𝓞 K.F, b ∈ Ideal.span (relNormO K '' (𝔞.num : Set (𝓞 K.K))) →
      incl K ((relNorm K dn)⁻¹ * (b : K.F)) ∈ 𝔞 * tauI K 𝔞 := by
    intro b hb
    refine Submodule.span_induction (p := fun (b : 𝓞 K.F) _ =>
      incl K ((relNorm K dn)⁻¹ * ((b : 𝓞 K.F) : K.F)) ∈ 𝔞 * tauI K 𝔞) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : ((w : 𝓞 K.K) : K.K) ∈ ((𝔞.num : Ideal (𝓞 K.K)) : FI K) :=
        (FractionalIdeal.mem_coeIdeal _).2 ⟨w, hw, rfl⟩
      rw [← 𝔞.den_mul_self_eq_num', show algebraMap (𝓞 K.K) K.K 𝔞.den = dn from hdn.symm] at hw'
      obtain ⟨y, hy, hwy⟩ := FractionalIdeal.mem_singleton_mul.1 hw'
      have e : incl K ((relNorm K dn)⁻¹ * ((relNormO K w : 𝓞 K.F) : K.F)) = y * tau K y := by
        rw [coe_relNormO, hwy, relNorm_mul, ← mul_assoc,
          inv_mul_cancel₀ (fun h => hden ((relNorm_eq_zero K).1 h)), one_mul, incl_relNorm]
      rw [e]
      exact FractionalIdeal.mul_mem_mul hy (mem_tauI.2 (by rwa [tau_tau]))
    · simp only [map_zero, mul_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have : incl K ((relNorm K dn)⁻¹ * ((a + b : 𝓞 K.F) : K.F))
          = incl K ((relNorm K dn)⁻¹ * (a : K.F)) + incl K ((relNorm K dn)⁻¹ * (b : K.F)) := by
        push_cast
        rw [mul_add, map_add]
      rw [this]
      exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      have : incl K ((relNorm K dn)⁻¹ * ((a • b : 𝓞 K.F) : K.F))
          = incl K (a : K.F) * incl K ((relNorm K dn)⁻¹ * (b : K.F)) := by
        have e : ((a • b : 𝓞 K.F) : K.F) = (a : K.F) * (b : K.F) := map_mul _ _ _
        rw [← map_mul]
        congr 1
        exact (congrArg (fun t => (relNorm K dn)⁻¹ * t) e).trans (by ring)
      rw [this]
      exact hsm a _ hb
  unfold n0 at hx
  rw [← hdn] at hx
  obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hx
  obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hj
  exact hgen b hb

theorem incl_mem_of_dvdM {𝔭 : PrimeF K} {𝔓 : PrimeK K} (h : LiesOver K 𝔓 𝔭) {ν : K.F}
    (hν : FibF.dvdM K 𝔞 𝔭 ν) : incl K ν ∈ (𝔓.asIdeal : FI K) * (𝔞 * tauI K 𝔞) := by
  unfold FibF.dvdM at hν
  refine FractionalIdeal.mul_induction_on (C := fun x =>
    incl K x ∈ (𝔓.asIdeal : FI K) * (𝔞 * tauI K 𝔞)) hν ?_ ?_
  · intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hi
    rw [map_mul]
    refine FractionalIdeal.mul_mem_mul ?_ (incl_mem_of_n0 𝔞 hj)
    refine (FractionalIdeal.mem_coeIdeal _).2 ⟨inclO K i', ?_, rfl⟩
    have : i' ∈ 𝔓.asIdeal.comap (inclO K) := by rw [h]; exact hi'
    exact this
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- If `𝔭 ∣ 𝔪_ν` (`ν ∈ 𝔭𝔫₀`) and `𝔓` lies over `𝔭`, then `e_𝔭 ≥ 1`. -/
theorem eExp_pos_of_dvdM (h𝔞 : 𝔞 ≠ 0) {𝔭 : PrimeF K} {𝔓 : PrimeK K} (h : LiesOver K 𝔓 𝔭)
    {ν : K.F} (hν0 : ν ≠ 0) (hν : FibF.dvdM K 𝔞 𝔭 ν) : 1 ≤ eExp 𝔞 ν 𝔓 := by
  have h0 : incl K ν ≠ 0 := fun h => hν0 ((incl K).injective (by rw [h, map_zero]))
  have hP : (𝔓.asIdeal : FI K) ≠ 0 := coeIdeal_ne_zero.2 𝔓.ne_bot
  have hτ : tauI K 𝔞 ≠ 0 := tauI_ne_zero K h𝔞
  have h1 := (mem_iff_count _ h0 (mul_ne_zero hP (mul_ne_zero h𝔞 hτ))).1
    (incl_mem_of_dvdM 𝔞 h hν) 𝔓
  rw [count_mul K.K 𝔓 hP (mul_ne_zero h𝔞 hτ), count_mul K.K 𝔓 h𝔞 hτ, count_self,
    count_tauI K 𝔓 h𝔞] at h1
  unfold eExp
  omega

theorem liesOver_tau {𝔭 : PrimeF K} {𝔓 : PrimeK K} (h : LiesOver K 𝔓 𝔭) :
    LiesOver K (tauPrime K 𝔓) 𝔭 := by
  unfold LiesOver at h ⊢
  rw [← h]
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_tauPrime]
  have : tauO K (inclO K a) = inclO K a := RingOfIntegers.ext (tau_incl K _)
  rw [this]

/-! ## Representatives of the pairs `{𝔓, τ𝔓}` -/

/-- A set of representatives of the pairs `{𝔓, τ𝔓}` of primes of `K` over the split primes
`𝔭 ∤ M` of `F` with `e_𝔭 ≠ 0`. -/
theorem exists_index (M : ℕ) {ν : K.F} (hν : ν ≠ 0) :
    ∃ I : Finset (PrimeK K), (∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) ∧ (∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I) ∧
      (∀ 𝔓 ∈ I, eExp 𝔞 ν 𝔓 ≠ 0) ∧
      ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → eExp 𝔞 ν 𝔓 ≠ 0 →
        𝔓 ∈ I ∨ tauPrime K 𝔓 ∈ I := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT (PrimeK K)
  have hfin : {𝔓 : PrimeK K | eExp 𝔞 ν 𝔓 ≠ 0}.Finite := by
    have h1 := finite_factors (K := K.K) (spanSingleton (𝓞 K.K)⁰ (incl K ν))
    have h2 := finite_factors (K := K.K) 𝔞
    rw [Filter.eventually_cofinite] at h1 h2
    refine ((h1.union h2).union (h2.preimage (tauPrimeEquiv K).injective.injOn)).subset ?_
    intro 𝔓 h𝔓
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hcon
    apply h𝔓
    unfold eExp
    have h3 : count K.K (tauPrime K 𝔓) 𝔞 = 0 := hcon.2
    rw [hcon.1.1, hcon.1.2, h3]
    ring
  refine ⟨hfin.toFinset.filter fun 𝔓 => ¬ aboveM K M 𝔓 ∧ 𝔓 < tauPrime K 𝔓, ?_, ?_, ?_, ?_⟩
  · intro 𝔓 h𝔓
    exact (Finset.mem_filter.1 h𝔓).2.1
  · intro 𝔓 h𝔓 h𝔓'
    have h1 := (Finset.mem_filter.1 h𝔓).2.2
    have h2 := (Finset.mem_filter.1 h𝔓').2.2
    rw [tauPrime_tauPrime] at h2
    exact lt_asymm h1 h2
  · intro 𝔓 h𝔓
    exact hfin.mem_toFinset.1 (Finset.mem_filter.1 h𝔓).1
  · intro 𝔓 h1 h2 h3
    rcases lt_trichotomy 𝔓 (tauPrime K 𝔓) with h | h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 h3, h2, h⟩)
    · exact absurd h.symm h1
    · refine Or.inr (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ?_, fun h' => h2 (aboveM_tau.1 h'), ?_⟩)
      · show eExp 𝔞 ν (tauPrime K 𝔓) ≠ 0
        rwa [eExp_tau 𝔞 ν hν]
      · rwa [tauPrime_tauPrime]

/-! ## The sets `𝒫_χ` -/

variable (K M)

/-- `𝒫_χ`: the split primes `𝔭 ∤ M` of `F` with `Re χ([τ𝔓/𝔓]) ≤ 1/2`, `𝔓` a prime over `𝔭`. -/
def Pchi (χ : GM K M →* ℂˣ) : Set (PrimeF K) :=
  {𝔭 | ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ ¬ IsConjStablePrime K 𝔓 ∧ ¬ aboveM K M 𝔓 ∧
    ((χ (gOf K M 𝔓) : ℂˣ) : ℂ).re ≤ 1 / 2}

/-- **(L) Thickness of the sets `𝒫_χ`** (`nc:eq:Ppsi`, first statement, for the characters of
`𝒢^{(M)}`; Hecke): for every `M ≥ 1` and every character `χ ≠ 1` of `𝒢^{(M)}`,
`∑_{𝔭 ∈ 𝒫_χ, N𝔭 ≤ y} 1/N𝔭 ≥ (1/7) log log y - C_χ`. It follows from `nc:eq:PIT` for the
character `𝔠 ↦ χ(τ𝔠/𝔠)` of the ideals of `K` prime to `M`, which is trivial on principal ideals
and not trivial. -/
def ThickChar : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ χ : GM K M →* ℂˣ, χ ≠ 1 → FibF.IsThick K (Pchi K M χ)

variable {K M}

theorem re_gOf_tau (χ : GM K M →* ℂˣ) (𝔓 : PrimeK K) :
    ((χ (gOf K M (tauPrime K 𝔓)) : ℂˣ) : ℂ).re = ((χ (gOf K M 𝔓) : ℂˣ) : ℂ).re := by
  have h := norm_char χ (gOf K M 𝔓)
  rw [gOf_tau, map_inv, Units.val_inv_eq_inv_val, Complex.inv_re,
    Complex.normSq_eq_norm_sq, h, one_pow, _root_.div_one]

/-- For typical `ν`: at least `k₁` of the representatives have `Re χ ≤ 1/2`. -/
theorem exists_many (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν0 : ν ≠ 0) (hν : ν ∈ normSetA K 𝔞)
    {I : Finset (PrimeK K)}
    (hI : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → eExp 𝔞 ν 𝔓 ≠ 0 →
        𝔓 ∈ I ∨ tauPrime K 𝔓 ∈ I)
    (χ : GM K M →* ℂˣ) {k₁ : ℕ} (hty : ν ∉ FibF.fewDiv K 𝔞 (Pchi K M χ) k₁) :
    ∃ T : Finset I, k₁ ≤ T.card ∧ ∀ i ∈ T, ((χ (gOf K M i.1) : ℂˣ) : ℂ).re ≤ 1 / 2 := by
  have h1 : ∃ T : Finset (PrimeF K), k₁ ≤ T.card ∧
      ∀ 𝔭 ∈ T, 𝔭 ∈ Pchi K M χ ∧ FibF.dvdM K 𝔞 𝔭 ν := by
    by_contra hcon
    exact hty ⟨hν, hcon⟩
  obtain ⟨T, hTc, hT⟩ := h1
  have h2 : ∀ 𝔭 ∈ T, ∃ i : I, LiesOver K i.1 𝔭 ∧ ((χ (gOf K M i.1) : ℂˣ) : ℂ).re ≤ 1 / 2 := by
    intro 𝔭 h𝔭
    obtain ⟨⟨𝔓, hov, hst, hab, hre⟩, hdv⟩ := hT 𝔭 h𝔭
    have he := eExp_pos_of_dvdM 𝔞 h𝔞 hov hν0 hdv
    have hne : tauPrime K 𝔓 ≠ 𝔓 := fun e => hst ((tauPrime_eq_iff K 𝔓).1 e)
    rcases hI 𝔓 hne hab (by omega) with h | h
    · exact ⟨⟨𝔓, h⟩, hov, hre⟩
    · exact ⟨⟨tauPrime K 𝔓, h⟩, liesOver_tau hov, by rw [re_gOf_tau]; exact hre⟩
  choose f hf using h2
  refine ⟨T.attach.image fun x => f x.1 x.2, ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    · exact hTc
    · intro x y hxy
      have hx := (hf x.1 x.2).1
      have hy := (hf y.1 y.2).1
      apply Subtype.ext
      apply HeightOneSpectrum.ext
      unfold LiesOver at hx hy
      rw [← hx, ← hy]
      simp only at hxy
      rw [hxy]
  · intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact (hf x.1 x.2).2

/-! ## `nc:eq:patterns` -/

/-- **`nc:eq:patterns`, first half**, for a pattern that occurs: if for every character `χ ≠ 1`
of `𝒢^{(M)}` fewer than `k₁` primes of `𝒫_χ` divide `𝔪_ν` does not hold (`ν` is typical), then
`| |𝒢^{(M)}| |Φ^π_ν/U¹| - |Box'| | ≤ |𝒢^{(M)}| (√3/2)^{k₁} |Box'|`, with
`|Box'| = ∏_{𝔓 ∈ I}(e_𝔭 + 1)`. -/
theorem pattern_count (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν0 : ν ≠ 0) (hν : ν ∈ normSetA K 𝔞)
    {I : Finset (PrimeK K)} (hI1 : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (hI2 : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I)
    (hI3 : ∀ 𝔓 ∈ I, eExp 𝔞 ν 𝔓 ≠ 0)
    (hI4 : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → eExp 𝔞 ν 𝔓 ≠ 0 →
        𝔓 ∈ I ∨ tauPrime K 𝔓 ∈ I)
    {k₁ : ℕ} (hty : ∀ χ : GM K M →* ℂˣ, χ ≠ 1 → ν ∉ FibF.fewDiv K 𝔞 (Pchi K M χ) k₁)
    {d₁ : K.K} (hd₁ : d₁ ∈ fibre K 𝔞 ν) :
    |(Nat.card (GM K M) : ℝ) * (nOrb K 𝔞 M ν (pat K M d₁) : ℝ)
        - ∏ i : I, ((eExp 𝔞 ν i.1 : ℝ) + 1)|
      ≤ (Nat.card (GM K M) : ℝ) * (Real.sqrt 3 / 2) ^ k₁ * ∏ i : I, ((eExp 𝔞 ν i.1 : ℝ) + 1) := by
  have h0 : d₁ ≠ 0 := fun h => hν0 (by rw [← hd₁.2, h, relNorm_zero])
  have ha := aExp_nonneg 𝔞 hd₁.1 h0
  have hadd := aExp_add 𝔞 hν0 hd₁
  have hout : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → 𝔓 ∉ I → tauPrime K 𝔓 ∉ I →
      aExp 𝔞 d₁ 𝔓 + aExp 𝔞 d₁ (tauPrime K 𝔓) = 0 := by
    intro 𝔓 h1 h2 h3 h4
    rw [hadd]
    by_contra hcon
    rcases hI4 𝔓 h1 h2 hcon with h | h
    · exact h3 h
    · exact h4 h
  rw [nOrb_eq_card 𝔞 hν0 hd₁ I hI1 hI2 hout]
  have hprod : ∏ i : I, ((eExp 𝔞 ν i.1 : ℝ) + 1)
      = ∏ i : I, (((aExp 𝔞 d₁ i.1 : ℤ) : ℝ) - ((-aExp 𝔞 d₁ (tauPrime K i.1) : ℤ) : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hadd i.1]
    push_cast
    ring
  rw [hprod]
  refine boxSol_bound (fun i : I => gOf K M i.1) (fun i => ?_) k₁ fun χ hχ => ?_
  · have := ha i.1
    have := ha (tauPrime K i.1)
    omega
  · obtain ⟨T, hTc, hT⟩ := exists_many 𝔞 h𝔞 hν0 hν hI4 χ (hty χ hχ)
    refine ⟨T, hTc, fun i hi => ⟨?_, hT i hi⟩⟩
    have h1 := hI3 i.1 i.2
    rw [← hadd i.1] at h1
    have := ha i.1
    have := ha (tauPrime K i.1)
    omega

variable (K)

/-- **`nc:eq:patterns`** (Steps 2, 3 and 5 of the proof of Proposition `nc:prop:F`) from the
thickness of the sets `𝒫_χ`, `χ ≠ 1` a character of `𝒢^{(M)}`. -/
theorem patternCount_of_thickChar (hT : ThickChar K) : PatternCount K 𝔞 := by
  intro M η hM hη
  set c : ℝ := (Nat.card (GM K M) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Nat.card_pos
  set η' : ℝ := min (η / 4) (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by norm_num)
  have hr1 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (div_pos hη'0 hc0) hr1
  have hk₁' : c * (Real.sqrt 3 / 2) ^ k₁ ≤ η' := by
    have := (lt_div_iff₀ hc0).1 hk₁
    linarith
  refine ⟨((Finset.univ : Finset (GM K M →* ℂˣ)).erase 1).image (Pchi K M), k₁, ?_, ?_⟩
  · intro P hP
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hP
    exact hT M hM χ (Finset.ne_of_mem_erase hχ)
  intro ν hν htyp π hπ
  have hty : ∀ χ : GM K M →* ℂˣ, χ ≠ 1 → ν ∉ FibF.fewDiv K 𝔞 (Pchi K M χ) k₁ := fun χ hχ =>
    htyp _ (Finset.mem_image.2 ⟨χ, Finset.mem_erase.2 ⟨hχ, Finset.mem_univ _⟩, rfl⟩)
  obtain ⟨y, hy, hy0, hyν⟩ := id hν
  have hν0 : ν ≠ 0 := by
    rw [← hyν]
    exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  have h𝔞 : 𝔞 ≠ 0 := fun h => hy0 (by rwa [h, FractionalIdeal.mem_zero_iff] at hy)
  obtain ⟨I, hI1, hI2, hI3, hI4⟩ := exists_index 𝔞 M hν0
  set B : ℝ := ∏ i : I, ((eExp 𝔞 ν i.1 : ℝ) + 1) with hB
  have hB0 : 0 < B := by
    refine Finset.prod_pos fun i _ => ?_
    have h1 := aExp_add 𝔞 hν0 (⟨hy, hyν⟩ : y ∈ fibre K 𝔞 ν) i.1
    have h2 := aExp_nonneg 𝔞 hy hy0 i.1
    have h3 := aExp_nonneg 𝔞 hy hy0 (tauPrime K i.1)
    have : (0 : ℝ) ≤ (eExp 𝔞 ν i.1 : ℝ) := by
      have : 0 ≤ eExp 𝔞 ν i.1 := by omega
      exact_mod_cast this
    linarith
  have hfin := finite_pats (𝔞 := 𝔞) M ν
  set Pt := hfin.toFinset with hPt
  have hmem : ∀ d ∈ fibre K 𝔞 ν, pat K M d ∈ Pt := fun d hd =>
    hfin.mem_toFinset.2 ⟨d, hd, rfl⟩
  have hcard : ((pats K 𝔞 M ν).ncard : ℝ) = (Pt.card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  have hcount : ∀ π ∈ Pt, |c * (nOrb K 𝔞 M ν π : ℝ) - B| ≤ η' * B := by
    intro π hπ
    obtain ⟨d, hd, rfl⟩ := hfin.mem_toFinset.1 hπ
    refine (pattern_count 𝔞 h𝔞 hν0 hν hI1 hI2 hI3 hI4 hty hd).trans ?_
    exact mul_le_mul_of_nonneg_right hk₁' hB0.le
  have hr : (rStar K 𝔞 ν : ℝ) = ∑ π ∈ Pt, (nOrb K 𝔞 M ν π : ℝ) := by
    rw [rStar_split M ν Pt hmem]; push_cast; rfl
  have := ratio_bound Pt (fun π => (nOrb K 𝔞 M ν π : ℝ)) hc0 hB0 hη'0.le (min_le_right _ _)
    hcount hr π (hfin.mem_toFinset.2 hπ)
  rw [hcard]
  refine this.trans ?_
  have hn0 : (0 : ℝ) < Pt.card := by
    exact_mod_cast Finset.card_pos.2 ⟨π, hfin.mem_toFinset.2 hπ⟩
  exact div_le_div_of_nonneg_right (by linarith [min_le_left (η / 4) (1 / 2 : ℝ)]) hn0.le

end
end PFC
end PartIV
end ArithmeticRigidity

import Mathlib
import ArithmeticRigidity.PartIII.ClassNumberForm

open NumberField NumberField.Units NumberField.InfinitePlace

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

/-! ## Elementary: Euler's function -/

theorem odd_le_totient_sq : ∀ n : ℕ, Odd n → n ≤ n.totient ^ 2 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h
        exact absurd hodd (Nat.not_odd_iff_even.2 (Nat.even_pow.2 ⟨even_two, hk.ne'⟩))
      · have := hp.two_le
        obtain ⟨m, hm⟩ := h
        omega
    rw [Nat.totient_prime_pow hp hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      simp only [show q + 3 - 1 = q + 2 by omega]
      nlinarith
    calc p ^ (j + 1) = p ^ j * p := pow_succ _ _
      _ ≤ (p ^ j) ^ 2 * (p - 1) ^ 2 := by
        apply Nat.mul_le_mul _ h1
        have : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
        nlinarith
      _ = (p ^ j * (p - 1)) ^ 2 := by ring
  | zero => intro h; simp at h
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    rw [Nat.odd_mul] at hodd
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hodd.1) (ihb hodd.2)

theorem le_two_mul_totient_sq (n : ℕ) (hn : n ≠ 0) : n ≤ 2 * n.totient ^ 2 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [Nat.totient_mul hcop, mul_pow]
  have h1 := odd_le_totient_sq m hm
  have h2 : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_two hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show 2 - 1 = 1 by rfl, mul_one]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      nlinarith
  calc 2 ^ k * m ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2 h1
    _ = _ := by ring

theorem totient_le_four (w : ℕ) (hw : w ≠ 0) (h : w.totient ≤ 4) : w ≤ 12 := by
  have h1 := le_two_mul_totient_sq w hw
  have h2 : w ≤ 32 := by nlinarith
  revert h
  interval_cases w <;> decide

theorem totient_le_six (w : ℕ) (hw : w ≠ 0) (h : w.totient ≤ 6) : w ≤ 18 := by
  have h1 := le_two_mul_totient_sq w hw
  have h2 : w ≤ 72 := by nlinarith
  revert h
  interval_cases w <;> decide

set_option maxRecDepth 100000 in
theorem totient_le_eight (w : ℕ) (hw : w ≠ 0) (h : w.totient ≤ 8) : w ≤ 30 := by
  have h1 := le_two_mul_totient_sq w hw
  have h2 : w ≤ 128 := by nlinarith
  revert h
  interval_cases w <;> decide

/-! ## Roots of unity: `φ(w) ≤ 2g` -/

/-- `φ(w) ≤ [K : ℚ]` for the number `w` of roots of unity of a number field `K`
(`ℚ(ζ_w) ⊆ K`). -/
theorem totient_torsionOrder_le (L : Type*) [Field L] [NumberField L] :
    (torsionOrder L).totient ≤ Module.finrank ℚ L := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion L, orderOf μ = torsionOrder L :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  have h := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hμ hμ
    (by rw [Nat.lcm_self]; exact Polynomial.cyclotomic.irreducible_rat (torsionOrder_pos L))
  rwa [Nat.lcm_self] at h

theorem totient_torsionOrder_le_two_mul_degF (K : CField) :
    (torsionOrder K.K).totient ≤ 2 * degF K := by
  have := totient_torsionOrder_le K.K
  rwa [finrank_K_eq] at this

/-! ## The ramified primes -/

/-- The set of primes `𝔓` of `K` over the primes of `F` that ramify in `K`; `r = numRam K` is
its cardinality. -/
def ramSet (K : CField) : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) :=
  {𝔓 | IsRamifiedPrime K 𝔓}

theorem numRam_eq (K : CField) : numRam K = (ramSet K).ncard := rfl

/-- Only finitely many primes ramify: a ramified `𝔓` contains `conj x - x` for every integer
`x` of `K`, and `K` has an integer that is not real. (So `numRam`, an `ncard`, is the true
number of ramified primes.) -/
theorem ramSet_finite (K : CField) : (ramSet K).Finite := by
  rcases Set.eq_empty_or_nonempty (ramSet K) with h | ⟨𝔓₀, h𝔓₀⟩
  · rw [h]; exact Set.finite_empty
  -- an integer of `K` that is not real
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 K.K, (starRingEnd ℂ) ((x : K.K) : ℂ) ≠ ((x : K.K) : ℂ) := by
    obtain ⟨z, hz, hzim⟩ := K.not_real
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) (⟨z, hz⟩ : K.K)
    by_contra hcon
    push Not at hcon
    apply hzim
    have hz' : z = ((a : K.K) : ℂ) / ((b : K.K) : ℂ) := by
      have := congrArg (fun t : K.K => (t : ℂ)) hab
      simpa using this.symm
    have : (starRingEnd ℂ) z = z := by
      rw [hz', map_div₀, hcon a, hcon b]
    exact Complex.conj_eq_iff_im.1 this
  obtain ⟨y₀, hy₀mem, hy₀⟩ := h𝔓₀ x
  have hy₀ne : y₀ ≠ 0 := by
    rintro rfl
    apply hx
    have : (0 : ℂ) = (starRingEnd ℂ) ((x : K.K) : ℂ) - ((x : K.K) : ℂ) := by simpa using hy₀
    linear_combination -this
  have hspan : Ideal.span {y₀} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hy₀ne
  refine (Ideal.finite_factors hspan).subset fun 𝔓 h𝔓 => ?_
  obtain ⟨y, hymem, hy⟩ := h𝔓 x
  have hyy : y = y₀ := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    exact hy.trans hy₀.symm
  show 𝔓.asIdeal ∣ Ideal.span {y₀}
  rw [Ideal.dvd_span_singleton]
  exact hyy ▸ hymem

/-! ## The hypotheses

Two statements of the literature about class numbers and discriminants, two about zeta
functions, one step about the Euler product `E`, and two numerical statements about explicit
fields. -/

/-- **Genus bound** (Lemma `qr:lem:52`, in the sharpened form of Remark `qr:rem:shortgap`):
`h_K / h_F ≥ Q 2^{r-1}`. It follows from Chevalley's ambiguous class number formula (Ch),
`|Cl_K^G| = h_F 2^{r+g} / (2 [U : U ∩ N K^×])`, and `[U : U ∩ N K^×] ≤ 2^g / Q`. -/
def GenusBound : Prop :=
  ∀ (K : CField) (hK : IsCM K),
    (hasseQ K hK : ℝ) * 2 ^ numRam K * classNumber K.F ≤ 2 * classNumber K.K

/-- **Dedekind's discriminant theorem**, the half that is used: every prime of `F` that ramifies
in `K` divides the relative discriminant `𝔡`, so `∏_{𝔭 ramified} N𝔭 ≤ N𝔡 = |d_K| / d_F²`
(with `N𝔓 = N𝔭` for the prime `𝔓` of `K` over a ramified `𝔭`). Stated for every `CField`
(`K/F` is a quadratic extension in every signature). -/
def DedekindRamified : Prop :=
  ∀ K : CField,
    ∏ᶠ 𝔓 ∈ ramSet K, ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) ≤ absDiscrK K / absDiscrF K ^ 2

/-- The Euler product `E` of `Statements.lean` converges, in the form that is used: it is at
least its finite subproduct over the ramified primes. (Every factor is `≥ 1`; the statement
fails only if the `tprod` is the junk value `1` of a divergent product.) Proved in
`EulerE.lean` (`eulerERamified`). -/
def EulerERamified : Prop :=
  ∀ K : CField,
    ∏ᶠ 𝔓 ∈ ramSet K, (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ ≤ eulerE K

/-- **(Ξ) at `s = 1, 2`** (Lemma `nc:lem:residue`, first inequality): for every number field,
`ρ ≤ 2 √|d| ζ(2) / (π^{r₁} (2π)^{r₂})`. This is `ξ(1) ≤ ξ(2)` for the completed zeta function
`ξ(s) = s(s-1)|d|^{s/2} (π^{-s/2}Γ(s/2))^{r₁} ((2π)^{-s}Γ(s))^{r₂} ζ(s)`, which increases on
`[1, ∞)` (it is `ξ(1/2 + t)`-even with nonnegative Taylor coefficients at `1/2`). -/
def XiResidueBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L],
    dedekindZeta_residue L * (Real.pi ^ nrRealPlaces L * (2 * Real.pi) ^ nrComplexPlaces L) ≤
      2 * Real.sqrt |(discr L : ℝ)| * (dedekindZeta L 2).re

/-- `ζ_L(2) ≤ ζ(2)^{[L:ℚ]} = (π²/6)^{[L:ℚ]}` (Euler products: the primes `𝔭` above `p` have
`N𝔭 = p^{f_𝔭}`, `∑ f_𝔭 ≤ [L:ℚ]`, and `(1 - p^{-2f})⁻¹ ≤ (1 - p⁻²)^{-f}`). -/
def ZetaTwoBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L],
    (dedekindZeta L 2).re ≤ (Real.pi ^ 2 / 6) ^ Module.finrank ℚ L

/-- **The case `g = 1`** (proof of Theorem `qr:thm:C`): for an imaginary quadratic field other
than `ℚ(√-3)`, `ℚ(i)`: `w = 2` and `T E_in = 2^{-r} √|d_K| E ≥ 1.5434` (the minimum of
`∏ t'(p)` is `t'(7) = 1.54335` at `d_K = -7`). Stated with the constant `1.5`, which suffices,
as `1.5 · 2^r · w ≤ 2 √|d_K| E / d_F` (`d_F = 1`). Proved in `GapCMQuadratic.lean` from
`DedekindRamified` and the convergence of `E`. -/
def ImagQuadraticRamification : Prop :=
  ∀ K : CField, IsCM K → degF K = 1 → K.K ≠ Qω → K.K ≠ Qi →
    1.5 * 2 ^ numRam K * (torsionOrder K.K : ℝ) ≤
      2 * (Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K)

/-- **Three real quadratic fields.** A quartic CM field with `w ≥ 8` is `ℚ(ζ₈)`, `ℚ(ζ₅)` or
`ℚ(ζ₁₂)`, and `F` is `ℚ(√2)`, `ℚ(√5)` or `ℚ(√3)`; for these `√d_F / ρ_F = d_F / (2 h_F R_F)` is
`8 / (2 log(1+√2)) = 4.538`, `5 / (2 log((1+√5)/2)) = 5.195`, `12 / (2 log(2+√3)) = 4.556`. -/
def QuarticCyclotomicResidue : Prop :=
  ∀ K : CField, IsCM K → degF K = 2 → 8 ≤ torsionOrder K.K →
    3.5 ≤ Real.sqrt (absDiscrF K) / residueF K

/-! ## The ramified primes contribute a factor at least `1` -/

theorem two_le_sqrt_mul (N : ℝ) (hN : 2 ≤ N) : 2 ≤ Real.sqrt N * (1 - N⁻¹)⁻¹ := by
  have hN0 : 0 < N := by linarith
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg N
  have hs2 : s ^ 2 = N := Real.sq_sqrt hN0.le
  have h1 : (1 - N⁻¹)⁻¹ = N / (N - 1) := by
    field_simp
  rw [h1, ← mul_div_assoc, le_div_iff₀ (by linarith), ← hs2]
  rcases le_or_gt s 2 with h | h
  · nlinarith [mul_nonneg hs0 (sq_nonneg (s - 1))]
  · nlinarith [mul_pos (pow_pos (by linarith : 0 < s) 2) (by linarith : 0 < s - 2)]

/-- If `c ≤ √N / (1 - N⁻¹)` for all `N ≥ 2`, then `c^r ≤ √N𝔡 · E`: from Dedekind's discriminant
theorem and the convergence of `E`. -/
theorem ramifiedFactorBound_gen (hD : DedekindRamified) (hE : EulerERamified) (K : CField)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ N : ℝ, 2 ≤ N → c ≤ Real.sqrt N * (1 - N⁻¹)⁻¹) :
    c ^ numRam K ≤ Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K := by
  classical
  have hfin := ramSet_finite K
  have hD' := hD K
  have hE' := hE K
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin] at hD' hE'
  rw [numRam_eq, Set.ncard_eq_toFinset_card _ hfin]
  set S := hfin.toFinset
  have hdF := absDiscrF_pos K
  have hdK := absDiscrK_pos K
  set P := ∏ 𝔓 ∈ S, Real.sqrt ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hP2 : P ^ 2 = ∏ 𝔓 ∈ S, ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) := by
    rw [hP, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun 𝔓 _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have hPle : P ≤ Real.sqrt (absDiscrK K) / absDiscrF K := by
    have h1 : P ^ 2 ≤ (Real.sqrt (absDiscrK K) / absDiscrF K) ^ 2 := by
      rw [hP2, div_pow, Real.sq_sqrt hdK.le]; exact hD'
    exact (pow_le_pow_iff_left₀ hP0 (by positivity) two_ne_zero).1 h1
  have hEpos : 0 ≤ ∏ 𝔓 ∈ S, (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ :=
    Finset.prod_nonneg fun 𝔓 _ => zero_le_one.trans (one_le_eulerFactor K 𝔓)
  calc c ^ S.card = ∏ _𝔓 ∈ S, c := by rw [Finset.prod_const]
    _ ≤ ∏ 𝔓 ∈ S, (Real.sqrt ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) *
          (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹) := by
        refine Finset.prod_le_prod₀ (fun _ _ => hc0) fun 𝔓 _ => ?_
        exact hc _ (by exact_mod_cast two_le_absNorm K 𝔓)
    _ = P * ∏ 𝔓 ∈ S, (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ := Finset.prod_mul_distrib
    _ ≤ Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K :=
        mul_le_mul hPle hE' hEpos (by positivity)

/-- `T E_in ≥ 1`: `2^r ≤ √N𝔡 · E` (each ramified prime contributes
`√N𝔭 / (1 - N𝔭⁻¹) ≥ 2`). -/
theorem ramifiedFactorBound (hD : DedekindRamified) (hE : EulerERamified) (K : CField) :
    (2 : ℝ) ^ numRam K ≤ Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K :=
  ramifiedFactorBound_gen hD hE K 2 (by norm_num) two_le_sqrt_mul

/-! ## The inequality of Remark `qr:rem:shortgap` -/

/-- From Lemma `qr:lem:51` and the genus bound: `κ_K² ≥ (2/w)(1/π)(8/π)^g · (T E_in) · Ψ_F`,
with `T E_in = √N𝔡 E / 2^r` and `Ψ_F = √d_F / ρ_F`. The unit index `Q` has cancelled. -/
theorem kappa_sq_ge (hG : GenusBound) (K : CField) (hK : IsCM K) :
    2 * ((8 / Real.pi) ^ degF K / Real.pi) *
      (Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K / 2 ^ numRam K) /
      (torsionOrder K.K : ℝ) * (Real.sqrt (absDiscrF K) / residueF K) ≤ kappa K ^ 2 := by
  have hpi := Real.pi_pos
  have hdK := absDiscrK_pos K
  have hdF := absDiscrF_pos K
  have hsK : 0 < Real.sqrt (absDiscrK K) := Real.sqrt_pos.2 hdK
  have hsF : 0 < Real.sqrt (absDiscrF K) := Real.sqrt_pos.2 hdF
  have hρF := residueF_pos K
  have hhK : (0 : ℝ) < classNumber K.K := Nat.cast_pos.2 (classNumber_pos _)
  have hhF : (0 : ℝ) < classNumber K.F := Nat.cast_pos.2 (classNumber_pos _)
  have hw : (0 : ℝ) < torsionOrder K.K := Nat.cast_pos.2 (torsionOrder_pos _)
  have hQ : (0 : ℝ) < hasseQ K hK := by
    rcases hasseQ_eq_one_or_two K hK with h | h <;> rw [h] <;> norm_num
  have hE : 0 < eulerE K := zero_lt_one.trans_le (one_le_eulerE K)
  have hgen := hG K hK
  have h4 : (4 : ℝ) ^ (1 - (numRam K : ℤ)) = 4 / ((2 : ℝ) ^ numRam K) ^ 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [kappa_sq_classNumberForm K hK, h4]
  set t : ℝ := 2 ^ numRam K with ht
  have htpos : 0 < t := by positivity
  set A : ℝ := (8 / Real.pi) ^ degF K / Real.pi with hA
  have hApos : 0 < A := by positivity
  have key : 4 / t ^ 2 * A * (Real.sqrt (absDiscrK K) / absDiscrF K) *
      ((classNumber K.K : ℝ) / classNumber K.F) * eulerE K /
      (hasseQ K hK * torsionOrder K.K) * (Real.sqrt (absDiscrF K) / residueF K) =
      (2 * A * (Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K / t) / (torsionOrder K.K : ℝ) *
        (Real.sqrt (absDiscrF K) / residueF K)) *
      (2 * classNumber K.K / (hasseQ K hK * t * classNumber K.F)) := by
    field_simp
    norm_num
  rw [key]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [one_le_div (by positivity)]
  exact hgen

/-- Lemma `nc:lem:residue` for the totally real field `F`: `Ψ_F = √d_F/ρ_F ≥ (6/π)^g / 2`. -/
theorem psi_ge (hXi : XiResidueBound) (hZ : ZetaTwoBound) (K : CField) (hK : IsCM K) :
    (6 / Real.pi) ^ degF K / 2 ≤ Real.sqrt (absDiscrF K) / residueF K := by
  have hpi := Real.pi_pos
  have hρ := residueF_pos K
  have h1 := hXi K.F
  have h2 : (dedekindZeta K.F 2).re ≤ (Real.pi ^ 2 / 6) ^ degF K := hZ K.F
  rw [nrRealPlaces_F K hK, show nrComplexPlaces K.F = 0 from hK.2, pow_zero, mul_one] at h1
  set Z : ℝ := (Real.pi ^ 2 / 6) ^ degF K with hZdef
  have hZpos : 0 < Z := by positivity
  have h3 : residueF K * Real.pi ^ degF K ≤ 2 * Real.sqrt (absDiscrF K) * Z :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (6 / Real.pi) ^ degF K * Z = Real.pi ^ degF K := by
    rw [hZdef, ← mul_pow]
    congr 1
    field_simp
  rw [div_le_div_iff₀ two_pos hρ]
  have h5 : (6 / Real.pi) ^ degF K * residueF K * Z ≤ Real.sqrt (absDiscrF K) * 2 * Z := by
    calc (6 / Real.pi) ^ degF K * residueF K * Z
        = residueF K * ((6 / Real.pi) ^ degF K * Z) := by ring
      _ = residueF K * Real.pi ^ degF K := by rw [h4]
      _ ≤ 2 * Real.sqrt (absDiscrF K) * Z := h3
      _ = Real.sqrt (absDiscrF K) * 2 * Z := by ring
  exact le_of_mul_le_mul_right h5 hZpos

/-! ## Numerical lemmas -/

theorem core_bound {A M w Ψ a m ψ c : ℝ} (hw : 0 < w) (ha0 : 0 ≤ a) (ha : a ≤ A) (hm0 : 0 ≤ m)
    (hm : m ≤ M) (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ Ψ) (h : c * w ≤ 2 * a * m * ψ) :
    c ≤ 2 * A * M / w * Ψ := by
  have h1 : 2 * a * m * ψ ≤ 2 * A * M * Ψ := by
    have : a * m ≤ A * M := mul_le_mul ha hm hm0 (ha0.trans ha)
    have h2 : a * m * ψ ≤ A * M * Ψ :=
      mul_le_mul this hψ hψ0 (mul_nonneg (ha0.trans ha) (hm0.trans hm))
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  linarith

theorem a_le (g : ℕ) : (8 / 3.15) ^ g / 3.15 ≤ (8 / Real.pi) ^ g / Real.pi := by
  have hpi := Real.pi_pos
  have h := Real.pi_lt_d2
  have h1 : (8 / 3.15 : ℝ) ≤ 8 / Real.pi := by
    apply div_le_div_of_nonneg_left (by norm_num) hpi h.le
  apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h1 g) hpi h.le

theorem psi_le (g : ℕ) : (6 / 3.15) ^ g / 2 ≤ (6 / Real.pi) ^ g / 2 := by
  have hpi := Real.pi_pos
  have h := Real.pi_lt_d2
  have h1 : (6 / 3.15 : ℝ) ≤ 6 / Real.pi := by
    apply div_le_div_of_nonneg_left (by norm_num) hpi h.le
  apply div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 g) (by norm_num)

theorem pow_ge_large (g : ℕ) (hg : 5 ≤ g) :
    29 * (g : ℝ) ^ 2 ≤ (8 / 3.15) ^ g * (6 / 3.15) ^ g := by
  rw [← mul_pow]
  induction g, hg using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : (4.8 : ℝ) ≤ 8 / 3.15 * (6 / 3.15) := by norm_num
    have h0 : (0 : ℝ) ≤ 29 * (n : ℝ) ^ 2 := by positivity
    calc 29 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 29 * (n : ℝ) ^ 2 * 4.8 := by
          push_cast
          nlinarith
      _ ≤ (8 / 3.15 * (6 / 3.15)) ^ n * (8 / 3.15 * (6 / 3.15)) :=
          mul_le_mul ih hx (by norm_num) (h0.trans ih)

/-! ## The gap for CM fields -/

/-- **The gap for CM fields, squared**: `κ_K² ≥ 1.1364 > 1.066²` for every CM field other than
`ℚ(√-3)` and `ℚ(i)`, by the route of Remark `qr:rem:shortgap`. -/
theorem cmGap_sq_of (hG : GenusBound) (hD : DedekindRamified) (hE : EulerERamified)
    (hXi : XiResidueBound) (hZ : ZetaTwoBound) (hQuad : ImagQuadraticRamification)
    (hCyc : QuarticCyclotomicResidue) (K : CField) (hK : IsCM K) (h1 : K.K ≠ Qω)
    (h2 : K.K ≠ Qi) : 1.1364 ≤ kappa K ^ 2 := by
  refine le_trans ?_ (kappa_sq_ge hG K hK)
  have hram := ramifiedFactorBound hD hE K
  have hΨ := psi_ge hXi hZ K hK
  have hφ := totient_torsionOrder_le_two_mul_degF K
  have hw0 : torsionOrder K.K ≠ 0 := torsionOrder_ne_zero K.K
  have hwpos : (0 : ℝ) < torsionOrder K.K := Nat.cast_pos.2 (torsionOrder_pos _)
  have heven := even_torsionOrder K.K
  have hg := degF_pos K
  have ht : (0 : ℝ) < 2 ^ numRam K := by positivity
  have hM : (1 : ℝ) ≤ Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K / 2 ^ numRam K := by
    rw [one_le_div ht]; exact hram
  have ha := a_le (degF K)
  have hψ := (psi_le (degF K)).trans hΨ
  have ha0 : (0 : ℝ) ≤ (8 / 3.15) ^ degF K / 3.15 := by positivity
  have hψ0 : (0 : ℝ) ≤ (6 / 3.15) ^ degF K / 2 := by positivity
  generalize hwdef : torsionOrder K.K = w at *
  generalize hgdef : degF K = g at *
  rcases Nat.lt_or_ge g 5 with hg5 | hg5
  · interval_cases g
    · -- g = 1
      have hq := hQuad K hK hgdef h1 h2
      rw [hwdef] at hq
      have hm : 1.5 * (w : ℝ) / 2 ≤
          Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K / 2 ^ numRam K := by
        rw [le_div_iff₀ ht]; linarith
      refine core_bound hwpos ha0 ha (by positivity) hm hψ0 hψ ?_
      nlinarith
    · -- g = 2
      have hw12 : w ≤ 12 := totient_le_four w hw0 (by omega)
      rcases Nat.lt_or_ge w 7 with hw6 | hw7
      · have hwr : (w : ℝ) ≤ 6 := by exact_mod_cast (by omega : w ≤ 6)
        refine core_bound hwpos ha0 ha zero_le_one hM hψ0 hψ ?_
        norm_num
        nlinarith
      · have hw8 : 8 ≤ w := by
          obtain ⟨k, hk⟩ := heven
          omega
        have hc := hCyc K hK hgdef (by rw [hwdef]; exact hw8)
        have hwr : (w : ℝ) ≤ 12 := by exact_mod_cast hw12
        refine core_bound hwpos ha0 ha zero_le_one hM (by norm_num) hc ?_
        norm_num
        nlinarith
    · -- g = 3
      have hw18 : w ≤ 18 := totient_le_six w hw0 (by omega)
      have hwr : (w : ℝ) ≤ 18 := by exact_mod_cast hw18
      refine core_bound hwpos ha0 ha zero_le_one hM hψ0 hψ ?_
      norm_num
      nlinarith
    · -- g = 4
      have hw30 : w ≤ 30 := totient_le_eight w hw0 (by omega)
      have hwr : (w : ℝ) ≤ 30 := by exact_mod_cast hw30
      refine core_bound hwpos ha0 ha zero_le_one hM hψ0 hψ ?_
      norm_num
      nlinarith
  · -- g ≥ 5
    have hw8 : w ≤ 8 * g ^ 2 := by
      have h := le_two_mul_totient_sq w hw0
      have : w.totient ^ 2 ≤ (2 * g) ^ 2 := Nat.pow_le_pow_left hφ 2
      nlinarith
    have hwr : (w : ℝ) ≤ 8 * (g : ℝ) ^ 2 := by exact_mod_cast hw8
    have hp := pow_ge_large g hg5
    refine core_bound hwpos ha0 ha zero_le_one hM hψ0 hψ ?_
    have e : 2 * ((8 / 3.15 : ℝ) ^ g / 3.15) * 1 * ((6 / 3.15) ^ g / 2) =
        (8 / 3.15) ^ g * (6 / 3.15) ^ g / 3.15 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    have hg2 : (0 : ℝ) ≤ (g : ℝ) ^ 2 := by positivity
    nlinarith

/-- **Theorem `qr:thm:C`, first sentence** (`CMGap` of `Statements.lean`): `κ_K ≥ 1.066` for
every CM field other than `ℚ(√-3)` and `ℚ(i)`, from the seven hypotheses above. -/
theorem cmGap_of (hG : GenusBound) (hD : DedekindRamified) (hE : EulerERamified)
    (hXi : XiResidueBound) (hZ : ZetaTwoBound) (hQuad : ImagQuadraticRamification)
    (hCyc : QuarticCyclotomicResidue) : CMGap := by
  intro K hK h1 h2
  have h := cmGap_sq_of hG hD hE hXi hZ hQuad hCyc K hK h1 h2
  have h0 := kappa_nonneg K
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

theorem cmGapWeak_of (hG : GenusBound) (hD : DedekindRamified) (hE : EulerERamified)
    (hXi : XiResidueBound) (hZ : ZetaTwoBound) (hQuad : ImagQuadraticRamification)
    (hCyc : QuarticCyclotomicResidue) : CMGapWeak := fun K hK h1 h2 =>
  lt_of_lt_of_le (by norm_num) (cmGap_of hG hD hE hXi hZ hQuad hCyc K hK h1 h2)

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms cmGap_of
end AxiomCheck

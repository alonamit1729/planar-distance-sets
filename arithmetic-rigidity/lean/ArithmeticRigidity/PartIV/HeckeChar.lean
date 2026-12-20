import ArithmeticRigidity.PartIV.HeckeSplit
import ArithmeticRigidity.PartIV.PFCThick

/-!
# `PFC.CharMertens K` and `PFC.ThickChar K` from `HeckeMertensWeak K.K`

`𝔠 ↦ χ([τ𝔠/𝔠])` is a Grössencharacter mod `(M)` with trivial `ω_f`, `ω_∞`
(`isGrossen_wChar`), not a norm power for `χ ≠ 1` (`not_normPower_wChar`). `charMertens`,
`thickChar`. No hypotheses left; no issues.
-/

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII Sieve PF PFC HeightOneSpectrum FractionalIdeal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Generic lemmas -/

section Generic

variable {k : Type} [Field k] [NumberField k]

theorem one_apply_of_coprime {𝔪 : Ideal (𝓞 k)} {α : 𝓞 k} (h : IsCoprime (Ideal.span {α}) 𝔪) :
    (1 : MulChar (𝓞 k ⧸ 𝔪) ℂ) (Ideal.Quotient.mk 𝔪 α) = 1 := by
  apply MulChar.one_apply
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔪 c) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq]
  have : α * c - 1 = -j := by rw [← hij]; ring
  rw [this]
  exact neg_mem hj

theorem wChar_pow_eq_one {w : HeightOneSpectrum (𝓞 k) → ℂˣ} {n : ℕ} (hw : ∀ 𝔓, w 𝔓 ^ n = 1)
    (𝔠 : Ideal (𝓞 k)) : wChar w 𝔠 ^ n = 1 := by
  unfold wChar
  rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj]
  refine finprod_induction (p := fun u : ℂˣ => u ^ n = 1) (one_pow n) ?_ ?_
  · intro a b ha hb
    rw [mul_pow, ha, hb, mul_one]
  · intro 𝔓
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw, one_zpow]

theorem coprime_prime {𝔪 : Ideal (𝓞 k)} {𝔓 : HeightOneSpectrum (𝓞 k)} (h : ¬ 𝔪 ≤ 𝔓.asIdeal) :
    IsCoprime 𝔓.asIdeal 𝔪 := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  have := 𝔓.isMaximal.eq_of_le hne le_sup_left
  exact h (this ▸ le_sup_right)

/-- A nonzero ideal with `v_𝔓 ≠ 0` is contained in `𝔓`. -/
theorem le_of_count_ne_zero {𝔠 : Ideal (𝓞 k)} (h𝔠 : 𝔠 ≠ ⊥) {𝔓 : HeightOneSpectrum (𝓞 k)}
    (h : count k 𝔓 (𝔠 : FractionalIdeal (𝓞 k)⁰ k) ≠ 0) : 𝔠 ≤ 𝔓.asIdeal := by
  rw [count_coeIdeal k 𝔓 h𝔠] at h
  have h1 : (Associates.mk 𝔓.asIdeal).count (Associates.mk 𝔠).factors ≠ 0 := by
    exact_mod_cast h
  rw [← Ideal.dvd_iff_le]
  have h2 := (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 h𝔠)
    (Associates.irreducible_mk.2 𝔓.irreducible) (k := 1)).2 (Nat.one_le_iff_ne_zero.2 h1)
  rw [pow_one] at h2
  exact Associates.mk_dvd_mk.1 h2

end Generic

/-! ## The character `𝔠 ↦ χ([τ𝔠/𝔠])` of the ideals of `K` -/

section Field

attribute [local instance] numberField_K numberField_F

variable {K : CField} {M : ℕ}

theorem sum_ite_single (S : Finset (PrimeK K)) (c : PrimeK K → ℤ) (hc : ∀ 𝔓, c 𝔓 ≠ 0 → 𝔓 ∈ S)
    (𝔓₀ : PrimeK K) : ∑ i ∈ S, c i * (if i = 𝔓₀ then 1 else 0) = c 𝔓₀ := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra h0
    exact h (hc _ (Ne.symm h0))

/-- `∏_{𝔓 ∈ S} (τ𝔓/𝔓)^{v_𝔓(I)} = τI/I` if `S` contains the support of `I`. -/
theorem JkM_eq_tauDiv (I : (FI K)ˣ) (S : Finset (PrimeK K)) (hS : ∀ 𝔓 ∈ S, ¬ aboveM K M 𝔓)
    (hsupp : ∀ 𝔓, count K.K 𝔓 (I : FI K) ≠ 0 → 𝔓 ∈ S) :
    ((JkM K M S hS (fun i => count K.K i.1 (I : FI K)) : JM K M) : (FI K)ˣ) = tauDiv K I := by
  apply Units.ext
  apply eq_of_count_eq K (unit_ne_zero _) (unit_ne_zero _)
  intro 𝔔
  rw [count_JkM]
  have h1 : ((tauDiv K I : (FI K)ˣ) : FI K) = tauI K I * (I : FI K)⁻¹ := by
    show ((tauU K I / I : (FI K)ˣ) : FI K) = _
    rw [Units.val_div_eq_div_val, coe_tauU, div_eq_mul_inv]
  rw [h1, count_mul K.K 𝔔 (tauI_ne_zero K I.ne_zero) (inv_ne_zero I.ne_zero), count_inv,
    count_tauI K 𝔔 I.ne_zero]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_coe_sort S (fun i => count K.K i (I : FI K) * if tauPrime K i = 𝔔 then 1 else 0)]
    have e : ∀ i : PrimeK K, (tauPrime K i = 𝔔) = (i = tauPrime K 𝔔) := fun i => by
      apply propext
      constructor
      · intro h; rw [← h, tauPrime_tauPrime]
      · intro h; rw [h, tauPrime_tauPrime]
    simp_rw [e]
    exact sum_ite_single S _ hsupp _
  · rw [Finset.sum_coe_sort S (fun i => count K.K i (I : FI K) * if i = 𝔔 then 1 else 0)]
    exact sum_ite_single S _ hsupp _

variable (K M)

/-- The modulus `(M)` of `K`. -/
def modM : Ideal (𝓞 K.K) := Ideal.span {((M : ℕ) : 𝓞 K.K)}

variable {K M}

theorem modM_le_iff {𝔓 : PrimeK K} : modM K M ≤ 𝔓.asIdeal ↔ aboveM K M 𝔓 :=
  Ideal.span_singleton_le_iff_mem _

theorem modM_ne_bot (hM : 1 ≤ M) : modM K M ≠ ⊥ := by
  unfold modM
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast (by omega : M ≠ 0)

/-- The values on the primes: `w(𝔓) = χ([τ𝔓/𝔓])` (and `1` for `𝔓 ∣ M`). -/
def wOf (χ : GM K M →* ℂˣ) (𝔓 : PrimeK K) : ℂˣ := χ (gOf K M 𝔓)

/-- `𝔠 ↦ χ([τ𝔠/𝔠])` is trivial on the principal ideals prime to `M`. -/
theorem wChar_span (χ : GM K M →* ℂˣ) {α : 𝓞 K.K} (hα : α ≠ 0)
    (hc : IsCoprime (Ideal.span {α}) (modM K M)) :
    wChar (wOf χ) (Ideal.span {α}) = 1 := by
  have h𝔠 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K.K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hα' : (α : K.K) ≠ 0 := by
    intro h; exact hα (RingOfIntegers.ext h)
  set x : K.Kˣ := Units.mk0 (α : K.K) hα' with hx
  set I : (FI K)ˣ := toPrincipalIdeal (𝓞 K.K) K.K x with hI
  have hIc : (I : FI K) = ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K) := by
    rw [hI, coe_toPrincipalIdeal, coeIdeal_span_singleton]; rfl
  have hfin := finite_factors (K := K.K) ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K)
  rw [Filter.eventually_cofinite] at hfin
  set S := hfin.toFinset with hSdef
  have hsupp : ∀ 𝔓, count K.K 𝔓 ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K) ≠ 0 → 𝔓 ∈ S :=
    fun 𝔓 h => hfin.mem_toFinset.2 h
  have hS : ∀ 𝔓 ∈ S, ¬ aboveM K M 𝔓 := by
    intro 𝔓 h𝔓 hab
    have h1 := le_of_count_ne_zero h𝔠 (hfin.mem_toFinset.1 h𝔓)
    have h2 : Ideal.span {α} ⊔ modM K M ≤ 𝔓.asIdeal := sup_le h1 (modM_le_iff.2 hab)
    rw [Ideal.isCoprime_iff_sup_eq.1 hc] at h2
    exact 𝔓.isPrime.ne_top (top_le_iff.1 h2)
  rw [wChar_eq_prod _ _ S hsupp]
  have e : (∏ 𝔓 ∈ S, wOf χ 𝔓 ^ count K.K 𝔓 ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K))
      = χ (QuotientGroup.mk (JkM K M S hS (fun i => count K.K i.1 (I : FI K)))) := by
    rw [mk_JkM, map_prod, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, hIc]; rfl
  rw [e]
  have h1 : (QuotientGroup.mk (JkM K M S hS (fun i => count K.K i.1 (I : FI K))) : GM K M) = 1 := by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      JkM_eq_tauDiv I S hS (fun 𝔓 h => hsupp 𝔓 (hIc ▸ h))]
    exact tauDiv_principal K x
  rw [h1, map_one, Units.val_one]

/-- `𝒥^{(M)}` is generated by the `τ𝔓/𝔓`, `𝔓 ∤ M`: every element is a `JkM`. -/
theorem exists_JkM (J : JM K M) : ∃ (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓)
    (kk : I → ℤ), J = JkM K M I hI kk := by
  have hJ : ((J : (FI K)ˣ) : FI K) * tauI K ((J : (FI K)ˣ) : FI K) = 1 := by
    have := congrArg (fun u : (FI K)ˣ => (u : FI K)) ((mem_JGrp K).1 J.2.1)
    simpa using this
  have hfin := finite_factors (K := K.K) ((J : (FI K)ˣ) : FI K)
  rw [Filter.eventually_cofinite] at hfin
  set I := hfin.toFinset.filter (fun 𝔓 => count K.K 𝔓 ((J : (FI K)ˣ) : FI K) < 0) with hIdef
  have hmem : ∀ 𝔓, 𝔓 ∈ I ↔ count K.K 𝔓 ((J : (FI K)ˣ) : FI K) < 0 := by
    intro 𝔓
    rw [hIdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  have hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓 := by
    intro 𝔓 h𝔓 hab
    have := (hmem 𝔓).1 h𝔓
    rw [J.2.2 𝔓 hab] at this
    exact lt_irrefl _ this
  have hτ : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I := by
    intro 𝔓 h𝔓 h'
    have h1 := (hmem 𝔓).1 h𝔓
    have h2 := (hmem _).1 h'
    have := count_add_count_tau K hJ 𝔓
    omega
  set kk : I → ℤ := fun i => -count K.K i.1 ((J : (FI K)ˣ) : FI K) with hk
  refine ⟨I, hI, kk, ?_⟩
  apply Subtype.ext
  apply Units.ext
  apply eq_of_count_eq K (unit_ne_zero _) (unit_ne_zero _)
  intro 𝔔
  by_cases h1 : 𝔔 ∈ I
  · have := count_Jk_self I hI hτ kk ⟨𝔔, h1⟩
    rw [this, hk]; simp
  · by_cases h2 : tauPrime K 𝔔 ∈ I
    · have := count_Jk_tau I hI hτ kk ⟨tauPrime K 𝔔, h2⟩
      simp only [tauPrime_tauPrime] at this
      rw [this, hk]
      have := count_add_count_tau K hJ 𝔔
      simp only
      omega
    · rw [count_Jk_other I hI kk h1 h2]
      have a1 := (hmem 𝔔).not.1 h1
      have a2 := (hmem _).not.1 h2
      have := count_add_count_tau K hJ 𝔔
      omega

/-- `∏ (τ𝔓/𝔓)^{k_𝔓}` as an ideal. -/
theorem coe_JkM (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ) :
    ((JkM K M I hI k : JM K M) : (FI K)ˣ) = ∏ i : I, tp K i.1 ^ k i := by
  unfold JkM
  rw [← Subgroup.coe_subtype, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow]; rfl

/-- A character of `𝒢^{(M)}` that is trivial on the classes `[τ𝔓/𝔓]` is trivial. -/
theorem eq_one_of_gOf (χ : GM K M →* ℂˣ) (h : ∀ 𝔓 : PrimeK K, χ (gOf K M 𝔓) = 1) : χ = 1 := by
  refine MonoidHom.ext fun g => ?_
  induction g using QuotientGroup.induction_on with
  | H J =>
    obtain ⟨I, hI, kk, hJeq⟩ := exists_JkM J
    show χ (QuotientGroup.mk J) = 1
    rw [hJeq, mk_JkM, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_zpow, h, one_zpow]

variable (K)

/-- `𝔠 ↦ χ([τ𝔠/𝔠])` is a Grössencharacter modulo `(M)` (a class character: `ω_f = 1`,
`ω_∞ = 1`). -/
theorem isGrossen_wChar (χ : GM K M →* ℂˣ) :
    EQ.IsGrossen K.K (modM K M) (wChar (wOf χ)) :=
  ⟨isIdealChar_wChar (fun 𝔓 => norm_char χ _), 1, fun _ => 1, isInfChar_one, fun α hα hc => by
    rw [wChar_span χ hα hc, one_apply_of_coprime hc, one_mul]⟩

/-- For `χ ≠ 1` it is not of the form `N^{it}`. -/
theorem not_normPower_wChar (hM : 1 ≤ M) {χ : GM K M →* ℂˣ} (hχ : χ ≠ 1) :
    ¬ EQ.IsNormPower K.K (modM K M) (wChar (wOf χ)) := by
  intro hN
  have hpow : ∀ 𝔠 : Ideal (𝓞 K.K), 𝔠 ≠ ⊥ → IsCoprime 𝔠 (modM K M) →
      wChar (wOf χ) 𝔠 ^ Nat.card (GM K M) = 1 := fun 𝔠 _ _ =>
    wChar_pow_eq_one (fun 𝔓 => by
      unfold wOf; rw [← map_pow, pow_card_eq_one', map_one]) 𝔠
  have h1 := eq_one_of_normPower_of_pow (modM_ne_bot hM) Nat.card_pos hpow hN
  apply hχ
  apply eq_one_of_gOf
  intro 𝔓
  by_cases hab : aboveM K M 𝔓
  · unfold gOf; rw [dif_neg (not_not.2 hab), map_one]
  · have := h1 𝔓.asIdeal 𝔓.ne_bot (coprime_prime (fun h => hab (modM_le_iff.1 h)))
    rw [wChar_prime] at this
    exact Units.ext this

/-- **`PFC.CharMertens` from `HeckeMertens`.** -/
theorem charMertens (h : HeckeMertensWeak K.K) : CharMertens K := by
  intro M hM χ hχ ε hε
  obtain ⟨C, hC⟩ := h.2 (modM K M) (wChar (wOf χ)) (modM_ne_bot hM) (isGrossen_wChar K χ)
    (not_normPower_wChar K hM hχ) ε hε
  obtain ⟨π₁, π₂, hπ⟩ := Asm2.splitPair K
  obtain ⟨C₁, hC₁0, hC₁⟩ := pair_sum hπ
  have hBfin : {𝔓 : PrimeK K | 𝔓.asIdeal ∣ modM K M}.Finite :=
    Ideal.finite_factors (modM_ne_bot hM)
  set B := hBfin.toFinset with hB
  set g : PrimeK K → ℂ := fun 𝔓 =>
    ((1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) : ℝ) : ℂ) * ((wOf χ 𝔓 : ℂˣ) : ℂ) with hg
  have hgn : ∀ 𝔓, ‖g 𝔓‖ ≤ 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
    intro 𝔓
    rw [hg]; simp only
    rw [norm_mul, Complex.norm_real, wOf, norm_char χ, mul_one,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨(C + B.card + C₁) / 2, fun y hy => ?_⟩
  have hLL := zero_le_loglog hy
  set T := Mert.primesKUpTo K y with hT
  have hT1 : ‖∑ 𝔓 ∈ T, g 𝔓‖ ≤ ε * Real.log (Real.log y) + C + B.card := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun 𝔓 => ¬ modM K M ≤ 𝔓.asIdeal)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have := hC y hy
      rw [primesUpTo_eq] at this
      convert this using 2
      refine Finset.sum_congr rfl fun 𝔓 _ => ?_
      rw [wChar_prime, hg]; simp only
      push_cast
      rw [div_eq_mul_inv, mul_comm, one_mul, div_eq_mul_inv]
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ 𝔓 ∈ T.filter (fun 𝔓 => ¬ ¬ modM K M ≤ 𝔓.asIdeal), ‖g 𝔓‖ ≤ 1 := by
        intro 𝔓 _
        refine (hgn 𝔓).trans ?_
        have : (1 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
          exact_mod_cast Mert.nrm_pos K.K 𝔓
        rw [div_le_one (by linarith)]; exact this
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : T.filter (fun 𝔓 => ¬ ¬ modM K M ≤ 𝔓.asIdeal) ⊆ B := by
        intro 𝔓 h𝔓
        rw [hB, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le]
        exact not_not.1 (Finset.mem_filter.1 h𝔓).2
      exact_mod_cast Finset.card_le_card hsub
  have hpair := hC₁ g hgn y
  set Z := ∑ 𝔭 ∈ splitUpTo K y, (g (π₁ 𝔭) + g (π₂ 𝔭)) with hZ
  have hZn : ‖Z‖ ≤ ε * Real.log (Real.log y) + C + B.card + C₁ := by
    have e : Z = ∑ 𝔓 ∈ T, g 𝔓 - (∑ 𝔓 ∈ T, g 𝔓 - Z) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add hT1 hpair)
  have hre : ∑ 𝔭 ∈ splitUpTo K y, reChi K M χ 𝔭 / (qv K 𝔭 : ℝ) = Z.re / 2 := by
    rw [hZ, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun 𝔭 h𝔭 => ?_
    have hs := (mem_splitUpTo.1 h𝔭).1
    obtain ⟨hne, hov, hn1, hn2⟩ := hπ 𝔭 hs
    obtain ⟨hov0, hst0⟩ := hs.choose_spec
    have hneτ : tauPrime K hs.choose ≠ hs.choose := fun e =>
      hst0 ((tauPrime_eq_iff K _).1 e)
    have key : ∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 →
        ((χ (gOf K M 𝔓) : ℂˣ) : ℂ).re = reChi K M χ 𝔭 := by
      intro 𝔓 h𝔓
      unfold reChi
      rw [dif_pos hs]
      by_cases e : 𝔓 = hs.choose
      · rw [e]
      · have : 𝔓 = tauPrime K hs.choose := by
          rcases (hov 𝔓).1 h𝔓 with a | a <;> rcases (hov _).1 hov0 with b | b <;>
            rcases (hov _).1 (liesOver_tau hov0) with c | c <;>
            first
              | exact absurd (a.trans b.symm) e
              | exact a.trans c.symm
              | exact absurd (c.trans b.symm) hneτ
        rw [this, re_gOf_tau]
    rw [Complex.add_re, hg]; simp only
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, hn1, hn2]
    unfold wOf
    rw [key _ ((hov _).2 (Or.inl rfl)), key _ ((hov _).2 (Or.inr rfl))]
    ring
  rw [hre, abs_div, abs_two]
  have h1 : |Z.re| ≤ ‖Z‖ := Complex.abs_re_le_norm Z
  have h2 : 0 ≤ ε * Real.log (Real.log y) := mul_nonneg hε.le hLL
  linarith

/-- **`PFC.ThickChar` from `HeckeMertens`.** -/
theorem thickChar (h : HeckeMertensWeak K.K) : ThickChar K :=
  thickChar_of_charMertens K (splitMertens K h) (charMertens K h)

end Field

end

end Hecke
end PartIV
end ArithmeticRigidity

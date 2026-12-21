/-
# EQNIntegral: norms of integers of `K` modulo powers of a prime of `F`

Package `EQN*`; see the header of `EQNMain.lean`. Finite-level local statements for `𝔞 = 𝒪_K`,
used for the direction `⟸` of `EQL.NormIffEta`.

* `intValuation_tauO`, `valuation_tau`: `|τ z|_𝔓 = |z|_𝔓` for a prime `𝔓 = τ𝔓` of `K`.
* `valuation_incl_le_one`: an element of `F` that is integral at `v` is integral at every `𝔓 ∣ v`.
* `exists_integral_mul`: at a non-split prime `v` of `F`, an element `z ∈ K` whose norm is
  integral at `v` is integral at `v`: `s z ∈ 𝒪_K` for some `s ∈ 𝒪_F ∖ v`
  (`|z|_𝔓 = |τz|_𝔓` and `|z τz|_𝔓 ≤ 1`).
* `relNorm_add_mul`: `N(x + δ y) = x² + N(δ) y²` for `x, y ∈ F`, `τδ = -δ`.
* `core_split`: at a split `v`, every `T ∈ 𝒪_F` is a norm from `𝒪_K` modulo every `v^m`.
* `core_nonsplit`: at a non-split `v`, every `T ∈ 𝒪_F` that is a norm from `K ⊗_F F_v`
  (`IsLocalNorm`) is a norm from `𝒪_K` modulo every `v^m` (`F` is dense in `F_v`, then
  `exists_integral_mul`).

No hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQNFwd
import ArithmeticRigidity.PartIV.NKLevelSplit
import ArithmeticRigidity.PartIV.NKLevelStruct

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open HeightOneSpectrum FractionalIdeal
open scoped ENNReal Classical nonZeroDivisors Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace EQN

open PartIII EQ

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## 1. Valuations at a conjugation-stable prime -/

theorem tauO_mem_pow_of_stable {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) {x : 𝓞 K.K} (k : ℕ)
    (hx : x ∈ 𝔓.asIdeal ^ k) : tauO K x ∈ 𝔓.asIdeal ^ k := by
  have h1 : 𝔓.asIdeal.map (tauO K) ≤ 𝔓.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    obtain ⟨y', hy', hyy⟩ := h y hy
    have : y' = tauO K y := RingOfIntegers.ext (Subtype.ext hyy)
    show tauO K y ∈ 𝔓.asIdeal
    rwa [← this]
  have h2 : tauO K x ∈ (𝔓.asIdeal ^ k).map (tauO K) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 k h2

theorem intValuation_tauO_le {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) (a : 𝓞 K.K) :
    𝔓.intValuation (tauO K a) ≤ 𝔓.intValuation a := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
  · have h1 := 𝔓.intValuation_if_neg ha
    rw [h1, intValuation_le_pow_iff_mem]
    apply tauO_mem_pow_of_stable h
    rw [← intValuation_le_pow_iff_mem, h1]

theorem intValuation_tauO {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) (a : 𝓞 K.K) :
    𝔓.intValuation (tauO K a) = 𝔓.intValuation a := by
  refine le_antisymm (intValuation_tauO_le h a) ?_
  have := intValuation_tauO_le h (tauO K a)
  rwa [NKLevel.tauO_tauO] at this

/-- `|τ z|_𝔓 = |z|_𝔓` if `τ𝔓 = 𝔓`. -/
theorem valuation_tau {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) (z : K.K) :
    𝔓.valuation K.K (tau K z) = 𝔓.valuation K.K z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) z
  have e : tau K (algebraMap (𝓞 K.K) K.K a / algebraMap (𝓞 K.K) K.K b) =
      algebraMap (𝓞 K.K) K.K (tauO K a) / algebraMap (𝓞 K.K) K.K (tauO K b) := by
    rw [map_div₀]; rfl
  rw [e, map_div₀, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap, intValuation_tauO h, intValuation_tauO h]

/-- An element of `F` integral at `v` is integral at every prime `𝔓` of `K` above `v`. -/
theorem valuation_incl_le_one {𝔓 : PrimeK K} {v : PrimeF K} (hov : LiesOver K 𝔓 v) {x : K.F}
    (hx : v.valuation K.F x ≤ 1) : 𝔓.valuation K.K (incl K x) ≤ 1 := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := exists_primeCompl_mul_eq_of_integer v x hx
  have hd0 : algebraMap (𝓞 K.F) K.F d ≠ 0 := by
    intro h0
    have : d = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K.F) K.F
      rw [h0, map_zero]
    exact hd (this ▸ zero_mem _)
  have hx' : x = algebraMap (𝓞 K.F) K.F n / algebraMap (𝓞 K.F) K.F d := by
    rw [eq_div_iff hd0]; exact hnd
  have e : incl K x = algebraMap (𝓞 K.K) K.K (inclO K n) / algebraMap (𝓞 K.K) K.K (inclO K d) := by
    rw [hx', map_div₀]; rfl
  have hdP : inclO K d ∉ 𝔓.asIdeal := by
    intro hmem
    apply hd
    show d ∈ (v.asIdeal : Set (𝓞 K.F))
    rw [← hov]
    exact hmem
  rw [e, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_one_iff.2 hdP, _root_.div_one]
  exact intValuation_le_one _ _

/-- **Integrality at a non-split prime**: if `v` does not split in `K` and `N(z)` is integral at
`v`, then `s z ∈ 𝒪_K` for some `s ∈ 𝒪_F ∖ v`. -/
theorem exists_integral_mul {v : PrimeF K} (hns : ¬ IsSplitPrime K v) {z : K.K}
    (hz : v.valuation K.F (relNorm K z) ≤ 1) :
    ∃ s : 𝓞 K.F, s ∉ v.asIdeal ∧ ∃ w : 𝓞 K.K, (w : K.K) = incl K (s : K.F) * z := by
  obtain ⟨𝔓, hov⟩ := NKLevel.exists_prime_over K v
  have hst : IsConjStablePrime K 𝔓 := by
    by_contra h; exact hns ⟨𝔓, hov, h⟩
  have h1 := valuation_incl_le_one hov hz
  rw [incl_relNorm, map_mul, valuation_tau hst, ← pow_two] at h1
  have h2 : 𝔓.valuation K.K z ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have : (1 : WithZero (Multiplicative ℤ)) < 𝔓.valuation K.K z ^ 2 := by
      rw [pow_two]
      exact one_lt_mul_of_lt_of_le' hcon hcon.le
    exact absurd h1 (not_le.2 this)
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := exists_primeCompl_mul_eq_of_integer 𝔓 z h2
  refine ⟨relNormO K d, ?_, tauO K d * n, ?_⟩
  · intro hmem
    have h3 : inclO K (relNormO K d) ∈ 𝔓.asIdeal := by
      have : relNormO K d ∈ 𝔓.asIdeal.comap (inclO K) := by rw [hov]; exact hmem
      exact this
    rw [NKLevel.inclO_relNormO] at h3
    rcases 𝔓.isPrime.mem_or_mem h3 with h4 | h4
    · exact hd h4
    · have := tauO_mem_pow_of_stable hst 1 (by simpa using h4)
      rw [NKLevel.tauO_tauO, pow_one] at this
      exact hd this
  · have e1 : incl K ((relNormO K d : 𝓞 K.F) : K.F) = (d : K.K) * tau K (d : K.K) := by
      rw [coe_relNormO, incl_relNorm]
    have e2 : algebraMap (𝓞 K.K) K.K n = z * algebraMap (𝓞 K.K) K.K d := hnd.symm
    rw [e1]
    show algebraMap (𝓞 K.K) K.K (tauO K d * n) = _
    rw [map_mul, e2]
    show tau K (d : K.K) * (z * (d : K.K)) = _
    ring

/-! ## 2. The norm form -/

theorem relNorm_add_mul {δ : K.K} (hτ : tau K δ = -δ) (x y : K.F) :
    relNorm K (incl K x + δ * incl K y) = x ^ 2 + relNorm K δ * y ^ 2 := by
  apply (incl K).injective
  simp only [incl_relNorm, map_add, map_mul, map_pow, tau_incl, hτ]
  ring

/-! ## 3. Balls in `F_v` -/

theorem ball_mem_nhds (v : PrimeF K) (u : v.adicCompletion K.F) (f : ℕ) :
    {y : v.adicCompletion K.F | Valued.v (y - u) < WithZero.exp (-(f : ℤ))} ∈ 𝓝 u := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K.F
  have hx0 : Valued.v ((π ^ f : K.F) : v.adicCompletion K.F) = WithZero.exp (-(f : ℤ)) := by
    rw [v.valuedAdicCompletion_eq_valuation', map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hne : (Valued.v : Valuation (v.adicCompletion K.F) _).restrict
      ((π ^ f : K.F) : v.adicCompletion K.F) ≠ 0 := by
    intro h
    have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h
    rw [Valuation.embedding_restrict, hx0, map_zero] at this
    exact WithZero.exp_ne_zero this
  rw [Valued.mem_nhds]
  refine ⟨Units.mk0 _ hne, fun y hy => ?_⟩
  have hy' := (Valuation.restrict_lt_iff_lt_embedding _).1 hy
  rw [Units.val_mk0, Valuation.embedding_restrict, hx0] at hy'
  exact hy'

/-- For `x ∈ 𝒪_F`: `|x|_v ≤ q^{-m}` iff `x ∈ v^m`. -/
theorem valuation_le_exp_iff (v : PrimeF K) (x : 𝓞 K.F) (m : ℕ) :
    v.valuation K.F (x : K.F) ≤ WithZero.exp (-(m : ℤ)) ↔ x ∈ v.asIdeal ^ m := by
  rw [show ((x : 𝓞 K.F) : K.F) = algebraMap (𝓞 K.F) K.F x from rfl, valuation_of_algebraMap,
    intValuation_le_pow_iff_mem]

/-- An `s ∉ v` is invertible modulo `v^m`. -/
theorem exists_mul_sub_one_mem (v : PrimeF K) {s : 𝓞 K.F} (hs : s ∉ v.asIdeal) (m : ℕ) :
    ∃ s' : 𝓞 K.F, s * s' - 1 ∈ v.asIdeal ^ m := by
  have h1 : Ideal.span {s} ⊔ v.asIdeal = ⊤ := by
    by_contra hne
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have := hmax.eq_of_le hne le_sup_right
    apply hs
    rw [this]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self s)
  have h2 : Ideal.span {s} ⊔ v.asIdeal ^ m = ⊤ := by
    exact Ideal.sup_pow_eq_top h1
  have h3 : (1 : 𝓞 K.F) ∈ Ideal.span {s} ⊔ v.asIdeal ^ m := by rw [h2]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨c, ?_⟩
  have : s * c - 1 = -b := by rw [← hab]; ring
  rw [this]
  exact neg_mem hb

/-! ## 4. Norms from `𝒪_K` modulo `v^m` -/

/-- **Split primes**: every `T ∈ 𝒪_F` is a norm from `𝒪_K` modulo `v^m`. -/
theorem core_split {v : PrimeF K} (hs : IsSplitPrime K v) (T : 𝓞 K.F) (m : ℕ) :
    ∃ w : 𝓞 K.K, relNormO K w - T ∈ v.asIdeal ^ m := by
  obtain ⟨e, he⟩ := NKLevel.splitStructure_of_isSplitPrime K v hs m
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ T, 1))
  refine ⟨w, ?_⟩
  have h1 := he (Ideal.Quotient.mk _ w)
  rw [hw, AddEquiv.apply_symm_apply, mul_one] at h1
  have h2 : NKLevel.normModI K (v.asIdeal ^ m) (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk (v.asIdeal ^ m) (relNormO K w) := rfl
  rw [← hw, h2] at h1
  exact Ideal.Quotient.eq.1 h1

/-- **Non-split primes**: a `T ∈ 𝒪_F` that is a norm from `K ⊗_F F_v` is a norm from `𝒪_K`
modulo `v^m`. -/
theorem core_nonsplit {v : PrimeF K} (hns : ¬ IsSplitPrime K v) (T : 𝓞 K.F)
    (hT : IsLocalNorm K v (((T : 𝓞 K.F) : K.F) : v.adicCompletion K.F)) (m : ℕ) :
    ∃ w : 𝓞 K.K, relNormO K w - T ∈ v.asIdeal ^ m := by
  obtain ⟨δ, hδ, hτ, x, y, hxy⟩ := hT
  -- approximate `x`, `y` by elements of `F`
  set g : v.adicCompletion K.F × v.adicCompletion K.F → v.adicCompletion K.F :=
    fun st => st.1 ^ 2 + ((relNorm K δ : K.F) : v.adicCompletion K.F) * st.2 ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  have hnh : g ⁻¹' {b : v.adicCompletion K.F |
      Valued.v (b - (((T : 𝓞 K.F) : K.F) : v.adicCompletion K.F)) < WithZero.exp (-(m : ℤ))} ∈
        𝓝 (x, y) := by
    apply hgc.continuousAt.preimage_mem_nhds
    show _ ∈ 𝓝 (x ^ 2 + ((relNorm K δ : K.F) : v.adicCompletion K.F) * y ^ 2)
    rw [hxy]
    exact ball_mem_nhds v _ m
  have hd : DenseRange (algebraMap K.F (v.adicCompletion K.F)) := v.denseRange_algebraMap K.F
  obtain ⟨⟨x', y'⟩, hx'y'⟩ := (hd.prodMap hd).mem_nhds hnh
  set z : K.K := incl K x' + δ * incl K y' with hz
  have hNz : Valued.v (((relNorm K z - (T : K.F) : K.F)) : v.adicCompletion K.F) <
      WithZero.exp (-(m : ℤ)) := by
    have e : (((relNorm K z - (T : K.F) : K.F)) : v.adicCompletion K.F) =
        g (algebraMap K.F _ x', algebraMap K.F _ y') -
          (((T : 𝓞 K.F) : K.F) : v.adicCompletion K.F) := by
      rw [hz, relNorm_add_mul hτ]
      show algebraMap K.F (v.adicCompletion K.F) (x' ^ 2 + relNorm K δ * y' ^ 2 - (T : K.F)) =
        (algebraMap K.F _ x') ^ 2 + algebraMap K.F _ (relNorm K δ) * (algebraMap K.F _ y') ^ 2 -
          algebraMap K.F _ (T : K.F)
      simp only [map_sub, map_add, map_mul, map_pow]
    rw [e]
    exact hx'y'
  rw [v.valuedAdicCompletion_eq_valuation'] at hNz
  have hexp1 : WithZero.exp (-(m : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hT1 : v.valuation K.F ((T : 𝓞 K.F) : K.F) ≤ 1 := v.valuation_le_one T
  have hNz1 : v.valuation K.F (relNorm K z) ≤ 1 := by
    have e : relNorm K z = (relNorm K z - (T : K.F)) + (T : K.F) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hNz.le.trans hexp1) hT1)
  obtain ⟨s, hs, w, hw⟩ := exists_integral_mul hns hNz1
  obtain ⟨s', hs'⟩ := exists_mul_sub_one_mem v hs m
  refine ⟨inclO K s' * w, ?_⟩
  rw [← valuation_le_exp_iff]
  have hss1 : v.valuation K.F (((s * s' - 1 : 𝓞 K.F) : 𝓞 K.F) : K.F) ≤ WithZero.exp (-(m : ℤ)) :=
    (valuation_le_exp_iff v _ m).2 hs'
  have e : (((relNormO K (inclO K s' * w) - T : 𝓞 K.F)) : K.F) =
      ((s * s' - 1 : 𝓞 K.F) : K.F) * (((s * s' + 1 : 𝓞 K.F) : K.F) * relNorm K z) +
        (relNorm K z - (T : K.F)) := by
    have h1 : ((relNormO K (inclO K s' * w) : 𝓞 K.F) : K.F) =
        ((s' : K.F) * (s : K.F)) ^ 2 * relNorm K z := by
      show relNorm K (incl K (s' : K.F) * (w : K.K)) = _
      rw [hw, ← mul_assoc, ← map_mul, EQS.relNorm_incl_mul]
    have e3 : ((s * s' - 1 : 𝓞 K.F) : K.F) = (s : K.F) * (s' : K.F) - 1 := by push_cast; ring
    have e4 : ((s * s' + 1 : 𝓞 K.F) : K.F) = (s : K.F) * (s' : K.F) + 1 := by push_cast; ring
    have e5 : (((relNormO K (inclO K s' * w) - T : 𝓞 K.F)) : K.F) =
        ((relNormO K (inclO K s' * w) : 𝓞 K.F) : K.F) - (T : K.F) := by push_cast; ring
    rw [e5, h1, e3, e4]
    ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ hNz.le)
  rw [map_mul]
  have h2 : v.valuation K.F (((s * s' + 1 : 𝓞 K.F) : K.F) * relNorm K z) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one (v.valuation_le_one _) hNz1
  calc v.valuation K.F ((s * s' - 1 : 𝓞 K.F) : K.F) *
        v.valuation K.F (((s * s' + 1 : 𝓞 K.F) : K.F) * relNorm K z)
      ≤ WithZero.exp (-(m : ℤ)) * 1 := mul_le_mul' hss1 h2
    _ = _ := mul_one _

end

end EQN
end PartIV
end ArithmeticRigidity

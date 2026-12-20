/-
# EQLatMeasure: Lemma `nc:lem:cellmeasure` (`EQO.CellMeasureEq`) from three local statements

Main theorem: `cellMeasureEq_of (hGe) (hEta) (hQ) : CellMeasureEq K 𝔞`, each hypothesis needed
only for `𝔞 ≠ 0`. The three Props:

* `NormDensityGe K 𝔞`: `densityM K p ≤ haar (N(𝔞_p))` (lower half of `nc:lem:localnorms`,
  measures). PROVED in `EQLatDens.lean` (`normDensityGe`).
* `QIdealCard K 𝔞`: `#(𝔫₀/q)^× = ∏_p p^{Ng} · ∏_{v ∣ M} q_v^{-val_v ν₀}(1 - 1/q_v)` for non-tail
  `ν₀` and `N ≥ L`. PROVED in `EQLatQ.lean` (`qIdealCard`).
* `NormIffEta K 𝔞` (P), Lemma `nc:lem:localnorms` (description): for `ν₀ ∈ 𝔫₀ ∖ {0}`,
  `ν₀ ∈ N(𝔞_p)` iff for every `v ∣ p`: `ν₀` is a local norm at `v` if `v` is ramified, and
  `val_v(ν₀ 𝔫₀⁻¹)` is even if `v` is inert. NOT proved; the only remaining hypothesis.

ISSUES
1. `CellMeasureEq` is proved with `N₀ = max(N₀ of EQI.normLocallyConstant, L)`; the count of
   units uses `N ≥ L`, which the paper's "N large" covers.
2. `NormIffEta` is stated for `ν₀ ≠ 0` only (it also holds for `ν₀ = 0`, not needed).
3. That a prime of `F` is not both split and ramified was not available; proved here
   (`not_split_of_ram`).
4. `Adl.primesDvd`, the `primesDvd` of the fibre files and `EQS.primesOf` are three definitions
   of the same finite set of primes.
-/
import ArithmeticRigidity.PartIV.EQOChain
import ArithmeticRigidity.PartIV.EQINormLC
import ArithmeticRigidity.PartIV.NCCMain
import ArithmeticRigidity.PartIV.LemXTrich

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped ENNReal Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. The three remaining statements -/

/-- **(P) Lemma `nc:lem:localnorms` (measures), lower half**: `Haar(N(𝔞_p)) ≥ ∏_{v ∣ p} d_v`
(`d_v = 1`, `q_v/(q_v+1)`, `1/2` for split, inert, ramified `v`). The upper half is
`Adl.normDensityLe_of_count` with `NCC.normClassCount`. -/
def NormDensityGe : Prop :=
  ∀ p : Nat.Primes,
    ENNReal.ofReal (densityM K (p : ℕ)) ≤ haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p))

/-- **(P) Lemma `nc:lem:localnorms` (description of the sets `N(𝔞_v) ∖ {0}`)**, for the elements of
`𝔫₀`: a nonzero `ν₀ ∈ 𝔫₀` is in `N(𝔞_p) = ∏_{v ∣ p} N(𝔞_v)` if and only if `η_v(ν₀) = 1` at the
ramified `v ∣ p` and `v(𝔪_{ν₀}) = v(ν₀) - v(𝔫₀)` is even at the inert `v ∣ p`. -/
def NormIffEta : Prop :=
  ∀ (p : Nat.Primes) (ν₀ : n0 K 𝔞), (ν₀ : K.F) ≠ 0 →
    (diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p) ↔
      ∀ v : PrimeF K, (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ v.asIdeal →
        (IsRamPrime K v → IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)) ∧
        (IsInertP K v → Even (valAt K 𝔞 v ν₀)))

/-- **(P) `|G'| = ∏_{v ∈ V} q_v^{k_v}(1 - q_v⁻¹)`, `k_v = N e_v - a_v`** (the paragraph before Lemma
`nc:lem:cellmeasure`: `𝔮' = ∏_v 𝔭_v^{k_v}`), written without `e_v`:
`∏_{v ∣ M} q_v^{N e_v} = ∏_{p ∣ M} p^{N g}`. For `ν₀ ∈ 𝔫₀` outside the tail `𝒵_L` and `N ≥ L`. -/
def QIdealCard : Prop :=
  ∀ (M L : ℕ) (hM : 1 ≤ M), ∀ N ≥ L, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    (Nat.card (RQ K 𝔞 M N ν₀)ˣ : ℝ) =
      (∏ p ∈ primesOf hM, ((((p : ℕ) ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ)) *
        ∏ᶠ (v : PrimeF K) (_ : DivM K M v),
          ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹)

/-! ## 2. Split and ramified exclude each other -/

variable {K} in
theorem conjStable_of_ramified {𝔓 : PrimeK K} (h : IsRamifiedPrime K 𝔓) :
    IsConjStablePrime K 𝔓 := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h x
  refine ⟨y + x, 𝔓.asIdeal.add_mem hy hx, ?_⟩
  push_cast
  rw [hyx]; ring

variable {K} in
theorem not_split_of_ram {v : PrimeF K} (h : IsRamPrime K v) : ¬ IsSplitPrime K v := by
  rintro ⟨𝔓', ho', hns⟩
  obtain ⟨𝔓, ho, hr⟩ := h
  have hst := conjStable_of_ramified hr
  have hcomap : 𝔓.asIdeal.comap (tauO K) = 𝔓.asIdeal := by
    ext z
    rw [Ideal.mem_comap]
    constructor
    · intro hz
      obtain ⟨y, hy, hyz⟩ := hst _ hz
      have : y = z := by
        apply RingOfIntegers.ext
        apply Subtype.ext
        rw [hyz]
        simp
      rwa [← this]
    · intro hz
      obtain ⟨y, hy, hyz⟩ := hst _ hz
      have : y = tauO K z := by
        apply RingOfIntegers.ext
        apply Subtype.ext
        rw [hyz]
        rfl
      rwa [← this]
  have heq : 𝔓'.asIdeal = 𝔓.asIdeal := by
    rcases LemX.over_cases ho ho' with h1 | h1
    · exact h1
    · rw [h1, hcomap]
  apply hns
  intro x hx
  rw [heq] at hx ⊢
  exact hst x hx

/-! ## 3. Lemma `nc:lem:cellmeasure` from the three statements -/

variable {K 𝔞}

theorem qv_two_le (v : PrimeF K) : (2 : ℝ) ≤ (qv K v : ℝ) := by
  have h1 : qv K v ≠ 1 := by
    unfold qv
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  have h0 : qv K v ≠ 0 := by
    unfold qv
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have : 2 ≤ qv K v := by omega
  exact_mod_cast this

/-- The local factor: `d_v(a) · 2^{[v ramified]} = q^{-a}(1 - q⁻¹)/δ_v` if `a` is even or `v` is not
inert. -/
theorem dLoc_mul (v : PrimeF K) (a : ℕ) (hev : IsInertP K v → Even a) :
    dLoc K v a * (if IsRamPrime K v then 2 else 1) =
      ((qv K v : ℝ) ^ a)⁻¹ * (1 - (qv K v : ℝ)⁻¹) * (localDensity K v)⁻¹ := by
  have hq := qv_two_le v
  have hq0 : (qv K v : ℝ) ≠ 0 := by linarith
  unfold dLoc localDensity kindOf
  by_cases hs : IsSplitPrime K v
  · have hr : ¬ IsRamPrime K v := fun hr => not_split_of_ram hr hs
    simp [hs, hr]
  · by_cases hr : IsRamPrime K v
    · simp [hs, hr]
    · have hin : IsInertP K v := ⟨hs, hr⟩
      simp only [hs, hr, or_self, ite_false, ite_eq_left (hev hin), mul_one]
      have : (qv K v : ℝ) + 1 ≠ 0 := by linarith
      field_simp
      ring

theorem cellMeasureEq_of (hGe : 𝔞 ≠ 0 → NormDensityGe K 𝔞) (hEta : 𝔞 ≠ 0 → NormIffEta K 𝔞)
    (hQ : 𝔞 ≠ 0 → QIdealCard K 𝔞) : CellMeasureEq K 𝔞 := by
  intro h𝔞 M L hM
  obtain ⟨N₀, hN₀⟩ := EQI.normLocallyConstant K 𝔞 M L hM
  refine ⟨max N₀ L, fun N hN ν₀ hnt => ?_⟩
  have hM0 : M ≠ 0 := by omega
  have hcm := EQS.cellMeasure K 𝔞 (EQS.rangePos K 𝔞) hM N ν₀
    (hN₀ N (le_trans (le_max_left _ _) hN) ν₀ hnt)
  have hHaar : ∀ p : Nat.Primes, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) =
      ENNReal.ofReal (densityM K (p : ℕ)) := fun p =>
    le_antisymm (Adl.normDensityLe_of_count h𝔞 (NCC.normClassCount K) p) (hGe h𝔞 p)
  have hcard := hQ h𝔞 M L hM N (le_trans (le_max_right _ _) hN) ν₀ hnt
  set V := (finite_divM K hM).toFinset with hV
  have hmemV : ∀ v : PrimeF K, v ∈ V ↔ DivM K M v := fun v => by
    rw [hV, Set.Finite.mem_toFinset]; rfl
  -- the local conditions at the primes of `F`
  have hcond : (∀ p : Nat.Primes, (p : ℕ) ∣ M →
      diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p)) ↔
      ∀ v : PrimeF K, DivM K M v →
        (IsRamPrime K v → IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)) ∧
        (IsInertP K v → Even (valAt K 𝔞 v ν₀)) := by
    constructor
    · intro h v hv
      obtain ⟨p, hp, hpv⟩ := (Adl.natCast_mem_prime_iff K v hM0).1 hv
      have hpM : (p : ℕ) ∣ M := (Adl.mem_primesDvd hM0 p).1 hp
      have hν0 : (ν₀ : K.F) ≠ 0 := by
        intro h0
        apply hnt v hv
        rw [h0]
        exact FractionalIdeal.zero_mem _
      exact (hEta h𝔞 p ν₀ hν0).1 (h p hpM) v hpv
    · intro h p hpM
      obtain ⟨v, hv, -⟩ := EQI.exists_prime_over K p.2 (J := ⊥)
        (by rw [bot_sup_eq]; exact EQI.span_natCast_ne_top K p.2)
      have hvM : DivM K M v :=
        (Adl.natCast_mem_prime_iff K v hM0).2 ⟨p, (Adl.mem_primesDvd hM0 p).2 hpM, hv⟩
      have hν0 : (ν₀ : K.F) ≠ 0 := by
        intro h0
        apply hnt v hvM
        rw [h0]
        exact FractionalIdeal.zero_mem _
      refine (hEta h𝔞 p ν₀ hν0).2 fun w hw => ?_
      exact h w ((Adl.natCast_mem_prime_iff K w hM0).2 ⟨p, (Adl.mem_primesDvd hM0 p).2 hpM, hw⟩)
  have hdA : dA K 𝔞 M ν₀ = ∏ v ∈ V, dLoc K v (valAt K 𝔞 v ν₀) := dA_eq_dProd hM _
  rw [hcm]
  by_cases hloc : ∀ p : Nat.Primes, (p : ℕ) ∣ M → diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p)
  · have hc := hcond.1 hloc
    rw [ite_eq_left hloc, ite_eq_left (fun v hv => (hc v hv.2).1 hv.1), mul_one]
    -- the left side
    have hL : (∏ p ∈ primesOf hM, (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ *
        ((((p : ℕ) ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ≥0∞)⁻¹).toReal =
        (densityM K M)⁻¹ *
          (∏ p ∈ primesOf hM, ((((p : ℕ) ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ))⁻¹ := by
      have hprimes : primesOf hM = Adl.primesDvd M := by
        ext p; rw [mem_primesOf, Adl.mem_primesDvd hM0]
      rw [ENNReal.toReal_prod, Adl.densityM_eq_prod K hM0, ← hprimes, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, hHaar,
        ENNReal.toReal_ofReal (Adl.densityM_nonneg K _), ENNReal.toReal_natCast]
    rw [hL, hcard]
    -- the right side
    have hfin : (∏ᶠ (v : PrimeF K) (_ : DivM K M v),
        ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹)) =
        ∏ v ∈ V, ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹) :=
      finprod_mem_eq_finite_toFinset_prod (s := {v : PrimeF K | DivM K M v}) _ (finite_divM K hM)
    have hdens : densityM K M = ∏ v ∈ V, localDensity K v :=
      finprod_mem_eq_finite_toFinset_prod (s := {v : PrimeF K | DivM K M v}) _ (finite_divM K hM)
    have htwo : (2 : ℝ) ^ (RamV K M).ncard = ∏ v ∈ V, (if IsRamPrime K v then (2 : ℝ) else 1) := by
      have : RamV K M = ↑(V.filter fun v => IsRamPrime K v) := by
        ext v
        simp only [RamV, Set.mem_ofPred_eq, Finset.coe_filter, hmemV]
        exact and_comm
      rw [this, Set.ncard_coe_finset, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    have hkey : dA K 𝔞 M ν₀ * 2 ^ (RamV K M).ncard =
        (∏ v ∈ V, ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹)) *
          (densityM K M)⁻¹ := by
      rw [hdA, htwo, hdens, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v hv => ?_
      exact dLoc_mul v _ (hc v ((hmemV v).1 hv)).2
    have hne : (∏ v ∈ V, ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
      have hq := qv_two_le v
      have h1 : (qv K v : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have h2 : ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ ≠ 0 := by positivity
      exact mul_ne_zero h2 (by linarith)
    rw [hkey, hfin]
    generalize (∏ v ∈ V, ((qv K v : ℝ) ^ valAt K 𝔞 v ν₀)⁻¹ * (1 - (qv K v : ℝ)⁻¹)) = Q at hne ⊢
    generalize (∏ p ∈ primesOf hM, ((((p : ℕ) ^ N) ^ Fintype.card (IdxN K 𝔞) : ℕ) : ℝ)) = P
    rw [div_eq_mul_inv, mul_inv]
    calc (densityM K M)⁻¹ * P⁻¹ = (Q * Q⁻¹) * ((densityM K M)⁻¹ * P⁻¹) := by
          rw [mul_inv_cancel₀ hne, one_mul]
      _ = _ := by ring
  · rw [ite_eq_right hloc, ENNReal.toReal_zero]
    have hc : ¬ ∀ v : PrimeF K, DivM K M v →
        (IsRamPrime K v → IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)) ∧
        (IsInertP K v → Even (valAt K 𝔞 v ν₀)) := fun h => hloc (hcond.2 h)
    push Not at hc
    obtain ⟨v, hv, hbad⟩ := hc
    by_cases hr : IsRamPrime K v ∧ ¬ IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)
    · rw [ite_eq_right (fun h => hr.2 (h v ⟨hr.1, hv⟩)), mul_zero]
    · have hin := hbad (fun h1 => by by_contra h2; exact hr ⟨h1, h2⟩)
      have hz : dA K 𝔞 M ν₀ = 0 := by
        rw [hdA]
        refine Finset.prod_eq_zero ((hmemV v).2 hv) ?_
        unfold dLoc
        rw [ite_eq_right (not_or.2 hin.1), ite_eq_right (Nat.not_even_iff_odd.2 hin.2)]
      rw [hz, zero_mul, zero_div, zero_mul]

end

end EQL
end PartIV
end ArithmeticRigidity

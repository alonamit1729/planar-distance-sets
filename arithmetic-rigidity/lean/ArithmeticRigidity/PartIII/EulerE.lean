import Mathlib
import ArithmeticRigidity.PartIII.GapCM

/-!
# The Euler product `E` of `Statements.lean` converges

`eulerE K = ∏' 𝔓, (1 - N𝔓⁻¹)⁻¹` over the primes `𝔓` of `K` that are stable under complex
conjugation. A `tprod` that does not converge is `1` in Lean, so the definition is the paper's
`E` only if the product converges. It does: a stable prime is ramified (finitely many,
`ramSet_finite`) or has residue degree at least `2` over its rational prime `p`
(`sq_resChar_le_absNorm`), and `∑_𝔓 N𝔓⁻¹` over the primes of degree `≥ 2` converges (at most
`[K:ℚ]` primes over each `p`, each of norm `≥ p²`).

* `multipliable_eulerE` : the product converges;
* `eulerERamified`      : the hypothesis `EulerERamified` of `GapCM.lean`.
-/

open NumberField IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

/-! ## Primes of a number field over a rational prime -/

section Generic

variable {L : Type*} [Field L] [NumberField L]

/-- The rational prime under `𝔓` (the residue characteristic). -/
noncomputable def resChar (𝔓 : HeightOneSpectrum (𝓞 L)) : ℕ :=
  Ideal.absNorm (Ideal.under ℤ 𝔓.asIdeal)

theorem resChar_prime (𝔓 : HeightOneSpectrum (𝓞 L)) : (resChar 𝔓).Prime := by
  have : NeZero 𝔓.asIdeal := ⟨𝔓.ne_bot⟩
  exact Nat.absNorm_under_prime 𝔓.asIdeal

theorem resChar_mem (𝔓 : HeightOneSpectrum (𝓞 L)) : ((resChar 𝔓 : ℕ) : 𝓞 L) ∈ 𝔓.asIdeal :=
  Int.absNorm_under_mem 𝔓.asIdeal

/-- `N𝔓 = p^n` with `n ≥ 1`, `p` the residue characteristic. -/
theorem absNorm_eq_resChar_pow (𝔓 : HeightOneSpectrum (𝓞 L)) :
    ∃ n, 0 < n ∧ Ideal.absNorm 𝔓.asIdeal = resChar 𝔓 ^ n := by
  have := 𝔓.isMaximal
  obtain ⟨p, n, hn, hp, hpp, h⟩ := Ideal.exists_prime_and_absNorm_eq_pow 𝔓.asIdeal
  refine ⟨n, hn, ?_⟩
  have h1 : ((resChar 𝔓 : ℕ) : ℤ) ∣ (p : ℤ) := by
    have : (((p : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓.asIdeal := by simpa using hp
    exact Int.cast_mem_ideal_iff.1 this
  have h2 : resChar 𝔓 ∣ p := by exact_mod_cast h1
  have h3 : resChar 𝔓 = p :=
    ((Nat.dvd_prime hpp).1 h2).resolve_left (resChar_prime 𝔓).ne_one
  rw [h, h3]

theorem resChar_le_absNorm (𝔓 : HeightOneSpectrum (𝓞 L)) :
    resChar 𝔓 ≤ Ideal.absNorm 𝔓.asIdeal := by
  obtain ⟨n, hn, h⟩ := absNorm_eq_resChar_pow 𝔓
  rw [h]
  exact Nat.le_self_pow hn.ne' _

/-- At most `[L : ℚ]` primes lie over a rational prime. -/
theorem card_le_of_resChar_eq (s : Finset (HeightOneSpectrum (𝓞 L))) (q : ℕ)
    (hq : ∀ 𝔓 ∈ s, resChar 𝔓 = q) : s.card ≤ Module.finrank ℚ L := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨𝔓₀, h𝔓₀⟩
  · simp
  have hqp : q.Prime := hq 𝔓₀ h𝔓₀ ▸ resChar_prime 𝔓₀
  have hinj : Function.Injective (fun 𝔓 : HeightOneSpectrum (𝓞 L) => 𝔓.asIdeal) :=
    fun a b h => HeightOneSpectrum.ext h
  set t : Finset (Ideal (𝓞 L)) := s.image (fun 𝔓 => 𝔓.asIdeal) with ht
  have hcard : t.card = s.card := Finset.card_image_of_injective _ hinj
  have hdvd : ∏ I ∈ t, I ∣ Ideal.span {((q : ℕ) : 𝓞 L)} := by
    refine Finset.prod_primes_dvd _ (fun I hI => ?_) (fun I hI => ?_)
    · obtain ⟨𝔓, _, rfl⟩ := Finset.mem_image.1 hI
      exact Ideal.prime_of_isPrime 𝔓.ne_bot 𝔓.isPrime
    · obtain ⟨𝔓, h𝔓, rfl⟩ := Finset.mem_image.1 hI
      rw [Ideal.dvd_span_singleton, ← hq 𝔓 h𝔓]
      exact resChar_mem 𝔓
  have hnorm : Ideal.absNorm (Ideal.span {((q : ℕ) : 𝓞 L)}) = q ^ Module.finrank ℚ L := by
    rw [Ideal.absNorm_span_singleton, show ((q : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have h1 : ∏ I ∈ t, Ideal.absNorm I ∣ q ^ Module.finrank ℚ L := by
    rw [← hnorm, ← map_prod]
    exact map_dvd Ideal.absNorm hdvd
  have h2 : q ^ t.card ≤ ∏ I ∈ t, Ideal.absNorm I := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun I hI => ?_
    obtain ⟨𝔓, h𝔓, rfl⟩ := Finset.mem_image.1 hI
    rw [← hq 𝔓 h𝔓]
    exact resChar_le_absNorm 𝔓
  have h3 : q ^ t.card ≤ q ^ Module.finrank ℚ L :=
    h2.trans (Nat.le_of_dvd (pow_pos hqp.pos _) h1)
  rw [← hcard]
  exact (Nat.pow_le_pow_iff_right hqp.one_lt).1 h3

/-- `∑ 1/(N𝔓 - 1)` over the primes with `N𝔓 ≥ p²` converges. -/
theorem summable_degree_ge_two :
    Summable (fun 𝔓 : HeightOneSpectrum (𝓞 L) =>
      if resChar 𝔓 ^ 2 ≤ Ideal.absNorm 𝔓.asIdeal then
        (((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) - 1)⁻¹ else 0) := by
  classical
  have hZ : Summable (fun k : ℕ => (((k : ℝ)) ^ 2)⁻¹) := Real.summable_nat_pow_inv.2 one_lt_two
  set h : ℕ → ℝ := fun k => 2 * (((k : ℝ)) ^ 2)⁻¹ with hh
  have hhs : Summable h := hZ.mul_left 2
  have hh0 : ∀ k, 0 ≤ h k := fun k => by positivity
  refine summable_of_sum_le (c := Module.finrank ℚ L * ∑' k, h k) (fun 𝔓 => ?_) (fun u => ?_)
  · show (0 : ℝ) ≤ _
    split_ifs with hc
    · have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℕ) := by
        have := resChar_le_absNorm 𝔓
        have := (resChar_prime 𝔓).two_le
        exact_mod_cast (by omega : 2 ≤ Ideal.absNorm 𝔓.asIdeal)
      exact inv_nonneg.2 (by linarith)
    · exact le_rfl
  · have hterm : ∀ 𝔓 ∈ u, (if resChar 𝔓 ^ 2 ≤ Ideal.absNorm 𝔓.asIdeal then
        (((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) - 1)⁻¹ else 0) ≤ h (resChar 𝔓) := by
      intro 𝔓 _
      split_ifs with hc
      · have hq2 : (2 : ℝ) ≤ resChar 𝔓 := by exact_mod_cast (resChar_prime 𝔓).two_le
        have hN : ((resChar 𝔓 : ℕ) : ℝ) ^ 2 ≤ (Ideal.absNorm 𝔓.asIdeal : ℕ) := by exact_mod_cast hc
        have hpos : (0 : ℝ) < ((resChar 𝔓 : ℕ) : ℝ) ^ 2 := by positivity
        show _ ≤ 2 * (((resChar 𝔓 : ℕ) : ℝ) ^ 2)⁻¹
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) hpos]
        nlinarith
      · exact hh0 _
    calc ∑ 𝔓 ∈ u, _ ≤ ∑ 𝔓 ∈ u, h (resChar 𝔓) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ u.image resChar, (u.filter fun 𝔓 => resChar 𝔓 = k).card • h k :=
          Finset.sum_comp h resChar
      _ ≤ ∑ k ∈ u.image resChar, (Module.finrank ℚ L : ℝ) * h k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hh0 k)
          exact_mod_cast card_le_of_resChar_eq _ k fun 𝔓 h𝔓 => (Finset.mem_filter.1 h𝔓).2
      _ = (Module.finrank ℚ L : ℝ) * ∑ k ∈ u.image resChar, h k := by rw [Finset.mul_sum]
      _ ≤ (Module.finrank ℚ L : ℝ) * ∑' k, h k :=
          mul_le_mul_of_nonneg_left (hhs.sum_le_tsum _ fun k _ => hh0 k) (Nat.cast_nonneg _)

end Generic

/-! ## Stable primes are ramified or of degree at least two -/

theorem isConjStable_of_isRamified (K : CField) (𝔓 : HeightOneSpectrum (𝓞 K.K))
    (h : IsRamifiedPrime K 𝔓) : IsConjStablePrime K 𝔓 := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h x
  refine ⟨y + x, add_mem hy hx, ?_⟩
  push_cast
  rw [hyx]
  ring

/-- A prime that is stable under conjugation and not ramified has `N𝔓 ≥ p²`: if `N𝔓 = p`, every
integer of `K` is congruent to a rational integer modulo `𝔓`, so conjugation is trivial on
`𝒪_K/𝔓`. -/
theorem sq_resChar_le_absNorm (K : CField) (𝔓 : HeightOneSpectrum (𝓞 K.K))
    (hs : IsConjStablePrime K 𝔓) (hn : ¬ IsRamifiedPrime K 𝔓) :
    resChar 𝔓 ^ 2 ≤ Ideal.absNorm 𝔓.asIdeal := by
  obtain ⟨n, hn0, hN⟩ := absNorm_eq_resChar_pow 𝔓
  rcases Nat.lt_or_ge n 2 with h | h
  · exfalso
    apply hn
    have hn1 : n = 1 := by omega
    rw [hn1, pow_one] at hN
    have : Fact (resChar 𝔓).Prime := ⟨resChar_prime 𝔓⟩
    have hcard : Nat.card (𝓞 K.K ⧸ 𝔓.asIdeal) = resChar 𝔓 := by
      rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hone : (1 : 𝓞 K.K ⧸ 𝔓.asIdeal) ≠ 0 := by
      have : Nontrivial (𝓞 K.K ⧸ 𝔓.asIdeal) := Ideal.Quotient.nontrivial_iff.2 𝔓.isPrime.ne_top
      exact one_ne_zero
    have htop := zmultiples_eq_top_of_prime_card hcard hone
    intro x
    have hx : Ideal.Quotient.mk 𝔓.asIdeal x ∈ AddSubgroup.zmultiples (1 : 𝓞 K.K ⧸ 𝔓.asIdeal) := by
      rw [htop]; trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    have hd : x - (k : 𝓞 K.K) ∈ 𝔓.asIdeal := by
      rw [← Ideal.Quotient.eq, ← hk]
      simp
    obtain ⟨y, hy, hyx⟩ := hs _ hd
    refine ⟨y - (x - (k : 𝓞 K.K)), sub_mem hy hd, ?_⟩
    have hkc : (starRingEnd ℂ) ((((k : 𝓞 K.K)) : K.K) : ℂ) = ((((k : 𝓞 K.K)) : K.K) : ℂ) := by
      simp
    have e1 : (((x - (k : 𝓞 K.K) : 𝓞 K.K) : K.K) : ℂ) =
        ((x : K.K) : ℂ) - ((((k : 𝓞 K.K)) : K.K) : ℂ) := rfl
    have e2 : (((y - (x - (k : 𝓞 K.K)) : 𝓞 K.K) : K.K) : ℂ) =
        ((y : K.K) : ℂ) - (((x : K.K) : ℂ) - ((((k : 𝓞 K.K)) : K.K) : ℂ)) := rfl
    rw [e2, hyx, e1, map_sub, hkc]
    ring
  · rw [hN]
    exact Nat.pow_le_pow_right (resChar_prime 𝔓).pos h

/-! ## Convergence -/

theorem eulerFactor_eq (K : CField) (𝔓 : HeightOneSpectrum (𝓞 K.K)) :
    (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ =
      1 + (((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) - 1)⁻¹ := by
  have h : (2 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K 𝔓
  have h1 : ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have h2 : ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **The Euler product `E` converges.** -/
theorem multipliable_eulerE (K : CField) :
    Multipliable (fun 𝔓 : {𝔓 : HeightOneSpectrum (𝓞 K.K) // IsConjStablePrime K 𝔓} =>
      (1 - ((Ideal.absNorm 𝔓.1.asIdeal : ℕ) : ℝ)⁻¹)⁻¹) := by
  classical
  simp_rw [eulerFactor_eq]
  apply Real.multipliable_one_add_of_summable
  have h1 := (summable_degree_ge_two (L := K.K)).subtype (IsConjStablePrime K)
  have hfin : Set.Finite {𝔓 : {𝔓 : HeightOneSpectrum (𝓞 K.K) // IsConjStablePrime K 𝔓} |
      IsRamifiedPrime K 𝔓.1} :=
    (ramSet_finite K).preimage (Subtype.val_injective.injOn)
  have h2 : Summable (fun 𝔓 : {𝔓 : HeightOneSpectrum (𝓞 K.K) // IsConjStablePrime K 𝔓} =>
      (((Ideal.absNorm 𝔓.1.asIdeal : ℕ) : ℝ) - 1)⁻¹ -
        (if resChar 𝔓.1 ^ 2 ≤ Ideal.absNorm 𝔓.1.asIdeal then
          (((Ideal.absNorm 𝔓.1.asIdeal : ℕ) : ℝ) - 1)⁻¹ else 0)) := by
    refine summable_of_hasFiniteSupport (Set.Finite.subset hfin fun 𝔓 h𝔓 => ?_)
    by_contra hnr
    apply h𝔓
    show _ - _ = (0 : ℝ)
    rw [ite_eq_left (sq_resChar_le_absNorm K 𝔓.1 𝔓.2 hnr), sub_self]
  have h3 := h2.add h1
  refine h3.congr fun 𝔓 => ?_
  simp [Function.comp]

/-- The hypothesis `EulerERamified` of `GapCM.lean` holds: `E` is at least its subproduct over
the ramified primes. -/
theorem eulerERamified : EulerERamified := by
  classical
  intro K
  have hfin := ramSet_finite K
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  have hm := multipliable_eulerE K
  have hsub : ∏ 𝔓 ∈ hfin.toFinset, (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ =
      ∏ 𝔓 ∈ hfin.toFinset.subtype (IsConjStablePrime K),
        (1 - ((Ideal.absNorm 𝔓.1.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ := by
    rw [Finset.prod_subtype_eq_prod_filter (s := hfin.toFinset) (p := IsConjStablePrime K)
      (fun 𝔓 => (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹)]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext 𝔓
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨h, isConjStable_of_isRamified K 𝔓 h⟩, fun h => h.1⟩
  rw [hsub]
  exact hm.prod_le_tprod_of_nonneg
    (fun 𝔓 _ => zero_le_one.trans (one_le_eulerFactor K 𝔓.1))
    (fun 𝔓 _ => one_le_eulerFactor K 𝔓.1)

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms multipliable_eulerE
#print axioms eulerERamified
end AxiomCheck

/-
# EQNCount: exponents of fractional ideals of a Dedekind domain at a prime (generic lemmas)

Package `EQN*` (namespace `PartIV.EQN`): proof of `EQL.NormIffEta K 𝔞`; see the header of
`EQNMain.lean`. This file has no reference to the setting `K/F`: `R` is a Dedekind domain with
fraction field `L`, `v` a nonzero prime, `count L v I` Mathlib's exponent of `v` in `I`.

* `le_iff_count`, `mem_iff_count`: `x ∈ I ↔ ∀ v, v(I) ≤ v(x)`.
* `count_span_eq`: `v(u) = m` for `u ∈ v^m ∖ v^{m+1}`; `count_span_of_notMem`.
* `valuation_eq_exp_count`: `|a|_v = exp(-v(a))`.
* `count_eq_of_notMem`: `v(e) = v(J)` for `e ∈ J ∖ vJ`; `exists_gen_at`.
* `mem_pow_mul_iff`: for `a ∈ J ∖ {0}`: `a ∈ v^j J ↔ j + v(J) ≤ v(a)`.
* `exists_notMem_mul_mem`: if `v(J) ≤ v(x)` there is `r ∉ v` with `r x ∈ J` ("`x ∈ J` locally at
  `v`"); `count_le_of_mul_mem` is the converse.
* `exists_count_eq`: an element with prescribed exponents at finitely many primes (Chinese
  remainder theorem).
* `exists_sub_one_mem`: an ideal `𝔟` contained in no prime containing `c ≠ 0` contains some
  `b ≡ 1` modulo `c^m`.

No hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open IsDedekindDomain HeightOneSpectrum FractionalIdeal
open scoped nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQN

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {L : Type*} [Field L] [Algebra R L]
  [IsFractionRing R L]

/-- A nonzero fractional ideal all of whose exponents are `≥ 0` is integral. -/
theorem le_one_of_count_nonneg {Q : FractionalIdeal R⁰ L} (hQ : Q ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, 0 ≤ count L v Q) : Q ≤ 1 := by
  rw [← finprod_heightOneSpectrum_factorization' (K := L) hQ]
  refine finprod_induction (fun J : FractionalIdeal R⁰ L => J ≤ 1) le_rfl (fun x y hx hy => ?_)
    fun v => ?_
  · calc x * y ≤ 1 * 1 := mul_le_mul' hx hy
      _ = 1 := one_mul 1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (h v)
    rw [hn, zpow_natCast, ← FractionalIdeal.coeIdeal_pow]
    exact FractionalIdeal.coeIdeal_le_one

theorem le_iff_count {I J : FractionalIdeal R⁰ L} (hI : I ≠ 0) (hJ : J ≠ 0) :
    I ≤ J ↔ ∀ v : HeightOneSpectrum R, count L v J ≤ count L v I := by
  refine ⟨fun h v => count_mono L v hI h, fun h => ?_⟩
  have hQ : I * J⁻¹ ≠ 0 := mul_ne_zero hI (inv_ne_zero hJ)
  have h1 : I * J⁻¹ ≤ 1 := le_one_of_count_nonneg hQ fun v => by
    rw [count_mul L v hI (inv_ne_zero hJ), count_inv]
    linarith [h v]
  calc I = I * J⁻¹ * J := by rw [mul_assoc, inv_mul_cancel₀ hJ, mul_one]
    _ ≤ 1 * J := mul_le_mul' h1 le_rfl
    _ = J := one_mul J

theorem mem_iff_count {x : L} (hx : x ≠ 0) {I : FractionalIdeal R⁰ L} (hI : I ≠ 0) :
    x ∈ I ↔ ∀ v : HeightOneSpectrum R, count L v I ≤ count L v (spanSingleton R⁰ x) := by
  rw [← le_iff_count (spanSingleton_ne_zero_iff.2 hx) hI, spanSingleton_le_iff_mem]

theorem count_span_mul (v : HeightOneSpectrum R) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    count L v (spanSingleton R⁰ (x * y)) =
      count L v (spanSingleton R⁰ x) + count L v (spanSingleton R⁰ y) := by
  rw [map_mul, count_mul L v (spanSingleton_ne_zero_iff.2 hx)
    (spanSingleton_ne_zero_iff.2 hy)]

theorem count_span_inv (v : HeightOneSpectrum R) (x : L) :
    count L v (spanSingleton R⁰ x⁻¹) = -count L v (spanSingleton R⁰ x) := by
  rw [← spanSingleton_inv, count_inv]

/-- `v(u) = m` for `u ∈ v^m ∖ v^{m+1}`. -/
theorem count_span_eq (v : HeightOneSpectrum R) {u : R} (m : ℕ) (h1 : u ∈ v.asIdeal ^ m)
    (h2 : u ∉ v.asIdeal ^ (m + 1)) :
    count L v (spanSingleton R⁰ (algebraMap R L u)) = m := by
  have hu : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
  have hs : Ideal.span {u} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hu
  rw [← coeIdeal_span_singleton, count_coeIdeal L v hs,
    Ideal.count_associates_factors_eq hs v.isPrime v.ne_bot]
  have := Ideal.count_normalizedFactors_eq (p := v.asIdeal) (x := Ideal.span {u}) (n := m)
    ((Ideal.span_singleton_le_iff_mem _).2 h1) (fun h => h2 ((Ideal.span_singleton_le_iff_mem _).1 h))
  exact_mod_cast this

theorem count_span_of_notMem (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal) :
    count L v (spanSingleton R⁰ (algebraMap R L r)) = 0 := by
  have := count_span_eq (L := L) v 0 (u := r) (by simp) (by simpa using hr)
  simpa using this

/-- `|a|_v = exp(-v(a))`. -/
theorem valuation_eq_exp_count (v : HeightOneSpectrum R) {a : L} (ha : a ≠ 0) :
    v.valuation L a = WithZero.exp (-(count L v (spanSingleton R⁰ a))) := by
  obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at ha
  have hI : spanSingleton R⁰ (algebraMap R L s / algebraMap R L t) =
      spanSingleton R⁰ ((algebraMap R L) t)⁻¹ * ((Ideal.span {s} : Ideal R) :
        FractionalIdeal R⁰ L) := by
    rw [coeIdeal_span_singleton, ← map_mul, div_eq_inv_mul]
  rw [count_well_defined L v (spanSingleton_ne_zero_iff.2 ha) hI, map_div₀,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap, v.intValuation_if_neg hs0,
    v.intValuation_if_neg ht0, ← WithZero.exp_sub]
  congr 1
  ring

/-- `v(e) = v(J)` for `e ∈ J ∖ vJ`. -/
theorem count_eq_of_notMem (v : HeightOneSpectrum R) {J : FractionalIdeal R⁰ L} {e : L}
    (he : e ∈ J) (hne : e ∉ (v.asIdeal : FractionalIdeal R⁰ L) * J) :
    count L v (spanSingleton R⁰ e) = count L v J := by
  have he0 : e ≠ 0 := fun h => hne (h ▸ zero_mem _)
  have hJ : J ≠ 0 := fun h => he0 (by rw [h] at he; simpa using he)
  have hv0 : (v.asIdeal : FractionalIdeal R⁰ L) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have h1 := (mem_iff_count he0 hJ).1 he
  rw [mem_iff_count he0 (mul_ne_zero hv0 hJ)] at hne
  push Not at hne
  obtain ⟨w, hw⟩ := hne
  rw [count_mul L w hv0 hJ] at hw
  by_cases hwv : w = v
  · subst hwv
    rw [count_self] at hw
    have := h1 w
    omega
  · rw [count_maximal_coprime L w (Ne.symm hwv)] at hw
    have := h1 w
    omega

theorem exists_gen_at (v : HeightOneSpectrum R) {J : FractionalIdeal R⁰ L} (hJ : J ≠ 0) :
    ∃ e ∈ J, e ≠ 0 ∧ count L v (spanSingleton R⁰ e) = count L v J := by
  have hv0 : (v.asIdeal : FractionalIdeal R⁰ L) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have hnle : ¬ J ≤ (v.asIdeal : FractionalIdeal R⁰ L) * J := by
    intro hle
    have := count_mono L v hJ hle
    rw [count_mul L v hv0 hJ, count_self] at this
    omega
  obtain ⟨e, he, hne⟩ := Set.not_subset.1 hnle
  exact ⟨e, he, fun h => hne (h ▸ zero_mem _), count_eq_of_notMem v he hne⟩

open scoped Classical in
/-- For `a ∈ J ∖ {0}`: `a ∈ v^j J ↔ j + v(J) ≤ v(a)`. -/
theorem mem_pow_mul_iff (v : HeightOneSpectrum R) {J : FractionalIdeal R⁰ L} {a : L}
    (ha0 : a ≠ 0) (ha : a ∈ J) (j : ℕ) :
    a ∈ ((v.asIdeal ^ j : Ideal R) : FractionalIdeal R⁰ L) * J ↔
      (j : ℤ) + count L v J ≤ count L v (spanSingleton R⁰ a) := by
  have hJ : J ≠ 0 := fun h => ha0 (by rw [h] at ha; simpa using ha)
  have hv0 : ((v.asIdeal ^ j : Ideal R) : FractionalIdeal R⁰ L) ≠ 0 :=
    coeIdeal_ne_zero.2 (pow_ne_zero _ v.ne_bot)
  have h1 := (mem_iff_count ha0 hJ).1 ha
  rw [mem_iff_count ha0 (mul_ne_zero hv0 hJ)]
  have hc : ∀ w : HeightOneSpectrum R,
      count L w (((v.asIdeal ^ j : Ideal R) : FractionalIdeal R⁰ L) * J) =
        (if w = v then (j : ℤ) else 0) + count L w J := by
    intro w
    rw [count_mul L w hv0 hJ, coeIdeal_pow, count_pow]
    split_ifs with h
    · subst h; rw [count_self]; ring
    · rw [count_maximal_coprime L w (Ne.symm h)]; ring
  constructor
  · intro h
    have := h v
    rw [hc, ite_eq_left rfl] at this
    exact this
  · intro h w
    rw [hc]
    split_ifs with hw
    · subst hw; exact h
    · rw [zero_add]; exact h1 w

/-- If `v(J) ≤ v(x)`, then `r x ∈ J` for some `r ∉ v`. -/
theorem exists_notMem_mul_mem (v : HeightOneSpectrum R) {x : L} (hx : x ≠ 0)
    {J : FractionalIdeal R⁰ L} (hJ : J ≠ 0)
    (h : count L v J ≤ count L v (spanSingleton R⁰ x)) :
    ∃ r : R, r ∉ v.asIdeal ∧ algebraMap R L r * x ∈ J := by
  obtain ⟨e, he, he0, hec⟩ := exists_gen_at v hJ
  have hval : v.valuation L (x / e) ≤ 1 := by
    rw [valuation_eq_exp_count v (div_ne_zero hx he0), div_eq_mul_inv,
      count_span_mul v hx (inv_ne_zero he0), count_span_inv, hec, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    omega
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := L) (x / e) hval
  refine ⟨d, d.2, ?_⟩
  have : algebraMap R L d * x = algebraMap R L n * e := by
    rw [← hnd]; field_simp
  rw [this, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ he

theorem count_le_of_mul_mem (v : HeightOneSpectrum R) {x : L} (hx : x ≠ 0)
    {J : FractionalIdeal R⁰ L} (hJ : J ≠ 0) {r : R} (hr : r ∉ v.asIdeal)
    (h : algebraMap R L r * x ∈ J) : count L v J ≤ count L v (spanSingleton R⁰ x) := by
  have hr0 : algebraMap R L r ≠ 0 := by
    intro h0
    apply hr
    rw [(IsFractionRing.injective R L).eq_iff' (map_zero _)] at h0
    rw [h0]; exact zero_mem _
  have := (mem_iff_count (mul_ne_zero hr0 hx) hJ).1 h v
  rwa [count_span_mul v hr0 hx, count_span_of_notMem v hr, zero_add] at this

/-- An element with prescribed exponents at finitely many primes. -/
theorem exists_count_eq (s : Finset (HeightOneSpectrum R)) (m : HeightOneSpectrum R → ℕ) :
    ∃ u : R, u ≠ 0 ∧ ∀ v ∈ s, count L v (spanSingleton R⁰ (algebraMap R L u)) = m v := by
  classical
  by_cases hs : s = ∅
  · exact ⟨1, one_ne_zero, by simp [hs]⟩
  have hπ : ∀ v : HeightOneSpectrum R, ∃ π : R, π ∈ v.asIdeal ^ m v ∧ π ∉ v.asIdeal ^ (m v + 1) := by
    intro v
    have hlt : v.asIdeal ^ (m v + 1) < v.asIdeal ^ m v :=
      Ideal.pow_right_strictAnti _ v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self _)
    obtain ⟨π, h1, h2⟩ := exists_mem_notMem_of_lt hlt
    exact ⟨π, h1, h2⟩
  choose π hπ1 hπ2 using hπ
  obtain ⟨u, hu⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s)
    (fun v : HeightOneSpectrum R => v.asIdeal) (fun v => m v + 1) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => π v.1)
  have key : ∀ v ∈ s, u ∈ v.asIdeal ^ m v ∧ u ∉ v.asIdeal ^ (m v + 1) := by
    intro v hv
    have h1 := hu v hv
    constructor
    · have h2 : u - π v ∈ v.asIdeal ^ m v := Ideal.pow_le_pow_right (Nat.le_succ _) h1
      have := add_mem h2 (hπ1 v)
      rwa [sub_add_cancel] at this
    · intro h3
      apply hπ2 v
      have := sub_mem h3 h1
      rwa [sub_sub_cancel] at this
  obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.1 hs
  refine ⟨u, fun h => (key v₀ hv₀).2 (h ▸ zero_mem _), fun v hv => ?_⟩
  exact count_span_eq v (m v) (key v hv).1 (key v hv).2

omit [IsDedekindDomain R] in
/-- An ideal contained in no prime that contains `c ≠ 0` has an element `≡ 1` modulo `c^m`. -/
theorem exists_sub_one_mem (𝔟 : Ideal R) {c : R} (hc : c ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, c ∈ v.asIdeal → ¬ 𝔟 ≤ v.asIdeal) (m : ℕ) :
    ∃ b ∈ 𝔟, ∃ t : R, b - 1 = c ^ m * t := by
  have h1 : 𝔟 ⊔ Ideal.span {c} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hcM : c ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hM0 : M ≠ ⊥ := fun h0 => hc (by rw [h0] at hcM; simpa using hcM)
    exact h ⟨M, hM.isPrime, hM0⟩ hcM (le_sup_left.trans hle)
  have h2 : 𝔟 ⊔ Ideal.span {c ^ m} = ⊤ := by
    rw [← Ideal.span_singleton_pow]
    exact Ideal.sup_pow_eq_top (n := m) h1 |>.symm ▸ rfl
  obtain ⟨b, hb, y, hy, hby⟩ := Submodule.mem_sup.1 (h2 ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨b, hb, -t, by linear_combination hby⟩

end EQN
end PartIV
end ArithmeticRigidity

module

public import Application.OrderTransfer

/-!
# Recovering the multiplier ideal from a motion denominator

The orders of the ideal ratio at any two conjugate primes are opposite,
including primes outside the list of tests. Its numerator ideal is therefore
the conjugate of its denominator. For a fixed orientation the remaining
ideal factors cancel, leaving the principal ideal of the transported slope.
-/

public section

open IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors

namespace PriceEntropy
namespace PrimePairs

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)
  [Fintype Y] {x : Y → ℂ} {z : Y → K} {A B : ℂ}

/-- Transport through the similarity preserves the norm-one multiplier identity. -/
theorem fieldSlope_mul_conj (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) :
    fieldSlope K A b a * onField P.stable (fieldSlope K A b a) = 1 := by
  have hA : ‖orientSource b A‖ = ‖A‖ := by
    cases b
    · rfl
    · exact Complex.norm_conj _
  apply Subtype.ext
  change (↑(fieldSlope K A b a) : ℂ) * conj (↑(fieldSlope K A b a) : ℂ) = 1
  rw [P.fieldSlope_coe h b ha, Complex.mul_conj, Complex.normSq_eq_norm_sq, mappedSlope,
    norm_div, norm_mul, orientLabel_unit h.inj ha, hA, mul_one,
    div_self (norm_ne_zero_iff.mpr h.scale), one_pow, Complex.ofReal_one]

/-- Opposite exponents hold at every conjugate pair, even when the prime is fixed
or the test list is empty. -/
theorem opposite_of_map (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (v w : HeightOneSpectrum R)
    (hm : Ideal.map ((onField P.stable).onIntegralModel R).toRingHom v.asIdeal = w.asIdeal) :
    count K w (P.ratio A b a) = -count K v (P.ratio A b a) := by
  let τ := onField P.stable
  let σ := τ.onIntegralModel R
  have hrev : Ideal.map σ.toRingHom w.asIdeal = v.asIdeal := by
    have hinv : σ.toRingHom.comp σ.toRingHom = RingHom.id R := by
      ext t
      apply IsFractionRing.injective R K
      change algebraMap R K (σ (σ t)) = algebraMap R K t
      unfold σ
      rw [RingEquiv.algebraMap_onIntegralModel, RingEquiv.algebraMap_onIntegralModel]
      exact τ.left_inv _
    rw [← hm]
    change Ideal.map σ.toRingHom (Ideal.map σ.toRingHom v.asIdeal) = _
    rw [Ideal.map_map, hinv, Ideal.map_id]
  have hi : count K w (P.inputIdeal b) + count K v (P.inputIdeal b) =
      count K w I + count K v I := by
    cases b
    · rfl
    · change count K w P.conjugateIdeal + count K v P.conjugateIdeal = _
      rw [P.conjugateIdeal_spec.2.2 v w hm, P.conjugateIdeal_spec.2.2 w v hrev, add_comm]
  have hu := P.slope_ne h b ha
  have hu' := (map_ne_zero_iff τ τ.injective).mpr hu
  have ho := congrArg (localOrder w) (P.fieldSlope_mul_conj h b ha)
  rw [localOrder_mul w hu hu',
    localOrder_equiv σ τ (RingEquiv.algebraMap_onIntegralModel R τ) v w hm] at ho
  unfold localOrder at ho
  rw [map_one, count_one] at ho
  have hs : spanSingleton R⁰ (fieldSlope K A b a) ≠ 0 := spanSingleton_ne_zero_iff.mpr hu
  simp only [ratio, count_div _ (mul_ne_zero hs (P.inputIdeal_ne b)) P.nonzero,
    count_mul K _ hs (P.inputIdeal_ne b)]
  omega

private theorem actual_ratio_ne (h : Placement I T x z A B) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) : P.ratio A b a ≠ 0 :=
  div_ne_zero (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha))
    (P.inputIdeal_ne b)) P.nonzero

/-- The numerator of the ratio is precisely the conjugate of its denominator. -/
theorem conj_mem_ratio_mul_denominatorPart (h : Placement I T x z A B) (b : Bool)
    {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) (t : K) :
    onField P.stable t ∈ P.ratio A b a * denominatorPart (P.ratio A b a) ↔
      t ∈ denominatorPart (P.ratio A b a) := by
  let τ := onField P.stable
  let σ := τ.onIntegralModel R
  have hr := P.actual_ratio_ne h b ha
  have hd := denominatorPart_ne_zero hr
  obtain ⟨N, hn, hmem, hc⟩ := exists_image_with_count σ τ
    (RingEquiv.algebraMap_onIntegralModel R τ) hd
  have he : P.ratio A b a * denominatorPart (P.ratio A b a) = N := by
    rw [← finprod_heightOneSpectrum_factorization' K (mul_ne_zero hr hd),
      ← finprod_heightOneSpectrum_factorization' K hn]
    apply finprod_congr
    intro w
    let v := HeightOneSpectrum.comap σ.toRingHom σ.surjective w
    have hm : Ideal.map σ.toRingHom v.asIdeal = w.asIdeal := Ideal.map_comap_eq_self_of_equiv σ _
    apply congrArg fun n : ℤ => (w.asIdeal : FractionalIdeal R⁰ K) ^ n
    rw [count_mul K w hr hd, hc v w hm, count_denominatorPart w hr,
      count_denominatorPart v hr, P.opposite_of_map h b ha v w hm]
    omega
  rw [he]
  exact hmem t

/-- Among actual labels of a fixed orientation, the denominator ideal determines
the principal ideal of the transported multiplier. -/
theorem spanSingleton_fieldSlope_eq_of_denominatorPart_eq (h : Placement I T x z A B)
    (b : Bool) {a a' : ℂ × ℂ} (ha : a ∈ orientLabels x b) (ha' : a' ∈ orientLabels x b)
    (hd : denominatorPart (P.ratio A b a) = denominatorPart (P.ratio A b a')) :
    spanSingleton R⁰ (fieldSlope K A b a) = spanSingleton R⁰ (fieldSlope K A b a') := by
  have he : P.ratio A b a * denominatorPart (P.ratio A b a) =
      P.ratio A b a' * denominatorPart (P.ratio A b a') := by
    ext t
    obtain ⟨u, rfl⟩ := (onField P.stable).surjective t
    rw [P.conj_mem_ratio_mul_denominatorPart h b ha,
      P.conj_mem_ratio_mul_denominatorPart h b ha', hd]
  rw [hd] at he
  have hr := mul_right_cancel₀ (denominatorPart_ne_zero (P.actual_ratio_ne h b ha')) he
  exact mul_right_cancel₀ (P.inputIdeal_ne b) ((div_left_inj₀ P.nonzero).mp hr)

end PrimePairs
end PriceEntropy

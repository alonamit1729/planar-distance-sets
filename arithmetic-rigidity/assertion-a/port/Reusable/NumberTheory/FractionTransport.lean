module
public import Reusable.NumberTheory.LocalOrder
public import Reusable.NumberTheory.PrimeTransport

/-!
# Transport of fractional ideals and their exponents

The equivalence of the fraction field may act nontrivially on the base ring.
-/
public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace FractionalIdeal
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (σ : R ≃+* R) (τ : K ≃+* K)
  (he : ∀ a, algebraMap R K (σ a) = τ (algebraMap R K a))

include he in
/-- Orders of elements commute with an automorphism of the fraction field
which restricts to the indicated ring automorphism. -/
theorem localOrder_equiv (v w : HeightOneSpectrum R)
    (hv : Ideal.map σ.toRingHom v.asIdeal = w.asIdeal) (x : K) :
    localOrder w (τ x) = localOrder v x := by
  classical
  have base (a : R) (ha : a ≠ 0) :
      localOrder w (τ (algebraMap R K a)) = localOrder v (algebraMap R K a) := by
    have h₁ : (Ideal.span {a} : Ideal R) ≠ 0 := by
      rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    have h₂ : (Ideal.span {σ a} : Ideal R) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact (map_ne_zero_iff σ σ.injective).mpr ha
    have ht := Ideal.count_factors_map_equiv σ v w hv h₁
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom] at ht
    rw [← he, localOrder, localOrder, ← coeIdeal_span_singleton, ← coeIdeal_span_singleton,
      count_coeIdeal K w h₂, count_coeIdeal K v h₁, ht]
  by_cases hx : x = 0
  · simp only [hx, map_zero, localOrder, count_zero]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := fun h => hx (by rw [h, map_zero, zero_div])
  have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
  have ha' := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
  rw [map_div₀, localOrder_div w ((map_ne_zero_iff τ τ.injective).mpr ha') ((map_ne_zero_iff τ τ.injective).mpr hb'),
    localOrder_div v ha' hb', base a ha, base b (nonZeroDivisors.ne_zero hb)]

include he in
/-- A nonzero fractional ideal has an image under a semilinear automorphism,
and its exponents are transported by the induced permutation of primes. -/
theorem exists_image_with_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ J : FractionalIdeal R⁰ K, J ≠ 0 ∧ (∀ t : K, τ t ∈ J ↔ t ∈ I) ∧
      ∀ v w : HeightOneSpectrum R, Ideal.map σ.toRingHom v.asIdeal = w.asIdeal →
        count K w J = count K v I := by
  classical
  obtain ⟨a,U,ha,hu⟩ := exists_eq_spanSingleton_mul I
  have hU := ideal_factor_ne_zero hI hu
  have hσU : Ideal.map σ.toRingHom U ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (f := σ.toRingHom) σ.injective).not.mpr hU
  have hσa := (map_ne_zero_iff σ σ.injective).mpr ha
  have hA := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hσa
  let J : FractionalIdeal R⁰ K :=
    spanSingleton R⁰ (algebraMap R K (σ a))⁻¹ * ↑(Ideal.map σ.toRingHom U)
  have hJ : J ≠ 0 := mul_ne_zero (spanSingleton_ne_zero_iff.mpr (inv_ne_zero hA))
    (coeIdeal_ne_zero.mpr hσU)
  refine ⟨J,hJ,?_,?_⟩
  · intro t
    rw [hu]
    unfold J
    simp only [mem_singleton_mul, mem_coeIdeal, Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective, RingEquiv.coe_toRingHom]
    constructor
    · rintro ⟨_,⟨_,⟨r,hr,rfl⟩,rfl⟩,ht⟩
      refine ⟨_,⟨r,hr,rfl⟩,τ.injective ?_⟩
      rw [ht, map_mul, map_inv₀, he, he]
    · rintro ⟨_,⟨r,hr,rfl⟩,ht⟩
      refine ⟨_,⟨σ r,⟨r,hr,rfl⟩,rfl⟩,?_⟩
      rw [ht, map_mul, map_inv₀, he, he]
  · intro v w hv
    have hp := Ideal.count_factors_map_equiv σ v w hv (constant_factor_ne_zero hI hu)
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom] at hp
    rw [count_well_defined K w hJ (a := σ a) (J := Ideal.map σ.toRingHom U) rfl,
      count_well_defined K v hI hu, Ideal.count_factors_map_equiv σ v w hv hU, hp]

end FractionalIdeal

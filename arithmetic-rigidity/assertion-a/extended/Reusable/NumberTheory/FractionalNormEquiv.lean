module

public import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Absolute norms under compatible ring and fraction field isomorphisms

The induced quotient ring isomorphisms preserve the indices of both an
integral numerator and a principal denominator. No choices of bases or
generators of the fractional ideal are required.
-/

public section
open scoped nonZeroDivisors

/-- Transport along a ring isomorphism preserves the absolute ideal norm. -/
theorem Ideal.absNorm_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] (σ : R ≃+* S) (U : Ideal R) :
    Ideal.absNorm (Ideal.map σ.toRingHom U) = Ideal.absNorm U := by
  by_cases h : U = ⊥
  · rw [h, Ideal.map_bot, Ideal.absNorm_bot, Ideal.absNorm_bot]
  have h' := (Ideal.map_eq_bot_iff_of_injective (f := σ.toRingHom) σ.injective).not.mpr h
  rw [Ideal.absNorm_of_ne_bot h', Ideal.absNorm_of_ne_bot h,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv U (Ideal.map σ.toRingHom U) σ rfl).symm.toEquiv

namespace FractionalIdeal

/-- If a field isomorphism takes one fractional ideal onto another and
restricts to an isomorphism of the base rings, the two absolute norms agree.
The ideals may be zero. -/
theorem absNorm_eq_of_equiv {R S K L : Type*}
    [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
    [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] [Module.Finite ℤ S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (σ : R ≃+* S) (τ : K ≃+* L)
    (he : ∀ a, algebraMap S L (σ a) = τ (algebraMap R K a))
    {I : FractionalIdeal R⁰ K} {J : FractionalIdeal S⁰ L}
    (h : ∀ x, τ x ∈ J ↔ x ∈ I) : absNorm J = absNorm I := by
  obtain ⟨a, U, _, hI⟩ := exists_eq_spanSingleton_mul I
  have hJ : J = spanSingleton S⁰ (algebraMap S L (σ a))⁻¹ * ↑(Ideal.map σ.toRingHom U) := by
    apply ext
    intro y
    obtain ⟨x, rfl⟩ := τ.surjective y
    rw [h, hI]
    simp only [mem_singleton_mul, mem_coeIdeal, Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective, RingEquiv.coe_toRingHom]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨_, ⟨σ r, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
      rw [map_mul, map_inv₀, he, he]
    · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hx⟩
      refine ⟨_, ⟨r, hr, rfl⟩, τ.injective ?_⟩
      rw [hx, map_mul, map_inv₀, he, he]
  have ha := Ideal.absNorm_map_ringEquiv σ (Ideal.span {a})
  rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom] at ha
  rw [hJ, hI, map_mul, map_mul, ← spanSingleton_inv, ← spanSingleton_inv,
    ← coeIdeal_span_singleton, ← coeIdeal_span_singleton, map_inv₀, map_inv₀,
    coeIdeal_absNorm, coeIdeal_absNorm, coeIdeal_absNorm, coeIdeal_absNorm,
    Ideal.absNorm_map_ringEquiv, ha]

end FractionalIdeal

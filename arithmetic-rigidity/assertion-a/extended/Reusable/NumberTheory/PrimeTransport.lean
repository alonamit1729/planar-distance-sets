module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Transporting prime exponents along equivalences of Dedekind domains -/

public section
open IsDedekindDomain
namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]

open Classical in
/-- A ring equivalence preserves the exponent of a height-one prime in
a nonzero ideal. The target prime may be specified independently. -/
theorem count_factors_map_equiv (σ : R ≃+* S)
    (v : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (hvw : map σ.toRingHom v.asIdeal = w.asIdeal) {I : Ideal R} (hI : I ≠ 0) :
    (Associates.mk w.asIdeal).count (Associates.mk (map σ.toRingHom I)).factors =
      (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  have hm : map σ.toRingHom I ≠ 0 := by
    intro h
    apply hI
    rw [← comap_map_of_bijective σ.toRingHom σ.bijective (I := I), h]
    exact (comap_bot_of_injective σ.toRingHom σ.injective)
  have hle (n : ℕ) :
      n ≤ (Associates.mk w.asIdeal).count (Associates.mk (map σ.toRingHom I)).factors ↔
      n ≤ (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
    rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hm)
      w.associates_irreducible,
      ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI)
      v.associates_irreducible, ← Associates.mk_pow, ← Associates.mk_pow,
      Associates.mk_le_mk_iff_dvd, Associates.mk_le_mk_iff_dvd, dvd_iff_le, dvd_iff_le,
      ← hvw, ← Ideal.map_pow, map_le_iff_le_comap, comap_map_of_bijective σ.toRingHom σ.bijective]
  exact le_antisymm ((hle _).mp le_rfl) ((hle _).mpr le_rfl)

end Ideal

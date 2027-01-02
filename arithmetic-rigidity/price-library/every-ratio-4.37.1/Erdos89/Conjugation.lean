module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.Principal

@[expose] public section

/-!
# Conjugation and prime exponents

Equal lengths give the same product of a principal ideal and its
conjugate. At a fixed prime this determines the exponent. At an exchanged
pair it determines the sum of the two exponents.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

theorem map_size (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map (f : 𝓞 K →+* 𝓞 K) I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact Nat.card_congr
    (Ideal.quotientEquiv I (Ideal.map (f : 𝓞 K →+* 𝓞 K) I) f rfl).symm.toEquiv

def mapped (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) : Place K where
  asIdeal := Ideal.map (f : 𝓞 K →+* 𝓞 K) p.asIdeal
  isPrime := by
    have := p.isPrime
    exact Ideal.map_isPrime_of_equiv f
  ne_bot := fun h => p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)

theorem mapped_twice {f : 𝓞 K ≃+* 𝓞 K} (hf : Function.Involutive f) :
    Function.Involutive (mapped f) := by
  have h : f.toRingHom.comp f.toRingHom = RingHom.id _ := RingHom.ext fun x => hf x
  intro p
  apply IsDedekindDomain.HeightOneSpectrum.ext
  change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal) = _
  rw [Ideal.map_map,h,Ideal.map_id]

def ord (p : Place K) (I : Ideal (𝓞 K)) := multiplicity p.asIdeal I

theorem ord_ge (p : Place K) {I : Ideal (𝓞 K)} (hi : I ≠ 0) {m : ℕ} :
    m ≤ ord p I ↔ p.asIdeal ^ m ∣ I :=
  (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm

theorem ord_mul (p : Place K) {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ord p (I*J) = ord p I + ord p J :=
  multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero hi hj))

theorem ord_span_map (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) {v : 𝓞 K} (hv : v ≠ 0) :
    ord (mapped f p) (principal (f v)) = ord p (principal v) := by
  have hfv := f.map_ne_zero_iff.mpr hv
  have h (m : ℕ) : m ≤ ord (mapped f p) (principal (f v)) ↔ m ≤ ord p (principal v) := by
    rw [ord_ge _ (principal_ne.mpr hfv),ord_ge _ (principal_ne.mpr hv),
      principal,principal,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
    change f v ∈ Ideal.map (f : 𝓞 K →+* 𝓞 K) p.asIdeal ^ m ↔ _
    rw [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective (f : 𝓞 K →+* 𝓞 K) f.surjective]
    exact ⟨fun ⟨x, hx, hfx⟩ => (f.injective hfx) ▸ hx, fun hv' => ⟨v, hv', rfl⟩⟩
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

end Erdos89.Lattice

open Erdos89.Lattice

namespace Erdos89.StableField

variable (F : StableField)

def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)

theorem conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))

def flip : 𝓞 F.K ≃+* 𝓞 F.K := RingOfIntegers.mapRingEquiv
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective)

@[simp] theorem eval_flip (v : 𝓞 F.K) : F.evalC (F.flip v) = starRingEnd ℂ (F.evalC v) := rfl

theorem flip_inv : Function.Involutive F.flip := by
  intro v
  apply F.evalC_injective
  rw [eval_flip,eval_flip,Complex.conj_conj]

def mirror : Exchange F.K where
  act := mapped F.flip
  inv := mapped_twice F.flip_inv
  size p := congrArg Nat.cast (map_size F.flip p.asIdeal)

def lengthIdeal (v : 𝓞 F.K) := principal v * principal (F.flip v)

theorem lengthIdeal_ne {v : 𝓞 F.K} (hv : v ≠ 0) : F.lengthIdeal v ≠ 0 :=
  mul_ne_zero (principal_ne.mpr hv) (principal_ne.mpr (F.flip.map_ne_zero_iff.mpr hv))

theorem lengthIdeal_eq {v w : 𝓞 F.K} (h : ‖F.evalC v‖ = ‖F.evalC w‖) :
    F.lengthIdeal v = F.lengthIdeal w := by
  have he : v * F.flip v = w * F.flip w := by
    apply F.evalC_injective
    simp only [map_mul,eval_flip,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp only [lengthIdeal,principal,Ideal.span_singleton_mul_span_singleton,he]

theorem ord_lengthIdeal {v : 𝓞 F.K} (hv : v ≠ 0) (p : Place F.K) :
    ord p (F.lengthIdeal v) = ord p (principal v) + ord (F.mirror.act p) (principal v) := by
  have hh := ord_span_map F.flip (mapped F.flip p) hv
  rw [mapped_twice F.flip_inv p] at hh
  rw [lengthIdeal,ord_mul p (principal_ne.mpr hv)
    (principal_ne.mpr (F.flip.map_ne_zero_iff.mpr hv)),hh]
  rfl

theorem lengthIdeal_size (v : 𝓞 F.K) :
    (Ideal.absNorm (F.lengthIdeal v) : ℝ) = (Ideal.absNorm (principal v) : ℝ)^2 := by
  have h : principal (F.flip v) = Ideal.map (F.flip : 𝓞 F.K →+* 𝓞 F.K) (principal v) := by
    simp only [principal,Ideal.map_span,Set.image_singleton]
    rfl
  rw [lengthIdeal,h,map_mul,map_size,Nat.cast_mul,sq]

end Erdos89.StableField

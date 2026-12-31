module
public import Reusable.NumberTheory.FractionTransport
public import Reusable.NumberTheory.IntegralRestriction
public import Reusable.NumberTheory.DenominatorPart
public import Application.TransportMotion
import Mathlib.Tactic.Linarith

/-! # Relative orders on a list of prime pairs exchanged by conjugation -/
@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
open Classical
namespace PriceEntropy

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

/-- Complex conjugation restricted to the specified subfield. -/
def onField (hk : ∀ v ∈ K, conj v ∈ K) : K ≃+* K where
  toFun x := ⟨conj (x:ℂ), hk _ x.property⟩
  invFun x := ⟨conj (x:ℂ), hk _ x.property⟩
  left_inv _ := Subtype.ext (starRingEnd_self_apply _)
  right_inv _ := Subtype.ext (starRingEnd_self_apply _)
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x:ℂ) (y:ℂ))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x:ℂ) (y:ℂ))

/-- Data needed of the prime pairs. A pair is indexed independently of its
residue characteristic, so repeated rational primes are allowed. -/
structure PrimePairs (I : FractionalIdeal R⁰ K) (T : ℝ) (ι : Type*) where
  nonzero : I ≠ 0
  stable : ∀ v ∈ K, conj v ∈ K
  left : ι → HeightOneSpectrum R
  right : ι → HeightOneSpectrum R
  p : ι → ℕ
  large : ∀ i, exp T < (p i:ℝ)
  residue : ∀ i (m : ℕ), (m:R) ∈ (left i).asIdeal ↔ p i ∣ m
  exchange : ∀ i, Ideal.map ((onField stable).onIntegralModel R).toRingHom (right i).asIdeal =
    (left i).asIdeal

namespace PrimePairs

variable (P : PrimePairs I T ι)

/-- The transported automorphism exchanges the primes in both directions. -/
theorem exchange_rev (i : ι) :
    Ideal.map ((onField P.stable).onIntegralModel R).toRingHom (P.left i).asIdeal =
      (P.right i).asIdeal := by
  let σ := (onField P.stable).onIntegralModel R
  have hinv : σ.toRingHom.comp σ.toRingHom = RingHom.id R := by
    ext a
    apply IsFractionRing.injective R K
    change algebraMap R K (σ (σ a)) = algebraMap R K a
    dsimp only [σ]
    rw [RingEquiv.algebraMap_onIntegralModel, RingEquiv.algebraMap_onIntegralModel]
    exact (onField P.stable).left_inv _
  rw [← P.exchange i]
  change Ideal.map σ.toRingHom (Ideal.map σ.toRingHom (P.right i).asIdeal) = _
  rw [Ideal.map_map, hinv, Ideal.map_id]

/-- A genuine conjugate fractional ideal, with transport of every prime order. -/
def conjugateIdeal : FractionalIdeal R⁰ K :=
  (exists_image_with_count ((onField P.stable).onIntegralModel R) (onField P.stable)
    (RingEquiv.algebraMap_onIntegralModel R _) P.nonzero).choose


/-- The image ideal has the prescribed elements and valuations. -/
theorem conjugateIdeal_spec : P.conjugateIdeal ≠ 0 ∧
    (∀ t : K, onField P.stable t ∈ P.conjugateIdeal ↔ t ∈ I) ∧
    ∀ v w : HeightOneSpectrum R, Ideal.map ((onField P.stable).onIntegralModel R).toRingHom v.asIdeal = w.asIdeal →
      count K w P.conjugateIdeal = count K v I :=
  (exists_image_with_count ((onField P.stable).onIntegralModel R) (onField P.stable)
    (RingEquiv.algebraMap_onIntegralModel R _) P.nonzero).choose_spec

/-- Select the left or right prime of a pair. -/
def side (c : Bool) (i : ι) := if c then P.right i else P.left i

/-- Conjugation switches the prime at which an order is evaluated. -/
theorem localOrder_conj (c : Bool) (i : ι) (t : K) :
    localOrder (P.side c i) (onField P.stable t) = localOrder (P.side (!c) i) t := by
  refine localOrder_equiv _ _ (RingEquiv.algebraMap_onIntegralModel R _) _ _ ?_ _
  cases c
  · exact P.exchange i
  · exact P.exchange_rev i

/-- The parameter used in the segment weights counts both sides of each pair. -/
def mass [Fintype ι] : ℝ := 2 * ∑ i, (1:ℝ) / P.p i

/-- Order of an element relative to the fractional ideal of the original box. -/
def rel (c : Bool) (i : ι) (t : K) : ℤ :=
  localOrder (P.side c i) t - count K (P.side c i) I

/-- Both relative orders of a segment in its original coordinates in the field. -/
def orders (z : Y → K) (s : Y × Y) (i : ι) : ℤ × ℤ :=
  (P.rel false i (segmentDiff z s), P.rel true i (segmentDiff z s))

/-- A small positive denominator is outside every chosen prime. -/
theorem avoids (c : Bool) (i : ι) {m : ℕ} (hm : 0 < m) (hm' : (m:ℝ) ≤ exp T) :
    (m:R) ∉ (P.side c i).asIdeal := by
  have h : (m:R) ∉ (P.left i).asIdeal := by
    intro hv
    have hnm := Nat.le_of_dvd hm ((P.residue i m).mp hv)
    exact (hm'.trans_lt (P.large i)).not_ge (by exact_mod_cast hnm)
  cases c
  · exact h
  · intro hv
    apply h
    rw [← P.exchange i]
    exact (Ideal.mem_map_iff_of_surjective _ (RingEquiv.surjective _)).mpr
      ⟨(m:R),hv,map_natCast _ _⟩

/-- Individual endpoint denominators suffice for nonnegativity on a difference. -/
theorem rel_nonneg (c : Bool) (i : ι) (z : Y → K)
    (hm : ∀ a, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z a ∈ I)
    {s : Y × Y} (hs : segmentDiff z s ≠ 0) : 0 ≤ P.rel c i (segmentDiff z s) := by
  obtain ⟨m,hm₀,hm₁,hm₂⟩ := hm s.2
  obtain ⟨n,hn₀,hn₁,hn₂⟩ := hm s.1
  apply sub_nonneg.mpr
  exact localOrder_sub_ge_of_clear _ (P.avoids c i hm₀ hm₁) (P.avoids c i hn₀ hn₁)
    (by rw [map_natCast]; exact hm₂) (by rw [map_natCast]; exact hn₂) (sub_ne_zero.mp hs)


/-- At reversing labels the input ideal is conjugated. -/
def inputIdeal (b : Bool) := if b then P.conjugateIdeal else I

/-- The input field coordinates agree with the source orientation. -/
def input (b : Bool) (t : K) : K := if b then onField P.stable t else t

/-- Both possible input ideals are nonzero. -/
theorem inputIdeal_ne (b : Bool) : P.inputIdeal b ≠ 0 := by
  cases b
  · exact P.nonzero
  · exact P.conjugateIdeal_spec.1

/-- Relative orders commute with the change of input coordinate. -/
theorem input_order (b c : Bool) (i : ι) (t : K) :
    localOrder (P.side c i) (P.input b t) - count K (P.side c i) (P.inputIdeal b) =
      P.rel (if b then !c else c) i t := by
  cases b
  · rfl
  change localOrder (P.side c i) (onField P.stable t) -
    count K (P.side c i) P.conjugateIdeal = P.rel (!c) i t
  rw [P.localOrder_conj]
  unfold rel
  congr 1
  apply P.conjugateIdeal_spec.2.2
  cases c
  · exact P.exchange i
  · exact P.exchange_rev i

end PrimePairs

/-- Placement data for the portions of §28 that use no archimedean bounds. -/
structure Placement (I : FractionalIdeal R⁰ K) (T : ℝ) (x : Y → ℂ) (z : Y → K)
    (A B : ℂ) : Prop where
  inj : Function.Injective x
  scale : A ≠ 0
  coord : ∀ i, (z i:ℂ) = A * x i + B
  clear : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z i ∈ I

/-- Transport the multiplier to the field. The fallback is used only on
labels for which field membership has not been certified. -/
def fieldSlope (K : Subfield ℂ) (A : ℂ) (b : Bool) (a : ℂ × ℂ) : K :=
  if h : mappedSlope A b a ∈ K then ⟨mappedSlope A b a,h⟩ else 1

end PriceEntropy

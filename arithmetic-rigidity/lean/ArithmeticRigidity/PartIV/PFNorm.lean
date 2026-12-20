/-
# Part IV: the two forms of "`𝔭 ∣ 𝔪_{N(y)}`", and `N_{K/F}` as Mathlib's norm

The sieve package (`SieveClassical.lean`, `Sieve.Hits`) writes "`𝔭 ∣ 𝔪_{N(y)}`" as
`y ∈ 𝔓𝔞` for a prime `𝔓` of `K` above `𝔭` (the form of Lemma `nc:lem:R`); Proposition F
(`FibPropF.lean`, `FibF.dvdM`) writes it as `N(y) ∈ 𝔭𝔫₀`, where `𝔫₀ = N𝔞` is the ideal generated
by the norms of the elements of `𝔞` (`SettingAdelic.n0`).  Step 7 of the proof of Proposition
`nc:prop:F` needs the implication from the first to the second.

Proved here (no hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`):

* `PF.norm_eq_relNorm`: `Algebra.norm F z = N(z) = z · τ z` (`K/F` is Galois with group `{1, τ}`);
  `PF.intNorm_eq`: `Algebra.intNorm 𝒪_F 𝒪_K z = relNormO K z`.
* `PF.relNormO_mem_mul`: for `𝔓` over `𝔭` and an ideal `𝔟` of `𝒪_K`, the norms of the elements of
  `𝔓𝔟` lie in `𝔭 · (N(b) : b ∈ 𝔟)` (multiplicativity of the ideal norm, Mathlib's
  `Ideal.spanNorm_mul`).
* `PF.dvdM_of_hits : Sieve.Hits K 𝔞 y 𝔭 → FibF.dvdM K 𝔞 𝔭 (relNorm K y)`.

The converse (for split `𝔭`, `N(y) ∈ 𝔭𝔫₀` implies `y ∈ 𝔓𝔞` or `y ∈ τ𝔓 𝔞`) is true but is not
needed for Step 7 and is not proved here.
-/
import ArithmeticRigidity.PartIV.FibPropF
import ArithmeticRigidity.PartIV.SieveClassical
import ArithmeticRigidity.PartIII.ClassNumberForm
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.NumberTheory.NumberField.Norm

open scoped Classical
open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace PF

open PartIII

attribute [local instance] numberField_K numberField_F algebraFK

variable (K : CField)

/-- `τ` as an `F`-algebra automorphism of `K`. -/
noncomputable def tauF : K.K ≃ₐ[K.F] K.K := AlgEquiv.ofCommutes (tau K) (fun x => tau_incl K x)

instance : Algebra.IsQuadraticExtension K.F K.K := isQuadraticExtension_FK K

theorem tauF_ne_one : tauF K ≠ 1 := by
  intro h
  obtain ⟨z, hz, hzim⟩ := K.not_real
  have := congrArg (fun f : K.K ≃ₐ[K.F] K.K => ((f ⟨z, hz⟩ : K.K) : ℂ)) h
  apply hzim
  have h2 : (starRingEnd ℂ) z = z := this
  exact Complex.conj_eq_iff_im.1 h2

theorem algebraMap_norm (z : K.K) : algebraMap K.F K.K (Algebra.norm K.F z) = z * tau K z := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have hcard : Fintype.card (K.K ≃ₐ[K.F] K.K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_FK]
  have huniv : (Finset.univ : Finset (K.K ≃ₐ[K.F] K.K)) = {1, tauF K} := by
    symm
    apply Finset.eq_univ_of_card
    rw [hcard, Finset.card_pair (Ne.symm (tauF_ne_one K))]
  rw [huniv, Finset.prod_pair (Ne.symm (tauF_ne_one K))]
  rfl

theorem norm_eq_relNorm (z : K.K) : Algebra.norm K.F z = relNorm K z := by
  have h := algebraMap_norm K z
  have h2 : algebraMap K.F K.K (relNorm K z) = z * tau K z := incl_relNorm K z
  exact (algebraMap K.F K.K).injective (h.trans h2.symm)

theorem intNorm_eq (z : 𝓞 K.K) : Algebra.intNorm (𝓞 K.F) (𝓞 K.K) z = relNormO K z := by
  apply RingOfIntegers.ext
  have := Algebra.algebraMap_intNorm (A := 𝓞 K.F) (K := K.F) (L := K.K) (B := 𝓞 K.K) z
  rw [norm_eq_relNorm] at this
  exact this

theorem algebraMap_eq_inclO : algebraMap (𝓞 K.F) (𝓞 K.K) = inclO K := by
  ext x; rfl

variable {K} (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The norms of the elements of `𝔓𝔟` lie in `𝔭 · (N(b) : b ∈ 𝔟)`, for `𝔓` over `𝔭`. -/
theorem relNormO_mem_mul {𝔓 : PrimeK K} {𝔭 : PrimeF K} (h : LiesOver K 𝔓 𝔭) (𝔟 : Ideal (𝓞 K.K))
    {b : 𝓞 K.K} (hb : b ∈ 𝔓.asIdeal * 𝔟) :
    relNormO K b ∈ 𝔭.asIdeal * Ideal.span (relNormO K '' (𝔟 : Set (𝓞 K.K))) := by
  have h1 := Ideal.intNorm_mem_spanNorm (R := 𝓞 K.F) hb
  rw [Ideal.spanNorm_mul, intNorm_eq] at h1
  have h2 : Ideal.spanNorm (𝓞 K.F) 𝔓.asIdeal ≤ 𝔭.asIdeal := by
    refine (Ideal.spanNorm_le_comap (𝓞 K.F) 𝔓.asIdeal).trans (le_of_eq ?_)
    rw [algebraMap_eq_inclO]; exact h
  have h3 : Ideal.spanNorm (𝓞 K.F) 𝔟 = Ideal.span (relNormO K '' (𝔟 : Set (𝓞 K.K))) := by
    unfold Ideal.spanNorm
    congr 1
    ext x
    simp only [Set.mem_image, intNorm_eq]
  rw [h3] at h1
  exact Ideal.mul_mono_left h2 h1

/-- **`𝔭 ∣ 𝔪_{N(y)}` in the two forms used in the paper**: if `y ∈ 𝔓𝔞` for a prime `𝔓` of `K`
above `𝔭` (the form of Lemma `nc:lem:R`), then `N(y) ∈ 𝔭 𝔫₀` (the form `dvdM` of
`FibPropF.lean`). -/
theorem dvdM_of_hits {y : K.K} {𝔭 : PrimeF K} (h : Sieve.Hits K 𝔞 y 𝔭) :
    FibF.dvdM K 𝔞 𝔭 (relNorm K y) := by
  obtain ⟨𝔓, hover, hy⟩ := h
  obtain ⟨dn, hdn⟩ : ∃ dn : K.K, dn = ((𝔞.den : 𝓞 K.K) : K.K) := ⟨_, rfl⟩
  have hden : dn ≠ 0 := by
    have := nonZeroDivisors.coe_ne_zero 𝔞.den
    rw [hdn]
    exact_mod_cast this
  have hN : relNorm K dn ≠ 0 := fun h => hden ((relNorm_eq_zero K).1 h)
  have h1 : dn * y ∈ ((𝔓.asIdeal * FractionalIdeal.num 𝔞 : Ideal (𝓞 K.K)) :
      FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) := by
    rw [FractionalIdeal.coeIdeal_mul, ← 𝔞.den_mul_self_eq_num',
      show algebraMap (𝓞 K.K) K.K 𝔞.den = dn from hdn.symm, ← mul_assoc,
      mul_comm (𝔓.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K), mul_assoc]
    exact FractionalIdeal.mem_singleton_mul.2 ⟨y, hy, rfl⟩
  obtain ⟨b, hb, hby⟩ := (FractionalIdeal.mem_coeIdeal _).1 h1
  have h2 := relNormO_mem_mul hover (FractionalIdeal.num 𝔞) hb
  have h3 : relNorm K y = (relNorm K dn)⁻¹ * ((relNormO K b : 𝓞 K.F) : K.F) := by
    have hb' : ((b : 𝓞 K.K) : K.K) = dn * y := hby
    rw [coe_relNormO, hb', relNorm_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  unfold FibF.dvdM n0
  rw [h3, hdn, ← mul_assoc, mul_comm (𝔭.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.F)) K.F),
    mul_assoc, ← FractionalIdeal.coeIdeal_mul]
  exact FractionalIdeal.mem_singleton_mul.2 ⟨_, (FractionalIdeal.mem_coeIdeal _).2 ⟨_, h2, rfl⟩, rfl⟩

end PF
end PartIV
end ArithmeticRigidity

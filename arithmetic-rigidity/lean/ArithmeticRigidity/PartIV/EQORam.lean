/-
# Part IV, Section `nc:sec:EQ`: the set `Ram` is finite and has `r` elements

See the header of `EQOChain.lean`. Proved here (axioms `propext`, `Classical.choice`,
`Quot.sound`): `ramCount : RamCount K`. `r = numRam K` of `PartIII/Statements.lean` counts the
primes `𝔓` of `K` on whose residue field `τ` acts trivially; `Ram` is the set of the primes of `F`
below them. A ramified `𝔓` contains `τδ - δ = -2δ` for an integer `δ ≠ 0` with `τδ = -δ`, so there
are finitely many; and `𝔓 ↦ 𝔓 ∩ 𝒪_F` is a bijection onto `Ram`, since the primes over `𝔭` are `𝔓`
and `τ𝔓 = 𝔓`.
-/
import ArithmeticRigidity.PartIV.EQOHasse
import ArithmeticRigidity.PartIV.LemXTrich

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The prime of `F` below a prime of `K`. -/
def belowP (𝔓 : PrimeK K) : PrimeF K where
  asIdeal := 𝔓.asIdeal.comap (inclO K)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔓.ne_bot
    have h1 : relNormO K x ∈ 𝔓.asIdeal.comap (inclO K) := by
      rw [Ideal.mem_comap, inclO_relNormO]
      exact Ideal.mul_mem_right _ _ hx
    rw [h, Ideal.mem_bot] at h1
    have h2 : relNorm K (x : K.K) = 0 := by
      have := congrArg (fun a : 𝓞 K.F => (a : K.F)) h1
      simpa using this
    exact hx0 (by exact_mod_cast (relNorm_eq_zero K).1 h2)

theorem liesOver_belowP (𝔓 : PrimeK K) : LiesOver K 𝔓 (belowP K 𝔓) := rfl

theorem belowP_eq {𝔓 : PrimeK K} {v : PrimeF K} (h : LiesOver K 𝔓 v) : belowP K 𝔓 = v :=
  IsDedekindDomain.HeightOneSpectrum.ext h

/-- A ramified prime of `K` is stable under `τ`. -/
theorem comap_tauO_of_isRamified {𝔓 : PrimeK K} (h : IsRamifiedPrime K 𝔓) :
    𝔓.asIdeal.comap (tauO K) = 𝔓.asIdeal := by
  ext x
  rw [Ideal.mem_comap]
  have h1 := NKLevel.tau_sub_mem_of_isRamified K h x
  constructor
  · intro h2
    have := Ideal.sub_mem _ h2 h1
    rwa [sub_sub_cancel] at this
  · intro h2
    have := Ideal.add_mem _ h1 h2
    rwa [sub_add_cancel] at this

/-- The ramified primes of `K` are finite in number. -/
theorem finite_ramified : {𝔓 : PrimeK K | IsRamifiedPrime K 𝔓}.Finite := by
  obtain ⟨δ, hδ, hτ⟩ := exists_integral_delta K
  have h2δ : (2 * δ : 𝓞 K.K) ≠ 0 := mul_ne_zero two_ne_zero hδ
  have hI : Ideal.span {(2 * δ : 𝓞 K.K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact h2δ
  refine (Ideal.finite_factors hI).subset fun 𝔓 h𝔓 => ?_
  have h1 := NKLevel.tau_sub_mem_of_isRamified K h𝔓 δ
  have h2 : tauO K δ = -δ := hτ
  rw [h2] at h1
  have h3 : (2 * δ : 𝓞 K.K) ∈ 𝔓.asIdeal := by
    have := Ideal.neg_mem_iff _ |>.2 h1
    have e : -(-δ - δ) = 2 * δ := by ring
    rwa [e] at this
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h3)

/-- **`Ram` is finite and has `r` elements.** -/
theorem ramCount : RamCount K := by
  have himg : Ram K = belowP K '' {𝔓 : PrimeK K | IsRamifiedPrime K 𝔓} := by
    ext v
    constructor
    · rintro ⟨𝔓, hov, hram⟩
      exact ⟨𝔓, hram, belowP_eq K hov⟩
    · rintro ⟨𝔓, hram, rfl⟩
      exact ⟨𝔓, liesOver_belowP K 𝔓, hram⟩
  have hinj : Set.InjOn (belowP K) {𝔓 : PrimeK K | IsRamifiedPrime K 𝔓} := by
    intro 𝔓 h𝔓 𝔓' h𝔓' heq
    have h1 : LiesOver K 𝔓' (belowP K 𝔓) := by rw [heq]; exact liesOver_belowP K 𝔓'
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rcases LemX.over_cases (liesOver_belowP K 𝔓) h1 with h | h
    · exact h.symm
    · rw [h, comap_tauO_of_isRamified K h𝔓]
  refine ⟨?_, ?_⟩
  · rw [himg]; exact (finite_ramified K).image _
  · rw [himg, hinj.ncard_image]; rfl

end
end EQO
end PartIV
end ArithmeticRigidity

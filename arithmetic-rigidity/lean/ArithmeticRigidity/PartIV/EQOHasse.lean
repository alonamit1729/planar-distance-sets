/-
# Part IV, Lemma `nc:lem:hasse`(a): norms by Hasse's theorem and the local symbols

Paper: `hexagon/part4.tex`, lines 737 to 765. See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`), from the cited statements (N)
(`HasseNormTheorem`, `LocalSymbols`, `SymbolProductFormula` of `EQClassical.lean`):

* `etaMul_of_localSymbols : LocalSymbols K → EtaMul K`;
* `isLocalNorm_of_normK`: a norm from `K^×` is a norm at every finite place (no hypothesis);
* `inert_isLocalNorm`: if `𝔪_ν ∈ S` then `ν` is a local norm at every prime that is neither split
  nor ramified ("`v(𝔪)` is even"), for `S` in the form `SNorm` (`𝔪𝒪_K = 𝔅 τ𝔅`);
* `hasseA : HasseNormTheorem K → LocalSymbols K → SymbolProductFormula K → HasseA K 𝔞`:
  **Lemma `nc:lem:hasse`(a)**.

The proof of `inert_isLocalNorm` does not use that an inert prime is unramified: with
`(ν)𝒪_K = ℭ τℭ`, `ℭ = 𝔅𝔞`, and `𝔓` the prime of `K` over `v` (`τ𝔓 = 𝔓`), take `c ∈ ℭ ∖ 𝔓ℭ`; then
`N(c)/ν` generates `𝔡 τ𝔡` with `𝔡 = (c)ℭ⁻¹` integral and prime to `𝔓`, so it is a unit at `v`, and
`v(ν) = v(N(c))` is even because `N(c)` is a local norm.
-/
import ArithmeticRigidity.PartIV.EQOStep4
import ArithmeticRigidity.PartIV.NKLevelStruct

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The coercion `F → F_v` is the ring homomorphism `FinitePlace.embedding v`. -/
theorem coe_eq_emb (v : PrimeF K) (a : K.F) :
    (a : v.adicCompletion K.F) = FinitePlace.embedding v a := rfl

theorem coe_ne_zero (v : PrimeF K) {a : K.F} (h : a ≠ 0) : (a : v.adicCompletion K.F) ≠ 0 := by
  rw [coe_eq_emb]; exact (map_ne_zero _).2 h

theorem coe_mul' (v : PrimeF K) (a b : K.F) :
    ((a * b : K.F) : v.adicCompletion K.F) = (a : v.adicCompletion K.F) * b := by
  rw [coe_eq_emb, coe_eq_emb, coe_eq_emb, map_mul]

/-- **(N)**: `η_v` is multiplicative on `F^×` at ramified `v`. -/
theorem etaMul_of_localSymbols (hLS : LocalSymbols K) : EtaMul K := by
  intro v hv a b ha hb
  have h := ((hLS v).2.2 hv).2.1 (a : v.adicCompletion K.F) (b : v.adicCompletion K.F)
    (coe_ne_zero K v ha) (coe_ne_zero K v hb)
  unfold eta
  rw [coe_mul']
  by_cases h1 : IsLocalNorm K v (a : v.adicCompletion K.F) <;>
    by_cases h2 : IsLocalNorm K v (b : v.adicCompletion K.F)
  · rw [if_pos h1, if_pos h2, if_pos (h.2 ⟨fun _ => h2, fun _ => h1⟩)]; norm_num
  · rw [if_pos h1, if_neg h2, if_neg (fun h3 => h2 ((h.1 h3).1 h1))]; norm_num
  · rw [if_neg h1, if_pos h2, if_neg (fun h3 => h1 ((h.1 h3).2 h2))]; norm_num
  · rw [if_neg h1, if_neg h2, if_pos (h.2 ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 h2⟩)]
    norm_num

/-- A norm from `K^×` is a norm from `K ⊗_F F_v` at every finite place `v`. -/
theorem isLocalNorm_of_normK {ν : K.F} (hν : ν ∈ normK K) (v : PrimeF K) :
    IsLocalNorm K v (ν : v.adicCompletion K.F) := by
  obtain ⟨z, -, rfl⟩ := hν
  obtain ⟨δ, hδ, hτ⟩ := exists_integral_delta K
  have hδ0 : ((δ : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast hδ
  have hτ' : tau K ((δ : 𝓞 K.K) : K.K) = -(δ : K.K) := by
    have := congrArg (fun a : 𝓞 K.K => (a : K.K)) hτ
    simpa using this
  obtain ⟨x, s, hs, hxs⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) z
  have hs0 : (s : 𝓞 K.K) ≠ 0 := nonZeroDivisors.ne_zero hs
  have hs0' : ((s : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast hs0
  have hw : ((x : 𝓞 K.K) : K.K) = ((s : 𝓞 K.K) : K.K) * z := by
    rw [← hxs]
    show (x : K.K) = (s : K.K) * ((x : K.K) / (s : K.K))
    field_simp
  have hform := norm_form K hδ hτ hs0 z x hw
  refine ⟨(δ : K.K), hδ0, hτ', FinitePlace.embedding v ((2 * relNorm K (s : K.K))⁻¹ *
    (relTraceO K (tauOE K s * x) : K.F)), FinitePlace.embedding v
      ((2 * relNorm K (δ : K.K) * relNorm K (s : K.K))⁻¹ *
        (relTraceO K (tauOE K s * x * tauOE K δ) : K.F)), ?_⟩
  rw [coe_eq_emb, coe_eq_emb, ← map_pow, ← map_pow, ← map_mul, ← map_add, ← hform]

/-- If `𝔪_ν ∈ S` then `ν` is a norm at every prime `v` of `F` that is neither split nor ramified
(the valuation of `ν` at `v` is even). -/
theorem inert_isLocalNorm (hLS : LocalSymbols K) {ν : K.F} (hν : ν ∈ withIdeal K 𝔞 (SNorm K))
    (hν0 : ν ≠ 0) (v : PrimeF K) (hs : ¬ IsSplitPrime K v) (hr : ¬ IsRamPrime K v) :
    IsLocalNorm K v (ν : v.adicCompletion K.F) := by
  obtain ⟨𝔪, ⟨-, B, hB⟩, h𝔪⟩ := hν
  obtain ⟨𝔓, h𝔓⟩ := NKLevel.exists_prime_over K v
  have hst : IsConjStablePrime K 𝔓 := by
    by_contra h; exact hs ⟨𝔓, h𝔓, h⟩
  have h1 := coe_map_mul_eq K 𝔞 h𝔪
  set ℭ : FI K := (B : FI K) * 𝔞 with hℭdef
  have hinc0 : incl K ν ≠ 0 := (map_ne_zero _).2 hν0
  have hℭ : ℭ * tauFI K ℭ = FractionalIdeal.spanSingleton _ (incl K ν) := by
    rw [← h1, ← hB, FractionalIdeal.coeIdeal_mul, hℭdef, map_mul, tauFI_coeIdeal]
    ring
  have hℭ0 : ℭ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hℭ
    exact hinc0 (FractionalIdeal.spanSingleton_eq_zero_iff.1 hℭ.symm)
  have hlt : ¬ ℭ ≤ (𝔓.asIdeal : FI K) * ℭ := by
    intro hle
    have h2 : ℭ * ℭ⁻¹ ≤ (𝔓.asIdeal : FI K) * ℭ * ℭ⁻¹ := mul_le_mul_left hle _
    rw [mul_inv_cancel₀ hℭ0, mul_assoc, mul_inv_cancel₀ hℭ0, mul_one] at h2
    have h3 : (1 : K.K) ∈ (𝔓.asIdeal : FI K) := h2 (FractionalIdeal.one_mem_one _)
    obtain ⟨a, ha, ha1⟩ := (FractionalIdeal.mem_coeIdeal _).1 h3
    have : a = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K.K) K.K
      rw [ha1, map_one]
    rw [this] at ha
    exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ha)
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ ℭ, c ∉ (𝔓.asIdeal : FI K) * ℭ := by
    by_contra hcon
    push Not at hcon
    exact hlt hcon
  have hc0 : c ≠ 0 := fun h => hc' (h ▸ FractionalIdeal.zero_mem _)
  have hd1 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c * ℭ⁻¹ ≤ 1 := by
    calc FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c * ℭ⁻¹ ≤ ℭ * ℭ⁻¹ :=
          mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.2 hc) _
      _ = 1 := mul_inv_cancel₀ hℭ0
  obtain ⟨D, hD⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hd1
  have hcD : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c = (D : FI K) * ℭ := by
    rw [hD, mul_assoc, inv_mul_cancel₀ hℭ0, mul_one]
  have hDP : ¬ D ≤ 𝔓.asIdeal := by
    intro hle
    apply hc'
    have h2 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c ≤ (𝔓.asIdeal : FI K) * ℭ := by
      rw [hcD]
      exact mul_le_mul_left (FractionalIdeal.coeIdeal_le_coeIdeal _ |>.2 hle) _
    exact h2 (FractionalIdeal.mem_spanSingleton_self _ c)
  set t : K.F := relNorm K c / ν with htdef
  have ht : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (incl K t) =
      ((D * conjI K D : Ideal (𝓞 K.K)) : FI K) := by
    have e1 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (incl K (relNorm K c)) =
        ((D * conjI K D : Ideal (𝓞 K.K)) : FI K) *
          FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (incl K ν) := by
      rw [incl_relNorm, ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← tauFI_spanSingleton,
        hcD, map_mul, tauFI_coeIdeal, ← hℭ, FractionalIdeal.coeIdeal_mul]
      ring
    have e2 : incl K (relNorm K c) = incl K t * incl K ν := by
      rw [← map_mul, htdef, div_mul_cancel₀ _ hν0]
    rw [e2, ← FractionalIdeal.spanSingleton_mul_spanSingleton] at e1
    exact mul_right_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.2 hinc0) e1
  have hmem : incl K t ∈ ((D * conjI K D : Ideal (𝓞 K.K)) : FI K) :=
    ht ▸ FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨w, -, hwt⟩ := (FractionalIdeal.mem_coeIdeal _).1 hmem
  have hw𝔓 : w ∉ 𝔓.asIdeal := by
    intro hin
    have hspan : Ideal.span {w} = D * conjI K D := by
      apply FractionalIdeal.coeIdeal_injective (K := K.K)
      show ((Ideal.span {w} : Ideal (𝓞 K.K)) : FI K) = ((D * conjI K D : Ideal (𝓞 K.K)) : FI K)
      rw [FractionalIdeal.coeIdeal_span_singleton, hwt, ht]
    have hle : D * conjI K D ≤ 𝔓.asIdeal := by
      rw [← hspan]; exact (Ideal.span_singleton_le_iff_mem _).2 hin
    rcases 𝔓.isPrime.mul_le.1 hle with h | h
    · exact hDP h
    · refine hDP fun d hd => ?_
      have h2 : tauOE K d ∈ conjI K D := (mem_conjI K).2 (by rwa [tauOE_tauOE])
      have h3 := NKLevel.stable_of_conjStable K hst _ (h h2)
      have h4 : tauO K (tauOE K d) = d := tauOE_tauOE K d
      rwa [h4] at h3
  have hint : IsIntegral ℤ t := by
    rw [← isIntegral_coe_iff K.F t]
    have h2 : ((t : K.F) : ℂ) = ((w : K.K) : ℂ) := by
      have := congrArg (fun a : K.K => (a : ℂ)) hwt
      exact this.symm
    rw [h2]
    exact (isIntegral_coe_iff K.K _).2 w.2
  set t₀ : 𝓞 K.F := ⟨t, hint⟩ with ht₀def
  have hincl : inclO K t₀ = w := by
    apply RingOfIntegers.ext
    rw [coe_inclO]
    exact hwt.symm
  have ht₀ : t₀ ∉ v.asIdeal := by
    intro hin
    have h2 : t₀ ∈ 𝔓.asIdeal.comap (inclO K) := by
      have h𝔓' : 𝔓.asIdeal.comap (inclO K) = v.asIdeal := h𝔓
      rw [h𝔓']; exact hin
    rw [Ideal.mem_comap, hincl] at h2
    exact hw𝔓 h2
  have hval : v.valuation K.F t = 1 := by
    have h2 : v.valuation K.F ((t₀ : 𝓞 K.F) : K.F) ≤ 1 := v.valuation_le_one t₀
    have h3 : ¬ v.valuation K.F ((t₀ : 𝓞 K.F) : K.F) < 1 :=
      fun h => ht₀ ((v.valuation_lt_one_iff_mem t₀).1 h)
    exact le_antisymm h2 (not_lt.1 h3)
  have hN : IsLocalNorm K v ((relNorm K c : K.F) : v.adicCompletion K.F) :=
    isLocalNorm_of_normK K ⟨c, hc0, rfl⟩ v
  have hNc0 : relNorm K c ≠ 0 := fun h => hc0 ((relNorm_eq_zero K).1 h)
  obtain ⟨b, hb⟩ := (((hLS v).2.1 hs hr) _ (coe_ne_zero K v hNc0)).1 hN
  refine (((hLS v).2.1 hs hr) _ (coe_ne_zero K v hν0)).2 ⟨b, ?_⟩
  rw [← hb]
  have e3 : relNorm K c = t * ν := by rw [htdef, div_mul_cancel₀ _ hν0]
  rw [e3, coe_mul', map_mul]
  have e4 : Valued.v (t : v.adicCompletion K.F) = 1 := by
    rw [← hval]; exact v.valuedAdicCompletion_eq_valuation' t
  rw [e4, one_mul]

/-- **Lemma `nc:lem:hasse`(a)** from (N): Hasse's norm theorem, the local symbols and the product
formula. -/
theorem hasseA (hN : HasseNormTheorem K) (hLS : LocalSymbols K) (hP : SymbolProductFormula K) :
    HasseA K 𝔞 := by
  intro ν hν hν0 hpos
  have hall : ν ∈ withIdeal K 𝔞 (SNorm K) → ∀ v : PrimeF K, ¬ IsRamPrime K v →
      IsLocalNorm K v (ν : v.adicCompletion K.F) := by
    intro hS v hr
    by_cases hs : IsSplitPrime K v
    · exact (hLS v).1 hs _ (coe_ne_zero K v hν0)
    · exact inert_isLocalNorm K 𝔞 hLS hS hν0 v hs hr
  refine ⟨⟨fun hn => ⟨?_, fun v _ => isLocalNorm_of_normK K hn v⟩, fun h => ?_⟩, fun hS => ?_⟩
  · have h𝔞 : 𝔞 ≠ 0 := by
      rintro rfl
      exact hν0 (n0_zero_eq K _ hν)
    obtain ⟨𝔪, h𝔪⟩ := exists_mIdeal K 𝔞 h𝔞 hν
    exact ⟨𝔪, mem_SNorm_of_norm K 𝔞 h𝔞 h𝔪 hn, h𝔪⟩
  · refine (hN ν hν0).2 ⟨fun v => ?_, hpos⟩
    by_cases hr : IsRamPrime K v
    · exact h.2 v hr
    · exact hall h.1 v hr
  · have h2 := (hP ν hν0).2
    have e1 : {ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ ν} = ∅ := by
      ext ρ; simp [hpos ρ]
    have e2 : {v : PrimeF K | ¬ IsLocalNorm K v (ν : v.adicCompletion K.F)} =
        {v : PrimeF K | IsRamPrime K v ∧ ¬ IsLocalNorm K v (ν : v.adicCompletion K.F)} := by
      ext v
      constructor
      · intro hv
        refine ⟨?_, hv⟩
        by_contra hr
        exact hv (hall hS v hr)
      · intro hv; exact hv.2
    rw [e1, Set.ncard_empty, add_zero, e2] at h2
    exact h2

end
end EQO
end PartIV
end ArithmeticRigidity

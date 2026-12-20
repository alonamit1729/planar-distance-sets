/-
# Part IV, Proposition `nc:prop:F`, Step 2: the orbits of one pattern as a box with a class
condition

Paper: `hexagon/part4.tex`, lines 2590-2601. No hypotheses; axioms `propext`, `Classical.choice`,
`Quot.sound`.

Main result, `nOrb_eq_card`: let `ν ≠ 0`, `d₁ ∈ Φ_ν`, `a_𝔓 = v_𝔓((d₁)𝔞⁻¹)`, and let `I` be a
finite set of primes of `K`, none dividing `M`, containing no pair `𝔓, τ𝔓`, and such that
`a_𝔓 + a_{τ𝔓} = 0` for every prime `𝔓 ∤ M` with `τ𝔓 ≠ 𝔓` and `𝔓, τ𝔓 ∉ I` (so `I` contains one
prime above each split `𝔭 ∤ M` dividing `𝔪_ν`). Then the number of orbits of `U¹` in `Φ_ν`
with the pattern of `d₁` is the number of exponent vectors `k ∈ ∏_{𝔓 ∈ I} [-a_{τ𝔓}, a_𝔓]` with
`∏ [τ𝔓/𝔓]^{k_𝔓} = 1` in `𝒢^{(M)}`:

  `nOrb K 𝔞 M ν (pat K M d₁) = (boxSol (fun i : I => gOf K M i) (-a ∘ τ) a).card`.

This is the bijection of Step 2 for the pattern `π` of `d₁ = d_π`, with `g_π = 1` (the box is
written relative to `d_π`, so it is the paper's `Box'` translated by `i'(d_π)`). The bijection is
`k ↦ d₁ s_k U¹`, `(s_k) = ∏ (τ𝔓/𝔓)^{k_𝔓}`; it uses Lemma `nc:lem:fibre`(a), (b) in the form of
`PFHilbert.lean` (`fibre_box`, `count_tau_of_relNorm_one`, `count_eq_zero_of_stable`,
`eq_of_count_eq`) and the orbit lemmas of `FibAlgebra.lean`. The second claim of Step 1 (weak
approximation) is not needed for the patterns that occur.
-/
import ArithmeticRigidity.PartIV.PFCChar
import ArithmeticRigidity.PartIV.PFCGroup
import ArithmeticRigidity.PartIV.PFTypical

open NumberField
open scoped nonZeroDivisors Classical

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

open PartIII PF IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} (𝔞 : FI K) {M : ℕ}

/-- `a_𝔓 = v_𝔓((d)𝔞⁻¹)`. -/
def aExp (d : K.K) (𝔓 : PrimeK K) : ℤ :=
  count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ d) - count K.K 𝔓 𝔞

theorem aExp_nonneg {d : K.K} (hd : d ∈ 𝔞) (hd0 : d ≠ 0) (𝔓 : PrimeK K) : 0 ≤ aExp 𝔞 d 𝔓 := by
  have h𝔞 : 𝔞 ≠ 0 := fun h => hd0 (by rwa [h, FractionalIdeal.mem_zero_iff] at hd)
  have := (mem_iff_count 𝔞 hd0 h𝔞).1 hd 𝔓
  unfold aExp; omega

theorem count_span_mul {d s : K.K} (hd : d ≠ 0) (hs : s ≠ 0) (𝔓 : PrimeK K) :
    count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ (d * s))
      = count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ d) + count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ s) := by
  rw [map_mul, count_mul K.K 𝔓 (spanSingleton_ne_zero_iff.2 hd) (spanSingleton_ne_zero_iff.2 hs)]

/-- A generator of norm one of `𝔍'(k)`, if there is one. -/
def sOf (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ) : K.K :=
  if h : ∃ s : K.K, relNorm K s = 1 ∧
      spanSingleton (𝓞 K.K)⁰ s = (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K)
  then h.choose else 1

theorem exists_gen_of_mem_P1 {J : (FI K)ˣ} (h : J ∈ P1 K) :
    ∃ s : K.K, relNorm K s = 1 ∧ spanSingleton (𝓞 K.K)⁰ s = (J : FI K) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, (mem_K1 K).1 hs, (coe_toPrincipalIdeal _).symm⟩

theorem mem_P1_of_gen {J : (FI K)ˣ} {s : K.K} (hs : relNorm K s = 1)
    (h : spanSingleton (𝓞 K.K)⁰ s = (J : FI K)) : J ∈ P1 K := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, relNorm_zero] at hs; exact zero_ne_one hs
  refine ⟨Units.mk0 s hs0, (mem_K1 K).2 hs, ?_⟩
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.val_mk0, h]

theorem sOf_spec (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) {k : I → ℤ}
    (hk : ∏ i : I, gOf K M i.1 ^ k i = 1) :
    relNorm K (sOf I hI k) = 1 ∧
      spanSingleton (𝓞 K.K)⁰ (sOf I hI k) = (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) := by
  have h : ∃ s : K.K, relNorm K s = 1 ∧
      spanSingleton (𝓞 K.K)⁰ s = (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) := by
    rw [← mk_JkM I hI k, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hk
    exact exists_gen_of_mem_P1 hk
  unfold sOf
  rw [dif_pos h]
  exact h.choose_spec

/-- **Step 2 of the proof of Proposition `nc:prop:F`**: the orbits of `U¹` in `Φ_ν` with the
pattern of `d₁` correspond to the exponent vectors `k` of the box `∏_{𝔓 ∈ I} [-a_{τ𝔓}, a_𝔓]`
whose ideal `∏ (τ𝔓/𝔓)^{k_𝔓}` has trivial class in `𝒢^{(M)}`. -/
theorem nOrb_eq_card {ν : K.F} (hν : ν ≠ 0) {d₁ : K.K} (hd₁ : d₁ ∈ fibre K 𝔞 ν)
    (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓)
    (hτ : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I)
    (hout : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → 𝔓 ∉ I → tauPrime K 𝔓 ∉ I →
      aExp 𝔞 d₁ 𝔓 + aExp 𝔞 d₁ (tauPrime K 𝔓) = 0) :
    nOrb K 𝔞 M ν (pat K M d₁)
      = (boxSol (fun i : I => gOf K M i.1) (fun i : I => -aExp 𝔞 d₁ (tauPrime K i.1))
          (fun i : I => aExp 𝔞 d₁ i.1)).card := by
  have h0 : d₁ ≠ 0 := fun h => hν (by rw [← hd₁.2, h, relNorm_zero])
  have ha := aExp_nonneg 𝔞 hd₁.1 h0
  set Sol := boxSol (fun i : I => gOf K M i.1) (fun i : I => -aExp 𝔞 d₁ (tauPrime K i.1))
    (fun i : I => aExp 𝔞 d₁ i.1) with hSol
  set F : (I → ℤ) → Set K.K := fun k => orbitU1 K (d₁ * sOf I hI k) with hF
  have hne : ∀ i : I, tauPrime K i.1 ≠ i.1 := fun i e => hτ i.1 i.2 (e.symm ▸ i.2)
  -- the elements `d₁ s_k`
  have hA : ∀ k ∈ Sol, relNorm K (sOf I hI k) = 1 ∧
      spanSingleton (𝓞 K.K)⁰ (sOf I hI k) = (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) :=
    fun k hk => sOf_spec I hI (mem_boxSol.1 hk).2
  have hs0 : ∀ k ∈ Sol, sOf I hI k ≠ 0 := fun k hk h => by
    have := (hA k hk).1
    rw [h, relNorm_zero] at this
    exact zero_ne_one this
  have hB : ∀ k ∈ Sol, d₁ * sOf I hI k ∈ fibre K 𝔞 ν ∧ pat K M (d₁ * sOf I hI k) = pat K M d₁ := by
    intro k hk
    obtain ⟨hN, hsp⟩ := hA k hk
    have hbox := (mem_boxSol.1 hk).1
    refine ⟨(fibre_box 𝔞 hν hd₁ hN).2 fun 𝔓 h𝔓 => ?_, ?_⟩
    · rw [hsp]
      show _ ≤ aExp 𝔞 d₁ 𝔓
      by_cases h1 : 𝔓 ∈ I
      · rw [count_Jk_tau I hI hτ k ⟨𝔓, h1⟩]
        exact (hbox ⟨𝔓, h1⟩).2
      · by_cases h2 : tauPrime K 𝔓 ∈ I
        · rw [count_Jk_self I hI hτ k ⟨tauPrime K 𝔓, h2⟩]
          have := (hbox ⟨tauPrime K 𝔓, h2⟩).1
          simp only [tauPrime_tauPrime] at this
          omega
        · rw [count_Jk_other I hI k h2 (by rwa [tauPrime_tauPrime])]
          exact ha 𝔓
    · funext 𝔓
      unfold pat
      split_ifs with h𝔓
      · rw [count_span_mul h0 (hs0 k hk), hsp, (JkM K M I hI k).2.2 𝔓 h𝔓, add_zero]
      · rfl
  -- the map is injective on the solutions
  have hinj : Set.InjOn F (Sol : Set (I → ℤ)) := by
    intro k hk k' hk' hkk'
    have hk := Finset.mem_coe.1 hk
    have hk' := Finset.mem_coe.1 hk'
    have h1 : d₁ * sOf I hI k' ∈ orbitU1 K (d₁ * sOf I hI k) := by
      show d₁ * sOf I hI k' ∈ F k
      rw [hkk']
      exact FibAlg.mem_orbitU1_self K _
    have h2 := FibAlg.span_eq_of_mem_orbitU1 K h1
    have h3 : (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K)
        = (((JkM K M I hI k' : JM K M) : (FI K)ˣ) : FI K) := by
      rw [← (hA k hk).2, ← (hA k' hk').2]
      rw [map_mul, map_mul] at h2
      exact mul_left_cancel₀ (spanSingleton_ne_zero_iff.2 h0) h2
    funext i
    rw [← count_Jk_tau I hI hτ k i, ← count_Jk_tau I hI hτ k' i, h3]
  -- the image is the set of orbits with the pattern of `d₁`
  have himg : {o : Set K.K | ∃ d ∈ fibre K 𝔞 ν, pat K M d = pat K M d₁ ∧ o = orbitU1 K d}
      = F '' (Sol : Set (I → ℤ)) := by
    ext o
    constructor
    · rintro ⟨d, hd, hpat, rfl⟩
      obtain ⟨hN, hds⟩ := fibre_subset 𝔞 hν hd₁ hd
      set s := d / d₁ with hs
      have hs0' : s ≠ 0 := fun h => by rw [h, relNorm_zero] at hN; exact zero_ne_one hN
      have hds' : d₁ * s ∈ fibre K 𝔞 ν := hds ▸ hd
      have hbx := (fibre_box 𝔞 hν hd₁ hN).1 hds'
      have hanti := count_tau_of_relNorm_one K hN
      set k : I → ℤ := fun i => count K.K (tauPrime K i.1) (spanSingleton (𝓞 K.K)⁰ s) with hk
      -- `(s) = 𝔍'(k)`
      have hsp : spanSingleton (𝓞 K.K)⁰ s = (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) := by
        apply eq_of_count_eq K (spanSingleton_ne_zero_iff.2 hs0') (unit_ne_zero _)
        intro 𝔔
        by_cases h1 : 𝔔 ∈ I
        · rw [count_Jk_self I hI hτ k ⟨𝔔, h1⟩]
          show _ = -count K.K (tauPrime K 𝔔) _
          rw [hanti]; ring
        · by_cases h2 : tauPrime K 𝔔 ∈ I
          · have := count_Jk_tau I hI hτ k ⟨tauPrime K 𝔔, h2⟩
            simp only [tauPrime_tauPrime] at this
            rw [this]
            show _ = count K.K (tauPrime K (tauPrime K 𝔔)) _
            rw [tauPrime_tauPrime]
          · rw [count_Jk_other I hI k h1 h2]
            by_cases h3 : tauPrime K 𝔔 = 𝔔
            · have h4 := hanti 𝔔
              rw [h3] at h4
              omega
            · by_cases h4 : aboveM K M 𝔔
              · have h5 := congrFun hpat 𝔔
                unfold pat at h5
                have h4' : ((M : ℕ) : 𝓞 K.K) ∈ 𝔔.asIdeal := h4
                rw [if_pos h4', if_pos h4', hds, count_span_mul h0 hs0'] at h5
                omega
              · have h5 := hout 𝔔 h3 h4 h1 h2
                have h6 := hbx 𝔔 h3
                have h7 := hbx (tauPrime K 𝔔) (by rw [tauPrime_tauPrime]; exact fun e => h3 e.symm)
                rw [tauPrime_tauPrime] at h7
                have h8 := hanti 𝔔
                have h9 := ha 𝔔
                have h10 := ha (tauPrime K 𝔔)
                unfold aExp at h5 h9 h10
                omega
      have hkSol : k ∈ Sol := by
        refine mem_boxSol.2 ⟨fun i => ⟨?_, ?_⟩, ?_⟩
        · have h7 := hbx (tauPrime K i.1) (by rw [tauPrime_tauPrime]; exact fun e => hne i e.symm)
          rw [tauPrime_tauPrime] at h7
          have h8 := hanti i.1
          show -aExp 𝔞 d₁ (tauPrime K i.1) ≤ count K.K (tauPrime K i.1) _
          unfold aExp
          omega
        · exact hbx i.1 (hne i)
        · rw [← mk_JkM I hI k, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
          exact mem_P1_of_gen hN hsp
      refine ⟨k, Finset.mem_coe.2 hkSol, ?_⟩
      show orbitU1 K (d₁ * sOf I hI k) = orbitU1 K d
      have hmem : d ∈ orbitU1 K (d₁ * sOf I hI k) := by
        refine FibAlg.mem_orbitU1_of_span_eq K (mul_ne_zero h0 (hs0 k hkSol)) ?_ ?_
        · rw [hd.2, (hB k hkSol).1.2]
        · rw [map_mul, (hA k hkSol).2, ← hsp, ← map_mul, ← hds]
      exact (FibAlg.orbitU1_eq_of_mem K hmem).symm
    · rintro ⟨k, hk, rfl⟩
      have hk := Finset.mem_coe.1 hk
      exact ⟨d₁ * sOf I hI k, (hB k hk).1, (hB k hk).2, rfl⟩
  unfold nOrb
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset]

end
end PFC
end PartIV
end ArithmeticRigidity

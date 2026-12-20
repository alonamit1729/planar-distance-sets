/-
# Part IV, Proposition `nc:prop:F`, Steps 2 and 5: the fibre, with the bijection explicit, and
`ξ(κ(d/d_π)) = ξ̃(𝔍'(k))`

Paper: `hexagon/part4.tex`, lines 2590-2596, 2713-2715. No hypotheses; axioms `propext`,
`Classical.choice`, `Quot.sound`.

* `orbSet_eq_image`: the orbits of `U¹` in `Φ_ν` with the pattern of `d₁` are the orbits of
  `d₁ s_k` (`s_k = PFC.sOf`, `(s_k) = ∏(τ𝔓/𝔓)^{k_𝔓}`), `k` in the box with trivial class, each
  once (`PFC.nOrb_eq_card` keeps only the cardinality; same proof).
* **`xi_sum_eq`**: `∑_{o ∈ Φ^π_ν/U¹} ξ(κ(d_o/d_π)) = ∑_{k ∈ Box, class 1} ∏ ξ̃(τ𝔓/𝔓)^{k_𝔓}`, for
  any representatives `d_o` (`PFW.orbRep`): `d_o/d_π = u s_k`, `ξ(κ(u s_k)) = ξ̃((s_k))`.
* `tp_eq`, `not_aboveM_of_liesOver`, `exists_many_hecke` (for `ν` with at least `k₁` primes of
  `𝒫_ψ` dividing `𝔪_ν`, at least `k₁` of the representatives `𝔓` have `Re ψ(τ𝔓/𝔓) ≤ 1/2`),
  `heckeSet_chi_subset` (`𝒫_ψ` for `ψ = χ` is contained in `PFC.Pchi`).
-/
import ArithmeticRigidity.PartIV.PFXKappa

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFX

open PartIII PF PFW PFC
open IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} (𝔞 : FI K) {M : ℕ}

/-! ## Step 2 with the bijection made explicit -/

/-- **Step 2** (lines 2590-2601), with the bijection: the orbits of `U¹` in `Φ_ν` with the
pattern of `d₁` are the orbits of the elements `d₁ s_k`, `(s_k) = ∏ (τ𝔓/𝔓)^{k_𝔓}`, for the
exponent vectors `k` of the box with trivial class, each orbit once. (This is the proof of
`PFC.nOrb_eq_card`, which only records the cardinality.) -/
theorem orbSet_eq_image {ν : K.F} (hν : ν ≠ 0) {d₁ : K.K} (hd₁ : d₁ ∈ fibre K 𝔞 ν)
    (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓)
    (hτ : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I)
    (hout : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → 𝔓 ∉ I → tauPrime K 𝔓 ∉ I →
      aExp 𝔞 d₁ 𝔓 + aExp 𝔞 d₁ (tauPrime K 𝔓) = 0) :
    orbSet K 𝔞 M ν (pat K M d₁)
        = (fun k : I → ℤ => orbitU1 K (d₁ * sOf I hI k)) ''
          ((boxSol (fun i : I => gOf K M i.1) (fun i : I => -aExp 𝔞 d₁ (tauPrime K i.1))
            (fun i : I => aExp 𝔞 d₁ i.1) : Finset (I → ℤ)) : Set (I → ℤ)) ∧
      Set.InjOn (fun k : I → ℤ => orbitU1 K (d₁ * sOf I hI k))
        ((boxSol (fun i : I => gOf K M i.1) (fun i : I => -aExp 𝔞 d₁ (tauPrime K i.1))
            (fun i : I => aExp 𝔞 d₁ i.1) : Finset (I → ℤ)) : Set (I → ℤ)) := by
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
  exact ⟨himg, hinj⟩

/-! ## `ξ(κ(d/d_π))` on the fibre is `ξ̃` of the ideal -/

variable {𝔞}

theorem mem_K1M_of_span {s : K.K} {J : (FI K)ˣ} (hJ : J ∈ JM K M) (hN : relNorm K s = 1)
    (hsp : spanSingleton (𝓞 K.K)⁰ s = (J : FI K)) : s ∈ K1M K M := by
  refine ⟨hN, fun q hq v hv => ?_⟩
  rw [hsp]
  refine hJ.2 v ?_
  obtain ⟨k, rfl⟩ := hq
  show (((q : ℕ) * k : ℕ) : 𝓞 K.K) ∈ v.asIdeal
  rw [Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ hv

theorem coe_JkM (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ) :
    ((JkM K M I hI k : JM K M) : (FI K)ˣ) = ∏ i : I, tp K i.1 ^ k i := by
  unfold JkM
  rw [← Subgroup.coe_subtype, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow]; rfl

/-- **Step 5, the identification** (lines 2713-2715): the sum of `ξ(κ(d/d_π))` over the orbits
of `U¹` in `Φ^π_ν` is the sum of `ξ̃(𝔍'(k)) = ∏ ξ̃(τ𝔓/𝔓)^{k_𝔓}` over the exponent vectors `k` of
the box with trivial class. -/
theorem xi_sum_eq (hM : 1 ≤ M) (ξ : NcChar K 𝔞 M hM) {ν : K.F} (hν : ν ≠ 0) {d₁ : K.K}
    (hd₁ : d₁ ∈ fibre K 𝔞 ν) (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓)
    (hτ : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I)
    (hout : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → 𝔓 ∉ I → tauPrime K 𝔓 ∉ I →
      aExp 𝔞 d₁ 𝔓 + aExp 𝔞 d₁ (tauPrime K 𝔓) = 0) :
    ∑ᶠ o ∈ orbSet K 𝔞 M ν (pat K M d₁),
        ((ξ.1 (kap K 𝔞 M hM (orbRep K o / d₁)) : Circle) : ℂ)
      = ∑ k ∈ boxSol (fun i : I => gOf K M i.1) (fun i : I => -aExp 𝔞 d₁ (tauPrime K i.1))
          (fun i : I => aExp 𝔞 d₁ i.1), ∏ i : I, ((psiExt hM ξ (tp K i.1) : Circle) : ℂ) ^ k i := by
  have h0 : d₁ ≠ 0 := fun h => hν (by rw [← hd₁.2, h, relNorm_zero])
  obtain ⟨himg, hinj⟩ := orbSet_eq_image 𝔞 hν hd₁ I hI hτ hout
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hN, hsp⟩ := sOf_spec I hI (mem_boxSol.1 hk).2
  set s := sOf I hI k with hs
  have hs0 : s ≠ 0 := ne_zero_of_relNorm hN
  have hsK : s ∈ K1M K M := mem_K1M_of_span (JkM K M I hI k).2 hN hsp
  obtain ⟨u, hu, hrep⟩ : orbRep K (orbitU1 K (d₁ * s)) ∈ orbitU1 K (d₁ * s) :=
    orbRep_mem ⟨_, FibAlg.mem_orbitU1_self K _⟩
  have hdiv : orbRep K (orbitU1 K (d₁ * s)) / d₁ = ((u : 𝓞 K.K) : K.K) * s := by
    rw [hrep]; field_simp
  have huK := unit_mem_K1M (K := K) M hu
  have hP : principalU K (((u : 𝓞 K.K) : K.K) * s) = ∏ i : I, tp K i.1 ^ k i := by
    rw [← coe_JkM I hI k]
    apply Units.ext
    rw [principalU_of_ne (mul_ne_zero (ne_zero_of_relNorm huK.1) hs0),
      PF.spanSingleton_unit_mul, hsp]
  show ((ξ.1 (kap K 𝔞 M hM (orbRep K (orbitU1 K (d₁ * s)) / d₁)) : Circle) : ℂ) = _
  rw [hdiv, ← psiExt_principal hM ξ (K1M_mul huK hsK), hP, map_prod]
  show Circle.coeHom _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow]
  rfl

/-! ## The primes of `𝒫_ψ` dividing `𝔪_ν` -/

theorem tp_eq (𝔓 : PrimeK K) :
    tp K 𝔓 = PFW.primeU K (tauPrime K 𝔓) / PFW.primeU K 𝔓 := by
  apply Units.ext
  show ((tauU K (PFC.primeU K 𝔓) / PFC.primeU K 𝔓 : (FI K)ˣ) : FI K) = _
  rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, coe_tauU]
  show tauI K ((𝔓.asIdeal : FI K)) / _ = ((tauPrime K 𝔓).asIdeal : FI K) / _
  rw [coe_tauPrime]
  rfl

theorem not_aboveM_of_liesOver {𝔭 : PrimeF K} {𝔓 : PrimeK K} (h : LiesOver K 𝔓 𝔭)
    (hM : ((M : ℕ) : 𝓞 K.F) ∉ 𝔭.asIdeal) : ¬ aboveM K M 𝔓 := by
  intro hab
  apply hM
  unfold LiesOver at h
  rw [← h, Ideal.mem_comap, map_natCast]
  exact hab

variable (𝔞)

/-- For `ν` with at least `k₁` primes of `𝒫_ψ` dividing `𝔪_ν`: at least `k₁` of the
representatives `𝔓` have `Re ψ(τ𝔓/𝔓) ≤ 1/2`. -/
theorem exists_many_hecke (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν0 : ν ≠ 0) (hν : ν ∈ normSetA K 𝔞)
    {I : Finset (PrimeK K)}
    (hI : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → eExp 𝔞 ν 𝔓 ≠ 0 →
        𝔓 ∈ I ∨ tauPrime K 𝔓 ∈ I)
    (ψ : (FI K)ˣ →* Circle) {k₁ : ℕ} (hty : ν ∉ FibF.fewDiv K 𝔞 (heckeSet K M ψ) k₁) :
    ∃ T : Finset I, k₁ ≤ T.card ∧ ∀ i ∈ T, ((ψ (tp K i.1) : Circle) : ℂ).re ≤ 1 / 2 := by
  have h1 : ∃ T : Finset (PrimeF K), k₁ ≤ T.card ∧
      ∀ 𝔭 ∈ T, 𝔭 ∈ heckeSet K M ψ ∧ FibF.dvdM K 𝔞 𝔭 ν := by
    by_contra hcon
    exact hty ⟨hν, hcon⟩
  obtain ⟨T, hTc, hT⟩ := h1
  have h2 : ∀ 𝔭 ∈ T, ∃ i : I, LiesOver K i.1 𝔭 ∧ ((ψ (tp K i.1) : Circle) : ℂ).re ≤ 1 / 2 := by
    intro 𝔭 h𝔭
    obtain ⟨⟨⟨𝔓, hov, hst⟩, hM𝔭, hre⟩, hdv⟩ := hT 𝔭 h𝔭
    have hab := not_aboveM_of_liesOver hov hM𝔭
    have he := eExp_pos_of_dvdM 𝔞 h𝔞 hov hν0 hdv
    have hne : tauPrime K 𝔓 ≠ 𝔓 := fun e => hst ((tauPrime_eq_iff K 𝔓).1 e)
    rcases hI 𝔓 hne hab (by omega) with h | h
    · exact ⟨⟨𝔓, h⟩, hov, by rw [tp_eq]; exact hre 𝔓 hov⟩
    · exact ⟨⟨tauPrime K 𝔓, h⟩, liesOver_tau hov, by
        rw [tp_eq]; exact hre _ (liesOver_tau hov)⟩
  choose f hf using h2
  refine ⟨T.attach.image fun x => f x.1 x.2, ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    · exact hTc
    · intro x y hxy
      have hx := (hf x.1 x.2).1
      have hy := (hf y.1 y.2).1
      apply Subtype.ext
      apply HeightOneSpectrum.ext
      unfold LiesOver at hx hy
      rw [← hx, ← hy]
      simp only at hxy
      rw [hxy]
  · intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact (hf x.1 x.2).2

theorem heckeSet_chi_subset (χ : GM K M →* ℂˣ) : heckeSet K M (chiExt M χ) ⊆ Pchi K M χ := by
  rintro 𝔭 ⟨⟨𝔓, hov, hst⟩, hM𝔭, hre⟩
  have hab := not_aboveM_of_liesOver hov hM𝔭
  refine ⟨𝔓, hov, hst, hab, ?_⟩
  have := hre 𝔓 hov
  rw [← tp_eq, show tp K 𝔓 = ((tpM K M 𝔓 hab : JM K M) : (FI K)ˣ) from rfl, chiExt_spec] at this
  unfold gOf
  rw [dif_pos hab]
  exact this

end
end PFX
end PartIV
end ArithmeticRigidity

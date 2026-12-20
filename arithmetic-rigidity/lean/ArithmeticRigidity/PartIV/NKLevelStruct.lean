/-
# Part IV: the primes of `F` that do not split in `K` (Definition `cm:def:local`)

For a general `K/F` (`CField`; no `Algebra F K` instance, no ramification theory of Mathlib is
used; everything is derived from `N z = z · τz`, `Tr z = z + τz`):

* `exists_prime_over`: every prime of `F` has a prime of `K` above it;
* `unique_prime_over`, `map_eq_pow`: at a non-split prime there is exactly one, and
  `𝔭𝒪_K = 𝔓^j`;
* **`nonSplitData_inert`**: if `kindOf K 𝔭 = inert` then `𝔭𝒪_K = 𝔓` and `#(𝒪_K/𝔓) ≥ q²`;
* **`nonSplitData_ramified`**: if `kindOf K 𝔭 = ramified` then `𝔭𝒪_K = 𝔓²` (also when `𝔭 ∣ 2`:
  `exists_sub_mem_of_ram` uses that every element of a finite field of characteristic 2 is a
  square, and `map_ne_of_ram` that `K ⊄ ℝ`).

So the three kinds of `kindOf` (`Setting.lean`, ISSUES 6: "not proved: that every prime of `F`
has a prime of `K` above it and that the three kinds are what they should be") are what they
should be. No `sorry`, no axioms beyond the three standard ones.
-/
import ArithmeticRigidity.PartIV.NKLevelFibre

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## Primes of `K` above a prime of `F` -/

theorem map_ne_top (K : CField) (𝔭 : PrimeF K) : 𝔭.asIdeal.map (inclO K) ≠ ⊤ := by
  intro h
  have h1 : (1 : 𝓞 K.K) ∈ 𝔭.asIdeal.map (inclO K) := by rw [h]; trivial
  have h2 := (mem_of_mem_map K 𝔭.asIdeal h1).1
  have : relNormO K 1 = 1 := by apply RingOfIntegers.ext; simp
  rw [this] at h2
  exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)

/-- Every prime of `F` has a prime of `K` above it. -/
theorem exists_prime_over (K : CField) (𝔭 : PrimeF K) : ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_ne_top K 𝔭)
  have hne : M ≠ ⊥ := by
    intro h
    rw [h, le_bot_iff] at hle
    exact map_ne_bot K 𝔭.ne_bot hle
  refine ⟨⟨M, hM.isPrime, hne⟩, ?_⟩
  show M.comap (inclO K) = 𝔭.asIdeal
  symm
  apply 𝔭.isMaximal.eq_of_le (Ideal.comap_ne_top _ hM.ne_top)
  rw [← Ideal.map_le_iff_le_comap]
  exact hle

theorem stable_of_conjStable (K : CField) {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) :
    ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := h x hx
  have : y = tauO K x := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    rw [hyx]; rfl
  rw [← this]; exact hy

theorem tau_sub_mem_of_isRamified (K : CField) {𝔓 : PrimeK K} (h : IsRamifiedPrime K 𝔓)
    (x : 𝓞 K.K) : tauO K x - x ∈ 𝔓.asIdeal := by
  obtain ⟨y, hy, hyx⟩ := h x
  have : y = tauO K x - x := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    rw [hyx]; rfl
  rw [← this]; exact hy

theorem isRamified_of_tau_sub_mem (K : CField) {𝔓 : PrimeK K}
    (h : ∀ x : 𝓞 K.K, tauO K x - x ∈ 𝔓.asIdeal) : IsRamifiedPrime K 𝔓 :=
  fun x => ⟨tauO K x - x, h x, rfl⟩

theorem incl_mem_iff (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K} (hov : LiesOver K 𝔓 𝔭)
    (r : 𝓞 K.F) : inclO K r ∈ 𝔓.asIdeal ↔ r ∈ 𝔭.asIdeal := by
  have h : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := hov
  rw [← h, Ideal.mem_comap]

/-! ## Inert primes: `𝔭 𝒪_K = 𝔓` -/

/-- If `τ` acts nontrivially on `𝒪_K / 𝔓` (and `τ𝔓 = 𝔓`), then `𝔓 = 𝔭 𝒪_K`. -/
theorem le_map_of_nontrivial (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K} (hov : LiesOver K 𝔓 𝔭)
    (hst : ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal) {w : 𝓞 K.K}
    (hw : tauO K w - w ∉ 𝔓.asIdeal) : 𝔓.asIdeal ≤ 𝔭.asIdeal.map (inclO K) := by
  intro x hx
  have memJ : ∀ r : 𝓞 K.F, inclO K r ∈ 𝔓.asIdeal → inclO K r ∈ 𝔭.asIdeal.map (inclO K) :=
    fun r hr => Ideal.mem_map_of_mem _ ((incl_mem_iff K hov r).1 hr)
  have hτx := hst x hx
  have h1 : x + tauO K x ∈ 𝔭.asIdeal.map (inclO K) := by
    rw [← inclO_relTraceO]; apply memJ; rw [inclO_relTraceO]
    exact Ideal.add_mem _ hx hτx
  have h2 : x * w + tauO K x * tauO K w ∈ 𝔭.asIdeal.map (inclO K) := by
    have e : inclO K (relTraceO K (x * w)) = x * w + tauO K x * tauO K w := by
      rw [inclO_relTraceO, map_mul]
    rw [← e]; apply memJ; rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hτx)
  have h3 : x * (w - tauO K w) ∈ 𝔭.asIdeal.map (inclO K) := by
    have : x * (w - tauO K w) = (x * w + tauO K x * tauO K w) - (x + tauO K x) * tauO K w := by
      ring
    rw [this]
    exact Ideal.sub_mem _ h2 (Ideal.mul_mem_right _ _ h1)
  set D := relTraceO K w ^ 2 - 4 * relNormO K w with hD
  have hfD : inclO K D = (w - tauO K w) ^ 2 := by
    rw [hD, map_sub, map_pow, map_mul, inclO_relTraceO, inclO_relNormO, map_ofNat]; ring
  have hDn : D ∉ 𝔭.asIdeal := by
    intro hcon
    rw [← incl_mem_iff K hov, hfD] at hcon
    have := 𝔓.isPrime.mem_of_pow_mem 2 hcon
    apply hw
    have e : tauO K w - w = -(w - tauO K w) := by ring
    rw [e]; exact neg_mem this
  obtain ⟨D', i, hi, hDi⟩ := 𝔭.isMaximal.exists_inv hDn
  have h4 : inclO K D' * inclO K D + inclO K i = 1 := by
    rw [← map_mul, ← map_add, hDi, map_one]
  have h5 : x = x * (w - tauO K w) * ((w - tauO K w) * inclO K D') + inclO K i * x := by
    calc x = x * (inclO K D' * inclO K D + inclO K i) := by rw [h4, mul_one]
      _ = _ := by rw [hfD]; ring
  rw [h5]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h3)
    (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi))

/-- `q ≤ #(𝒪_K/𝔓)`. -/
theorem card_le_card_of_liesOver (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K}
    (hov : LiesOver K 𝔓 𝔭) :
    Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) ≤ Nat.card (𝓞 K.K ⧸ 𝔓.asIdeal) := by
  have hfin : Finite (𝓞 K.K ⧸ 𝔓.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔓.ne_bot
  have hle : 𝔭.asIdeal ≤ 𝔓.asIdeal.comap (inclO K) := by
    intro r hr; exact (incl_mem_iff K hov r).2 hr
  refine Nat.card_le_card_of_injective (Ideal.quotientMap 𝔓.asIdeal (inclO K) hle) ?_
  apply Ideal.quotientMap_injective'
  intro r hr; exact (incl_mem_iff K hov r).1 hr

/-- `q² ≤ #(𝒪_K/𝔓)` if `τ` acts nontrivially on `𝒪_K/𝔓`. -/
theorem card_sq_le_card_of_nontrivial (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K}
    (hov : LiesOver K 𝔓 𝔭) (hst : ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal) {w : 𝓞 K.K}
    (hw : tauO K w - w ∉ 𝔓.asIdeal) :
    Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) ^ 2 ≤ Nat.card (𝓞 K.K ⧸ 𝔓.asIdeal) := by
  have hfin : Finite (𝓞 K.K ⧸ 𝔓.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔓.ne_bot
  have hle : 𝔭.asIdeal ≤ 𝔓.asIdeal.comap (inclO K) := by
    intro r hr; exact (incl_mem_iff K hov r).2 hr
  set φ := Ideal.quotientMap 𝔓.asIdeal (inclO K) hle with hφ
  have hcard : Nat.card ((𝓞 K.F ⧸ 𝔭.asIdeal) × (𝓞 K.F ⧸ 𝔭.asIdeal))
      = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) ^ 2 := by rw [Nat.card_prod, pow_two]
  rw [← hcard]
  refine Nat.card_le_card_of_injective
    (fun p : (𝓞 K.F ⧸ 𝔭.asIdeal) × (𝓞 K.F ⧸ 𝔭.asIdeal) =>
      φ p.1 + φ p.2 * Ideal.Quotient.mk _ w) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b'
  simp only [hφ, Ideal.quotientMap_mk] at h
  rw [← map_mul, ← map_mul, ← map_add, ← map_add, Ideal.Quotient.eq] at h
  have h' : inclO K (a - a') + inclO K (b - b') * w ∈ 𝔓.asIdeal := by
    have : inclO K (a - a') + inclO K (b - b') * w
        = inclO K a + inclO K b * w - (inclO K a' + inclO K b' * w) := by
      rw [map_sub, map_sub]; ring
    rw [this]; exact h
  have hb : b - b' ∈ 𝔭.asIdeal := by
    by_contra hcon
    obtain ⟨u, i, hi, hui⟩ := 𝔭.isMaximal.exists_inv hcon
    have h1 : inclO K u * inclO K (b - b') + inclO K i = 1 := by
      rw [← map_mul, ← map_add, hui, map_one]
    have hiP : inclO K i ∈ 𝔓.asIdeal := (incl_mem_iff K hov i).2 hi
    have h2 : w + inclO K (u * (a - a')) ∈ 𝔓.asIdeal := by
      have : w + inclO K (u * (a - a'))
          = inclO K u * (inclO K (a - a') + inclO K (b - b') * w) + inclO K i * w := by
        calc w + inclO K (u * (a - a'))
            = (inclO K u * inclO K (b - b') + inclO K i) * w + inclO K (u * (a - a')) := by
              rw [h1, one_mul]
          _ = _ := by rw [map_mul]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_right _ _ hiP)
    have h3 := hst _ h2
    rw [map_add, tauO_inclO] at h3
    apply hw
    have : tauO K w - w = (tauO K w + inclO K (u * (a - a'))) - (w + inclO K (u * (a - a'))) := by
      ring
    rw [this]; exact Ideal.sub_mem _ h3 h2
  have ha : a - a' ∈ 𝔭.asIdeal := by
    rw [← incl_mem_iff K hov]
    have hbP : inclO K (b - b') ∈ 𝔓.asIdeal := (incl_mem_iff K hov _).2 hb
    have : inclO K (a - a') = (inclO K (a - a') + inclO K (b - b') * w) - inclO K (b - b') * w := by
      ring
    rw [this]; exact Ideal.sub_mem _ h' (Ideal.mul_mem_right _ _ hbP)
  exact Prod.ext (Ideal.Quotient.eq.2 ha) (Ideal.Quotient.eq.2 hb)

theorem not_split_not_ram_of_inert (K : CField) (𝔭 : PrimeF K) (h : kindOf K 𝔭 = .inert) :
    ¬ IsSplitPrime K 𝔭 ∧ ¬ IsRamPrime K 𝔭 := by
  classical
  unfold kindOf at h
  by_cases h1 : IsSplitPrime K 𝔭
  · simp [h1] at h
  · by_cases h2 : IsRamPrime K 𝔭
    · simp [h1, h2] at h
    · exact ⟨h1, h2⟩

theorem not_split_ram_of_ramified (K : CField) (𝔭 : PrimeF K) (h : kindOf K 𝔭 = .ramified) :
    ¬ IsSplitPrime K 𝔭 ∧ IsRamPrime K 𝔭 := by
  classical
  unfold kindOf at h
  by_cases h1 : IsSplitPrime K 𝔭
  · simp [h1] at h
  · by_cases h2 : IsRamPrime K 𝔭
    · exact ⟨h1, h2⟩
    · simp [h1, h2] at h

/-- **Inert primes**: the data of `NKLevelFibre.lean` with `𝔭 𝒪_K = 𝔓`, `(m, c) = (1, 2)`. -/
theorem nonSplitData_inert (K : CField) (𝔭 : PrimeF K) (h : kindOf K 𝔭 = .inert) :
    ∃ D : NonSplitData K 𝔭 1 2, ∃ w : 𝓞 K.K, tauO K w - w ∉ D.𝔓.asIdeal := by
  obtain ⟨hns, hnr⟩ := not_split_not_ram_of_inert K 𝔭 h
  obtain ⟨𝔓, hov⟩ := exists_prime_over K 𝔭
  have hcs : IsConjStablePrime K 𝔓 := by
    by_contra hcon; exact hns ⟨𝔓, hov, hcon⟩
  have hst := stable_of_conjStable K hcs
  have hw : ∃ w, tauO K w - w ∉ 𝔓.asIdeal := by
    by_contra hcon
    push Not at hcon
    exact hnr ⟨𝔓, hov, isRamified_of_tau_sub_mem K hcon⟩
  obtain ⟨w, hw⟩ := hw
  refine ⟨⟨𝔓, hov, hst, ?_, rfl, card_sq_le_card_of_nontrivial K hov hst hw⟩, w, hw⟩
  rw [pow_one]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr; exact (incl_mem_iff K hov r).2 hr
  · exact le_map_of_nontrivial K hov hst hw


/-! ## Ramified primes: `𝔭 𝒪_K = 𝔓²` -/

theorem tau_mem_pow_of_stable (K : CField) {𝔓 : PrimeK K}
    (hst : ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal) {x : 𝓞 K.K} (j : ℕ)
    (hx : x ∈ 𝔓.asIdeal ^ j) : tauO K x ∈ 𝔓.asIdeal ^ j := by
  have h1 : 𝔓.asIdeal.map (tauO K) ≤ 𝔓.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun y hy => hst y hy
  have h2 : tauO K x ∈ (𝔓.asIdeal ^ j).map (tauO K) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 j h2

/-- At a non-split prime `𝔭` there is only one prime of `K` above `𝔭`. -/
theorem unique_prime_over (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭)
    (hov : LiesOver K 𝔓 𝔭) {Q : Ideal (𝓞 K.K)} (hQ : Q.IsPrime)
    (hle : 𝔭.asIdeal.map (inclO K) ≤ Q) : Q = 𝔓.asIdeal := by
  have hne : Q ≠ ⊥ := by
    intro h
    rw [h, le_bot_iff] at hle
    exact map_ne_bot K 𝔭.ne_bot hle
  have hQmax : Q.IsMaximal := hQ.isMaximal hne
  let Qs : PrimeK K := ⟨Q, hQ, hne⟩
  have hovQ : LiesOver K Qs 𝔭 := by
    show Q.comap (inclO K) = 𝔭.asIdeal
    symm
    apply 𝔭.isMaximal.eq_of_le (Ideal.comap_ne_top _ hQ.ne_top)
    rw [← Ideal.map_le_iff_le_comap]
    exact hle
  have hcs : IsConjStablePrime K Qs := by
    by_contra hcon; exact hns ⟨Qs, hovQ, hcon⟩
  have hstQ := stable_of_conjStable K hcs
  by_contra hneq
  have hco : 𝔓.asIdeal ⊔ Q = ⊤ :=
    Ideal.IsMaximal.coprime_of_ne 𝔓.isMaximal hQmax (fun h => hneq h.symm)
  have h1 : (1 : 𝓞 K.K) ∈ 𝔓.asIdeal ⊔ Q := by rw [hco]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  have hN : relNormO K u ∈ 𝔭.asIdeal := by
    rw [← incl_mem_iff K hov, inclO_relNormO]
    exact Ideal.mul_mem_right _ _ hu
  have h2 : u * tauO K u ∈ Q := by
    rw [← inclO_relNormO]; exact hle (Ideal.mem_map_of_mem _ hN)
  have huQ : u ∈ Q := by
    rcases hQ.mem_or_mem h2 with h | h
    · exact h
    · have := hstQ _ h
      rwa [tauO_tauO] at this
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  exact Ideal.add_mem _ huQ hv

theorem map_eq_pow (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭)
    (hov : LiesOver K 𝔓 𝔭) : ∃ j : ℕ, 𝔭.asIdeal.map (inclO K) = 𝔓.asIdeal ^ j := by
  classical
  have hI : 𝔭.asIdeal.map (inclO K) ≠ ⊥ := map_ne_bot K 𝔭.ne_bot
  have hall : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors (𝔭.asIdeal.map (inclO K)),
      p = 𝔓.asIdeal := by
    intro p hp
    obtain ⟨hpp, hple⟩ := (Ideal.mem_normalizedFactors_iff hI).1 hp
    exact unique_prime_over K hns hov hpp hple
  have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hI
  rw [Multiset.eq_replicate_card.2 hall, Multiset.prod_replicate, associated_iff_eq] at h1
  exact ⟨_, h1.symm⟩

/-- If `τ` acts trivially on `𝒪_K/𝔓`, then `𝒪_F → 𝒪_K/𝔓` is onto. -/
theorem exists_sub_mem_of_ram (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K} (hov : LiesOver K 𝔓 𝔭)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ 𝔓.asIdeal) (x : 𝓞 K.K) :
    ∃ r : 𝓞 K.F, x - inclO K r ∈ 𝔓.asIdeal := by
  by_cases h2 : (2 : 𝓞 K.F) ∈ 𝔭.asIdeal
  · -- residue characteristic 2: every element of `𝒪_F/𝔭` is a square
    have h2P : (2 : 𝓞 K.K) ∈ 𝔓.asIdeal := by
      have := (incl_mem_iff K hov 2).2 h2
      rwa [map_ofNat] at this
    have hsq : ∃ r : 𝓞 K.F, relNormO K x - r * r ∈ 𝔭.asIdeal := by
      have := 𝔭.isMaximal
      let _ := Ideal.Quotient.field 𝔭.asIdeal
      have : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
      have h20 : (2 : 𝓞 K.F ⧸ 𝔭.asIdeal) = 0 := by
        have : Ideal.Quotient.mk 𝔭.asIdeal 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h2
        rwa [map_ofNat] at this
      have : CharP (𝓞 K.F ⧸ 𝔭.asIdeal) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h20
      have hchar : ringChar (𝓞 K.F ⧸ 𝔭.asIdeal) = 2 := ringChar.eq _ 2
      obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two hchar
        (Ideal.Quotient.mk 𝔭.asIdeal (relNormO K x))
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨r, ?_⟩
      rw [← map_mul] at ha
      exact Ideal.Quotient.eq.1 ha
    obtain ⟨r, hr⟩ := hsq
    refine ⟨r, ?_⟩
    apply 𝔓.isPrime.mem_of_pow_mem 2
    have hx := hram x
    have e : (x - inclO K r) ^ 2 = -(x * (tauO K x - x)) - inclO K (relNormO K x - r * r)
        + 2 * (inclO K (relNormO K x) - x * inclO K r) := by
      rw [map_sub, map_mul, inclO_relNormO]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_left _ _ hx)) ?_)
      (Ideal.mul_mem_right _ _ h2P)
    exact (incl_mem_iff K hov _).2 hr
  · obtain ⟨u, i, hi, hui⟩ := 𝔭.isMaximal.exists_inv h2
    refine ⟨u * relTraceO K x, ?_⟩
    have h1 : inclO K u * 2 + inclO K i = 1 := by
      have := congrArg (inclO K) hui
      rwa [map_add, map_mul, map_ofNat, map_one] at this
    have hiP : inclO K i ∈ 𝔓.asIdeal := (incl_mem_iff K hov i).2 hi
    have e : x - inclO K (u * relTraceO K x)
        = inclO K i * x - inclO K u * (tauO K x - x) := by
      rw [map_mul, inclO_relTraceO]
      calc x - inclO K u * (x + tauO K x)
          = (inclO K u * 2 + inclO K i) * x - inclO K u * (x + tauO K x) := by rw [h1, one_mul]
        _ = _ := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hiP) (Ideal.mul_mem_left _ _ (hram x))

/-- `K` is not real: `τ` moves some integer of `K`. -/
theorem exists_tau_ne (K : CField) : ∃ y : 𝓞 K.K, tauO K y ≠ y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz, him⟩ := K.not_real
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) (⟨z, hz⟩ : K.K)
  have hx' : (starRingEnd ℂ) (((x : 𝓞 K.K) : K.K) : ℂ) = (((x : 𝓞 K.K) : K.K) : ℂ) := by
    have := congrArg (fun t : 𝓞 K.K => ((t : K.K) : ℂ)) (hcon x)
    exact this
  have hy' : (starRingEnd ℂ) (((y : 𝓞 K.K) : K.K) : ℂ) = (((y : 𝓞 K.K) : K.K) : ℂ) := by
    have := congrArg (fun t : 𝓞 K.K => ((t : K.K) : ℂ)) (hcon y)
    exact this
  have hz' : z = (((x : 𝓞 K.K) : K.K) : ℂ) / (((y : 𝓞 K.K) : K.K) : ℂ) := by
    have := congrArg (fun t : K.K => (t : ℂ)) hxy
    simpa using this.symm
  apply him
  rw [← Complex.conj_eq_iff_im, hz', map_div₀, hx', hy']

/-- If `τ` acts trivially on `𝒪_K/𝔓` then `𝔭 𝒪_K ≠ 𝔓` (otherwise `𝒪_K = 𝒪_F + 𝔭𝒪_K` and
`τ = id`). -/
theorem map_ne_of_ram (K : CField) {𝔓 : PrimeK K} {𝔭 : PrimeF K} (hov : LiesOver K 𝔓 𝔭)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ 𝔓.asIdeal) :
    𝔭.asIdeal.map (inclO K) ≠ 𝔓.asIdeal := by
  intro heq
  set 𝔡 : Ideal (𝓞 K.K) := Ideal.span (Set.range fun y : 𝓞 K.K => tauO K y - y) with h𝔡
  have hgen : ∀ y, tauO K y - y ∈ 𝔡 := fun y => Ideal.subset_span ⟨y, rfl⟩
  -- `τp - p ∈ 𝔓 𝔡` for `p ∈ 𝔭 𝒪_K`
  have hp : ∀ p ∈ 𝔭.asIdeal.map (inclO K), tauO K p - p ∈ 𝔓.asIdeal * 𝔡 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, _, rfl⟩ := hx
      rw [tauO_inclO, sub_self]; exact Ideal.zero_mem _
    | zero => rw [map_zero, sub_self]; exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      have : tauO K (x + y) - (x + y) = (tauO K x - x) + (tauO K y - y) := by
        rw [map_add]; ring
      rw [this]; exact Ideal.add_mem _ hx hy
    | smul c x hx' hx =>
      have hxP : x ∈ 𝔓.asIdeal := by rw [← heq]; exact hx'
      have : tauO K (c • x) - c • x = tauO K c * (tauO K x - x) + x * (tauO K c - c) := by
        rw [smul_eq_mul, map_mul]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_mul hxP (hgen c))
  have hle : 𝔡 ≤ 𝔓.asIdeal * 𝔡 := by
    rw [h𝔡, Ideal.span_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨r, hr⟩ := exists_sub_mem_of_ram K hov hram y
    have : tauO K y - y = tauO K (y - inclO K r) - (y - inclO K r) := by
      rw [map_sub, tauO_inclO]; ring
    show tauO K y - y ∈ 𝔓.asIdeal * 𝔡
    rw [this]
    exact hp _ (by rw [heq]; exact hr)
  have heq2 : 𝔓.asIdeal * 𝔡 = 1 * 𝔡 := by
    rw [one_mul]; exact le_antisymm (Ideal.mul_le.2 fun a _ b hb => Ideal.mul_mem_left _ _ hb) hle
  have hd0 : 𝔡 = 0 := by
    by_contra hne
    have := mul_right_cancel₀ hne heq2
    exact 𝔓.isPrime.ne_top (by rw [this, Ideal.one_eq_top])
  obtain ⟨y, hy⟩ := exists_tau_ne K
  apply hy
  have := hgen y
  rw [hd0] at this
  exact sub_eq_zero.1 this

/-- **Ramified primes**: `𝔭 𝒪_K = 𝔓²`, the data of `NKLevelFibre.lean` with `(m, c) = (2, 1)`
(tame or wild). -/
theorem nonSplitData_ramified (K : CField) (𝔭 : PrimeF K) (h : kindOf K 𝔭 = .ramified) :
    ∃ D : NonSplitData K 𝔭 2 1, ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal := by
  obtain ⟨hns, 𝔓, hov, hr⟩ := not_split_ram_of_ramified K 𝔭 h
  have hram := tau_sub_mem_of_isRamified K hr
  have hst : ∀ x ∈ 𝔓.asIdeal, tauO K x ∈ 𝔓.asIdeal := by
    intro x hx
    have : tauO K x = (tauO K x - x) + x := by ring
    rw [this]; exact Ideal.add_mem _ (hram x) hx
  refine ⟨⟨𝔓, hov, hst, ?_, rfl, by rw [pow_one]; exact card_le_card_of_liesOver K hov⟩, hram⟩
  obtain ⟨j, hj⟩ := map_eq_pow K hns hov
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hj
    exact map_ne_top K 𝔭 hj
  have hj1 : j ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hj
    exact map_ne_of_ram K hov hram hj
  have hj2 : j ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ϖ, hϖ1, hϖ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ 𝔓.asIdeal 𝔓.ne_bot
      𝔓.isPrime.ne_top 1
    rw [pow_one] at hϖ1
    have hN : relNormO K ϖ ∈ 𝔭.asIdeal := by
      rw [← incl_mem_iff K hov, inclO_relNormO]
      exact Ideal.mul_mem_right _ _ hϖ1
    have h3 : ϖ * tauO K ϖ ∈ 𝔓.asIdeal ^ (2 + 1) := by
      rw [← inclO_relNormO]
      have := Ideal.mem_map_of_mem (inclO K) hN
      rw [hj] at this
      exact Ideal.pow_le_pow_right hcon this
    have h4 := mem_pow_of_mul_unif 𝔓 hϖ1 hϖ2 h3
    have h5 := tau_mem_pow_of_stable K hst 2 h4
    rw [tauO_tauO] at h5
    exact hϖ2 h5
  have : j = 2 := by omega
  rw [hj, this]

end

end NKLevel
end PartIV
end ArithmeticRigidity

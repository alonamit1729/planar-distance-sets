/-
# Part IV: `SNorm K` is the set `S` of the paper

See the header of `EQIFinal.lean`. `SNorm_eq_SPaper : SNorm K = SPaper K`, where `SPaper` is the
set of nonzero integral ideals of `F` with even valuation at every inert prime (`𝔭𝒪_K` prime).
-/
import ArithmeticRigidity.PartIV.EQIEuler
import ArithmeticRigidity.PartIV.NKLevelStruct

open MeasureTheory Filter Topology NumberField
open scoped Classical nonZeroDivisors
open UniqueFactorizationMonoid

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

noncomputable section

/-! ## 1. Ideals of a Dedekind domain -/

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- `I = P^a I'` with `P ∤ I'`, and `a` is the multiplicity of `P` in `I`. -/
theorem exists_pow_decomp {P I : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (I' : Ideal R), I = P ^ a * I' ∧ ¬ I' ≤ P ∧ (normalizedFactors I).count P = a := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hfin : ∃ n, ¬ P ^ (n + 1) ∣ I := FiniteMultiplicity.of_prime_left hprime hI
  set k := Nat.find hfin with hk
  have hk1 : ¬ P ^ (k + 1) ∣ I := Nat.find_spec hfin
  have hk0 : P ^ k ∣ I := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero]; exact one_dvd _
    · by_contra hcon
      have h1 : ¬ P ^ ((k - 1) + 1) ∣ I := by rwa [Nat.sub_add_cancel h0]
      have := Nat.find_min' hfin h1
      omega
  obtain ⟨I', hI'⟩ := hk0
  refine ⟨k, I', hI', fun hle => hk1 ?_, ?_⟩
  · rw [hI', pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle)
  · have := hP
    exact Ideal.count_normalizedFactors_eq (Ideal.le_of_dvd ⟨I', hI'⟩)
      (fun h => hk1 (Ideal.dvd_iff_le.2 h))

/-- If `P^m X = P^n Y` and `P` divides neither `X` nor `Y`, then `m = n`. -/
theorem pow_eq_of_mul_eq {P X Y : Ideal R} (hP0 : P ≠ ⊥) {m n : ℕ}
    (h : P ^ m * X = P ^ n * Y) (hX : ¬ X ≤ P) (hY : ¬ Y ≤ P) : m = n := by
  have key : ∀ {m n : ℕ} {X Y : Ideal R}, P ^ m * X = P ^ n * Y → ¬ X ≤ P → m ≤ n → m = n := by
    intro m n X Y h hX hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add, mul_assoc] at h
    have h1 := mul_left_cancel₀ (pow_ne_zero m hP0) h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rfl
    · exfalso
      apply hX
      rw [h1]
      exact Ideal.mul_le_left.trans (Ideal.pow_le_self hd.ne')
  rcases le_total m n with hmn | hmn
  · exact key h hX hmn
  · exact (key h.symm hY hmn).symm

end Dedekind

/-! ## 2. The set `S` of the paper -/

open PartIII EQ EQS NKLevel

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- **The set `S` of the paper** (`part4.tex`, line 724): the nonzero integral ideals of `F` with
even valuation at every inert prime. A prime `𝔭` of `F` is inert if `𝔭 𝒪_K` is a prime ideal
(the standard definition; the equivalence with `kindOf K 𝔭 = .inert` of `Setting.lean`, defined
through the action of `τ` on `𝒪_K/𝔓`, is not formalised). -/
def SPaper : Set (Ideal (𝓞 K.F)) :=
  {𝔪 | 𝔪 ≠ ⊥ ∧ ∀ 𝔭 : PrimeF K, (𝔭.asIdeal.map (inclO K)).IsPrime →
    Even ((normalizedFactors 𝔪).count 𝔭.asIdeal)}

theorem conjI_map (I : Ideal (𝓞 K.F)) : conjI K (I.map (inclO K)) = I.map (inclO K) := by
  unfold conjI
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun a => tauOE_inclO K a

theorem conjI_pow (A : Ideal (𝓞 K.K)) (n : ℕ) : conjI K (A ^ n) = conjI K A ^ n :=
  Ideal.map_pow _ A n

theorem conjI_mono {A B : Ideal (𝓞 K.K)} (h : A ≤ B) : conjI K A ≤ conjI K B :=
  Ideal.map_mono h

theorem comap_map_of_ne_top (𝔭 : PrimeF K) (h : 𝔭.asIdeal.map (inclO K) ≠ ⊤) :
    (𝔭.asIdeal.map (inclO K)).comap (inclO K) = 𝔭.asIdeal := by
  refine (𝔭.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  intro htop
  apply h
  rw [Ideal.eq_top_iff_one]
  have : (1 : 𝓞 K.F) ∈ (𝔭.asIdeal.map (inclO K)).comap (inclO K) := by rw [htop]; trivial
  simpa using this

/-- `S ⊆` the paper's `S`: a relative norm of an integral ideal has even valuation at the inert
primes. -/
theorem SNorm_subset_SPaper : SNorm K ⊆ SPaper K := by
  rintro 𝔪 ⟨h𝔪, B, hB⟩
  refine ⟨h𝔪, fun 𝔭 hin => ?_⟩
  set 𝔓 : Ideal (𝓞 K.K) := 𝔭.asIdeal.map (inclO K) with h𝔓
  have h𝔓0 : 𝔓 ≠ ⊥ := map_ne_bot K 𝔭.ne_bot
  have hB0 : B ≠ ⊥ := by
    rintro rfl
    rw [Ideal.bot_mul] at hB
    exact map_ne_bot K h𝔪 hB.symm
  obtain ⟨a, 𝔪', h1, h2, h3⟩ := exists_pow_decomp 𝔭.isPrime 𝔭.ne_bot h𝔪
  obtain ⟨b, B', h4, h5, -⟩ := exists_pow_decomp hin h𝔓0 hB0
  rw [h3]
  have hX : ¬ B' * conjI K B' ≤ 𝔓 := by
    intro hle
    rcases (hin.mul_le).1 hle with h | h
    · exact h5 h
    · apply h5
      have := conjI_mono K h
      rwa [conjI_conjI, h𝔓, conjI_map] at this
  have hY : ¬ 𝔪'.map (inclO K) ≤ 𝔓 := by
    intro hle
    apply h2
    have := Ideal.comap_mono (f := inclO K) hle
    rw [comap_map_of_ne_top K 𝔭 hin.ne_top] at this
    exact Ideal.le_comap_map.trans this
  have heq : 𝔓 ^ (2 * b) * (B' * conjI K B') = 𝔓 ^ a * 𝔪'.map (inclO K) := by
    have e1 : conjI K B = 𝔓 ^ b * conjI K B' := by
      rw [h4, conjI_mul, conjI_pow, h𝔓, conjI_map]
    have e2 : 𝔪.map (inclO K) = 𝔓 ^ a * 𝔪'.map (inclO K) := by
      rw [h1, Ideal.map_mul, Ideal.map_pow]
    rw [← e2, ← hB, e1]
    conv_rhs => rw [h4]
    ring
  rw [← pow_eq_of_mul_eq h𝔓0 heq hX hY]
  exact even_two_mul b

theorem tauO_mem_of_stable {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) {x : 𝓞 K.K}
    (hx : x ∈ 𝔓.asIdeal) : tauO K x ∈ 𝔓.asIdeal := by
  obtain ⟨y, hy, hyx⟩ := h x hx
  have : y = tauO K x := RingOfIntegers.ext (Subtype.ext hyx)
  rwa [← this]

theorem conjI_of_stable {𝔓 : PrimeK K} (h : IsConjStablePrime K 𝔓) :
    conjI K 𝔓.asIdeal = 𝔓.asIdeal := by
  have hle : 𝔓.asIdeal ≤ conjI K 𝔓.asIdeal := fun x hx =>
    (mem_conjI K).2 (tauO_mem_of_stable K h hx)
  refine le_antisymm ?_ hle
  have := conjI_mono K hle
  rwa [conjI_conjI] at this

/-- A prime of `F` that is not inert lies in `S`. -/
theorem prime_mem_SNorm_of_not_inert (𝔭 : PrimeF K) (hin : ¬ (𝔭.asIdeal.map (inclO K)).IsPrime) :
    𝔭.asIdeal ∈ SNorm K := by
  by_cases hsplit : IsSplitPrime K 𝔭
  · exact prime_mem_SNorm K hsplit
  obtain ⟨𝔓, hover⟩ := NKLevel.exists_prime_over K 𝔭
  have hst : IsConjStablePrime K 𝔓 := by
    by_contra h; exact hsplit ⟨𝔓, hover, h⟩
  have hover' : 𝔓.asIdeal.comap (inclO K) = 𝔭.asIdeal := hover
  have h1 : 𝔓.asIdeal * 𝔓.asIdeal ≤ 𝔭.asIdeal.map (inclO K) := by
    have h := mul_conj_le_map K 𝔓.asIdeal
    rw [conjI_of_stable K hst] at h
    refine h.trans (Ideal.map_mono (Ideal.span_le.2 ?_))
    rintro _ ⟨x, hx, rfl⟩
    show relNormO K x ∈ 𝔭.asIdeal
    rw [← hover', Ideal.mem_comap, EQS.inclO_relNormO]
    exact Ideal.mul_mem_right _ _ hx
  have h2 : 𝔭.asIdeal.map (inclO K) ≤ 𝔓.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, hover']
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 h2
  obtain ⟨D, hD⟩ := Ideal.dvd_iff_le.2 h1
  rw [hC, mul_assoc] at hD
  have hD' : 𝔓.asIdeal = C * D := mul_left_cancel₀ 𝔓.ne_bot hD
  have hirr : Irreducible 𝔓.asIdeal := 𝔓.prime.irreducible
  rcases hirr.isUnit_or_isUnit hD' with hu | hu
  · exfalso
    apply hin
    rw [hC, Ideal.isUnit_iff.1 hu, Ideal.mul_top]
    exact 𝔓.isPrime
  · refine ⟨𝔭.ne_bot, 𝔓.asIdeal, ?_⟩
    rw [conjI_of_stable K hst, hC, hD, Ideal.isUnit_iff.1 hu, Ideal.mul_top]

theorem sq_mem_SNorm (𝔭 : PrimeF K) : 𝔭.asIdeal * 𝔭.asIdeal ∈ SNorm K :=
  ⟨mul_ne_zero 𝔭.ne_bot 𝔭.ne_bot, 𝔭.asIdeal.map (inclO K), by rw [conjI_map, Ideal.map_mul]⟩

theorem count_prime (𝔮 𝔭 : PrimeF K) :
    (normalizedFactors 𝔭.asIdeal).count 𝔮.asIdeal = if 𝔮 = 𝔭 then 1 else 0 := by
  rw [normalizedFactors_irreducible 𝔭.prime.irreducible, normalize_eq, Multiset.count_singleton]
  by_cases h : 𝔮 = 𝔭
  · simp [h]
  · have : 𝔮.asIdeal ≠ 𝔭.asIdeal := fun h' => h (IsDedekindDomain.HeightOneSpectrum.ext h')
    simp [h, this]

/-- The paper's `S` is contained in `S`: induction on the norm. -/
theorem SPaper_subset_SNorm : SPaper K ⊆ SNorm K := by
  have key : ∀ n : ℕ, ∀ 𝔪 : Ideal (𝓞 K.F), Ideal.absNorm 𝔪 = n → 𝔪 ∈ SPaper K → 𝔪 ∈ SNorm K := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro 𝔪 hn ⟨h𝔪, hpar⟩
      by_cases htop : 𝔪 = ⊤
      · rw [htop, ← Ideal.one_eq_top]; exact one_mem_SNorm K
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔪 htop
      have hM0 : M ≠ ⊥ := fun h => h𝔪 (le_bot_iff.1 (h ▸ hle))
      set 𝔭 : PrimeF K := ⟨M, hM.isPrime, hM0⟩ with h𝔭
      obtain ⟨𝔪', h𝔪'⟩ := Ideal.dvd_iff_le.2 (show 𝔪 ≤ 𝔭.asIdeal from hle)
      have h𝔪'0 : 𝔪' ≠ ⊥ := by
        rintro rfl; exact h𝔪 (by rw [h𝔪', Ideal.mul_bot])
      have hN2 : 2 ≤ Ideal.absNorm 𝔭.asIdeal := two_le_absNorm K 𝔭
      have hpos : ∀ {I : Ideal (𝓞 K.F)}, I ≠ ⊥ → 1 ≤ Ideal.absNorm I := fun {I} hI =>
        Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
      have hcount : ∀ 𝔮 : PrimeF K, (normalizedFactors 𝔪).count 𝔮.asIdeal =
          (if 𝔮 = 𝔭 then 1 else 0) + (normalizedFactors 𝔪').count 𝔮.asIdeal := by
        intro 𝔮
        rw [h𝔪', normalizedFactors_mul 𝔭.ne_bot h𝔪'0, Multiset.count_add, count_prime]
      by_cases hin : (𝔭.asIdeal.map (inclO K)).IsPrime
      · -- inert: `𝔭² ∣ 𝔪`
        have h1 := hpar 𝔭 hin
        rw [hcount 𝔭, ite_eq_left_iff.2 (fun h => absurd rfl h)] at h1
        have h2 : 0 < (normalizedFactors 𝔪').count 𝔭.asIdeal := by
          rcases Nat.eq_zero_or_pos ((normalizedFactors 𝔪').count 𝔭.asIdeal) with h0 | h0
          · rw [h0] at h1; simp at h1
          · exact h0
        obtain ⟨𝔪'', h𝔪''⟩ := dvd_of_mem_normalizedFactors (Multiset.count_pos.1 h2)
        have h𝔪''0 : 𝔪'' ≠ ⊥ := by
          rintro rfl; exact h𝔪'0 (by rw [h𝔪'', Ideal.mul_bot])
        have hlt : Ideal.absNorm 𝔪'' < n := by
          rw [← hn, h𝔪', h𝔪'', map_mul, map_mul]
          have := hpos h𝔪''0
          have h5 : Ideal.absNorm 𝔪'' < Ideal.absNorm 𝔭.asIdeal * Ideal.absNorm 𝔪'' := by nlinarith
          have h6 : Ideal.absNorm 𝔭.asIdeal * Ideal.absNorm 𝔪'' ≤
              Ideal.absNorm 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal * Ideal.absNorm 𝔪'') :=
            Nat.mul_le_mul_left _ h5.le
          omega
        have hS'' : 𝔪'' ∈ SPaper K := by
          refine ⟨h𝔪''0, fun 𝔮 hq => ?_⟩
          have h3 := hpar 𝔮 hq
          have h4 : (normalizedFactors 𝔪').count 𝔮.asIdeal =
              (if 𝔮 = 𝔭 then 1 else 0) + (normalizedFactors 𝔪'').count 𝔮.asIdeal := by
            rw [h𝔪'', normalizedFactors_mul 𝔭.ne_bot h𝔪''0, Multiset.count_add, count_prime]
          rw [hcount 𝔮, h4] at h3
          rw [Nat.even_iff] at h3 ⊢
          split_ifs at h3 <;> omega
        have := ih _ hlt 𝔪'' rfl hS''
        rw [h𝔪', h𝔪'', ← mul_assoc]
        exact mul_mem_SNorm K (sq_mem_SNorm K 𝔭) this
      · -- not inert: `𝔭 ∈ S`
        have hlt : Ideal.absNorm 𝔪' < n := by
          rw [← hn, h𝔪', map_mul]
          have := hpos h𝔪'0
          nlinarith
        have hS' : 𝔪' ∈ SPaper K := by
          refine ⟨h𝔪'0, fun 𝔮 hq => ?_⟩
          have h3 := hpar 𝔮 hq
          have hne : 𝔮 ≠ 𝔭 := by
            rintro rfl; exact hin hq
          rwa [hcount 𝔮, ite_eq_right_iff.2 (fun h => absurd h hne), zero_add] at h3
        have := ih _ hlt 𝔪' rfl hS'
        rw [h𝔪']
        exact mul_mem_SNorm K (prime_mem_SNorm_of_not_inert K 𝔭 hin) this
  exact fun 𝔪 h => key _ 𝔪 rfl h

/-- **`SNorm K` is the set `S` of the paper**: a nonzero integral ideal of `F` is of the form
`𝔪 𝒪_K = 𝔅 · τ𝔅` if and only if its valuation at every inert prime is even. -/
theorem SNorm_eq_SPaper : SNorm K = SPaper K :=
  Set.Subset.antisymm (SNorm_subset_SPaper K) (SPaper_subset_SNorm K)


end
end EQI
end PartIV
end ArithmeticRigidity

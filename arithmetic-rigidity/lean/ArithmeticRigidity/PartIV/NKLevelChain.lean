/-
# Part IV: the norm Kneser inequality at finite level (Theorem `cm:thm:NK`), global step

Paper: `hexagon/part3.tex`, Section `cm:sub:NK` (Theorem `cm:thm:NK`, used by Part IV through
Section `nc:sec:NK`); the proof is "the induction of Theorem `ds:thm:NK`, one new factor at a
time, using only Lemma `cm:lem:local`(c) for the new factor and Fubini".

This file does that induction for a general `K/F` (`CField`):

* `normModI K I : 𝒪_K / I𝒪_K → 𝒪_F / I`, the relative norm modulo an ideal `I` of `𝒪_F`
  (well defined: `mem_of_mem_map`);
* `idealFactor K I hI d`, the `NormFactor` `𝒪_K / I𝒪_K → 𝒪_F / I` with weight
  `1 / (|d| #(𝒪_F / I))` on each class; `levelFactor K M` of `Setting.lean` is
  `idealFactor K (M𝒪_F) _ (densityM K M)` (`levelFactor_oneSet_iff`);
* `oneSet_mul`: one new coprime factor (Chinese remainder theorem in `𝒪_F` and in `𝒪_K`, and
  `NormFactor.OneSet.prod` of Part II); `oneSet_prod`: induction over a finite set of primes;
* `LocalTwoSet K`: the two-set inequality (Lemma `cm:lem:local`(c) at finite level) for all local
  factors `𝒪_K / 𝔭^k 𝒪_K → 𝒪_F / 𝔭^k`, `k ≥ 1`;
* **`normKneserLevel_of_local : LocalTwoSet K → NormKneserLevel K`** (factorization of `M𝒪_F`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`. The local statement
`LocalTwoSet K` is reduced to local hypotheses in `NKLevelLocal.lean`.
-/
import ArithmeticRigidity.PartIV.SettingStatements

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

@[simp] theorem coe_inclO (K : CField) (a : 𝓞 K.F) : ((inclO K a : 𝓞 K.K) : K.K) = incl K a := rfl

theorem inclO_injective (K : CField) : Function.Injective (inclO K) := by
  intro a b h
  apply RingOfIntegers.ext
  apply Subtype.ext
  have := congrArg (fun x : 𝓞 K.K => ((x : K.K) : ℂ)) h
  simpa using this

theorem relNormO_add (K : CField) (z w : 𝓞 K.K) :
    relNormO K (z + w) = relNormO K z + relTraceO K (z * tauO K w) + relNormO K w := by
  apply RingOfIntegers.ext
  apply Subtype.ext
  simp [relNorm, relTrace, tau]
  ring

theorem relTraceO_add (K : CField) (z w : 𝓞 K.K) :
    relTraceO K (z + w) = relTraceO K z + relTraceO K w := by
  apply RingOfIntegers.ext
  apply Subtype.ext
  simp [relTrace]
  ring

theorem relTraceO_incl_mul (K : CField) (a : 𝓞 K.F) (z : 𝓞 K.K) :
    relTraceO K (inclO K a * z) = a * relTraceO K z := by
  apply RingOfIntegers.ext
  apply Subtype.ext
  have ha : (starRingEnd ℂ) ((a : K.F) : ℂ) = ((a : K.F) : ℂ) := (a : K.F).2.2
  simp [relTrace, ha]
  ring

theorem relNormO_incl_mul (K : CField) (a : 𝓞 K.F) (z : 𝓞 K.K) :
    relNormO K (inclO K a * z) = a ^ 2 * relNormO K z := by
  apply RingOfIntegers.ext
  apply Subtype.ext
  have ha : (starRingEnd ℂ) ((a : K.F) : ℂ) = ((a : K.F) : ℂ) := (a : K.F).2.2
  simp [relNorm, ha]
  ring

theorem tauO_inclO (K : CField) (a : 𝓞 K.F) : tauO K (inclO K a) = inclO K a := by
  apply RingOfIntegers.ext
  simp [tau_incl]

theorem inclO_relNormO (K : CField) (z : 𝓞 K.K) : inclO K (relNormO K z) = z * tauO K z := by
  apply RingOfIntegers.ext
  simp [incl_relNorm]

theorem inclO_relTraceO (K : CField) (z : 𝓞 K.K) : inclO K (relTraceO K z) = z + tauO K z := by
  apply RingOfIntegers.ext
  apply Subtype.ext
  simp [relTrace, tau]

theorem tauO_tauO (K : CField) (z : 𝓞 K.K) : tauO K (tauO K z) = z := by
  apply RingOfIntegers.ext
  apply Subtype.ext
  simp [tau]

theorem relNormO_mul (K : CField) (z w : 𝓞 K.K) :
    relNormO K (z * w) = relNormO K z * relNormO K w := by
  apply RingOfIntegers.ext
  simp [relNorm_mul]

/-- For `w ∈ I 𝒪_K`: `N(w) ∈ I` and `Tr(z · τ w) ∈ I` for all `z`. -/
theorem mem_of_mem_map (K : CField) (I : Ideal (𝓞 K.F)) {w : 𝓞 K.K}
    (hw : w ∈ I.map (inclO K)) :
    relNormO K w ∈ I ∧ ∀ z, relTraceO K (z * tauO K w) ∈ I := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    constructor
    · have := relNormO_incl_mul K a 1
      rw [mul_one] at this
      rw [this]
      exact I.mul_mem_right _ (by rw [pow_two]; exact I.mul_mem_left _ ha)
    · intro z
      rw [tauO_inclO, mul_comm, relTraceO_incl_mul]
      exact I.mul_mem_right _ ha
  | zero =>
    refine ⟨?_, fun z => ?_⟩
    · have : relNormO K 0 = 0 := by apply RingOfIntegers.ext; simp
      rw [this]; exact I.zero_mem
    · have : relTraceO K (z * tauO K 0) = 0 := by
        apply RingOfIntegers.ext; apply Subtype.ext; simp [relTrace]
      rw [this]; exact I.zero_mem
  | add x y _ _ hx hy =>
    refine ⟨?_, fun z => ?_⟩
    · rw [relNormO_add]
      exact I.add_mem (I.add_mem hx.1 (hy.2 x)) hy.1
    · rw [map_add, mul_add, relTraceO_add]
      exact I.add_mem (hx.2 z) (hy.2 z)
  | smul c x _ hx =>
    refine ⟨?_, fun z => ?_⟩
    · rw [smul_eq_mul, relNormO_mul]
      exact I.mul_mem_left _ hx.1
    · rw [smul_eq_mul, map_mul, ← mul_assoc]
      exact hx.2 _

/-- The norm modulo an ideal `I` of `𝒪_F`: `𝒪_K / I𝒪_K → 𝒪_F / I`. -/
def normModI (K : CField) (I : Ideal (𝓞 K.F)) : 𝓞 K.K ⧸ I.map (inclO K) → 𝓞 K.F ⧸ I :=
  Quotient.lift (fun z => Ideal.Quotient.mk I (relNormO K z)) (by
    intro a b hab
    have h : a - b ∈ I.map (inclO K) := (Submodule.quotientRel_def _).1 hab
    show Ideal.Quotient.mk _ (relNormO K a) = Ideal.Quotient.mk _ (relNormO K b)
    have ha : a = b + (a - b) := by ring
    rw [ha, relNormO_add, Ideal.Quotient.eq]
    have := mem_of_mem_map K I h
    have e : relNormO K b + relTraceO K (b * tauO K (a - b)) + relNormO K (a - b) - relNormO K b
        = relTraceO K (b * tauO K (a - b)) + relNormO K (a - b) := by ring
    rw [e]
    exact I.add_mem (this.2 b) this.1)

@[simp] theorem normModI_mk (K : CField) (I : Ideal (𝓞 K.F)) (z : 𝓞 K.K) :
    normModI K I (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk I (relNormO K z) := rfl

theorem map_ne_bot (K : CField) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) : I.map (inclO K) ≠ ⊥ := by
  rwa [Ne, Ideal.map_eq_bot_iff_of_injective (inclO_injective K)]

theorem finite_quotK (K : CField) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) :
    Finite (𝓞 K.K ⧸ I.map (inclO K)) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (map_ne_bot K hI)

theorem finite_quotF (K : CField) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) : Finite (𝓞 K.F ⧸ I) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ hI

open Classical in
/-- The norm factor `𝒪_K / I𝒪_K → 𝒪_F / I` for a nonzero ideal `I` of `𝒪_F`, where every class
of `𝒪_F / I` has weight `1 / (|d| · #(𝒪_F / I))`. -/
def idealFactor (K : CField) (I : Ideal (𝓞 K.F)) (hI : I ≠ ⊥) (d : ℝ) : NormFactor :=
  haveI := finite_quotK K hI
  haveI := finite_quotF K hI
  { Λ := 𝓞 K.K ⧸ I.map (inclO K)
    T := 𝓞 K.F ⧸ I
    instFintypeΛ := Fintype.ofFinite _
    instFintypeT := Fintype.ofFinite _
    N := normModI K I
    w := fun _ => 1 / (|d| * Nat.card (𝓞 K.F ⧸ I))
    w_nonneg := fun _ => by positivity }


theorem isCoprime_map (K : CField) {I J : Ideal (𝓞 K.F)} (h : IsCoprime I J) :
    IsCoprime (I.map (inclO K)) (J.map (inclO K)) := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  rw [← Ideal.map_sup, h, Ideal.map_top]

/-- One new coprime factor (Chinese remainder theorem and `OneSet.prod`). -/
theorem oneSet_mul (K : CField) (I J : Ideal (𝓞 K.F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hIJ : I * J ≠ ⊥)
    (hco : IsCoprime I J) (d₁ d₂ : ℝ) (h1 : (idealFactor K I hI d₁).OneSet)
    (h2 : (idealFactor K J hJ d₂).TwoSet) : (idealFactor K (I * J) hIJ (d₁ * d₂)).OneSet := by
  classical
  have hmap : (I * J).map (inclO K) = I.map (inclO K) * J.map (inclO K) := Ideal.map_mul _ _ _
  obtain ⟨e0, he0⟩ : ∃ e0 : (𝓞 K.K ⧸ (I * J).map (inclO K)) ≃+*
      (𝓞 K.K ⧸ I.map (inclO K)) × (𝓞 K.K ⧸ J.map (inclO K)),
      ∀ x : 𝓞 K.K, e0 (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) :=
    ⟨(Ideal.quotEquivOfEq hmap).trans
      (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_map K hco)), fun x => rfl⟩
  obtain ⟨eT0, heT0⟩ : ∃ eT0 : (𝓞 K.F ⧸ I * J) ≃+* (𝓞 K.F ⧸ I) × (𝓞 K.F ⧸ J),
      ∀ x : 𝓞 K.F, eT0 (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) :=
    ⟨Ideal.quotientMulEquivQuotientProd I J hco, fun x => rfl⟩
  refine NormFactor.OneSet.of_equiv
    (F := (idealFactor K I hI d₁).prod (idealFactor K J hJ d₂))
    (G := idealFactor K (I * J) hIJ (d₁ * d₂)) e0.symm.toAddEquiv eT0.symm.toEquiv ?_ ?_ (h1.prod h2)
  · intro z
    obtain ⟨y, rfl⟩ := e0.surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h3 : normModI K (I * J) (e0.symm (e0 (Ideal.Quotient.mk _ x)))
        = eT0.symm (normModI K I (e0 (Ideal.Quotient.mk _ x)).1,
            normModI K J (e0 (Ideal.Quotient.mk _ x)).2) := by
      rw [e0.symm_apply_apply, he0, normModI_mk, normModI_mk, normModI_mk, ← heT0,
        eT0.symm_apply_apply]
    exact h3
  · intro s
    show 1 / (|d₁ * d₂| * (Nat.card (𝓞 K.F ⧸ I * J) : ℝ))
      = 1 / (|d₁| * (Nat.card (𝓞 K.F ⧸ I) : ℝ)) * (1 / (|d₂| * (Nat.card (𝓞 K.F ⧸ J) : ℝ)))
    rw [Nat.card_congr eT0.toEquiv, Nat.card_prod, abs_mul]
    push_cast
    rw [one_div_mul_one_div]
    ring_nf

theorem oneSet_top (K : CField) (h : (⊤ : Ideal (𝓞 K.F)) ≠ ⊥) : (idealFactor K ⊤ h 1).OneSet := by
  intro X hX
  obtain ⟨x, hx⟩ := hX
  have ht : (idealFactor K ⊤ h 1).N (x - x) ∈ (idealFactor K ⊤ h 1).normDiff X X :=
    NormFactor.mem_normDiff.mpr ⟨x, hx, x, hx, rfl⟩
  have hc : Nat.card (𝓞 K.F ⧸ (⊤ : Ideal (𝓞 K.F))) = 1 := by
    have : Subsingleton (𝓞 K.F ⧸ (⊤ : Ideal (𝓞 K.F))) := Ideal.Quotient.subsingleton_iff.2 rfl
    exact Nat.card_unique
  calc (idealFactor K ⊤ h 1).haar X ≤ 1 := NormFactor.haar_le_one _
    _ = (idealFactor K ⊤ h 1).w ((idealFactor K ⊤ h 1).N (x - x)) := by
      show (1 : ℝ) = 1 / (|(1 : ℝ)| * (Nat.card (𝓞 K.F ⧸ (⊤ : Ideal (𝓞 K.F))) : ℝ))
      rw [hc]; simp
    _ ≤ _ := Finset.single_le_sum (fun s _ => (idealFactor K ⊤ h 1).w_nonneg s) ht

theorem oneSet_congr (K : CField) {I J : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) {a b : ℝ}
    (hIJ : I = J) (hab : a = b) (hh : (idealFactor K I hI a).OneSet) :
    (idealFactor K J hJ b).OneSet := by
  subst hIJ; subst hab; exact hh

theorem prod_pow_ne_bot (K : CField) (s : Finset (PrimeF K)) (k : PrimeF K → ℕ) :
    ∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭 ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro 𝔭 _
  exact pow_ne_zero _ 𝔭.ne_bot

/-- The induction of Theorem `cm:thm:NK` (= `ds:thm:NK`): the one-set inequality for
`∏ 𝔭^{k_𝔭}` follows from the two-set inequalities for the prime powers. -/
theorem oneSet_prod (K : CField) (k : PrimeF K → ℕ) (d : PrimeF K → ℝ) (s : Finset (PrimeF K))
    (h : ∀ 𝔭 ∈ s, (idealFactor K (𝔭.asIdeal ^ k 𝔭) (pow_ne_zero _ 𝔭.ne_bot) (d 𝔭)).TwoSet) :
    (idealFactor K (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭) (prod_pow_ne_bot K s k) (∏ 𝔭 ∈ s, d 𝔭)).OneSet := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : Ideal (𝓞 K.F)) ≠ ⊥ := by simp
    exact oneSet_congr K (by rwa [← Ideal.one_eq_top]) _ (by simp) (by simp)
      (oneSet_top K (by rwa [← Ideal.one_eq_top]))
  | insert 𝔮 s hq ih =>
    have ih' := ih (fun 𝔭 hp => h 𝔭 (Finset.mem_insert_of_mem hp))
    have hco : IsCoprime (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭) (𝔮.asIdeal ^ k 𝔮) := by
      refine IsCoprime.prod_left fun 𝔭 hp => IsCoprime.pow ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      refine Ideal.IsMaximal.coprime_of_ne 𝔭.isMaximal 𝔮.isMaximal ?_
      intro heq
      exact hq (IsDedekindDomain.HeightOneSpectrum.ext heq ▸ hp)
    have key := oneSet_mul K _ _ (prod_pow_ne_bot K s k) (pow_ne_zero _ 𝔮.ne_bot)
      (mul_ne_zero (prod_pow_ne_bot K s k) (pow_ne_zero _ 𝔮.ne_bot)) hco _ _ ih'
      (h 𝔮 (Finset.mem_insert_self _ _))
    have e1 : ∏ 𝔭 ∈ insert 𝔮 s, 𝔭.asIdeal ^ k 𝔭 = (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭) * 𝔮.asIdeal ^ k 𝔮 := by
      rw [Finset.prod_insert hq, mul_comm]
    have e2 : ∏ 𝔭 ∈ insert 𝔮 s, d 𝔭 = (∏ 𝔭 ∈ s, d 𝔭) * d 𝔮 := by
      rw [Finset.prod_insert hq, mul_comm]
    exact oneSet_congr K _ _ e1.symm e2.symm key


/-- **Local hypothesis of Theorem `cm:thm:NK`** = Lemma `cm:lem:local`(c) at finite level: the
two-set inequality for the local factor `𝒪_K / 𝔭^k 𝒪_K → 𝒪_F / 𝔭^k`, with the weight
`1 / (λ_𝔭 q^k)` on every class, `λ_𝔭 = localDensity K 𝔭`. -/
def LocalTwoSet (K : CField) : Prop :=
  ∀ (𝔭 : PrimeF K) (k : ℕ), 0 < k →
    (idealFactor K (𝔭.asIdeal ^ k) (pow_ne_zero _ 𝔭.ne_bot) (localDensity K 𝔭)).TwoSet

theorem levelIdealF_ne_bot (K : CField) {M : ℕ} (hM : M ≠ 0) : levelIdealF K M ≠ ⊥ := by
  rw [levelIdealF, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hM

theorem map_levelIdealF (K : CField) (M : ℕ) : (levelIdealF K M).map (inclO K) = levelIdealK K M := by
  rw [levelIdealF, levelIdealK, Ideal.map_span, Set.image_singleton, map_natCast]

/-- `levelFactor K M` is the factor of the ideal `M 𝒪_F`. -/
theorem levelFactor_oneSet_iff (K : CField) (M : ℕ) (hM : M ≠ 0)
    (h : (idealFactor K (levelIdealF K M) (levelIdealF_ne_bot K hM) (densityM K M)).OneSet) :
    (levelFactor K M hM).OneSet := by
  refine NormFactor.OneSet.of_equiv
    (F := idealFactor K (levelIdealF K M) (levelIdealF_ne_bot K hM) (densityM K M))
    (G := levelFactor K M hM) (Ideal.quotEquivOfEq (map_levelIdealF K M)).toAddEquiv
    (Equiv.refl _) ?_ ?_ h
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  · intro s
    rfl

theorem normKneserLevel_of_local (K : CField) (h : LocalTwoSet K) : NormKneserLevel K := by
  classical
  intro M hM
  apply levelFactor_oneSet_iff
  have hI : levelIdealF K M ≠ ⊥ := levelIdealF_ne_bot K hM
  have hI0 : levelIdealF K M ≠ 0 := hI
  set s : Finset (PrimeF K) := (Ideal.finite_factors hI0).toFinset with hs
  have hmem : ∀ 𝔭 : PrimeF K, 𝔭 ∈ s ↔ (M : 𝓞 K.F) ∈ 𝔭.asIdeal := by
    intro 𝔭
    rw [hs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, levelIdealF, Ideal.dvd_span_singleton]
  set k : PrimeF K → ℕ := fun 𝔭 => multiplicity 𝔭.asIdeal (levelIdealF K M) with hk
  have hfm : ∀ 𝔭 : PrimeF K, FiniteMultiplicity 𝔭.asIdeal (levelIdealF K M) := fun 𝔭 =>
    FiniteMultiplicity.of_prime_left 𝔭.prime hI0
  have hkpos : ∀ 𝔭 ∈ s, 0 < k 𝔭 := by
    intro 𝔭 hp
    rw [hs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact multiplicity_pos_of_dvd hp (hfm 𝔭)
  have hprod : ∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭 = levelIdealF K M := by
    have h1 := Ideal.finprod_heightOneSpectrum_factorization hI0
    refine Eq.trans (Eq.symm ?_) h1
    refine (finprod_eq_prod_of_mulSupport_subset
      (fun v : PrimeF K => v.maxPowDividing (levelIdealF K M)) (s := s) ?_).trans
        (Finset.prod_congr rfl fun 𝔭 _ => rfl)
    intro 𝔭 hp
    rw [Function.mem_mulSupport] at hp
    rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hnd
    apply hp
    have : k 𝔭 = 0 := multiplicity_eq_zero_of_not_dvd hnd
    show 𝔭.asIdeal ^ k 𝔭 = 1
    rw [this, pow_zero]
  have hdens : ∏ 𝔭 ∈ s, localDensity K 𝔭 = densityM K M := by
    rw [densityM]
    symm
    have : ∀ 𝔭 : PrimeF K, (M : 𝓞 K.F) ∈ 𝔭.asIdeal ↔ 𝔭 ∈ (s : Set (PrimeF K)) := fun 𝔭 =>
      (hmem 𝔭).symm
    simp_rw [this]
    exact finprod_mem_coe_finset _ _
  exact oneSet_congr K _ _ hprod hdens
    (oneSet_prod K k (localDensity K) s fun 𝔭 hp => h 𝔭 (k 𝔭) (hkpos 𝔭 hp))

end

end NKLevel
end PartIV
end ArithmeticRigidity

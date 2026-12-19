import ArithmeticRigidity.PartII.Fibres
import ArithmeticRigidity.PartII.LocalGlobal

/-!
# Part II, Section 6: proofs of statements of `Fibres.lean`
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.Fibres

noncomputable section

example : BorelSpace Ohat := inferInstance
example : BorelSpace G := inferInstance
example : SecondCountableTopology Ohat := inferInstance

/-! ## Lemma `ds:lem:fibreprops` (b) -/

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

/-- The inner integral of `Psi` is integrable. -/
theorem integrable_inner {H : G → ℝ} (hH : Continuous H) {C : ℝ} (hC : ∀ x, |H x| ≤ C)
    (μ : Measure Ohat) [IsFiniteMeasure μ] (w : ℂ) : Integrable (fun y => H (w, y)) μ := by
  refine Integrable.mono' (integrable_const C) ?_ (ae_of_all _ fun y => ?_)
  · exact (hH.comp (Continuous.prodMk_right w)).aestronglyMeasurable
  · simpa using hC (w, y)

/-- The inner integral of `Psi` is continuous in the first variable. -/
theorem continuous_inner {H : G → ℝ} (hH : Continuous H) {C : ℝ} (hC : ∀ x, |H x| ≤ C)
    (μ : Measure Ohat) [IsFiniteMeasure μ] : Continuous fun w : ℂ => ∫ y, H (w, y) ∂μ := by
  refine continuous_of_dominated (bound := fun _ => C) (fun w => ?_) (fun w => ?_)
    (integrable_const C) (ae_of_all _ fun y => ?_)
  · exact (hH.comp (Continuous.prodMk_right w)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by simpa using hC (w, y)
  · exact hH.comp (Continuous.prodMk_left y)

theorem fibrePropsB_proof : FibrePropsB := by
  rintro H H' c hH hH' ⟨C, hC⟩ ⟨C', hC'⟩ hc x
  unfold Psi
  have h1 : Continuous fun s : ℝ => ∫ y, H ((Real.sqrt x.1 : ℂ) * e s, y) ∂(sigmaFin x.2) :=
    (continuous_inner hH hC _).comp (continuous_const.mul continuous_e)
  have h2 : Continuous fun s : ℝ => ∫ y, H' ((Real.sqrt x.1 : ℂ) * e s, y) ∂(sigmaFin x.2) :=
    (continuous_inner hH' hC' _).comp (continuous_const.mul continuous_e)
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := c)
    (f := fun s : ℝ => (∫ y, H ((Real.sqrt x.1 : ℂ) * e s, y) ∂(sigmaFin x.2))
      - ∫ y, H' ((Real.sqrt x.1 : ℂ) * e s, y) ∂(sigmaFin x.2)) (fun s _ => ?_)
  · simpa using this
  · rw [← integral_sub (integrable_inner hH hC _ _) (integrable_inner hH' hC' _ _)]
    have := norm_integral_le_of_norm_le_const (μ := sigmaFin x.2) (C := c)
      (f := fun y => H ((Real.sqrt x.1 : ℂ) * e s, y) - H' ((Real.sqrt x.1 : ℂ) * e s, y))
      (ae_of_all _ fun y => by simpa using hc _)
    simpa using this

/-! ## Proposition `ds:prop:N`, the second inequality -/

/-- The second inequality of Proposition N: `∫ F dm ≤ m({F > 0})`. -/
theorem propositionN_snd (F : G → ℝ) (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG {x | 0 < F x} < ⊤) : ENNReal.ofReal (∫ x, F x ∂mG) ≤ mG {x | 0 < F x} := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hle : ∫ x, F x ∂mG ≤ ∫ x, Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ)) x ∂mG := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => (h01 x).1)
      ((integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)) (ae_of_all _ fun x => ?_)
    by_cases hx : 0 < F x
    · simpa [Set.indicator, hx] using (h01 x).2
    · have : F x = 0 := le_antisymm (not_lt.1 hx) (h01 x).1
      simp [Set.indicator, this]
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hle
  calc ENNReal.ofReal (∫ x, F x ∂mG) ≤ ENNReal.ofReal (mG.real {x | 0 < F x}) :=
        ENNReal.ofReal_le_ofReal hle
    _ = mG {x | 0 < F x} := ENNReal.ofReal_toReal hfin.ne

/-! ## Lemma `ds:lem:fibreprops` (c), first statement -/

/-- The finite set of primes dividing `M`. -/
def primesDvd (M : ℕ) (hM : 1 ≤ M) : Finset Nat.Primes :=
  (Set.Finite.subset (s := (fun p : Nat.Primes => (p : ℕ)) ⁻¹' (↑(Nat.divisors M) : Set ℕ))
    ((Nat.divisors M).finite_toSet.preimage (Nat.Primes.coe_nat_injective.injOn))
    (fun p (hp : p ∈ {p : Nat.Primes | (p : ℕ) ∣ M}) => by
      simpa using ⟨hp, Nat.one_le_iff_ne_zero.1 hM⟩)).toFinset

theorem mem_primesDvd {M : ℕ} (hM : 1 ≤ M) (p : Nat.Primes) :
    p ∈ primesDvd M hM ↔ (p : ℕ) ∣ M := by
  simp [primesDvd]

/-- A function of level `M` does not depend on the components at the primes not dividing `M`. -/
theorem LevelFn.congr {M : ℕ} {H : G → ℝ} (hH : LevelFn M H) (w : ℂ) (y y' : Ohat)
    (h : ∀ p : Nat.Primes, (p : ℕ) ∣ M → y p = y' p) : H (w, y) = H (w, y') := by
  classical
  have key : ∀ p : Nat.Primes, ∃ d : Op p, y p = y' p + M • d := by
    intro p
    by_cases hp : (p : ℕ) ∣ M
    · exact ⟨0, by simp [h p hp]⟩
    · have hu : IsUnit ((M : ℕ) : ℤ_[p]) := by
        rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
        exact (Nat.Prime.coprime_iff_not_dvd p.2).2 hp
      obtain ⟨u, hu⟩ := hu
      refine ⟨((↑u⁻¹ : ℤ_[p]) * ((y p).1 - (y' p).1), (↑u⁻¹ : ℤ_[p]) * ((y p).2 - (y' p).2)), ?_⟩
      have aux : ∀ a a' : ℤ_[p], a = a' + (M : ℤ_[p]) * ((↑u⁻¹ : ℤ_[p]) * (a - a')) := by
        intro a a'
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]; ring
      refine Prod.ext ?_ ?_
      · simpa using aux _ _
      · simpa using aux _ _
  choose d hd using key
  have : y = y' + M • d := by
    funext p; simpa using hd p
  rw [this, hH]

/-- Extension by zero of a point of `∏_{p ∈ I} 𝒪_p`. -/
def extI (I : Finset Nat.Primes) (z : ∀ p : I, Op (p : Nat.Primes)) : Ohat := by
  classical
  exact fun p => if hp : p ∈ I then z ⟨p, hp⟩ else 0

theorem continuous_extI (I : Finset Nat.Primes) : Continuous (extI I) := by
  classical
  refine continuous_pi fun p => ?_
  unfold extI
  by_cases hp : p ∈ I
  · simp only [hp, dite_true]; exact continuous_apply _
  · simp only [hp, dite_false]; exact continuous_const

theorem extI_restrict (I : Finset Nat.Primes) (y : Ohat) (p : Nat.Primes) (hp : p ∈ I) :
    extI I (I.restrict y) p = y p := by
  simp [extI, hp]

/-- For `H` of level `M`, the inner integral of `Psi` is an integral over `∏_{p ∣ M} 𝒪_p`. -/
theorem inner_eq_pi {M : ℕ} (hM : 1 ≤ M) {H : G → ℝ} (hc : Continuous H) (hH : LevelFn M H)
    (w : ℂ) (ν : Zhat) :
    ∫ y, H (w, y) ∂(sigmaFin ν)
      = ∫ z, H (w, extI (primesDvd M hM) z)
          ∂(Measure.pi fun p : primesDvd M hM => sigmaP (p : Nat.Primes) (ν p)) := by
  have h1 : ∀ y : Ohat, H (w, y) = H (w, extI (primesDvd M hM) ((primesDvd M hM).restrict y)) :=
    fun y => hH.congr w _ _ fun p hp =>
      (extI_restrict _ y p ((mem_primesDvd hM p).2 hp)).symm
  have h2 := Measure.infinitePi_map_restrict
    (μ := fun p : Nat.Primes => sigmaP p (ν p)) (I := primesDvd M hM)
  rw [← h2, integral_map]
  · unfold sigmaFin
    exact integral_congr_ae (ae_of_all _ h1)
  · exact (Finset.measurable_restrict _).aemeasurable
  · exact (hc.comp ((Continuous.prodMk_right w).comp (continuous_extI _))).aestronglyMeasurable

/-- Lemma `ds:lem:fibreprops`(c), first statement: for `H` continuous of level `M`, `Ψ_H(t, ν)`
depends only on `t` and `(ν_p)_{p ∣ M}`. -/
theorem psi_congr_of_level {M : ℕ} (hM : 1 ≤ M) {H : G → ℝ} (hc : Continuous H)
    (hH : LevelFn M H) (t : ℝ) (ν ν' : Zhat) (h : ∀ p : Nat.Primes, (p : ℕ) ∣ M → ν p = ν' p) :
    Psi H (t, ν) = Psi H (t, ν') := by
  unfold Psi
  have : (fun p : primesDvd M hM => sigmaP (p : Nat.Primes) (ν p))
      = fun p : primesDvd M hM => sigmaP (p : Nat.Primes) (ν' p) := by
    funext p; rw [h p ((mem_primesDvd hM p).1 p.2)]
  simp only [inner_eq_pi hM hc hH, this]

/-! ## Lemma `ds:lem:fibreprops` (c): `Ω_M` is open and its complement is a null set -/

section Local

variable {p : ℕ} [hp : Fact p.Prime]

theorem isOpen_toZModPow_eq (K : ℕ) (t : ℤ_[p]) :
    IsOpen {t' : ℤ_[p] | PadicInt.toZModPow K t' = PadicInt.toZModPow K t} := by
  have : {t' : ℤ_[p] | PadicInt.toZModPow K t' = PadicInt.toZModPow K t}
      = Metric.ball t ((p : ℝ) ^ (-(K : ℤ) + 1)) := by
    ext t'
    rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm,
      ← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  rw [this]
  exact Metric.isOpen_ball

/-- The set `N(𝒪_p) ∖ {0}`. -/
def normSetP (p : ℕ) [Fact p.Prime] : Set ℤ_[p] := {t | t ∈ Set.range (Np (p := p)) ∧ t ≠ 0}

/-- `N(𝒪_p) ∖ {0}` is open in `ℤ_p` (proof of Lemma `ds:lem:Tboundary`). -/
theorem isOpen_normSetP : IsOpen (normSetP p) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨⟨x, rfl⟩, ht0⟩
  obtain ⟨V, hV⟩ : ∃ V, PadicInt.toZModPow V (Np x) ≠ 0 := by
    by_contra h
    push Not at h
    exact ht0 (PadicInt.ext_of_toZModPow.1 fun n => by rw [h n, map_zero])
  refine ⟨{t' | PadicInt.toZModPow (V + 2 * 0 + 4) t' = PadicInt.toZModPow (V + 2 * 0 + 4) (Np x)},
    ?_, isOpen_toZModPow_eq _ _, rfl⟩
  intro t' ht'
  obtain ⟨s, -, hs⟩ := LocalGlobal.exists_sq_mul_eq p 0 V (Np x) t' hV ht'
  refine ⟨⟨(s * x.1, s * x.2), ?_⟩, ?_⟩
  · rw [hs]; unfold Np; ring
  · intro h0
    have h1 := LocalGlobal.Modulus.toZModPow_eq_mono (a := V) (b := V + 2 * 0 + 4) (by omega) _ _ ht'
    rw [h0, map_zero] at h1
    exact hV h1.symm

theorem one_mem_normSetP : (1 : ℤ_[p]) ∈ normSetP p :=
  ⟨⟨(1, 0), by simp [Np]⟩, one_ne_zero⟩

instance instNeBotPadicInt : (𝓝[≠] (0 : ℤ_[p])).NeBot := by
  have h1 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have h2 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n =>
      pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)⟩
  exact h2.neBot

instance : (haarZp p).IsAddHaarMeasure := by unfold haarZp; infer_instance

theorem haarZp_singleton (t : ℤ_[p]) : haarZp p {t} = 0 := measure_singleton t

theorem haarZp_range_ne_zero : haarZp p (Set.range (Np (p := p))) ≠ 0 := by
  have h1 : 0 < haarZp p (normSetP p) :=
    isOpen_normSetP.measure_pos _ ⟨1, one_mem_normSetP⟩
  exact (lt_of_lt_of_le h1 (measure_mono fun t ht => ht.1)).ne'

theorem haarZp_range_ne_top : haarZp p (Set.range (Np (p := p))) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) isCompact_univ.measure_lt_top).ne

/-- `ν_p` is the normalised restriction of the Haar measure to `N(𝒪_p)` (the fallback of
`toProb` is not used). -/
theorem nuP_eq : nuP p = (haarZp p (Set.range (Np (p := p))))⁻¹ •
    (haarZp p).restrict (Set.range (Np (p := p))) := by
  unfold nuP toProb
  rw [ite_eq_left]
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
    ENNReal.inv_mul_cancel haarZp_range_ne_zero haarZp_range_ne_top]

/-- `ν_p` is carried by `N(𝒪_p) ∖ {0}`. -/
theorem nuP_compl_normSetP : nuP p (normSetP p)ᶜ = 0 := by
  rw [nuP_eq, smul_apply, Measure.restrict_apply isOpen_normSetP.measurableSet.compl,
    smul_eq_mul]
  have : (normSetP p)ᶜ ∩ Set.range (Np (p := p)) ⊆ {0} := by
    rintro t ⟨h1, h2⟩
    by_contra h0
    exact h1 ⟨h2, h0⟩
  rw [measure_mono_null this (haarZp_singleton 0), mul_zero]

end Local

theorem OmegaM_eq (M : ℕ) (hM : 1 ≤ M) :
    OmegaM M = (⋂ p ∈ primesDvd M hM, {x : ℝ × Zhat | x.2 p ∈ normSetP (p : ℕ)})
      ∩ {x | 0 ≤ x.1} := by
  ext x
  simp only [OmegaM, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_primesDvd, normSetP]
  tauto

/-- Lemma `ds:lem:fibreprops`(c): `Ω_M` is open in `ℝ_{≥0} × Ẑ`. -/
theorem OmegaM_open (M : ℕ) (hM : 1 ≤ M) :
    ∃ U : Set (ℝ × Zhat), IsOpen U ∧ OmegaM M = U ∩ {x | 0 ≤ x.1} := by
  refine ⟨_, ?_, OmegaM_eq M hM⟩
  refine isOpen_biInter_finset fun p _ => ?_
  exact isOpen_normSetP.preimage ((continuous_apply p).comp continuous_snd)

/-- Lemma `ds:lem:fibreprops`(c): the complement of `Ω_M` in `ℝ_{≥0} × Ẑ` is a null set. -/
theorem OmegaM_compl_null (M : ℕ) (hM : 1 ≤ M) :
    typeMeasure ({x | 0 ≤ x.1} \ OmegaM M) = 0 := by
  have hsub : ({x : ℝ × Zhat | 0 ≤ x.1} \ OmegaM M)
      ⊆ ⋃ p ∈ primesDvd M hM,
        (Set.univ : Set ℝ) ×ˢ ((fun ν : Zhat => ν p) ⁻¹' (normSetP (p : ℕ))ᶜ) := by
    rintro x ⟨hx0, hx⟩
    rw [OmegaM_eq M hM] at hx
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_and] at hx
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage,
      Set.mem_compl_iff, not_exists, not_not] at hcon
    exact hx (fun p hp => hcon p hp) hx0
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun p _ => ?_)
  unfold typeMeasure
  rw [Measure.prod_prod]
  have : nuHat ((fun ν : Zhat => ν p) ⁻¹' (normSetP (p : ℕ))ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply p) isOpen_normSetP.measurableSet.compl]
    unfold nuHat
    rw [Measure.infinitePi_map_eval]
    exact nuP_compl_normSetP
  rw [this, mul_zero]

/-! ## Uniqueness of the invariant probability measure of an orbit -/

section Unique

variable {p : ℕ} [hp : Fact p.Prime]

/-- Conjugation of `𝒪_p`. -/
def conjP (u : Op p) : Op p := (u.1, -u.2)

theorem gm_conj_gm (a u x : Op p) :
    gm (gm a (conjP u)) (gm u x) = (Np u * (gm a x).1, Np u * (gm a x).2) := by
  refine Prod.ext ?_ ?_ <;> simp only [gm, conjP, Np] <;> ring

theorem Np_gm (u v : Op p) : Np (gm u v) = Np u * Np v := by
  simp only [gm, Np]; ring

theorem Np_conjP (u : Op p) : Np (conjP u) = Np u := by
  simp only [conjP, Np]; ring

theorem continuous_gm (u : Op p) : Continuous (gm u) := by
  unfold gm; fun_prop

/-- Reduction modulo `p^n`. -/
def redP (n : ℕ) (y : Op p) : ZMod (p ^ n) × ZMod (p ^ n) :=
  (PadicInt.toZModPow n y.1, PadicInt.toZModPow n y.2)

theorem redP_gm (n : ℕ) (u y z : Op p) (h : redP n y = redP n z) :
    redP n (gm u y) = redP n (gm u z) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [redP] at h1 h2
  simp only [redP, gm, map_sub, map_add, map_mul, h1, h2]

/-- The ball `{y : y ≡ r (mod p^n)}`. -/
def ballP (n : ℕ) (r : ZMod (p ^ n) × ZMod (p ^ n)) : Set (Op p) := {y | redP n y = r}

theorem isOpen_toZModPow_fibre (K : ℕ) (a : ZMod (p ^ K)) :
    IsOpen {t' : ℤ_[p] | PadicInt.toZModPow K t' = a} := by
  by_cases h : ∃ t : ℤ_[p], PadicInt.toZModPow K t = a
  · obtain ⟨t, rfl⟩ := h
    exact isOpen_toZModPow_eq K t
  · have : {t' : ℤ_[p] | PadicInt.toZModPow K t' = a} = ∅ := by
      ext t'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨t', h'⟩
    rw [this]; exact isOpen_empty

theorem isOpen_ballP (n : ℕ) (r : ZMod (p ^ n) × ZMod (p ^ n)) : IsOpen (ballP (p := p) n r) := by
  have : ballP (p := p) n r = {t' : ℤ_[p] | PadicInt.toZModPow n t' = r.1}
      ×ˢ {t' : ℤ_[p] | PadicInt.toZModPow n t' = r.2} := by
    ext y; simp [ballP, redP, Prod.ext_iff]
  rw [this]
  exact (isOpen_toZModPow_fibre n _).prod (isOpen_toZModPow_fibre n _)

theorem ballP_mono {n m : ℕ} (h : n ≤ m) (y : Op p) : ballP m (redP m y) ⊆ ballP n (redP n y) := by
  intro z hz
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  simp only [redP] at h1 h2
  simp only [ballP, redP, Set.mem_ofPred_eq]
  rw [LocalGlobal.Modulus.toZModPow_eq_mono h _ _ h1, LocalGlobal.Modulus.toZModPow_eq_mono h _ _ h2]

/-- The balls `ballP n r`. -/
def ballsP (p : ℕ) [Fact p.Prime] : Set (Set (Op p)) := {S | ∃ n r, S = ballP n r}

theorem isPiSystem_ballsP : IsPiSystem (ballsP p) := by
  rintro _ ⟨n, r, rfl⟩ _ ⟨m, r', rfl⟩ ⟨y, hy, hy'⟩
  have e1 : r = redP n y := hy.symm
  have e2 : r' = redP m y := hy'.symm
  subst e1 e2
  rcases le_total n m with h | h
  · exact ⟨m, _, Set.inter_eq_right.2 (ballP_mono h y)⟩
  · exact ⟨n, _, Set.inter_eq_left.2 (ballP_mono h y)⟩

theorem ballP_subset_ball (n : ℕ) (a : Op p) {ε : ℝ} (hε : (p : ℝ) ^ (-(n : ℤ)) < ε) :
    ballP n (redP n a) ⊆ Metric.ball a ε := by
  intro z hz
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  simp only [redP] at h1 h2
  have aux : ∀ s t : ℤ_[p], PadicInt.toZModPow n s = PadicInt.toZModPow n t →
      dist s t ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    intro s t h
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  rw [Metric.mem_ball, Prod.dist_eq]
  exact lt_of_le_of_lt (max_le (aux _ _ h1) (aux _ _ h2)) hε

theorem isTopologicalBasis_ballsP : TopologicalSpace.IsTopologicalBasis (ballsP p) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n, r, rfl⟩; exact isOpen_ballP n r
  · intro a U ha hU
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a ha
    have hp1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    refine ⟨_, ⟨n, redP n a, rfl⟩, rfl, (ballP_subset_ball n a ?_).trans hεU⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn

theorem measure_ext_ballsP (μ μ' : Measure (Op p)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (h : ∀ n r, μ (ballP n r) = μ' (ballP n r)) : μ = μ' := by
  refine ext_of_generate_finite (ballsP p) ?_ isPiSystem_ballsP ?_ (by simp)
  · rw [← isTopologicalBasis_ballsP.borel_eq_generateFrom]
    exact BorelSpace.measurable_eq
  · rintro _ ⟨n, r, rfl⟩; exact h n r

theorem measure_ballP_le {x : Op p} {μ : Measure (Op p)} (hμ : IsInvProb (orbitP x) μ) (n : ℕ)
    {r r' : ZMod (p ^ n) × ZMod (p ^ n)} (hr : (ballP n r ∩ orbitP x).Nonempty)
    (hr' : (ballP n r' ∩ orbitP x).Nonempty) : μ (ballP n r) ≤ μ (ballP n r') := by
  obtain ⟨y, hy, u, hu, rfl⟩ := hr
  obtain ⟨y', hy', u', hu', rfl⟩ := hr'
  have hv : Np (gm u' (conjP u)) = 1 := by rw [Np_gm, Np_conjP, hu, hu', one_mul]
  have hvy : gm (gm u' (conjP u)) (gm u x) = gm u' x := by
    rw [gm_conj_gm, hu, one_mul, one_mul]
  have hsub : ballP n r ⊆ gm (gm u' (conjP u)) ⁻¹' ballP n r' := by
    intro z hz
    have hz' : redP n z = redP n (gm u x) := by
      rw [show redP n z = r from hz, show redP n (gm u x) = r from hy]
    show redP n (gm (gm u' (conjP u)) z) = r'
    rw [redP_gm n _ _ _ hz', hvy]; exact hy'
  calc μ (ballP n r) ≤ μ (gm (gm u' (conjP u)) ⁻¹' ballP n r') := measure_mono hsub
    _ = μ.map (gm (gm u' (conjP u))) (ballP n r') :=
        (Measure.map_apply (continuous_gm _).measurable (isOpen_ballP n r').measurableSet).symm
    _ = μ (ballP n r') := by rw [hμ.2.2 _ hv]

open _root_.Classical in
theorem measure_ballP_mul {x : Op p} {μ : Measure (Op p)} (hμ : IsInvProb (orbitP x) μ) (n : ℕ)
    {r : ZMod (p ^ n) × ZMod (p ^ n)} (hr : (ballP n r ∩ orbitP x).Nonempty) :
    ((Finset.univ.filter fun r' : ZMod (p ^ n) × ZMod (p ^ n) =>
      (ballP n r' ∩ orbitP x).Nonempty).card : ℝ≥0∞) * μ (ballP n r) = 1 := by
  have := hμ.1
  have hzero : ∀ r' : ZMod (p ^ n) × ZMod (p ^ n), ¬ (ballP n r' ∩ orbitP x).Nonempty →
      μ (ballP n r') = 0 := by
    intro r' h
    exact measure_mono_null (show ballP n r' ⊆ (orbitP x)ᶜ from fun y hy ho => h ⟨y, hy, ho⟩) hμ.2.1
  have hsum : ∑ r' : ZMod (p ^ n) × ZMod (p ^ n), μ (ballP n r') = 1 := by
    rw [← measure_biUnion_finset]
    · have : (⋃ r' ∈ (Finset.univ : Finset (ZMod (p ^ n) × ZMod (p ^ n))), ballP (p := p) n r')
          = Set.univ := by
        ext y; simp [ballP]
      rw [this]; exact measure_univ
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun y hya hyb => hab (hya.symm.trans hyb)
    · exact fun r' _ => (isOpen_ballP n r').measurableSet
  rw [← Finset.sum_filter_of_ne (p := fun r' => (ballP n r' ∩ orbitP x).Nonempty)
    (fun r' _ h => by by_contra hc; exact h (hzero r' hc))] at hsum
  rw [← hsum, Finset.sum_congr rfl (fun r' hr' =>
    le_antisymm (measure_ballP_le hμ n (Finset.mem_filter.1 hr').2 hr)
      (measure_ballP_le hμ n hr (Finset.mem_filter.1 hr').2)), Finset.sum_const, nsmul_eq_mul]

/-- An orbit of `𝒪_p¹` carries at most one invariant probability measure. -/
theorem isInvProb_unique {x : Op p} {μ μ' : Measure (Op p)} (hμ : IsInvProb (orbitP x) μ)
    (hμ' : IsInvProb (orbitP x) μ') : μ = μ' := by
  classical
  have := hμ.1
  have := hμ'.1
  refine measure_ext_ballsP μ μ' fun n r => ?_
  by_cases hr : (ballP n r ∩ orbitP x).Nonempty
  · have h1 := measure_ballP_mul hμ n hr
    have h2 := measure_ballP_mul hμ' n hr
    have hne : ((Finset.univ.filter fun r' : ZMod (p ^ n) × ZMod (p ^ n) =>
        (ballP n r' ∩ orbitP x).Nonempty).card : ℝ≥0∞) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact (ENNReal.mul_right_inj hne (ENNReal.natCast_ne_top _)).1 (h1.trans h2.symm)
  · have hs : ballP n r ⊆ (orbitP x)ᶜ := fun y hy ho => hr ⟨y, hy, ho⟩
    rw [measure_mono_null hs hμ.2.1, measure_mono_null hs hμ'.2.1]

end Unique

/-! ## Multiplication by a unit of `ℤ_p` carries `σ_{p,t}` to `σ_{p,s²t}` -/

section Scale

variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplication by a unit `s` of `ℤ_p` on `𝒪_p`. -/
def scaleP (s : ℤ_[p]ˣ) : Op p ≃ₜ Op p where
  toFun y := ((s : ℤ_[p]) * y.1, (s : ℤ_[p]) * y.2)
  invFun y := ((↑s⁻¹ : ℤ_[p]) * y.1, (↑s⁻¹ : ℤ_[p]) * y.2)
  left_inv y := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem scaleP_apply (s : ℤ_[p]ˣ) (y : Op p) :
    scaleP s y = ((s : ℤ_[p]) * y.1, (s : ℤ_[p]) * y.2) := rfl

theorem scaleP_symm (s : ℤ_[p]ˣ) (y : Op p) : (scaleP s).symm y = scaleP s⁻¹ y := rfl

theorem scaleP_inv_scaleP (s : ℤ_[p]ˣ) (y : Op p) : scaleP s⁻¹ (scaleP s y) = y :=
  (scaleP s).symm_apply_apply y

theorem scaleP_gm (s : ℤ_[p]ˣ) (u x : Op p) : scaleP s (gm u x) = gm u (scaleP s x) := by
  refine Prod.ext ?_ ?_ <;> simp only [scaleP_apply, gm] <;> ring

theorem Np_scaleP (s : ℤ_[p]ˣ) (x : Op p) : Np (scaleP s x) = (s : ℤ_[p]) ^ 2 * Np x := by
  simp only [scaleP_apply, Np]; ring

theorem orbitP_scaleP (s : ℤ_[p]ˣ) (x : Op p) : orbitP (scaleP s x) = scaleP s '' orbitP x := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨gm u x, ⟨u, hu, rfl⟩, scaleP_gm s u x⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, scaleP_gm s u x⟩

theorem orbitsP_scaleP (s : ℤ_[p]ˣ) (t : ℤ_[p]) :
    orbitsP ((s : ℤ_[p]) ^ 2 * t) = Set.image (scaleP s) '' orbitsP t := by
  ext o
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨orbitP (scaleP s⁻¹ x'), ⟨scaleP s⁻¹ x', ?_, rfl⟩, ?_⟩
    · rw [Np_scaleP, hx', ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    · rw [← orbitP_scaleP]
      congr 1
      have := scaleP_inv_scaleP s⁻¹ x'
      rwa [inv_inv] at this
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨scaleP s x, by rw [Np_scaleP, hx], (orbitP_scaleP s x).symm⟩

theorem isInvProb_scaleP (s : ℤ_[p]ˣ) {o : Set (Op p)} {μ : Measure (Op p)}
    (h : IsInvProb o μ) : IsInvProb (scaleP s '' o) (μ.map (scaleP s)) := by
  have := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (scaleP s).continuous.measurable.aemeasurable).2 h.1, ?_, ?_⟩
  · have : (μ.map (scaleP s)) (scaleP s '' o)ᶜ = μ (scaleP s ⁻¹' (scaleP s '' o)ᶜ) :=
      (scaleP s).toMeasurableEquiv.map_apply _
    rw [this, Set.preimage_compl, Set.preimage_image_eq _ (scaleP s).injective]
    exact h.2.1
  · intro u hu
    rw [Measure.map_map (continuous_gm u).measurable (scaleP s).continuous.measurable]
    have : gm u ∘ scaleP s = scaleP s ∘ gm u := by
      funext x; exact (scaleP_gm s u x).symm
    rw [this, ← Measure.map_map (scaleP s).continuous.measurable (continuous_gm u).measurable,
      h.2.2 u hu]

theorem orbitMeasure_scaleP (s : ℤ_[p]ˣ) (x : Op p) :
    orbitMeasure (scaleP s '' orbitP x) = (orbitMeasure (orbitP x)).map (scaleP s) := by
  by_cases h : ∃ μ, IsInvProb (orbitP x) μ
  · have h' : ∃ μ, IsInvProb (scaleP s '' orbitP x) μ := ⟨_, isInvProb_scaleP s h.choose_spec⟩
    unfold orbitMeasure
    rw [dite_eq_left h, dite_eq_left h']
    have h1 := h'.choose_spec
    have h2 := isInvProb_scaleP s h.choose_spec
    have e := orbitP_scaleP s x
    have key : ∀ o : Set (Op p), o = orbitP (scaleP s x) → ∀ μ μ' : Measure (Op p),
        IsInvProb o μ → IsInvProb o μ' → μ = μ' := by
      rintro _ rfl μ μ' a b; exact isInvProb_unique a b
    exact key _ e.symm _ _ h1 h2
  · have h' : ¬ ∃ μ, IsInvProb (scaleP s '' orbitP x) μ := by
      rintro ⟨μ, hμ⟩
      refine h ⟨μ.map (scaleP s⁻¹), ?_⟩
      have := isInvProb_scaleP s⁻¹ hμ
      rw [Set.image_image] at this
      simp only [scaleP_inv_scaleP, Set.image_id'] at this
      exact this
    unfold orbitMeasure
    rw [dite_eq_right h, dite_eq_right h', Measure.map_zero]

/-- `Measure.map` of a measurable equivalence, as an additive equivalence. -/
def mapAddEquiv {α : Type*} [MeasurableSpace α] (f : α ≃ᵐ α) : Measure α ≃+ Measure α where
  toFun μ := μ.map f
  invFun μ := μ.map f.symm
  left_inv μ := by simp [Measure.map_map f.symm.measurable f.measurable]
  right_inv μ := by simp [Measure.map_map f.measurable f.symm.measurable]
  map_add' μ ν := Measure.map_add μ ν f.measurable

theorem toProb_map {α : Type*} [MeasurableSpace α] [Zero α] [MeasurableSingletonClass α]
    (f : α ≃ᵐ α) (hf0 : f 0 = 0) (m : Measure α) : toProb (m.map f) = (toProb m).map f := by
  unfold toProb
  have hiff := Measure.isProbabilityMeasure_map_iff (μ := m) f.measurable.aemeasurable
  by_cases h : IsProbabilityMeasure m
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h')), Measure.map_dirac' f.measurable, hf0]

/-- `σ_{p,s²t}` is the image of `σ_{p,t}` under multiplication by the unit `s`. -/
theorem sigmaP_scaleP (s : ℤ_[p]ˣ) (t : ℤ_[p]) :
    sigmaP p ((s : ℤ_[p]) ^ 2 * t) = (sigmaP p t).map (scaleP s) := by
  have hinj : Function.Injective (Set.image (scaleP s)) :=
    Set.image_injective.2 (scaleP s).injective
  unfold sigmaP
  rw [orbitsP_scaleP, Set.ncard_image_of_injective _ hinj, finsum_mem_image hinj.injOn]
  have h1 : ∑ᶠ o ∈ orbitsP t, orbitMeasure (scaleP s '' o)
      = ∑ᶠ o ∈ orbitsP t, mapAddEquiv (scaleP s).toMeasurableEquiv (orbitMeasure o) := by
    refine finsum_mem_congr rfl ?_
    rintro _ ⟨x, -, rfl⟩
    exact orbitMeasure_scaleP s x
  have h2 : ∑ᶠ o ∈ orbitsP t, mapAddEquiv (scaleP s).toMeasurableEquiv (orbitMeasure o)
      = mapAddEquiv (scaleP s).toMeasurableEquiv (∑ᶠ o ∈ orbitsP t, orbitMeasure o) := by
    rw [AddEquiv.map_finsum]
    exact finsum_congr fun o => (AddEquiv.map_finsum _ _).symm
  rw [h1, h2]
  have h3 : ∀ m : Measure (Op p), mapAddEquiv (scaleP s).toMeasurableEquiv m
      = m.map (scaleP s).toMeasurableEquiv := fun _ => rfl
  rw [h3, ← Measure.map_smul _ (scaleP s).toMeasurableEquiv.measurable.aemeasurable,
    toProb_map _ (by simp [scaleP_apply])]
  rfl

end Scale

/-! ## Lemma `ds:lem:fibreprops` (c): continuity of `Ψ_H` on `Ω_M` -/

/-- A function of level `M` is invariant under translations by `M Ô`, componentwise. -/
theorem LevelFn.congr' {M : ℕ} {H : G → ℝ} (hH : LevelFn M H) (w : ℂ) (y y' : Ohat)
    (h : ∀ p : Nat.Primes, ∃ d : Op p, y p = y' p + M • d) : H (w, y) = H (w, y') := by
  choose d hd using h
  have : y = y' + M • d := by
    funext p; simpa using hd p
  rw [this, hH]

/-- The norm group of `1 + M 𝒪_p` contains a neighbourhood of `1`: if `t ≠ 0` and `t'` is close
to `t`, then `t' = s² t` with `s` a unit, `s ≡ 1` modulo `M`. -/
theorem exists_unit_sq_mul_eq {p : ℕ} [hp : Fact p.Prime] {M : ℕ} (hM : 1 ≤ M) (hpM : p ∣ M)
    {t : ℤ_[p]} (ht : t ≠ 0) :
    ∃ K : ℕ, ∀ t' : ℤ_[p], PadicInt.toZModPow K t' = PadicInt.toZModPow K t →
      ∃ s : ℤ_[p]ˣ, ((M : ℤ_[p]) ∣ (s : ℤ_[p]) - 1) ∧ t' = (s : ℤ_[p]) ^ 2 * t := by
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.1 hM
  obtain ⟨V, hV⟩ : ∃ V, PadicInt.toZModPow V t ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (PadicInt.ext_of_toZModPow.1 fun n => by rw [h n, map_zero])
  set k := M.factorization p with hk
  have hk1 : 1 ≤ k := hp.out.factorization_pos_of_dvd hM0 hpM
  have hMdvd : (M : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k := by
    have h1 : (M : ℤ_[p]) = (p : ℤ_[p]) ^ k * ((M / p ^ k : ℕ) : ℤ_[p]) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
    have hu : IsUnit (((M / p ^ k : ℕ) : ℤ_[p])) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact Nat.coprime_ordCompl hp.out hM0
    rw [h1, hu.mul_right_dvd]
  refine ⟨V + 2 * k + 4, fun t' ht' => ?_⟩
  obtain ⟨s0, hs1, hs2⟩ := LocalGlobal.exists_sq_mul_eq p k V t t' hV ht'
  have hdvd : (p : ℤ_[p]) ^ k ∣ s0 - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hs1,
      map_one, sub_self]
  have hunit : IsUnit s0 := by
    by_contra hnu
    have hlt : ‖s0‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one s0)
      (fun h => hnu (PadicInt.isUnit_iff.2 h))
    have hps : (p : ℤ_[p]) ∣ s0 := (PadicInt.norm_lt_one_iff_dvd s0).1 hlt
    have hp1 : (p : ℤ_[p]) ∣ s0 - 1 := (dvd_pow_self _ (by omega)).trans hdvd
    have : (p : ℤ_[p]) ∣ 1 := by
      have := dvd_sub hps hp1
      simpa using this
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one this)
  obtain ⟨s, rfl⟩ := hunit
  exact ⟨s, hMdvd.trans hdvd, hs2⟩

/-- The inner integral of `Psi` does not change when the components `ν_p`, `p ∣ M`, are
multiplied by norms of units `≡ 1` modulo `M`. -/
theorem inner_eq_of_unit {M : ℕ} (hM : 1 ≤ M) {H : G → ℝ} (hc : Continuous H) (hH : LevelFn M H)
    (ν ν0 : Zhat)
    (h : ∀ p ∈ primesDvd M hM, ∃ s : ℤ_[(p : ℕ)]ˣ, ((M : ℤ_[(p : ℕ)]) ∣ (s : ℤ_[(p : ℕ)]) - 1) ∧
      ν p = (s : ℤ_[(p : ℕ)]) ^ 2 * ν0 p) (w : ℂ) :
    ∫ y, H (w, y) ∂(sigmaFin ν) = ∫ y, H (w, y) ∂(sigmaFin ν0) := by
  classical
  rw [inner_eq_pi hM hc hH, inner_eq_pi hM hc hH]
  choose s hs1 hs2 using fun p : primesDvd M hM => h p p.2
  have hmeas : (fun p : primesDvd M hM => sigmaP (p : Nat.Primes) (ν p))
      = fun p : primesDvd M hM => (sigmaP (p : Nat.Primes) (ν0 p)).map (scaleP (s p)) := by
    funext p; rw [hs2 p, sigmaP_scaleP]
  have hprob : ∀ p : primesDvd M hM,
      IsProbabilityMeasure ((sigmaP (p : Nat.Primes) (ν0 p)).map (scaleP (s p))) := fun p =>
    (Measure.isProbabilityMeasure_map_iff (scaleP (s p)).continuous.measurable.aemeasurable).2
      inferInstance
  rw [hmeas, ← Measure.pi_map_pi (fun p => (scaleP (s p)).continuous.measurable.aemeasurable),
    integral_map]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    refine hH.congr' w _ _ fun q => ?_
    by_cases hq : q ∈ primesDvd M hM
    · obtain ⟨c, hc'⟩ := hs1 ⟨q, hq⟩
      refine ⟨(c * (z ⟨q, hq⟩).1, c * (z ⟨q, hq⟩).2), ?_⟩
      have e : ((s ⟨q, hq⟩ : ℤ_[(q : ℕ)]ˣ) : ℤ_[(q : ℕ)]) = 1 + (M : ℤ_[(q : ℕ)]) * c := by
        rw [← hc']; ring
      simp only [extI, hq, dite_true, scaleP_apply, e]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    · exact ⟨0, by simp [extI, hq]⟩
  · exact (continuous_pi fun p =>
      (scaleP (s p)).continuous.comp (continuous_apply p)).measurable.aemeasurable
  · exact (hc.comp ((Continuous.prodMk_right w).comp (continuous_extI _))).aestronglyMeasurable

/-- For bounded continuous `H`, `t ↦ Ψ_H(t, ν)` is continuous. -/
theorem continuous_psi_fst {H : G → ℝ} (hc : Continuous H) {C : ℝ} (hC : ∀ x, |H x| ≤ C)
    (ν : Zhat) : Continuous fun t : ℝ => Psi H (t, ν) := by
  unfold Psi
  have hg := continuous_inner hc hC (sigmaFin ν)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have : Continuous fun q : ℝ × ℝ => ((Real.sqrt q.1 : ℂ) * e q.2) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)).mul
      (continuous_e.comp continuous_snd)
  exact hg.comp this

/-- Lemma `ds:lem:fibreprops`(c), last statement, without the compact support: for `H` bounded
continuous of level `M`, `Ψ_H` is continuous at every point `(t, ν)` with
`ν_p ∈ N(𝒪_p) ∖ {0}` for all `p ∣ M` (also for `t < 0`). -/
theorem continuousAt_psi {M : ℕ} (hM : 1 ≤ M) {H : G → ℝ} (hc : Continuous H) {C : ℝ}
    (hC : ∀ x, |H x| ≤ C) (hH : LevelFn M H) (x0 : ℝ × Zhat)
    (hx0 : ∀ p : Nat.Primes, (p : ℕ) ∣ M → x0.2 p ≠ 0) : ContinuousAt (Psi H) x0 := by
  classical
  have hK : ∀ p : primesDvd M hM, ∃ K : ℕ, ∀ t' : ℤ_[(p : ℕ)],
      PadicInt.toZModPow K t' = PadicInt.toZModPow K (x0.2 p) →
      ∃ s : ℤ_[(p : ℕ)]ˣ, ((M : ℤ_[(p : ℕ)]) ∣ (s : ℤ_[(p : ℕ)]) - 1) ∧
        t' = (s : ℤ_[(p : ℕ)]) ^ 2 * x0.2 p := fun p =>
    exists_unit_sq_mul_eq hM ((mem_primesDvd hM p).1 p.2) (hx0 p ((mem_primesDvd hM p).1 p.2))
  choose K hK using hK
  let W : Set (ℝ × Zhat) := ⋂ p : primesDvd M hM,
    {x | PadicInt.toZModPow (K p) (x.2 p) = PadicInt.toZModPow (K p) (x0.2 p)}
  have hWo : IsOpen W := isOpen_iInter_of_finite fun p =>
    (isOpen_toZModPow_eq (K p) (x0.2 p)).preimage
      (f := fun x : ℝ × Zhat => x.2 (p : Nat.Primes)) (by fun_prop)
  have hx0W : x0 ∈ W := Set.mem_iInter.2 fun p => rfl
  have heq : ∀ x ∈ W, Psi H (x.1, x0.2) = Psi H x := by
    intro x hx
    unfold Psi
    have : ∀ w : ℂ, ∫ y, H (w, y) ∂(sigmaFin x.2) = ∫ y, H (w, y) ∂(sigmaFin x0.2) :=
      inner_eq_of_unit hM hc hH x.2 x0.2 fun p hp => hK ⟨p, hp⟩ _ (Set.mem_iInter.1 hx ⟨p, hp⟩)
    simp only [this]
  have hcont : ContinuousAt (fun x : ℝ × Zhat => Psi H (x.1, x0.2)) x0 :=
    ((continuous_psi_fst hc hC x0.2).comp continuous_fst).continuousAt
  exact hcont.congr (Filter.eventually_of_mem (hWo.mem_nhds hx0W) heq)

/-- **Lemma `ds:lem:fibreprops`(c).** -/
theorem fibrePropsC_proof : FibrePropsC := by
  intro M hM
  refine ⟨OmegaM_open M hM, OmegaM_compl_null M hM, fun H hc hcs hH => ⟨?_, ?_⟩⟩
  · exact fun t ν ν' h => psi_congr_of_level hM hc hH t ν ν' h
  · obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    intro x hx
    exact (continuousAt_psi hM hc (C := C) (fun y => by simpa using hC y) hH x
      fun p hp => (hx.2 p hp).2).continuousWithinAt

/-! ## Lemma `ds:lem:fibreprops` (d) -/

section Trunc

variable {p : ℕ} [hp : Fact p.Prime]

/-- The representative of `y` modulo `p^k` with coordinates in `{0, …, p^k - 1}`. -/
def truncP (k : ℕ) (y : Op p) : Op p :=
  ((((PadicInt.toZModPow k y.1).val : ℕ) : ℤ_[p]), (((PadicInt.toZModPow k y.2).val : ℕ) : ℤ_[p]))

theorem truncP_congr (k : ℕ) {y z : Op p} (h : redP k y = redP k z) : truncP k y = truncP k z := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [redP] at h1 h2
  simp only [truncP, h1, h2]

theorem redP_truncP (k : ℕ) (y : Op p) : redP k (truncP k y) = redP k y := by
  simp only [redP, truncP, map_natCast, ZMod.natCast_zmod_val]

theorem continuous_truncP (k : ℕ) : Continuous (truncP (p := p) k) := by
  rw [continuous_iff_continuousAt]
  intro y
  refine (continuousAt_const (y := truncP k y)).congr ?_
  exact Filter.eventually_of_mem ((isOpen_ballP k (redP k y)).mem_nhds rfl)
    fun z hz => (truncP_congr k hz).symm

theorem truncP_add_smul (k M : ℕ) (hM : p ^ k ∣ M) (y d : Op p) :
    truncP k (y + M • d) = truncP k y := by
  refine truncP_congr k ?_
  have h0 : PadicInt.toZModPow k ((M : ℕ) : ℤ_[p]) = 0 := by
    rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hM
  simp [redP, h0]

end Trunc

/-- The truncation `Ô → Ô`: modulo `p^k` at the primes `p ≤ k`, and `0` at the others. -/
def tau (k : ℕ) (y : Ohat) : Ohat := fun p => if (p : ℕ) ≤ k then truncP k (y p) else 0

theorem continuous_tau (k : ℕ) : Continuous (tau k) := by
  refine continuous_pi fun p => ?_
  unfold tau
  by_cases h : (p : ℕ) ≤ k
  · simp only [h, ite_true]; exact (continuous_truncP k).comp (continuous_apply p)
  · simp only [h, ite_false]; exact continuous_const

theorem tau_add_smul (k : ℕ) (y d : Ohat) : tau k (y + (k.factorial ^ k) • d) = tau k y := by
  funext p
  unfold tau
  by_cases h : (p : ℕ) ≤ k
  · simp only [h, ite_true]
    exact truncP_add_smul k _ (pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial p.2).2 h) k) _ _
  · simp only [h, ite_false]

/-- `tau k` tends to the identity, uniformly. -/
theorem tendsto_tau :
    Tendsto (fun z : ℕ × G => (z.2, ((z.2.1, tau z.1 z.2.2) : G))) (atTop ×ˢ ⊤) (uniformity G) := by
  rw [uniformity_prod, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff]
  constructor
  · rw [tendsto_def]
    intro V hV
    exact Filter.univ_mem' fun z => refl_mem_uniformity hV
  · rw [Pi.uniformity, tendsto_iInf]
    intro p
    rw [tendsto_comap_iff, Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    have hp1 : (((p : ℕ) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    have hev : ∀ᶠ k : ℕ in atTop, (p : ℕ) ≤ k ∧ n ≤ k :=
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
    refine (hev.prod_inl _).mono ?_
    rintro ⟨k, x⟩ ⟨hpk, hnk⟩
    have hk : (((p : ℕ) : ℝ)) ^ (-(k : ℤ)) < ε := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hp1.le hnk) hn
    have hmem : truncP k (x.2 p) ∈ ballP k (redP k (x.2 p)) := redP_truncP k _
    have := ballP_subset_ball k (x.2 p) hk hmem
    rw [Metric.mem_ball, dist_comm] at this
    simpa [tau, hpk] using this

/-- **Lemma `ds:lem:fibreprops`(d).** -/
theorem fibrePropsD_proof : FibrePropsD := by
  rintro H hH ⟨C, hC⟩
  have hc : Continuous H := hH.continuous
  let Hk : ℕ → G → ℝ := fun k x => H (x.1, tau k x.2)
  have hHkc : ∀ k, Continuous (Hk k) := fun k =>
    hc.comp (continuous_fst.prodMk ((continuous_tau k).comp continuous_snd))
  have hHkC : ∀ k x, |Hk k x| ≤ C := fun k x => hC _
  have hlev : ∀ k, LevelFn (k.factorial ^ k) (Hk k) := fun k w x y => by
    simp only [Hk, tau_add_smul]
  have hM : ∀ k : ℕ, 1 ≤ k.factorial ^ k := fun k => Nat.one_le_pow _ _ (Nat.factorial_pos k)
  have hmeas : ∀ k, Measurable fun x : typeDomain => Psi (Hk k) x := by
    intro k
    refine Continuous.measurable (continuous_iff_continuousAt.2 fun x => ?_)
    exact (continuousAt_psi (hM k) (hHkc k) (hHkC k) (hlev k) x.1
      (fun p _ => (x.2.2 p).2)).comp continuous_subtypeVal.continuousAt
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : G, dist (H x) (Hk k x) < ε := by
    intro ε hε
    have h1 : Tendsto (fun z : ℕ × G => (H z.2, H (z.2.1, tau z.1 z.2.2))) (atTop ×ˢ ⊤)
        (uniformity ℝ) := Filter.Tendsto.comp hH tendsto_tau
    have h2 := Metric.uniformity_basis_dist.tendsto_right_iff.1 h1 ε hε
    rw [← principal_univ, eventually_prod_principal_iff] at h2
    exact h2.mono fun k hk x => hk x (Set.mem_univ x)
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun x => ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (hunif (ε / 2) (half_pos hε)).mono fun k hk => ?_
  have := fibrePropsB_proof (Hk k) H (ε / 2) (hHkc k) hc ⟨C, hHkC k⟩ ⟨C, hC⟩
    (fun y => by
      have := (hk y).le
      rwa [Real.dist_eq, abs_sub_comm] at this) x.1
  rw [Real.dist_eq]
  linarith

/-! ## Lemma `ds:lem:fibreprops` (a): the invariant measures of the orbits -/

section NormOne

variable {p : ℕ} [hp : Fact p.Prime]

/-- `𝒪_p¹`, the group of elements of norm `1` of `𝒪_p`. -/
def K1 (p : ℕ) [Fact p.Prime] : Type := {u : Op p // Np u = 1}

instance : TopologicalSpace (K1 p) := instTopologicalSpaceSubtype
instance : MeasurableSpace (K1 p) := Subtype.instMeasurableSpace
instance : BorelSpace (K1 p) := Subtype.borelSpace _
instance : T2Space (K1 p) := inferInstanceAs (T2Space {u : Op p // Np u = 1})

theorem continuous_Np : Continuous (Np (p := p)) := by unfold Np; fun_prop

instance : CompactSpace (K1 p) :=
  isCompact_iff_compactSpace.1 ((isClosed_singleton (x := (1 : ℤ_[p]))).preimage
    continuous_Np).isCompact

theorem gm_assoc (u v x : Op p) : gm (gm u v) x = gm u (gm v x) := by
  refine Prod.ext ?_ ?_ <;> simp only [gm] <;> ring

theorem one_gm (x : Op p) : gm (1, 0) x = x := by
  refine Prod.ext ?_ ?_ <;> simp [gm]

theorem conj_gm_self (u : Op p) : gm (conjP u) u = (Np u, 0) := by
  refine Prod.ext ?_ ?_ <;> simp only [gm, conjP, Np] <;> ring

instance : Mul (K1 p) := ⟨fun u v => ⟨gm u.1 v.1, by rw [Np_gm, u.2, v.2, one_mul]⟩⟩
instance : One (K1 p) := ⟨⟨(1, 0), by simp [Np]⟩⟩
instance : Inv (K1 p) := ⟨fun u => ⟨conjP u.1, by rw [Np_conjP, u.2]⟩⟩

theorem K1.mul_val (u v : K1 p) : (u * v).1 = gm u.1 v.1 := rfl
theorem K1.one_val : (1 : K1 p).1 = (1, 0) := rfl
theorem K1.inv_val (u : K1 p) : (u⁻¹).1 = conjP u.1 := rfl

instance : Group (K1 p) :=
  Group.ofLeftAxioms
    (fun a b c => Subtype.ext (by simp only [K1.mul_val, gm_assoc]))
    (fun a => Subtype.ext (by simp only [K1.mul_val, K1.one_val, one_gm]))
    (fun a => Subtype.ext (by simp only [K1.mul_val, K1.inv_val, K1.one_val, conj_gm_self, a.2]))

instance : IsTopologicalGroup (K1 p) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun q : Op p × Op p => gm q.1 q.2 := by unfold gm; fun_prop
    exact this.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous (conjP (p := p)) := by unfold conjP; fun_prop
    exact this.comp continuous_subtypeVal

/-- The Haar probability measure of `𝒪_p¹`. -/
def haarK1 (p : ℕ) [Fact p.Prime] : Measure (K1 p) := Measure.haarMeasure ⊤

instance : (haarK1 p).IsHaarMeasure := by unfold haarK1; infer_instance

instance : IsProbabilityMeasure (haarK1 p) := ⟨by
  unfold haarK1
  exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (K1 p)))⟩

/-- The orbit map `u ↦ u x`. -/
def actK1 (x : Op p) (u : K1 p) : Op p := gm u.1 x

theorem continuous_actK1 (x : Op p) : Continuous (actK1 x) := by
  have : Continuous fun u : Op p => gm u x := by unfold gm; fun_prop
  exact this.comp continuous_subtypeVal

theorem range_actK1 (x : Op p) : Set.range (actK1 x) = orbitP x := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

theorem isClosed_orbitP (x : Op p) : IsClosed (orbitP x) := by
  rw [← range_actK1]
  exact (isCompact_range (continuous_actK1 x)).isClosed

/-- The invariant probability measure of the orbit of `x`: the image of the Haar measure. -/
def orbitHaar (x : Op p) : Measure (Op p) := (haarK1 p).map (actK1 x)

theorem isInvProb_orbitHaar (x : Op p) : IsInvProb (orbitP x) (orbitHaar x) := by
  have hm := (continuous_actK1 x).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · unfold orbitHaar
    rw [Measure.map_apply hm (isClosed_orbitP x).measurableSet.compl]
    have : actK1 x ⁻¹' (orbitP x)ᶜ = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨u.1, u.2, rfl⟩
    rw [this, measure_empty]
  · intro u hu
    unfold orbitHaar
    rw [Measure.map_map (continuous_gm u).measurable hm]
    let g : K1 p := ⟨u, hu⟩
    have : gm u ∘ actK1 x = actK1 x ∘ (g * ·) := by
      funext v
      show gm u (gm v.1 x) = gm (g * v).1 x
      rw [K1.mul_val, gm_assoc]
    rw [this, ← Measure.map_map hm (measurable_const_mul g), map_mul_left_eq_self]

theorem orbitMeasure_orbitP (x : Op p) : orbitMeasure (orbitP x) = orbitHaar x := by
  have h : ∃ μ, IsInvProb (orbitP x) μ := ⟨_, isInvProb_orbitHaar x⟩
  unfold orbitMeasure
  rw [dite_eq_left h]
  exact isInvProb_unique h.choose_spec (isInvProb_orbitHaar x)

/-- The invariant measure of an orbit gives positive mass to every open set that meets it. -/
theorem orbitHaar_pos (x : Op p) {U : Set (Op p)} (hU : IsOpen U) {y : Op p} (hy : y ∈ orbitP x)
    (hyU : y ∈ U) : 0 < orbitHaar x U := by
  rw [← range_actK1] at hy
  obtain ⟨u, rfl⟩ := hy
  unfold orbitHaar
  rw [Measure.map_apply (continuous_actK1 x).measurable hU.measurableSet]
  exact (hU.preimage (continuous_actK1 x)).measure_pos _ ⟨u, hyU⟩

end NormOne

/-! ## Lemma `ds:lem:fibreprops` (a): the local measures `σ_{p,t}` -/

section LocalSupport

variable {p : ℕ} [hp : Fact p.Prime]

theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

theorem mem_orbitP_self (x : Op p) : x ∈ orbitP x := ⟨(1, 0), by simp [Np], (one_gm x).symm⟩

theorem Np_of_mem_orbitP {x y : Op p} (h : y ∈ orbitP x) : Np y = Np x := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [Np_gm, hu, one_mul]

theorem orbitP_subset {x y : Op p} (h : y ∈ orbitP x) : orbitP y ⊆ orbitP x := by
  obtain ⟨u, hu, rfl⟩ := h
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨gm v u, by rw [Np_gm, hu, hv, one_mul], (gm_assoc v u x).symm⟩

theorem mem_orbitP_symm {x y : Op p} (h : y ∈ orbitP x) : x ∈ orbitP y := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨conjP u, by rw [Np_conjP, hu], ?_⟩
  rw [← gm_assoc, conj_gm_self, hu, one_gm]

theorem orbitP_eq_of_mem {x y : Op p} (h : y ∈ orbitP x) : orbitP y = orbitP x :=
  Set.Subset.antisymm (orbitP_subset h) (orbitP_subset (mem_orbitP_symm h))

/-- Two points of `N⁻¹(t)`, `t ≠ 0`, that are congruent modulo `t` are in the same orbit. -/
theorem mem_orbitP_of_congr {y y' : Op p} (hN : Np y' = Np y) (ht : Np y ≠ 0) (δ : Op p)
    (h : y' = (y.1 + Np y * δ.1, y.2 + Np y * δ.2)) : y' ∈ orbitP y := by
  let u : Op p := (1 + (gm δ (conjP y)).1, (gm δ (conjP y)).2)
  have hu : gm u y = y' := by
    rw [h]
    refine Prod.ext ?_ ?_ <;> simp only [u, gm, conjP, Np] <;> ring
  refine ⟨u, ?_, hu.symm⟩
  have h1 : Np u * Np y = 1 * Np y := by rw [← Np_gm, hu, hN, one_mul]
  exact mul_right_cancel₀ ht h1

theorem exists_congr_of_redP {t : ℤ_[p]} (ht : t ≠ 0) {y y' : Op p}
    (h : redP t.valuation y' = redP t.valuation y) :
    ∃ δ : Op p, y' = (y.1 + t * δ.1, y.2 + t * δ.2) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [redP] at h1 h2
  have aux : ∀ a a' : ℤ_[p], PadicInt.toZModPow t.valuation a' = PadicInt.toZModPow t.valuation a →
      ∃ c, a' = a + t * c := by
    intro a a' ha
    have hd : (p : ℤ_[p]) ^ t.valuation ∣ a' - a := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, ha,
        sub_self]
    have ht' : t ∣ a' - a := by
      have hs := PadicInt.unitCoeff_spec ht
      rw [hs, (Units.isUnit _).mul_left_dvd]
      exact hd
    obtain ⟨c, hc⟩ := ht'
    exact ⟨c, by rw [← hc]; ring⟩
  obtain ⟨c1, hc1⟩ := aux _ _ h1
  obtain ⟨c2, hc2⟩ := aux _ _ h2
  exact ⟨(c1, c2), Prod.ext hc1 hc2⟩

/-- For `t ≠ 0` the set of orbits of `𝒪_p¹` in `N⁻¹(t)` is finite. -/
theorem orbitsP_finite {t : ℤ_[p]} (ht : t ≠ 0) : (orbitsP t).Finite := by
  refine Set.Finite.of_injOn (f := fun o : Set (Op p) => redP t.valuation '' o)
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ heq
  have hmem : redP t.valuation x ∈ redP t.valuation '' orbitP x' := by
    rw [← show redP t.valuation '' orbitP x = redP t.valuation '' orbitP x' from heq]
    exact ⟨x, mem_orbitP_self x, rfl⟩
  obtain ⟨y', hy', hred⟩ := hmem
  have hNy' : Np y' = t := (Np_of_mem_orbitP hy').trans hx'
  obtain ⟨δ, hδ⟩ := exists_congr_of_redP ht hred
  have : y' ∈ orbitP x :=
    mem_orbitP_of_congr (hNy'.trans hx.symm) (hx ▸ ht) δ (by rw [hx]; exact hδ)
  rw [← orbitP_eq_of_mem this, orbitP_eq_of_mem hy']

/-- The formula for `σ_{p,t}` when `t ∈ N(𝒪_p) ∖ {0}` (the fallback of `toProb` is not used). -/
theorem sigmaP_apply {t : ℤ_[p]} (ht : t ≠ 0) (hr : t ∈ Set.range (Np (p := p)))
    (S : Set (Op p)) :
    sigmaP p t S = ((orbitsP_finite ht).toFinset.card : ℝ≥0∞)⁻¹ *
      ∑ o ∈ (orbitsP_finite ht).toFinset, orbitMeasure o S := by
  have hne : (orbitsP_finite ht).toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hr
    exact ⟨orbitP x, (Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩⟩
  have hprob : ∀ o ∈ (orbitsP_finite ht).toFinset, orbitMeasure o Set.univ = 1 := by
    intro o ho
    obtain ⟨x, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
    rw [orbitMeasure_orbitP]
    exact (isInvProb_orbitHaar x).1.measure_univ
  have hform : ∀ S : Set (Op p),
      (((orbitsP t).ncard : ℝ≥0∞)⁻¹ • ∑ᶠ o ∈ orbitsP t, orbitMeasure o) S
        = ((orbitsP_finite ht).toFinset.card : ℝ≥0∞)⁻¹ *
          ∑ o ∈ (orbitsP_finite ht).toFinset, orbitMeasure o S := by
    intro S
    rw [finsum_mem_eq_finite_toFinset_sum _ (orbitsP_finite ht),
      Set.ncard_eq_toFinset_card _ (orbitsP_finite ht), smul_apply, measure_finset_sum_apply,
      smul_eq_mul]
  have hP : IsProbabilityMeasure (((orbitsP t).ncard : ℝ≥0∞)⁻¹ • ∑ᶠ o ∈ orbitsP t, orbitMeasure o) := by
    refine ⟨?_⟩
    rw [hform, Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
    exact_mod_cast hne.card_pos.ne'
  unfold sigmaP toProb
  rw [ite_eq_left hP, hform]

/-- `σ_{p,t}` is carried by `N⁻¹(t)`. -/
theorem sigmaP_compl_fibre {t : ℤ_[p]} (ht : t ≠ 0) (hr : t ∈ Set.range (Np (p := p))) :
    sigmaP p t {y | Np y = t}ᶜ = 0 := by
  rw [sigmaP_apply ht hr, Finset.sum_eq_zero, mul_zero]
  intro o ho
  obtain ⟨x, hx, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
  rw [orbitMeasure_orbitP]
  refine measure_mono_null ?_ (isInvProb_orbitHaar x).2.1
  intro y hy hyo
  exact hy ((Np_of_mem_orbitP hyo).trans hx)

/-- `σ_{p,t}` gives positive mass to every open set that meets `N⁻¹(t)`. -/
theorem sigmaP_pos {y : Op p} (ht : Np y ≠ 0) {U : Set (Op p)} (hU : IsOpen U) (hy : y ∈ U) :
    0 < sigmaP p (Np y) U := by
  rw [sigmaP_apply ht ⟨y, rfl⟩]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_
  have hmem : orbitP y ∈ (orbitsP_finite ht).toFinset :=
    (Set.Finite.mem_toFinset _).2 ⟨y, rfl, rfl⟩
  have hpos : 0 < orbitMeasure (orbitP y) U := by
    rw [orbitMeasure_orbitP]
    exact orbitHaar_pos y hU (mem_orbitP_self y) hy
  exact (lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun o => orbitMeasure o U)
    (fun _ _ => bot_le) hmem)).ne'

end LocalSupport

/-! ## Lemma `ds:lem:fibreprops` (a) -/

theorem normSq_e (s : ℝ) : Complex.normSq (e s) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have : e s = Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    unfold e; push_cast; rfl
  rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem N_circle {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : N ((Real.sqrt t : ℂ) * e s) = t := by
  unfold N
  rw [map_mul, normSq_e, mul_one, Complex.normSq_ofReal, Real.mul_self_sqrt ht]

theorem continuous_circle (t : ℝ) : Continuous fun s : ℝ => (Real.sqrt t : ℂ) * e s :=
  continuous_const.mul continuous_e

/-- `σ_{∞,t}` is carried by the circle `|w|² = t`. -/
theorem sigmaInf_compl {t : ℝ} (ht : 0 ≤ t) : sigmaInf t {w | N w ≠ t} = 0 := by
  have hN : Continuous N := by unfold N; exact Complex.continuous_normSq
  have hmeas : MeasurableSet {w : ℂ | N w ≠ t} :=
    (isOpen_ne_fun hN continuous_const).measurableSet
  unfold sigmaInf
  rw [Measure.map_apply (continuous_circle t).measurable hmeas]
  have : (fun s : ℝ => (Real.sqrt t : ℂ) * e s) ⁻¹' {w | N w ≠ t} = ∅ := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact N_circle ht s
  rw [this, measure_empty]

theorem exists_circle_eq (w : ℂ) : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (Real.sqrt (N w) : ℂ) * e s = w := by
  have hnorm : Real.sqrt (N w) = ‖w‖ := by
    unfold N
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  set s0 : ℝ := Complex.arg w / (2 * Real.pi) with hs0
  refine ⟨Int.fract s0, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have he : e (Int.fract s0) = Complex.exp (Complex.arg w * Complex.I) := by
    unfold e
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊s0⌋, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [← Int.self_sub_floor, hs0]
    push_cast
    field_simp
    ring
  rw [hnorm, he, Complex.norm_mul_exp_arg_mul_I]

/-- `σ_{∞,t}` gives positive mass to every open set that meets the circle `|w|² = t`. -/
theorem sigmaInf_pos (w : ℂ) {U : Set ℂ} (hU : IsOpen U) (hw : w ∈ U) : 0 < sigmaInf (N w) U := by
  obtain ⟨s1, h0, h1, hs⟩ := exists_circle_eq w
  unfold sigmaInf
  rw [Measure.map_apply (continuous_circle _).measurable hU.measurableSet,
    Measure.restrict_apply (hU.preimage (continuous_circle _)).measurableSet]
  have hA : IsOpen ((fun s : ℝ => (Real.sqrt (N w) : ℂ) * e s) ⁻¹' U) :=
    hU.preimage (continuous_circle _)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hA s1 (by rw [Set.mem_preimage, hs]; exact hw)
  have hsub : Set.Ioo s1 (min (s1 + δ) 1)
      ⊆ (fun s : ℝ => (Real.sqrt (N w) : ℂ) * e s) ⁻¹' U ∩ Set.Ioc 0 1 := by
    rintro s ⟨hs1, hs2⟩
    refine ⟨hball ?_, by linarith, (hs2.trans_le (min_le_right _ _)).le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := hs2.trans_le (min_le_left _ _)
    constructor <;> linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos, lt_min_iff]
  exact ⟨by linarith, h1⟩

/-- **Lemma `ds:lem:fibreprops`(a).** -/
theorem fibrePropsA_proof : FibrePropsA := by
  rintro ⟨t, ν⟩ ⟨ht, hν⟩
  have ht : 0 ≤ t := ht
  have hν : ∀ p : Nat.Primes, ν p ∈ Set.range (Np (p := p)) ∧ ν p ≠ 0 := hν
  constructor
  · have hsub : (normHat ⁻¹' {(t, ν)})ᶜ ⊆ ({w : ℂ | N w ≠ t} ×ˢ (Set.univ : Set Ohat)) ∪
        ⋃ p : Nat.Primes, (Set.univ : Set ℂ) ×ˢ {y : Ohat | Np (y p) ≠ ν p} := by
      intro d hd
      by_contra hcon
      simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
        Set.mem_iUnion, not_or, not_not, not_exists] at hcon
      refine hd ?_
      show normHat d = (t, ν)
      exact Prod.ext hcon.1 (funext hcon.2)
    refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun p => ?_))
    · unfold sigma
      rw [Measure.prod_prod, sigmaInf_compl ht, zero_mul]
    · unfold sigma
      rw [Measure.prod_prod]
      have hNp : Continuous (Np (p := (p : ℕ))) := continuous_Np
      have hmeas : MeasurableSet {a : Op (p : ℕ) | Np a ≠ ν p} :=
        (isOpen_ne_fun hNp continuous_const).measurableSet
      have : sigmaFin ν {y : Ohat | Np (y p) ≠ ν p} = 0 := by
        have h1 : {y : Ohat | Np (y p) ≠ ν p} = (fun y : Ohat => y p) ⁻¹' {a | Np a ≠ ν p} := rfl
        rw [h1, ← Measure.map_apply (measurable_pi_apply p) hmeas]
        unfold sigmaFin
        rw [Measure.infinitePi_map_eval]
        exact sigmaP_compl_fibre (hν p).2 (hν p).1
      rw [this, mul_zero]
  · rintro ⟨w, y⟩ hd U hU hdU
    have hw : N w = t := congrArg Prod.fst hd
    have hy : ∀ p : Nat.Primes, Np (y p) = ν p := fun p => congrFun (congrArg Prod.snd hd) p
    obtain ⟨U1, U2, hU1, hU2, hw1, hy2, hsub⟩ := isOpen_prod_iff.1 hU w y hdU
    obtain ⟨I, V, hV, hpi⟩ := isOpen_pi_iff.1 hU2 y hy2
    refine lt_of_lt_of_le ?_ (measure_mono ((Set.prod_mono (Set.Subset.refl U1) hpi).trans hsub))
    unfold sigma
    rw [Measure.prod_prod]
    refine ENNReal.mul_pos ?_ ?_
    · show sigmaInf t U1 ≠ 0
      rw [← hw]; exact (sigmaInf_pos w hU1 hw1).ne'
    · unfold sigmaFin
      rw [Measure.infinitePi_pi _ (fun i hi => (hV i hi).1.measurableSet), Finset.prod_ne_zero_iff]
      intro i hi
      have h0 : Np (y i) ≠ 0 := by rw [hy i]; exact (hν i).2
      have := sigmaP_pos h0 (hV i hi).1 (hV i hi).2
      rw [hy i] at this
      exact this.ne'

/-! ## Proposition `ds:prop:N`: reduction to three statements

The proof of Proposition N in the paper has four ingredients: (1) the uniform continuity of
`F ⋆ F̃` (stated before the proposition), (2) the density points of `A = {F ≥ τ}` (Lebesgue
differentiation for the family `U_k(x)`), (3) Theorem `ds:thm:NKinf` transported to compact
subsets of `G`, and (4) Lemma `ds:lem:fibreprops`(a). Here (1), (2), (3) are stated as
propositions and Proposition N is deduced from them and from (4), which is proved above. -/

/-- The function `F ⋆ F̃` is continuous (the paper: uniformly continuous, for `F ∈ L²(G)`). -/
def StarConvContinuous : Prop :=
  ∀ F : G → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → mG {x | 0 < F x} < ⊤ →
    Continuous (starConv F)

/-- Density points (proof of Proposition N, first step): a measurable set `A` of finite measure
contains a measurable set `A'` of full measure in `A` such that `m(A ∩ (A + d)) > 0` for all
`d ∈ A' - A'`. -/
def DensityPoints : Prop :=
  ∀ A : Set G, MeasurableSet A → mG A < ⊤ → ∃ A' : Set G, A' ⊆ A ∧ MeasurableSet A' ∧
    mG (A \ A') = 0 ∧ ∀ x ∈ A', ∀ x' ∈ A', 0 < mG (A ∩ (fun u : G => u - (x - x')) ⁻¹' A)

/-- The norm Kneser inequality for compact subsets of `G` (proof of Proposition N, second step;
from Theorem `ds:thm:NKinf`): `(Leb × ν)(𝐍(K - K)) ≥ (4/π) m(K)`. -/
def NormKneserCompact : Prop :=
  ∀ K : Set G, IsCompact K →
    ENNReal.ofReal (4 / Real.pi) * mG K ≤ typeMeasure (normHat '' Set.image2 (· - ·) K K)

section PropN

variable {F : G → ℝ}

theorem starConv_integrand_le (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (d u : G) :
    F u * F (u - d) ≤ Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ)) u := by
  by_cases hu : 0 < F u
  · have : F u * F (u - d) ≤ 1 * 1 :=
      mul_le_mul (h01 u).2 (h01 _).2 (h01 _).1 zero_le_one
    simpa [Set.indicator, hu] using this
  · have : F u = 0 := le_antisymm (not_lt.1 hu) (h01 u).1
    simp [Set.indicator, this]

theorem starConv_integrable (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG {x | 0 < F x} < ⊤) (d : G) : Integrable (fun u => F u * F (u - d)) mG := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hind : Integrable (Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ))) mG :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  refine Integrable.mono' hind
    (hF.mul (hF.comp (measurable_sub_const d))).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h01 u).1 (h01 _).1)]
  exact starConv_integrand_le h01 d u

theorem starConv_nonneg (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (d : G) : 0 ≤ starConv F d :=
  integral_nonneg fun u => mul_nonneg (h01 u).1 (h01 _).1

theorem starConv_le (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG {x | 0 < F x} < ⊤) (d : G) : starConv F d ≤ mG.real {x | 0 < F x} := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hind : Integrable (Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ))) mG :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  have := integral_mono (starConv_integrable hF h01 hfin d) hind
    (fun u => starConv_integrand_le h01 d u)
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at this
  exact this

theorem starConv_pos (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG {x | 0 < F x} < ⊤) {τ : ℝ} (hτ : 0 < τ) (d : G)
    (h : 0 < mG ({x | τ ≤ F x} ∩ (fun u : G => u - d) ⁻¹' {x | τ ≤ F x})) :
    0 < starConv F d := by
  unfold starConv
  rw [integral_pos_iff_support_of_nonneg (fun u => mul_nonneg (h01 u).1 (h01 _).1)
    (starConv_integrable hF h01 hfin d)]
  refine lt_of_lt_of_le h (measure_mono ?_)
  rintro u ⟨hu1, hu2⟩
  have h1 : τ ≤ F u := hu1
  have h2 : τ ≤ F (u - d) := hu2
  exact (mul_pos (hτ.trans_le h1) (hτ.trans_le h2)).ne'

end PropN

instance (t : ℝ) : IsProbabilityMeasure (sigmaInf t) := by
  unfold sigmaInf
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (continuous_circle t).measurable.aemeasurable).2 this

/-- `Ψ_H(t, ν) = ∫ H dσ_{t,ν}` for bounded continuous `H`. -/
theorem Psi_eq_integral {H : G → ℝ} (hc : Continuous H) {C : ℝ} (hC : ∀ x, |H x| ≤ C)
    (x : ℝ × Zhat) : Psi H x = ∫ z, H z ∂(sigma x) := by
  have hint : Integrable H (sigma x) := by
    unfold sigma
    refine Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using hC z)
  unfold sigma at hint ⊢
  rw [integral_prod _ hint]
  unfold Psi sigmaInf
  rw [integral_map (continuous_circle x.1).measurable.aemeasurable
    (continuous_inner hc hC _).aestronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one]

/-- If `H ≥ 0` is bounded continuous and positive at a point of the fibre of `x`, then
`Ψ_H(x) > 0` (by Lemma `ds:lem:fibreprops`(a)). -/
theorem Psi_pos {H : G → ℝ} (hc : Continuous H) {C : ℝ} (hC : ∀ x, |H x| ≤ C) (h0 : ∀ z, 0 ≤ H z)
    {x : ℝ × Zhat} (hx : x ∈ typeDomain) (d : G) (hd : normHat d = x) (hpos : 0 < H d) :
    0 < Psi H x := by
  have hint : Integrable H (sigma x) := by
    unfold sigma
    refine Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using hC z)
  rw [Psi_eq_integral hc hC, integral_pos_iff_support_of_nonneg h0 hint]
  exact (fibrePropsA_proof x hx).2 d hd _ hc.isOpen_support hpos.ne'

theorem typeMeasure_zero_component : typeMeasure {x : ℝ × Zhat | ∃ p : Nat.Primes, x.2 p = 0} = 0 := by
  have : {x : ℝ × Zhat | ∃ p : Nat.Primes, x.2 p = 0}
      ⊆ ⋃ p : Nat.Primes, (Set.univ : Set ℝ) ×ˢ ((fun ν : Zhat => ν p) ⁻¹' {0}) := by
    rintro x ⟨p, hp⟩
    exact Set.mem_iUnion.2 ⟨p, Set.mem_univ _, hp⟩
  refine measure_mono_null this (measure_iUnion_null fun p => ?_)
  unfold typeMeasure
  rw [Measure.prod_prod]
  have : nuHat ((fun ν : Zhat => ν p) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton _)]
    unfold nuHat
    rw [Measure.infinitePi_map_eval]
    exact measure_mono_null (show ({0} : Set ℤ_[(p : ℕ)]) ⊆ (normSetP (p : ℕ))ᶜ from
      fun t ht h => h.2 ht) nuP_compl_normSetP
  rw [this, mul_zero]

/-- **Proposition `ds:prop:N`**, from the continuity of `F ⋆ F̃`, the density points and the
norm Kneser inequality for compact subsets of `G`. -/
theorem propositionN_of (h1 : StarConvContinuous) (h2 : DensityPoints) (h3 : NormKneserCompact) :
    PropositionN := by
  intro F hF h01 hfin
  refine ⟨?_, propositionN_snd F hF h01 hfin⟩
  have hc : Continuous (starConv F) := h1 F hF h01 hfin
  have hC : ∀ x, |starConv F x| ≤ mG.real {x | 0 < F x} := fun x => by
    rw [abs_of_nonneg (starConv_nonneg h01 x)]; exact starConv_le hF h01 hfin x
  -- the inequality for the sets `{F ≥ τ}`
  have key : ∀ τ : ℝ, 0 < τ →
      ENNReal.ofReal (4 / Real.pi) * mG {x | τ ≤ F x} ≤ typeMeasure (PsiPos (starConv F) 0) := by
    intro τ hτ
    have hA : MeasurableSet {x | τ ≤ F x} := measurableSet_le measurable_const hF
    have hAfin : mG {x | τ ≤ F x} < ⊤ :=
      lt_of_le_of_lt (measure_mono fun x (hx : τ ≤ F x) => hτ.trans_le hx) hfin
    obtain ⟨A', hA'sub, hA'meas, hA'null, hA'pos⟩ := h2 _ hA hAfin
    have hAA' : mG {x | τ ≤ F x} = mG A' := by
      refine le_antisymm ?_ (measure_mono hA'sub)
      calc mG {x | τ ≤ F x} ≤ mG (A' ∪ ({x | τ ≤ F x} \ A')) :=
            measure_mono fun x hx => by
              by_cases hxa : x ∈ A'
              · exact Or.inl hxa
              · exact Or.inr ⟨hx, hxa⟩
        _ ≤ mG A' + mG ({x | τ ≤ F x} \ A') := measure_union_le _ _
        _ = mG A' := by rw [hA'null, add_zero]
    have hA'fin : mG A' ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA'sub) hAfin).ne
    rw [hAA', hA'meas.measure_eq_iSup_isCompact_of_ne_top hA'fin]
    simp only [ENNReal.mul_iSup]
    refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
    refine (h3 K hK).trans ?_
    have hsub : normHat '' Set.image2 (· - ·) K K
        ⊆ PsiPos (starConv F) 0 ∪ {x : ℝ × Zhat | ∃ p : Nat.Primes, x.2 p = 0} := by
      rintro _ ⟨_, ⟨x, hx, x', hx', rfl⟩, rfl⟩
      by_cases hz : ∃ p : Nat.Primes, (normHat (x - x')).2 p = 0
      · exact Or.inr hz
      · push Not at hz
        have hdom : normHat (x - x') ∈ typeDomain :=
          ⟨Complex.normSq_nonneg _, fun p => ⟨⟨_, rfl⟩, hz p⟩⟩
        refine Or.inl ⟨hdom, ?_⟩
        refine Psi_pos hc hC (starConv_nonneg h01) hdom (x - x') rfl ?_
        exact starConv_pos hF h01 hfin hτ _ (hA'pos x (hKA hx) x' (hKA hx'))
    calc typeMeasure (normHat '' Set.image2 (· - ·) K K)
        ≤ typeMeasure (PsiPos (starConv F) 0 ∪ {x : ℝ × Zhat | ∃ p : Nat.Primes, x.2 p = 0}) :=
          measure_mono hsub
      _ ≤ typeMeasure (PsiPos (starConv F) 0)
            + typeMeasure {x : ℝ × Zhat | ∃ p : Nat.Primes, x.2 p = 0} := measure_union_le _ _
      _ = typeMeasure (PsiPos (starConv F) 0) := by rw [typeMeasure_zero_component, add_zero]
  -- `{F > 0}` is the increasing union of the sets `{F ≥ 1/(n+1)}`
  have hU : {x | 0 < F x} = ⋃ n : ℕ, {x | (1 : ℝ) / (n + 1) ≤ F x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  have hmono : Monotone fun n : ℕ => {x | (1 : ℝ) / (n + 1) ≤ F x} := by
    intro n m hnm x hx
    refine le_trans ?_ (show (1 : ℝ) / (n + 1) ≤ F x from hx)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => key _ (by positivity)

/-! ## The function `F ⋆ F̃` is continuous -/

instance : mG.IsAddHaarMeasure := by unfold mG haarOhat; infer_instance
instance : mG.IsAddRightInvariant := by unfold mG haarOhat; infer_instance
instance : mG.WeaklyRegular := by unfold mG; infer_instance
instance : SFinite mG := by unfold mG; infer_instance

theorem integrable_of_01 {F : G → ℝ} (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG {x | 0 < F x} < ⊤) : Integrable F mG := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hind : Integrable (Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ))) mG :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  refine Integrable.mono' hind hF.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 u).1]
  by_cases hu : 0 < F u
  · simpa [Set.indicator, hu] using (h01 u).2
  · have : F u = 0 := le_antisymm (not_lt.1 hu) (h01 u).1
    simp [Set.indicator, this]

/-- `F ⋆ F̃` is continuous, for `F : G → [0,1]` measurable with `m({F > 0}) < ∞`. -/
theorem starConvContinuous_proof : StarConvContinuous := by
  intro F hF h01 hfin
  have hFi : Integrable F mG := integrable_of_01 hF h01 hfin
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨g, hg, hgi⟩ := hFi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hbound : ∀ d u : G, ‖F u * g (u - d)‖ ≤ ‖F u‖ * ‖g‖ := fun d u => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  have hmeas : ∀ d : G, AEStronglyMeasurable (fun u => F u * g (u - d)) mG := fun d =>
    (hF.mul (g.continuous.measurable.comp (measurable_sub_const d))).aestronglyMeasurable
  refine ⟨fun d => ∫ u, F u * g (u - d) ∂mG, ?_, fun d => hεU ?_⟩
  · refine continuous_of_dominated (bound := fun u => ‖F u‖ * ‖g‖) hmeas
      (fun d => ae_of_all _ (hbound d)) (hFi.norm.mul_const _) (ae_of_all _ fun u => ?_)
    exact continuous_const.mul (g.continuous.comp (continuous_const.sub continuous_id))
  · have hi1 := starConv_integrable hF h01 hfin d
    have hi2 : Integrable (fun u => F u * g (u - d)) mG :=
      Integrable.mono' (hFi.norm.mul_const ‖g‖) (hmeas d) (ae_of_all _ (hbound d))
    have hi3 : Integrable (fun u => ‖F (u - d) - g (u - d)‖) mG :=
      (hFi.sub hgi).norm.comp_sub_right d
    rw [Real.dist_eq]
    unfold starConv
    rw [← integral_sub hi1 hi2]
    calc |∫ u, (F u * F (u - d) - F u * g (u - d)) ∂mG|
        ≤ ∫ u, ‖F (u - d) - g (u - d)‖ ∂mG := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hi3 (ae_of_all _ fun u => ?_)
          rw [← mul_sub, norm_mul]
          have h1 : ‖F u‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (h01 u).1]; exact (h01 u).2
          calc ‖F u‖ * ‖F (u - d) - g (u - d)‖ ≤ 1 * ‖F (u - d) - g (u - d)‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = ‖F (u - d) - g (u - d)‖ := one_mul _
      _ = ∫ u, ‖F u - g u‖ ∂mG := integral_sub_right_eq_self (fun u => ‖F u - g u‖) d
      _ ≤ ε / 2 := hg
      _ < ε := half_lt_self hε

/-! ## Density points

Instead of the Lebesgue differentiation theorem for the family `U_k(x)` (the paper's argument),
we use the continuity of `d ↦ m(A ∩ (A + d))` (`starConvContinuous_proof`), Tonelli, Markov and
Borel–Cantelli: for a neighbourhood `U` of `0` on which `m(A ∖ (A - v)) ≤ δ`, the set of `x ∈ A`
with `m({v ∈ U : x + v ∉ A}) ≥ m(U)/2` has measure at most `2δ`. -/

/-- `m(A ∖ (A - v))` is small for `v` close to `0`. -/
theorem exists_nhds_diff_small {A : Set G} (hA : MeasurableSet A) (hAfin : mG A < ⊤) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ mG U ≠ ⊤ ∧
      ∀ v ∈ U, mG (A \ {x | x + v ∈ A}) ≤ ENNReal.ofReal δ := by
  set F : G → ℝ := A.indicator fun _ => (1 : ℝ) with hFdef
  have hF : Measurable F := measurable_const.indicator hA
  have h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hFdef, hx]
  have hpos : {x | 0 < F x} = A := by
    ext x; by_cases hx : x ∈ A <;> simp [hFdef, Set.indicator, hx]
  have hfin : mG {x | 0 < F x} < ⊤ := by rw [hpos]; exact hAfin
  have hc : Continuous (starConv F) := starConvContinuous_proof F hF h01 hfin
  -- the value of `starConv F` at `-v`
  have hval : ∀ v : G, starConv F (-v) = mG.real (A ∩ {x | x + v ∈ A}) := by
    intro v
    have hT : MeasurableSet {x : G | x + v ∈ A} := (measurable_add_const v) hA
    unfold starConv
    have : (fun u : G => F u * F (u - -v))
        = (A ∩ {x | x + v ∈ A}).indicator fun _ => (1 : ℝ) := by
      funext u
      rw [sub_neg_eq_add]
      by_cases h1 : u ∈ A <;> by_cases h2 : u + v ∈ A <;>
        simp [hFdef, Set.indicator, h1, h2]
    rw [this, integral_indicator (hA.inter hT), setIntegral_const, smul_eq_mul, mul_one]
  have hval0 : starConv F 0 = mG.real A := by
    have := hval 0
    simpa using this
  -- continuity at `0`
  have hc0 : ContinuousAt (fun v : G => starConv F (-v)) 0 :=
    (hc.comp continuous_neg).continuousAt
  have hev : ∀ᶠ v in 𝓝 (0 : G), dist (starConv F (-v)) (starConv F (-0)) < δ :=
    Metric.tendsto_nhds.1 hc0 δ hδ
  obtain ⟨K0, hK0, hK0n⟩ := exists_compact_mem_nhds (0 : G)
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 (Filter.inter_mem hev hK0n)
  refine ⟨U, hUo, hU0, (lt_of_le_of_lt (measure_mono fun v hv => (hUsub hv).2)
    hK0.measure_lt_top).ne, fun v hv => ?_⟩
  have hd : dist (starConv F (-v)) (starConv F (-0)) < δ := (hUsub hv).1
  rw [neg_zero, hval0, hval, Real.dist_eq] at hd
  have hT : MeasurableSet {x : G | x + v ∈ A} := (measurable_add_const v) hA
  have hsplit : mG (A ∩ {x | x + v ∈ A}) + mG (A \ {x | x + v ∈ A}) = mG A :=
    measure_inter_add_sdiff A hT
  have hfin1 : mG (A ∩ {x | x + v ∈ A}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hAfin).ne
  have hfin2 : mG (A \ {x | x + v ∈ A}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hAfin).ne
  have hreal : mG.real (A ∩ {x | x + v ∈ A}) + mG.real (A \ {x | x + v ∈ A}) = mG.real A := by
    unfold Measure.real
    rw [← ENNReal.toReal_add hfin1 hfin2, hsplit]
  have hle : mG.real (A \ {x | x + v ∈ A}) ≤ δ := by
    have := (abs_lt.1 hd).1
    linarith
  calc mG (A \ {x | x + v ∈ A}) = ENNReal.ofReal (mG.real (A \ {x | x + v ∈ A})) :=
        (ENNReal.ofReal_toReal hfin2).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hle

/-- The measure of the set of points of `A` that are bad for `U`. -/
theorem measure_bad_le {A U : Set G} (hA : MeasurableSet A) (hU : MeasurableSet U)
    (hU0 : mG U ≠ 0) (hUtop : mG U ≠ ⊤) {δ : ℝ≥0∞}
    (hδ : ∀ v ∈ U, mG (A \ {x | x + v ∈ A}) ≤ δ) :
    MeasurableSet {x : G | x ∈ A ∧ mG U / 2 ≤ mG (U ∩ {v | x + v ∉ A})} ∧
      mG {x : G | x ∈ A ∧ mG U / 2 ≤ mG (U ∩ {v | x + v ∉ A})} ≤ 2 * δ := by
  let Φ : G × G → ℝ≥0∞ := fun z =>
    A.indicator 1 z.1 * (U.indicator 1 z.2 * Aᶜ.indicator 1 (z.1 + z.2))
  have hΦ : Measurable Φ :=
    ((measurable_one.indicator hA).comp measurable_fst).mul
      (((measurable_one.indicator hU).comp measurable_snd).mul
        ((measurable_one.indicator hA.compl).comp (measurable_fst.add measurable_snd)))
  have hg : Measurable fun x : G => ∫⁻ v, Φ (x, v) ∂mG := hΦ.lintegral_prod_right'
  -- the inner integral in `v`
  have hin1 : ∀ x : G, ∫⁻ v, Φ (x, v) ∂mG
      = A.indicator (fun x => mG (U ∩ {v | x + v ∉ A})) x := by
    intro x
    have hT : MeasurableSet {v : G | x + v ∉ A} := (measurable_const_add x) hA.compl
    by_cases hx : x ∈ A
    · have : (fun v : G => Φ (x, v)) = (U ∩ {v | x + v ∉ A}).indicator 1 := by
        funext v
        by_cases h1 : v ∈ U <;> by_cases h2 : x + v ∈ A <;> simp [Φ, Set.indicator, hx, h1, h2]
      rw [this, lintegral_indicator_one (hU.inter hT)]
      simp [Set.indicator, hx]
    · simp [Φ, Set.indicator, hx]
  -- the inner integral in `x`
  have hin2 : ∀ v : G, ∫⁻ x, Φ (x, v) ∂mG ≤ U.indicator (fun _ => δ) v := by
    intro v
    have hT : MeasurableSet {x : G | x + v ∈ A} := (measurable_add_const v) hA
    by_cases hv : v ∈ U
    · have : (fun x : G => Φ (x, v)) = (A \ {x | x + v ∈ A}).indicator 1 := by
        funext x
        by_cases h1 : x ∈ A <;> by_cases h2 : x + v ∈ A <;> simp [Φ, Set.indicator, hv, h1, h2]
      rw [this, lintegral_indicator_one (hA.diff hT)]
      simpa [Set.indicator, hv] using hδ v hv
    · simp [Φ, Set.indicator, hv]
  have htot : ∫⁻ x, ∫⁻ v, Φ (x, v) ∂mG ∂mG ≤ δ * mG U := by
    rw [lintegral_lintegral_swap (f := fun x v => Φ (x, v)) hΦ.aemeasurable]
    calc ∫⁻ v, ∫⁻ x, Φ (x, v) ∂mG ∂mG ≤ ∫⁻ v, U.indicator (fun _ => δ) v ∂mG :=
          lintegral_mono hin2
      _ = δ * mG U := by rw [lintegral_indicator hU, setLIntegral_const]
  have hc0 : mG U / 2 ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, hU0]
  have hset : {x : G | x ∈ A ∧ mG U / 2 ≤ mG (U ∩ {v | x + v ∉ A})}
      = {x : G | mG U / 2 ≤ ∫⁻ v, Φ (x, v) ∂mG} := by
    ext x
    simp only [Set.mem_ofPred_eq, hin1]
    by_cases hx : x ∈ A
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hc0]
  rw [hset]
  refine ⟨measurableSet_le measurable_const hg, ?_⟩
  have hmarkov := mul_meas_ge_le_lintegral (μ := mG) hg (mG U / 2)
  have h1 : mG U / 2 * mG {x : G | mG U / 2 ≤ ∫⁻ v, Φ (x, v) ∂mG} ≤ δ * mG U :=
    hmarkov.trans htot
  have h2 : mG U * mG {x : G | mG U / 2 ≤ ∫⁻ v, Φ (x, v) ∂mG} ≤ mG U * (2 * δ) := by
    calc mG U * mG {x : G | mG U / 2 ≤ ∫⁻ v, Φ (x, v) ∂mG}
        = 2 * (mG U / 2 * mG {x : G | mG U / 2 ≤ ∫⁻ v, Φ (x, v) ∂mG}) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * (δ * mG U) := mul_le_mul_right h1 2
      _ = mG U * (2 * δ) := by ring
  exact (ENNReal.mul_le_mul_iff_right hU0 hUtop).1 h2

/-- **Density points** (first step of the proof of Proposition N). -/
theorem densityPoints_proof : DensityPoints := by
  intro A hA hAfin
  have hex : ∀ k : ℕ, ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ mG U ≠ ⊤ ∧
      ∀ v ∈ U, mG (A \ {x | x + v ∈ A}) ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := fun k =>
    exists_nhds_diff_small hA hAfin (by positivity)
  choose U hUo hU0 hUtop hUδ using hex
  have hUpos : ∀ k, mG (U k) ≠ 0 := fun k => ((hUo k).measure_pos mG ⟨0, hU0 k⟩).ne'
  let B : ℕ → Set G := fun k => {x : G | x ∈ A ∧ mG (U k) / 2 ≤ mG (U k ∩ {v | x + v ∉ A})}
  have hB : ∀ k, MeasurableSet (B k) ∧ mG (B k) ≤ 2 * ENNReal.ofReal (((1 : ℝ) / 2) ^ k) :=
    fun k => measure_bad_le hA (hUo k).measurableSet (hUpos k) (hUtop k) (hUδ k)
  have hsum : ∑' k, mG (B k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => (hB k).2)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      summable_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hnull : mG (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero hsum
  refine ⟨A \ limsup B atTop, Set.sdiff_subset,
    hA.diff (MeasurableSet.measurableSet_limsup fun k => (hB k).1), ?_, ?_⟩
  · refine measure_mono_null ?_ hnull
    rintro x ⟨hxA, hx⟩
    by_contra hxl
    exact hx ⟨hxA, hxl⟩
  · rintro x ⟨hxA, hx⟩ x' ⟨hx'A, hx'⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hx hx'
    obtain ⟨k, hk, hk'⟩ := (hx.and hx').exists
    have hlt : mG (U k ∩ {v | x + v ∉ A}) < mG (U k) / 2 := by
      by_contra h; exact hk ⟨hxA, not_lt.1 h⟩
    have hlt' : mG (U k ∩ {v | x' + v ∉ A}) < mG (U k) / 2 := by
      by_contra h; exact hk' ⟨hx'A, not_lt.1 h⟩
    have hgood : 0 < mG {v : G | x + v ∈ A ∧ x' + v ∈ A} := by
      by_contra h0
      have h0' : mG {v : G | x + v ∈ A ∧ x' + v ∈ A} = 0 := le_antisymm (not_lt.1 h0) bot_le
      have hcov : U k ⊆ {v : G | x + v ∈ A ∧ x' + v ∈ A}
          ∪ (U k ∩ {v | x + v ∉ A}) ∪ (U k ∩ {v | x' + v ∉ A}) := by
        intro v hv
        by_cases h1 : x + v ∈ A
        · by_cases h2 : x' + v ∈ A
          · exact Or.inl (Or.inl ⟨h1, h2⟩)
          · exact Or.inr ⟨hv, h2⟩
        · exact Or.inl (Or.inr ⟨hv, h1⟩)
      have : mG (U k) < mG (U k) :=
        calc mG (U k) ≤ mG ({v : G | x + v ∈ A ∧ x' + v ∈ A}
              ∪ (U k ∩ {v | x + v ∉ A}) ∪ (U k ∩ {v | x' + v ∉ A})) := measure_mono hcov
          _ ≤ mG {v : G | x + v ∈ A ∧ x' + v ∈ A} + mG (U k ∩ {v | x + v ∉ A})
              + mG (U k ∩ {v | x' + v ∉ A}) :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
          _ = mG (U k ∩ {v | x + v ∉ A}) + mG (U k ∩ {v | x' + v ∉ A}) := by
            rw [h0', zero_add]
          _ < mG (U k) / 2 + mG (U k) / 2 := ENNReal.add_lt_add hlt hlt'
          _ = mG (U k) := ENNReal.add_halves _
      exact lt_irrefl _ this
    have hsub : {v : G | x + v ∈ A ∧ x' + v ∈ A}
        ⊆ (fun v : G => x + v) ⁻¹' (A ∩ (fun u : G => u - (x - x')) ⁻¹' A) := by
      rintro v ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show x + v - (x - x') ∈ A
      have : x + v - (x - x') = x' + v := by abel
      rw [this]; exact h2
    calc 0 < mG {v : G | x + v ∈ A ∧ x' + v ∈ A} := hgood
      _ ≤ mG ((fun v : G => x + v) ⁻¹' (A ∩ (fun u : G => u - (x - x')) ⁻¹' A)) :=
        measure_mono hsub
      _ = mG (A ∩ (fun u : G => u - (x - x')) ⁻¹' A) := measure_preimage_add mG x _

/-- **Proposition `ds:prop:N`**, from the norm Kneser inequality for compact subsets of `G`. -/
theorem propositionN_of_normKneserCompact (h : NormKneserCompact) : PropositionN :=
  propositionN_of starConvContinuous_proof densityPoints_proof h

/-! ## Lemma `ds:lem:T`: reduction to the count of norms in a box

The proof of Lemma T in the paper has two steps: the asymptotic count of the norms
`t₁R² < n < t₂R²` in a residue class (from Theorem `ds:thm:LG`(c) and `ds:eq:Nbounds`), and the
inner approximation of `V` by boxes. The first is stated as `BoxCount`; the second is proved. -/

/-- The class `c + m Ẑ`. -/
def classZ (c m : ℕ) : Set Zhat :=
  {ν | ∀ p : Nat.Primes, ((m : ℕ) : ℤ_[(p : ℕ)]) ∣ ν p - ((c : ℕ) : ℤ_[(p : ℕ)])}

/-- The number of norms `n ≤ 4R²` whose type at scale `R` is in `S`. -/
def countT (R : ℝ) (S : Set (ℝ × Zhat)) : ℕ :=
  {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 4 * R ^ 2 ∧ type R n ∈ S}.ncard

/-- The types of the norms `n ≤ 4R²` have density `¼ (Leb × ν)(S)` in `S`. -/
def HasDensity (S : Set (ℝ × Zhat)) : Prop :=
  Tendsto (fun R : ℝ => (countT R S : ℝ) / normCount gaussLattice (4 * R ^ 2)) atTop
    (𝓝 (1 / 4 * (typeMeasure S).toReal))

/-- The display in the proof of Lemma `ds:lem:T`:
`#{t₁R² < n < t₂R² : n ∈ 𝒩, n ≡ c (m)} ∼ ν(c + mẐ) (t₂ - t₁)/4 · 𝒩(4R²)` for
`0 ≤ t₁ ≤ t₂ ≤ 4` (from Theorem `ds:thm:LG`(c) and `ds:eq:Nbounds`). -/
def BoxCount : Prop :=
  ∀ (m c : ℕ) (t₁ t₂ : ℝ), 1 ≤ m → 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 4 →
    HasDensity (Set.Ioo t₁ t₂ ×ˢ classZ c m)

section Classes

theorem natCast_dvd_prime_pow (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℕ) : ℤ_[p]) ∣ (p : ℤ_[p]) ^ m.factorization p := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.1 hm
  have h1 : ((m : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ m.factorization p
      * ((m / p ^ m.factorization p : ℕ) : ℤ_[p]) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hu : IsUnit (((m / p ^ m.factorization p : ℕ) : ℤ_[p])) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact Nat.coprime_ordCompl hp.out hm0
  rw [h1, hu.mul_right_dvd]

theorem isOpen_dvd_sub (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) (c : ℤ_[p]) :
    IsOpen {x : ℤ_[p] | ((m : ℕ) : ℤ_[p]) ∣ x - c} := by
  rw [isOpen_iff_forall_mem_open]
  intro x0 hx0
  refine ⟨_, ?_, isOpen_toZModPow_eq (m.factorization p) x0, rfl⟩
  intro x hx
  have hd : (p : ℤ_[p]) ^ m.factorization p ∣ x - x0 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      show PadicInt.toZModPow (m.factorization p) x = PadicInt.toZModPow (m.factorization p) x0
        from hx, sub_self]
  have : x - c = (x - x0) + (x0 - c) := by ring
  show ((m : ℕ) : ℤ_[p]) ∣ x - c
  rw [this]
  exact dvd_add ((natCast_dvd_prime_pow p hm).trans hd) hx0

theorem natCast_isUnit_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (h : ¬ p ∣ m) :
    IsUnit ((m : ℕ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 h

theorem classZ_eq (c : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    classZ c m = ⋂ p ∈ primesDvd m hm,
      {ν : Zhat | ((m : ℕ) : ℤ_[(p : ℕ)]) ∣ ν p - ((c : ℕ) : ℤ_[(p : ℕ)])} := by
  ext ν
  simp only [classZ, Set.mem_ofPred_eq, Set.mem_iInter, mem_primesDvd]
  constructor
  · exact fun h p _ => h p
  · intro h p
    by_cases hp : (p : ℕ) ∣ m
    · exact h p hp
    · exact (natCast_isUnit_of_not_dvd (p : ℕ) hp).dvd

theorem isOpen_classZ (c : ℕ) {m : ℕ} (hm : 1 ≤ m) : IsOpen (classZ c m) := by
  rw [classZ_eq c hm]
  refine isOpen_biInter_finset fun p _ => ?_
  exact (isOpen_dvd_sub (p : ℕ) hm ((c : ℕ) : ℤ_[(p : ℕ)])).preimage
    (f := fun ν : Zhat => ν p) (continuous_apply p)

/-- Two classes, one modulo a multiple of the modulus of the other, are nested or disjoint. -/
theorem classZ_subset_of_inter {c c' m m' : ℕ} (hmm : m ∣ m')
    (h : (classZ c m ∩ classZ c' m').Nonempty) : classZ c' m' ⊆ classZ c m := by
  obtain ⟨ν, h1, h2⟩ := h
  intro ν' hν' p
  have hd : ((m : ℕ) : ℤ_[(p : ℕ)]) ∣ ((m' : ℕ) : ℤ_[(p : ℕ)]) := by exact_mod_cast
    (Nat.cast_dvd_cast (α := ℤ_[(p : ℕ)]) hmm)
  have e : ν' p - ((c : ℕ) : ℤ_[(p : ℕ)])
      = (ν' p - ((c' : ℕ) : ℤ_[(p : ℕ)])) - (ν p - ((c' : ℕ) : ℤ_[(p : ℕ)]))
        + (ν p - ((c : ℕ) : ℤ_[(p : ℕ)])) := by ring
  rw [e]
  exact dvd_add (dvd_sub (hd.trans (hν' p)) (hd.trans (h2 p))) (h1 p)

end Classes

section Density

theorem countSet_finite (R : ℝ) (S : Set (ℝ × Zhat)) :
    {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 4 * R ^ 2 ∧ type R n ∈ S}.Finite := by
  refine (Set.finite_Iic ⌊4 * R ^ 2⌋₊).subset fun n hn => ?_
  exact Nat.le_floor hn.2.1

theorem countT_mono (R : ℝ) {S T : Set (ℝ × Zhat)} (h : S ⊆ T) : countT R S ≤ countT R T :=
  Set.ncard_le_ncard (fun _ hn => ⟨hn.1, hn.2.1, h hn.2.2⟩) (countSet_finite R T)

theorem countT_union_add_inter (R : ℝ) (S T : Set (ℝ × Zhat)) :
    countT R (S ∪ T) + countT R (S ∩ T) = countT R S + countT R T := by
  unfold countT
  rw [← Set.ncard_union_add_ncard_inter _ _ (countSet_finite R S) (countSet_finite R T)]
  congr 2
  · ext n; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  · ext n; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto

theorem hasDensity_empty : HasDensity ∅ := by
  unfold HasDensity
  have : ∀ R : ℝ, countT R ∅ = 0 := fun R => by simp [countT]
  simp only [this, Nat.cast_zero, zero_div, measure_empty, ENNReal.toReal_zero, mul_zero]
  exact tendsto_const_nhds

theorem HasDensity.union {S T : Set (ℝ × Zhat)} (hS : HasDensity S) (hT : HasDensity T)
    (hST : HasDensity (S ∩ T)) (hTm : MeasurableSet T) (hSf : typeMeasure S ≠ ⊤)
    (hTf : typeMeasure T ≠ ⊤) : HasDensity (S ∪ T) := by
  unfold HasDensity at *
  have hc : ∀ R : ℝ, (countT R (S ∪ T) : ℝ) / normCount gaussLattice (4 * R ^ 2)
      = (countT R S : ℝ) / normCount gaussLattice (4 * R ^ 2)
        + (countT R T : ℝ) / normCount gaussLattice (4 * R ^ 2)
        - (countT R (S ∩ T) : ℝ) / normCount gaussLattice (4 * R ^ 2) := by
    intro R
    have := countT_union_add_inter R S T
    have h' : (countT R (S ∪ T) : ℝ) = countT R S + countT R T - countT R (S ∩ T) := by
      have : ((countT R (S ∪ T) + countT R (S ∩ T) : ℕ) : ℝ) = ((countT R S + countT R T : ℕ) : ℝ) :=
        by rw [this]
      push_cast at this
      linarith
    rw [h']; ring
  have hm : (typeMeasure (S ∪ T)).toReal
      = (typeMeasure S).toReal + (typeMeasure T).toReal - (typeMeasure (S ∩ T)).toReal := by
    have h1 := measure_union_add_inter (μ := typeMeasure) S hTm
    have hf1 : typeMeasure (S ∩ T) ≠ ⊤ :=
      ne_top_of_le_ne_top hSf (measure_mono Set.inter_subset_left)
    have hf2 : typeMeasure (S ∪ T) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hSf, hTf⟩) ?_
      rw [← h1]; exact le_self_add
    have := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add hf2 hf1, ENNReal.toReal_add hSf hTf] at this
    linarith
  simp only [hc]
  have := (hS.add hT).sub hST
  convert this using 2
  rw [hm]; ring

end Density

section LemmaT

variable {M : ℕ} {S T : Set (ℝ × Zhat)}

/-- A box `(t₁, t₂) × (c + M^j Ẑ)` with `0 ≤ t₁ ≤ t₂ ≤ 4`, or the empty set. -/
def GoodBox (M : ℕ) (S : Set (ℝ × Zhat)) : Prop :=
  S = ∅ ∨ ∃ (t₁ t₂ : ℝ) (c j : ℕ), 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ 4 ∧
    S = Set.Ioo t₁ t₂ ×ˢ classZ c (M ^ j)

theorem GoodBox.inter (hS : GoodBox M S) (hT : GoodBox M T) : GoodBox M (S ∩ T) := by
  rcases hS with rfl | ⟨a, b, c, j, ha, hab, hb, rfl⟩
  · left; simp
  rcases hT with rfl | ⟨a', b', c', j', ha', hab', hb', rfl⟩
  · left; simp
  rw [Set.prod_inter_prod, Set.Ioo_inter_Ioo]
  by_cases hI : a ⊔ a' ≤ b ⊓ b'
  swap
  · left; rw [Set.Ioo_eq_empty (fun h => hI h.le), Set.empty_prod]
  by_cases hne : (classZ c (M ^ j) ∩ classZ c' (M ^ j')).Nonempty
  swap
  · left; rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.prod_empty]
  right
  rcases le_total j j' with h | h
  · refine ⟨a ⊔ a', b ⊓ b', c', j', le_sup_of_le_left ha, hI, inf_le_of_left_le hb, ?_⟩
    rw [Set.inter_eq_right.2 (classZ_subset_of_inter (pow_dvd_pow M h) hne)]
  · refine ⟨a ⊔ a', b ⊓ b', c, j, le_sup_of_le_left ha, hI, inf_le_of_left_le hb, ?_⟩
    rw [Set.inter_eq_left.2 (classZ_subset_of_inter (pow_dvd_pow M h)
      (by rwa [Set.inter_comm]))]

theorem GoodBox.subset (hS : GoodBox M S) : S ⊆ Set.Icc 0 4 ×ˢ Set.univ := by
  rcases hS with rfl | ⟨a, b, c, j, ha, hab, hb, rfl⟩
  · exact Set.empty_subset _
  · rintro ⟨t, ν⟩ ⟨ht, -⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩

theorem GoodBox.isOpen (hM : 1 ≤ M) (hS : GoodBox M S) : IsOpen S := by
  rcases hS with rfl | ⟨a, b, c, j, ha, hab, hb, rfl⟩
  · exact isOpen_empty
  · exact isOpen_Ioo.prod (isOpen_classZ c (Nat.one_le_pow j M hM))

theorem GoodBox.hasDensity (hbox : BoxCount) (hM : 1 ≤ M) (hS : GoodBox M S) : HasDensity S := by
  rcases hS with rfl | ⟨a, b, c, j, ha, hab, hb, rfl⟩
  · exact hasDensity_empty
  · exact hbox _ _ _ _ (Nat.one_le_pow j M hM) ha hab hb

theorem typeMeasure_strip_ne_top :
    typeMeasure ((Set.Icc (0 : ℝ) 4) ×ˢ (Set.univ : Set Zhat)) ≠ ⊤ := by
  unfold typeMeasure
  rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
  exact ENNReal.ofReal_ne_top

/-- The union of a list of sets. -/
def UL (l : List (Set (ℝ × Zhat))) : Set (ℝ × Zhat) := {x | ∃ S ∈ l, x ∈ S}

theorem UL_cons (B : Set (ℝ × Zhat)) (l : List (Set (ℝ × Zhat))) : UL (B :: l) = B ∪ UL l := by
  ext x; simp [UL]

theorem inter_UL (B : Set (ℝ × Zhat)) (l : List (Set (ℝ × Zhat))) :
    B ∩ UL l = UL (l.map (B ∩ ·)) := by
  ext x
  simp only [UL, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨hB, S, hS, hx⟩
    exact ⟨B ∩ S, ⟨S, hS, rfl⟩, hB, hx⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, hB, hx⟩
    exact ⟨hB, S, hS, hx⟩

/-- A finite union of boxes has a density. -/
theorem hasDensity_UL (hbox : BoxCount) (hM : 1 ≤ M) :
    ∀ (n : ℕ) (l : List (Set (ℝ × Zhat))), l.length = n → (∀ S ∈ l, GoodBox M S) →
      HasDensity (UL l) ∧ IsOpen (UL l) ∧ UL l ⊆ Set.Icc 0 4 ×ˢ Set.univ := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this
    have : UL [] = ∅ := by ext x; simp [UL]
    rw [this]
    exact ⟨hasDensity_empty, isOpen_empty, Set.empty_subset _⟩
  | succ n ih =>
    intro l hl hgood
    match l, hl, hgood with
    | B :: l', hl, hgood =>
      have hB : GoodBox M B := hgood B (by simp)
      have h1 := ih l' (by simpa using hl) (fun S hS => hgood S (by simp [hS]))
      have h2 := ih (l'.map (B ∩ ·)) (by simpa using hl) (fun S hS => by
        obtain ⟨S', hS', rfl⟩ := List.mem_map.1 hS
        exact hB.inter (hgood S' (by simp [hS'])))
      rw [UL_cons]
      refine ⟨?_, (hB.isOpen hM).union h1.2.1, Set.union_subset hB.subset h1.2.2⟩
      refine (hB.hasDensity hbox hM).union h1.1 (by rw [inter_UL]; exact h2.1)
        h1.2.1.measurableSet ?_ ?_
      · exact ne_top_of_le_ne_top typeMeasure_strip_ne_top (measure_mono hB.subset)
      · exact ne_top_of_le_ne_top typeMeasure_strip_ne_top (measure_mono h1.2.2)

/-- Every point of `Ẑ` is in a class `c + M^j Ẑ` with `c` a natural number. -/
theorem exists_nat_mem_classZ (hM : 1 ≤ M) (j : ℕ) (ν : Zhat) : ∃ c : ℕ, ν ∈ classZ c (M ^ j) := by
  have hm : 1 ≤ M ^ j := Nat.one_le_pow j M hM
  let e : Nat.Primes → ℕ := fun p => (M ^ j).factorization p
  let s : Nat.Primes → ℕ := fun p => (p : ℕ) ^ e p
  let a : Nat.Primes → ℕ := fun p => (PadicInt.toZModPow (e p) (ν p)).val
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset a s (primesDvd (M ^ j) hm)
    (fun p _ => pow_ne_zero _ p.2.ne_zero)
    (fun p _ q _ hpq => Nat.Coprime.pow _ _
      ((Nat.coprime_primes p.2 q.2).2 fun h => hpq (Subtype.ext h)))
  refine ⟨c, ?_⟩
  rw [classZ_eq c hm]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  intro p hp
  have h1 : ((p : ℕ) : ℤ_[(p : ℕ)]) ^ e p ∣ ν p - ((c : ℕ) : ℤ_[(p : ℕ)]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, sub_eq_zero]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hc p hp)
    rw [this]
    exact (ZMod.natCast_zmod_val _).symm
  exact (natCast_dvd_prime_pow (p : ℕ) hm).trans h1

/-- Every point `(t, ν)` of `V` with `0 < t < 4` has a neighbourhood that is a box inside `V`. -/
theorem exists_goodBox_nhds (hM : 1 ≤ M) {U V : Set (ℝ × Zhat)} (hU : IsOpen U)
    (hV : V = U ∩ {x | 0 ≤ x.1 ∧ x.1 ≤ 4}) (hlev : LevelSet M V) (x : ℝ × Zhat) (hx : x ∈ V)
    (h0 : 0 < x.1) (h4 : x.1 < 4) : ∃ S, GoodBox M S ∧ S ⊆ V ∧ S ∈ 𝓝 x := by
  classical
  obtain ⟨t, ν⟩ := x
  have hxU : (t, ν) ∈ U := by rw [hV] at hx; exact hx.1
  obtain ⟨U1, U2, hU1, hU2, ht1, hν2, hsub⟩ := isOpen_prod_iff.1 hU t ν hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU1 t ht1
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.1 hU2 ν hν2
  have hK : ∀ p : Nat.Primes, ∃ K : ℕ, p ∈ I →
      {y : ℤ_[(p : ℕ)] | PadicInt.toZModPow K y = PadicInt.toZModPow K (ν p)} ⊆ u p := by
    intro p
    by_cases hp : p ∈ I
    · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hu p hp).1 (ν p) (hu p hp).2
      have hp1 : (((p : ℕ) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hp1
      refine ⟨n, fun _ y hy => hb ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (show (((p : ℕ) : ℝ)) ^ (-(n : ℤ)) < δ by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn)
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, show PadicInt.toZModPow n y = PadicInt.toZModPow n (ν p) from hy, sub_self]
    · exact ⟨0, fun h => absurd h hp⟩
  choose K hK using hK
  obtain ⟨c, hc⟩ := exists_nat_mem_classZ hM (I.sup K) ν
  have hlt1 : max 0 (t - ε) < t := max_lt h0 (by linarith)
  have hlt2 : t < min 4 (t + ε) := lt_min h4 (by linarith)
  have h0 : 0 < t := h0
  refine ⟨Set.Ioo (max 0 (t - ε)) (min 4 (t + ε)) ×ˢ classZ c (M ^ I.sup K),
    Or.inr ⟨_, _, c, I.sup K, le_max_left _ _, (hlt1.trans hlt2).le, min_le_left _ _, rfl⟩, ?_,
    (isOpen_Ioo.prod (isOpen_classZ c (Nat.one_le_pow _ M hM))).mem_nhds ⟨⟨hlt1, hlt2⟩, hc⟩⟩
  rintro ⟨t', ν'⟩ ⟨⟨h1, h2⟩, hν'⟩
  have h1a : 0 < t' := lt_of_le_of_lt (le_max_left _ _) h1
  have h1b : t - ε < t' := lt_of_le_of_lt (le_max_right _ _) h1
  have h2a : t' < 4 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : t' < t + ε := lt_of_lt_of_le h2 (min_le_right _ _)
  let ν'' : Zhat := fun p => if (p : ℕ) ∣ M then ν' p else ν p
  have hV'' : (t', ν'') ∈ V := by
    rw [hV]
    refine ⟨hsub ⟨hball ?_, hpi ?_⟩, h1a.le, h2a.le⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · intro p hp
      have hpI : p ∈ I := hp
      by_cases hpM : (p : ℕ) ∣ M
      · have e : ν'' p = ν' p := by simp [ν'', hpM]
        show ν'' p ∈ u p
        rw [e]
        apply hK p hpI
        show PadicInt.toZModPow (K p) (ν' p) = PadicInt.toZModPow (K p) (ν p)
        have hd1 : ((M ^ I.sup K : ℕ) : ℤ_[(p : ℕ)]) ∣ ν' p - ν p := by
          have := dvd_sub (hν' p) (hc p)
          rwa [sub_sub_sub_cancel_right] at this
        have hd2 : (((p : ℕ) ^ K p : ℕ) : ℤ_[(p : ℕ)]) ∣ ((M ^ I.sup K : ℕ) : ℤ_[(p : ℕ)]) :=
          Nat.cast_dvd_cast ((pow_dvd_pow_of_dvd hpM (K p)).trans
            (pow_dvd_pow M (Finset.le_sup hpI)))
        have hd3 : ((p : ℕ) : ℤ_[(p : ℕ)]) ^ K p ∣ ν' p - ν p := by
          have := hd2.trans hd1
          rwa [Nat.cast_pow] at this
        rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
          Ideal.mem_span_singleton]
        exact hd3
      · have e : ν'' p = ν p := by simp [ν'', hpM]
        show ν'' p ∈ u p
        rw [e]; exact (hu p hpI).2
  exact (hlev t' ν'' ν' fun p hp => by simp [ν'', hp]).1 hV''

/-- **Lemma `ds:lem:T`**, from the count of the norms in a box. -/
theorem lemmaT_of_boxCount (hbox : BoxCount) : LemmaT := by
  intro M V U hM hU hV hlev a ha
  by_cases ha0 : a ≤ 0
  · exact Eventually.of_forall fun R =>
      le_trans (mul_nonpos_of_nonpos_of_nonneg ha0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  push Not at ha0
  have hVm : MeasurableSet V := by
    rw [hV]
    exact hU.measurableSet.inter ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  have hstrip : {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4} = {x | 0 < x.1} ∩ {x | x.1 < 4} :=
    Set.ext fun _ => Iff.rfl
  have hV'm : MeasurableSet (V ∩ {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4}) := by
    rw [hstrip]
    exact hVm.inter ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
  have hVsub : V ⊆ Set.Icc 0 4 ×ˢ Set.univ := by
    rw [hV]; rintro x ⟨-, h1, h2⟩; exact ⟨⟨h1, h2⟩, trivial⟩
  have hVfin : typeMeasure V ≠ ⊤ :=
    ne_top_of_le_ne_top typeMeasure_strip_ne_top (measure_mono hVsub)
  have hnull : ∀ r : ℝ, typeMeasure (({r} : Set ℝ) ×ˢ (Set.univ : Set Zhat)) = 0 := fun r => by
    unfold typeMeasure
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hVV' : typeMeasure V ≤ typeMeasure (V ∩ {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4}) := by
    have hsub : V ⊆ (V ∩ {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4})
        ∪ (({0} : Set ℝ) ×ˢ (Set.univ : Set Zhat)) ∪ (({4} : Set ℝ) ×ˢ (Set.univ : Set Zhat)) := by
      intro x hx
      have hx' := hVsub hx
      rcases hx'.1.1.eq_or_lt with h | h
      · exact Or.inl (Or.inr ⟨h.symm, trivial⟩)
      · rcases hx'.1.2.eq_or_lt with h' | h'
        · exact Or.inr ⟨h', trivial⟩
        · exact Or.inl (Or.inl ⟨hx, h, h'⟩)
    calc typeMeasure V ≤ _ := measure_mono hsub
      _ ≤ typeMeasure (V ∩ {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4})
            + typeMeasure (({0} : Set ℝ) ×ˢ (Set.univ : Set Zhat))
            + typeMeasure (({4} : Set ℝ) ×ˢ (Set.univ : Set Zhat)) :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = typeMeasure (V ∩ {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4}) := by
          rw [hnull, hnull, add_zero, add_zero]
  have hlt : ENNReal.ofReal (4 * a) < typeMeasure (V ∩ {x : ℝ × Zhat | 0 < x.1 ∧ x.1 < 4}) := by
    refine lt_of_lt_of_le ?_ hVV'
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hVfin]
    linarith
  obtain ⟨C, hCV', hC, hCm⟩ := hV'm.exists_lt_isCompact_of_ne_top
    (ne_top_of_le_ne_top hVfin (measure_mono Set.inter_subset_left)) hlt
  have hpt : ∀ x ∈ C, ∃ S, GoodBox M S ∧ S ⊆ V ∧ S ∈ 𝓝 x := fun x hx =>
    exists_goodBox_nhds hM hU hV hlev x (hCV' hx).1 (hCV' hx).2.1 (hCV' hx).2.2
  choose! B hBgood hBsub hBnhds using hpt
  obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover B hBnhds
  have hl : ∀ S ∈ t.toList.map B, GoodBox M S := by
    intro S hS
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
    exact hBgood x (htC x (Finset.mem_toList.1 hx))
  obtain ⟨hD, -, -⟩ := hasDensity_UL hbox hM _ (t.toList.map B) rfl hl
  have hWV : UL (t.toList.map B) ⊆ V := by
    rintro y ⟨S, hS, hy⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
    exact hBsub x (htC x (Finset.mem_toList.1 hx)) hy
  have hCW : C ⊆ UL (t.toList.map B) := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hcover hy)
    exact ⟨B x, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩, hyx⟩
  have hWfin : typeMeasure (UL (t.toList.map B)) ≠ ⊤ :=
    ne_top_of_le_ne_top hVfin (measure_mono hWV)
  have hWlt : a < 1 / 4 * (typeMeasure (UL (t.toList.map B))).toReal := by
    have : ENNReal.ofReal (4 * a) < typeMeasure (UL (t.toList.map B)) :=
      lt_of_lt_of_le hCm (measure_mono hCW)
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hWfin] at this
    linarith
  have hev := (tendsto_order.1 hD).1 a hWlt
  refine hev.mono fun R hR => ?_
  show a * (normCount gaussLattice (4 * R ^ 2) : ℝ) ≤ ((countT R V : ℕ) : ℝ)
  have hN : (0 : ℝ) ≤ normCount gaussLattice (4 * R ^ 2) := Nat.cast_nonneg _
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact Nat.cast_nonneg _
  · have h1 := (lt_div_iff₀ hpos).1 hR
    have h2 : (countT R (UL (t.toList.map B)) : ℝ) ≤ countT R V := by
      exact_mod_cast countT_mono R hWV
    linarith

end LemmaT

/-! ## Proposition `ds:prop:N`: the compact exhaustion

The norm Kneser inequality for compact subsets of `G` follows from the inequality for compact
subsets of finite level (Theorem `ds:thm:NKinf` in the adelic model): `K_j = K + ({0} × M_j Ô)`
decreases to `K`, and `𝐍(K_j - K_j)` decreases to `𝐍(K - K)`. Here `M_j = (j!)^j`. -/

/-- **Theorem `ds:thm:NKinf` in the adelic model**: the norm Kneser inequality for a compact
subset `K` of `G = ℂ × Ô` of level `M` (`K = ⋃_a W_a × (a + MÔ)`, the `W_a` compact). -/
def NormKneserLevel : Prop :=
  ∀ (M : ℕ) (K : Set G), 1 ≤ M → IsCompact K → (∀ x ∈ K, ∀ y : Ohat, (x.1, x.2 + M • y) ∈ K) →
    ENNReal.ofReal (4 / Real.pi) * mG K ≤ typeMeasure (normHat '' Set.image2 (· - ·) K K)

section Exhaustion

instance : IsFiniteMeasureOnCompacts typeMeasure := by unfold typeMeasure; infer_instance

/-- `K + ({0} × M Ô)`. -/
def thicken (K : Set G) (M : ℕ) : Set G := {x | ∃ a ∈ K, ∃ y : Ohat, x = (a.1, a.2 + M • y)}

theorem isCompact_thicken {K : Set G} (hK : IsCompact K) (M : ℕ) : IsCompact (thicken K M) := by
  have : thicken K M
      = (fun q : G × Ohat => ((q.1.1, q.1.2 + M • q.2) : G)) '' (K ×ˢ (Set.univ : Set Ohat)) := by
    ext x
    constructor
    · rintro ⟨a, ha, y, rfl⟩; exact ⟨(a, y), ⟨ha, trivial⟩, rfl⟩
    · rintro ⟨⟨a, y⟩, ⟨ha, -⟩, rfl⟩; exact ⟨a, ha, y, rfl⟩
  rw [this]
  refine (hK.prod isCompact_univ).image ?_
  exact (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).add (continuous_snd.const_smul M))

theorem subset_thicken (K : Set G) (M : ℕ) : K ⊆ thicken K M :=
  fun a ha => ⟨a, ha, 0, by simp⟩

theorem thicken_invariant (K : Set G) (M : ℕ) (x : G) (hx : x ∈ thicken K M) (y : Ohat) :
    (x.1, x.2 + M • y) ∈ thicken K M := by
  obtain ⟨a, ha, y', rfl⟩ := hx
  exact ⟨a, ha, y' + y, by simp only [smul_add, add_assoc]⟩

theorem thicken_anti (K : Set G) {M M' : ℕ} (h : M ∣ M') : thicken K M' ⊆ thicken K M := by
  obtain ⟨q, rfl⟩ := h
  rintro _ ⟨a, ha, y, rfl⟩
  exact ⟨a, ha, q • y, by rw [mul_smul]⟩

/-- `M_j = (j!)^j`. -/
def Mj (j : ℕ) : ℕ := j.factorial ^ j

theorem Mj_pos (j : ℕ) : 1 ≤ Mj j := Nat.one_le_pow _ _ (Nat.factorial_pos j)

theorem Mj_dvd {i j : ℕ} (h : i ≤ j) : Mj i ∣ Mj j :=
  (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial h) i).trans (pow_dvd_pow _ h)

theorem tendsto_norm_Mj (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun j : ℕ => ‖((Mj j : ℕ) : ℤ_[p])‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨max p n, fun j hj => ?_⟩
  have hpj : p ≤ j := le_trans (le_max_left _ _) hj
  have hnj : n ≤ j := le_trans (le_max_right _ _) hj
  have hd : p ^ n ∣ Mj j :=
    (pow_dvd_pow p hnj).trans (pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp.out).2 hpj) j)
  have hd' : (p : ℤ_[p]) ^ n ∣ ((Mj j : ℕ) : ℤ_[p]) := by
    have := Nat.cast_dvd_cast (α := ℤ_[p]) hd
    rwa [Nat.cast_pow] at this
  have hle : ‖((Mj j : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact hd'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt hle ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn

theorem continuous_normHat : Continuous normHat := by
  have hN : Continuous N := by unfold N; exact Complex.continuous_normSq
  unfold normHat
  exact (hN.comp continuous_fst).prodMk
    (continuous_pi fun p => continuous_Np.comp ((continuous_apply p).comp continuous_snd))

theorem isCompact_normDiff {K : Set G} (hK : IsCompact K) :
    IsCompact (normHat '' Set.image2 (· - ·) K K) := by
  rw [← Set.image_prod]
  exact ((hK.prod hK).image (continuous_fst.sub continuous_snd)).image continuous_normHat

/-- The norm Kneser inequality for compact sets, from the inequality at finite level. -/
theorem normKneserCompact_of_level (h : NormKneserLevel) : NormKneserCompact := by
  intro K hK
  let E : ℕ → Set (ℝ × Zhat) := fun j =>
    normHat '' Set.image2 (· - ·) (thicken K (Mj j)) (thicken K (Mj j))
  have hbound : ∀ j, ENNReal.ofReal (4 / Real.pi) * mG K ≤ typeMeasure (E j) := fun j =>
    (mul_le_mul_right (measure_mono (subset_thicken K (Mj j))) _).trans
      (h (Mj j) _ (Mj_pos j) (isCompact_thicken hK _) (thicken_invariant K _))
  have hanti : Antitone E := fun i j hij =>
    Set.image_mono (Set.image2_subset (thicken_anti K (Mj_dvd hij)) (thicken_anti K (Mj_dvd hij)))
  have hcomp : ∀ j, IsCompact (E j) := fun j => isCompact_normDiff (isCompact_thicken hK _)
  have hlim := tendsto_measure_iInter_atTop (μ := typeMeasure)
    (fun n => (hcomp n).isClosed.measurableSet.nullMeasurableSet) hanti
    ⟨0, (hcomp 0).measure_lt_top.ne⟩
  have h1 : ENNReal.ofReal (4 / Real.pi) * mG K ≤ typeMeasure (⋂ n, E n) :=
    ge_of_tendsto' hlim hbound
  refine h1.trans (measure_mono fun x hx => ?_)
  rw [Set.mem_iInter] at hx
  have hw : ∀ j, ∃ a ∈ K, ∃ b ∈ K, ∃ z : Ohat,
      x = normHat ((a.1 - b.1, a.2 - b.2 + Mj j • z) : G) := by
    intro j
    obtain ⟨_, ⟨_, ⟨a, ha, y, rfl⟩, _, ⟨b, hb, y', rfl⟩, rfl⟩, rfl⟩ := hx j
    refine ⟨a, ha, b, hb, y - y', ?_⟩
    congr 1
    refine Prod.ext rfl ?_
    show a.2 + Mj j • y - (b.2 + Mj j • y') = a.2 - b.2 + Mj j • (y - y')
    rw [smul_sub]; abel
  choose a ha b hb z hz using hw
  obtain ⟨q, hq, φ, hφ, hlimq⟩ := (hK.prod hK).tendsto_subseq
    (x := fun j => (a j, b j)) (fun j => ⟨ha j, hb j⟩)
  refine ⟨q.1 - q.2, ⟨q.1, hq.1, q.2, hq.2, rfl⟩, ?_⟩
  have hsub : Tendsto (fun j : ℕ => a (φ j) - b (φ j)) atTop (𝓝 (q.1 - q.2)) :=
    ((continuous_fst.sub continuous_snd).tendsto q).comp hlimq
  have hzero : Tendsto (fun j : ℕ => Mj (φ j) • z (φ j)) atTop (𝓝 (0 : Ohat)) := by
    rw [tendsto_pi_nhds]
    intro p
    have hn : Tendsto (fun j : ℕ => ‖((Mj (φ j) : ℕ) : ℤ_[(p : ℕ)])‖) atTop (𝓝 0) :=
      (tendsto_norm_Mj (p : ℕ)).comp hφ.tendsto_atTop
    have aux : ∀ w : ℕ → ℤ_[(p : ℕ)],
        Tendsto (fun j : ℕ => ((Mj (φ j) : ℕ) : ℤ_[(p : ℕ)]) * w j) atTop (𝓝 0) := fun w =>
      squeeze_zero_norm (fun j => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hn
    have := (aux fun j => (z (φ j) p).1).prodMk_nhds (aux fun j => (z (φ j) p).2)
    convert this using 1
    funext j
    refine Prod.ext ?_ ?_ <;> simp
  have hd : Tendsto (fun j : ℕ => (((a (φ j)).1 - (b (φ j)).1,
      (a (φ j)).2 - (b (φ j)).2 + Mj (φ j) • z (φ j)) : G)) atTop (𝓝 (q.1 - q.2)) := by
    have := hsub.add ((tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds hzero)
    rw [show ((0 : ℂ), (0 : Ohat)) = (0 : G) from rfl, add_zero] at this
    convert this using 1
    funext j
    refine Prod.ext ?_ ?_ <;> simp
  have h3 : Tendsto (fun _ : ℕ => x) atTop (𝓝 (normHat (q.1 - q.2))) := by
    have := (continuous_normHat.tendsto _).comp hd
    convert this using 1
    funext j
    exact hz (φ j)
  exact tendsto_nhds_unique h3 tendsto_const_nhds

/-- **Proposition `ds:prop:N`**, from Theorem `ds:thm:NKinf` in the adelic model. -/
theorem propositionN_of_normKneserLevel (h : NormKneserLevel) : PropositionN :=
  propositionN_of_normKneserCompact (normKneserCompact_of_level h)

end Exhaustion

/-! ## Lemma `ds:lem:T`: the count of norms in a box

`BoxCount` follows from Theorem `ds:thm:LG`(c) in the adelic model (`ClassCount`) and from
`𝒩(tX) ∼ t 𝒩(X)` (`RegVar`, the second part of `ds:eq:Nbounds`). -/

/-- The number of norms `n ≤ X` in the class `c + mẐ`. -/
def countClass (m c : ℕ) (X : ℝ) : ℕ :=
  {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ diagZ n ∈ classZ c m}.ncard

/-- **Theorem `ds:thm:LG`(c) in the adelic model**:
`#{n ≤ X : n ∈ 𝒩, n ≡ c (mod m)} = (ν(c + mẐ) + o(1)) 𝒩(X)`. -/
def ClassCount : Prop :=
  ∀ m c : ℕ, 1 ≤ m →
    Tendsto (fun X : ℝ => (countClass m c X : ℝ) / normCount gaussLattice X) atTop
      (𝓝 (nuHat (classZ c m)).toReal)

/-- `𝒩(tX) ∼ t 𝒩(X)` for fixed `t > 0` (`ds:eq:Nbounds`; a consequence of Landau's theorem). -/
def RegVar : Prop :=
  ∀ t : ℝ, 0 < t →
    Tendsto (fun X : ℝ => (normCount gaussLattice (t * X) : ℝ) / normCount gaussLattice X) atTop
      (𝓝 t)

section BoxCount

theorem classSet_finite (X : ℝ) (P : ℕ → Prop) :
    {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ P n}.Finite :=
  (finite_norms_le gaussLattice X).subset fun _ hn => ⟨hn.1, hn.2.1⟩

theorem countClass_le (m c : ℕ) (X : ℝ) : countClass m c X ≤ normCount gaussLattice X :=
  Set.ncard_le_ncard (fun _ hn => ⟨hn.1, hn.2.1⟩) (finite_norms_le gaussLattice X)

theorem tendsto_normCount_atTop :
    Tendsto (fun X : ℝ => (normCount gaussLattice X : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (((⌈b⌉₊ : ℕ) : ℝ) ^ 2)] with X hX
  have hsub : (↑((Finset.range ⌈b⌉₊).image fun k : ℕ => (k + 1) ^ 2) : Set ℕ)
      ⊆ {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X} := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
    have hk' : k + 1 ≤ ⌈b⌉₊ := Finset.mem_range.1 hk
    refine ⟨mem_normSet_gauss.2 ⟨Nat.one_le_pow _ _ (Nat.succ_pos k), (k + 1 : ℤ), 0, by
      push_cast; ring⟩, ?_⟩
    refine le_trans ?_ hX
    have : ((k + 1 : ℕ) : ℝ) ≤ ((⌈b⌉₊ : ℕ) : ℝ) := by exact_mod_cast hk'
    push_cast
    push_cast at this
    exact pow_le_pow_left₀ (by positivity) this 2
  have h1 := Set.ncard_le_ncard hsub (finite_norms_le gaussLattice X)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b hab => by
    have : a + 1 = b + 1 := Nat.pow_left_injective (n := 2) (by norm_num) hab
    omega), Finset.card_range] at h1
  calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    _ ≤ (normCount gaussLattice X : ℝ) := by exact_mod_cast h1

theorem tendsto_mul_sq_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ => t * R ^ 2) atTop atTop :=
  (tendsto_pow_atTop (two_ne_zero)).const_mul_atTop ht

/-- The count of the norms in a box, from Theorem `ds:thm:LG`(c) and `𝒩(tX) ∼ t𝒩(X)`. -/
theorem boxCount_of (hC : ClassCount) (hR : RegVar) : BoxCount := by
  intro m c t₁ t₂ hm h1 h12 h2
  -- the limit of `A(tR²) / 𝒩(4R²)`
  have hA : ∀ t : ℝ, 0 ≤ t → Tendsto (fun R : ℝ => (countClass m c (t * R ^ 2) : ℝ)
      / normCount gaussLattice (4 * R ^ 2)) atTop (𝓝 ((nuHat (classZ c m)).toReal * (t / 4))) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | htpos
    · have : ∀ R : ℝ, countClass m c (0 * R ^ 2) = 0 := by
        intro R
        unfold countClass
        have : {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 0 * R ^ 2 ∧ diagZ n ∈ classZ c m}
            = ∅ := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hn, hle, -⟩
          have h1n : 1 ≤ n := (mem_normSet_gauss.1 hn).1
          have : (1 : ℝ) ≤ n := by exact_mod_cast h1n
          linarith
        rw [this, Set.ncard_empty]
      simp only [this, Nat.cast_zero, zero_div, mul_zero]
      exact tendsto_const_nhds
    · have f1 := (hC m c hm).comp (tendsto_mul_sq_atTop htpos)
      have f2 := (hR (t / 4) (by positivity)).comp (tendsto_mul_sq_atTop (show (0 : ℝ) < 4 by norm_num))
      refine (f1.mul f2).congr fun R => ?_
      simp only [Function.comp]
      have e : t / 4 * (4 * R ^ 2) = t * R ^ 2 := by ring
      rw [e]
      rcases eq_or_ne (normCount gaussLattice (t * R ^ 2)) 0 with h0 | h0
      · have : countClass m c (t * R ^ 2) = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ countClass_le m c (t * R ^ 2))
        simp [this]
      · have h0' : (normCount gaussLattice (t * R ^ 2) : ℝ) ≠ 0 := by exact_mod_cast h0
        field_simp
  have hinv : Tendsto (fun R : ℝ => (1 : ℝ) / normCount gaussLattice (4 * R ^ 2)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp
      (tendsto_normCount_atTop.comp (tendsto_mul_sq_atTop (show (0 : ℝ) < 4 by norm_num)))
    refine this.congr fun R => ?_
    simp [Function.comp, one_div]
  have hmeas : 1 / 4 * (typeMeasure (Set.Ioo t₁ t₂ ×ˢ classZ c m)).toReal
      = (nuHat (classZ c m)).toReal * (t₂ / 4) - (nuHat (classZ c m)).toReal * (t₁ / 4) := by
    unfold typeMeasure
    rw [Measure.prod_prod, Real.volume_Ioo, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.2 h12)]
    ring
  -- the count in the box, up to `1`
  have hb : ∀ R : ℝ, 0 < R →
      (countClass m c (t₂ * R ^ 2) : ℝ) - countClass m c (t₁ * R ^ 2) - 1
          ≤ countT R (Set.Ioo t₁ t₂ ×ˢ classZ c m) ∧
        (countT R (Set.Ioo t₁ t₂ ×ˢ classZ c m) : ℝ)
          ≤ (countClass m c (t₂ * R ^ 2) : ℝ) - countClass m c (t₁ * R ^ 2) := by
    intro R hRpos
    have hR2 : 0 < R ^ 2 := by positivity
    have hmem : ∀ n : ℕ, type R n ∈ Set.Ioo t₁ t₂ ×ˢ classZ c m ↔
        t₁ * R ^ 2 < n ∧ (n : ℝ) < t₂ * R ^ 2 ∧ diagZ n ∈ classZ c m := by
      intro n
      show ((n : ℝ) / R ^ 2 ∈ Set.Ioo t₁ t₂ ∧ diagZ n ∈ classZ c m) ↔ _
      rw [Set.mem_Ioo, lt_div_iff₀ hR2, div_lt_iff₀ hR2]
      tauto
    set T : Set ℕ := {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 4 * R ^ 2 ∧
      type R n ∈ Set.Ioo t₁ t₂ ×ˢ classZ c m} with hT
    set B1 : Set ℕ := {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ t₁ * R ^ 2 ∧
      diagZ n ∈ classZ c m} with hB1
    set B2 : Set ℕ := {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ t₂ * R ^ 2 ∧
      diagZ n ∈ classZ c m} with hB2
    have hTfin : T.Finite := countSet_finite R _
    have hB1fin : B1.Finite := classSet_finite _ _
    have hB2fin : B2.Finite := classSet_finite _ _
    have hdisj : Disjoint T B1 := by
      rw [Set.disjoint_left]
      rintro n ⟨-, -, hn⟩ ⟨-, hn', -⟩
      have := ((hmem n).1 hn).1
      linarith
    have hsub1 : T ∪ B1 ⊆ B2 := by
      rintro n (⟨hn, -, hn'⟩ | ⟨hn, hn', hcl⟩)
      · exact ⟨hn, ((hmem n).1 hn').2.1.le, ((hmem n).1 hn').2.2⟩
      · exact ⟨hn, hn'.trans (mul_le_mul_of_nonneg_right h12 hR2.le), hcl⟩
    have hsub2 : B2 ⊆ T ∪ B1 ∪ {⌊t₂ * R ^ 2⌋₊} := by
      rintro n ⟨hn, hn', hcl⟩
      by_cases hc1 : (n : ℝ) ≤ t₁ * R ^ 2
      · exact Or.inl (Or.inr ⟨hn, hc1, hcl⟩)
      · rcases hn'.eq_or_lt with heq | hlt
        · refine Or.inr ?_
          rw [Set.mem_singleton_iff, ← heq, Nat.floor_natCast]
        · refine Or.inl (Or.inl ⟨hn, hlt.le.trans (mul_le_mul_of_nonneg_right h2 hR2.le), ?_⟩)
          exact (hmem n).2 ⟨not_le.1 hc1, hlt, hcl⟩
    have e1 : T.ncard + B1.ncard ≤ B2.ncard := by
      rw [← Set.ncard_union_eq hdisj hTfin hB1fin]
      exact Set.ncard_le_ncard hsub1 hB2fin
    have e2 : B2.ncard ≤ T.ncard + B1.ncard + 1 := by
      calc B2.ncard ≤ (T ∪ B1 ∪ {⌊t₂ * R ^ 2⌋₊}).ncard :=
            Set.ncard_le_ncard hsub2 ((hTfin.union hB1fin).union (Set.finite_singleton _))
        _ ≤ (T ∪ B1).ncard + ({⌊t₂ * R ^ 2⌋₊} : Set ℕ).ncard := Set.ncard_union_le _ _
        _ ≤ T.ncard + B1.ncard + 1 := by
          rw [Set.ncard_singleton]
          exact Nat.add_le_add_right (Set.ncard_union_le _ _) 1
    have e1' : (T.ncard : ℝ) + B1.ncard ≤ B2.ncard := by exact_mod_cast e1
    have e2' : (B2.ncard : ℝ) ≤ T.ncard + B1.ncard + 1 := by exact_mod_cast e2
    show (B2.ncard : ℝ) - B1.ncard - 1 ≤ T.ncard ∧ (T.ncard : ℝ) ≤ (B2.ncard : ℝ) - B1.ncard
    constructor <;> linarith
  unfold HasDensity
  rw [hmeas]
  have hup := (hA t₂ (h1.trans h12)).sub (hA t₁ h1)
  have hlow := hup.sub hinv
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRpos
    have hN : (0 : ℝ) ≤ normCount gaussLattice (4 * R ^ 2) := Nat.cast_nonneg _
    have := div_le_div_of_nonneg_right (hb R hRpos).1 hN
    calc _ = ((countClass m c (t₂ * R ^ 2) : ℝ) - countClass m c (t₁ * R ^ 2) - 1)
          / normCount gaussLattice (4 * R ^ 2) := by ring
      _ ≤ _ := this
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRpos
    have hN : (0 : ℝ) ≤ normCount gaussLattice (4 * R ^ 2) := Nat.cast_nonneg _
    have := div_le_div_of_nonneg_right (hb R hRpos).2 hN
    calc _ ≤ ((countClass m c (t₂ * R ^ 2) : ℝ) - countClass m c (t₁ * R ^ 2))
          / normCount gaussLattice (4 * R ^ 2) := this
      _ = _ := by ring

/-- **Lemma `ds:lem:T`**, from Theorem `ds:thm:LG`(c) in the adelic model and `𝒩(tX) ∼ t𝒩(X)`. -/
theorem lemmaT_of (hC : ClassCount) (hR : RegVar) : LemmaT :=
  lemmaT_of_boxCount (boxCount_of hC hR)

end BoxCount

end

end ArithmeticRigidity.PartII.Fibres

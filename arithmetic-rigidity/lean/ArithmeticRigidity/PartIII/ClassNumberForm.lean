import ArithmeticRigidity.PartIII.Statements
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.NumberTheory.NumberField.DedekindZeta

open NumberField

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

/-! ## `K` over `F = K ∩ ℝ` -/

/-- The inclusion `F → K`. -/
noncomputable def inclFK (K : CField) : K.F →+* K.K :=
  (IntermediateField.inclusion (realSubfield_le K.K)).toRingHom

/-- `K` as an algebra over `F = K ∩ ℝ` (local instance). -/
@[reducible] noncomputable def algebraFK (K : CField) : Algebra K.F K.K := (inclFK K).toAlgebra

attribute [local instance] algebraFK

theorem algebraMap_FK_coe (K : CField) (x : K.F) : ((algebraMap K.F K.K x : K.K) : ℂ) = (x : ℂ) :=
  rfl

theorem smul_FK_coe (K : CField) (a : K.F) (x : K.K) : ((a • x : K.K) : ℂ) = (a : ℂ) * (x : ℂ) :=
  rfl

instance isScalarTower_FK (K : CField) : IsScalarTower ℚ K.F K.K :=
  IsScalarTower.of_algebraMap_eq fun q => by
    apply Subtype.ext
    simp

/-- Complex conjugation on `K`, as a function. -/
noncomputable def conjK (K : CField) (x : K.K) : K.K := ⟨(starRingEnd ℂ) (x : ℂ), K.conj_mem _ x.2⟩

/-- `[K : F] = 2`: with `δ = z - conj z ≠ 0`, every `x ∈ K` is `(x + conj x)/2 + ((x - conj x)/(2δ)) δ`. -/
theorem finrank_FK (K : CField) : Module.finrank K.F K.K = 2 := by
  obtain ⟨z, hz, hzim⟩ := K.not_real
  set δ : K.K := ⟨z, hz⟩ - conjK K ⟨z, hz⟩ with hδ
  have hδc : (δ : ℂ) = z - (starRingEnd ℂ) z := rfl
  have hδ0 : (δ : ℂ) ≠ 0 := by
    rw [hδc]
    intro h
    apply hzim
    have := congrArg Complex.im h
    simp at this
    linarith
  have hδconj : (starRingEnd ℂ) (δ : ℂ) = -(δ : ℂ) := by
    rw [hδc]; simp
  let f : (K.F × K.F) →ₗ[K.F] K.K :=
    { toFun := fun p => algebraMap K.F K.K p.1 + p.2 • δ
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        abel
      map_smul' := by
        intro a p
        apply Subtype.ext
        show ((a * p.1 : K.F) : ℂ) + ((a * p.2 : K.F) : ℂ) * (δ : ℂ)
          = (a : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * (δ : ℂ))
        push_cast
        ring }
  have hf : ∀ p : K.F × K.F, ((f p : K.K) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * (δ : ℂ) := fun p => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : (p.1 : ℂ) + (p.2 : ℂ) * (δ : ℂ) = 0 := by
      rw [← hf, hp]; rfl
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [map_add, map_mul, p.1.2.2, p.2.2.2, hδconj, map_zero] at h2
    have h3 : (p.2 : ℂ) * (δ : ℂ) = 0 := by linear_combination (h1 - h2) / 2
    have h4 : (p.2 : ℂ) = 0 := (mul_eq_zero.1 h3).resolve_right hδ0
    have h5 : (p.1 : ℂ) = 0 := by rw [h4] at h1; simpa using h1
    exact Prod.ext (Subtype.ext h5) (Subtype.ext h4)
  have hsurj : Function.Surjective f := by
    intro x
    have ha : ((x : ℂ) + (starRingEnd ℂ) (x : ℂ)) / 2 ∈ K.F := by
      refine ⟨?_, ?_⟩
      · exact div_mem (add_mem x.2 (K.conj_mem _ x.2)) (by exact_mod_cast K.K.algebraMap_mem 2)
      · rw [map_div₀, map_add, Complex.conj_conj, map_ofNat, add_comm]
    have hb : ((x : ℂ) - (starRingEnd ℂ) (x : ℂ)) / (2 * (δ : ℂ)) ∈ K.F := by
      refine ⟨?_, ?_⟩
      · exact div_mem (sub_mem x.2 (K.conj_mem _ x.2))
          (mul_mem (by exact_mod_cast K.K.algebraMap_mem 2) δ.2)
      · rw [map_div₀, map_sub, map_mul, hδconj]
        simp only [Complex.conj_conj, map_ofNat]
        field_simp
        ring
    refine ⟨(⟨_, ha⟩, ⟨_, hb⟩), ?_⟩
    apply Subtype.ext
    rw [hf]
    simp only
    field_simp
    ring
  have e : (K.F × K.F) ≃ₗ[K.F] K.K := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  rw [← e.finrank_eq]
  simp

/-! ## Invariance of the invariants of a number field under isomorphism -/

section Transport

variable {A B : Type*} [Field A] [Field B] [NumberField A] [NumberField B]

theorem classNumber_eq_of_ringEquiv (e : A ≃+* B) : classNumber A = classNumber B :=
  Fintype.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)).toEquiv

theorem absNorm_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
    [IsDedekindDomain S] [Module.Free ℤ R] [Module.Free ℤ S] [Module.Finite ℤ R]
    [Module.Finite ℤ S] [Infinite R] [Infinite S] (f : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.map (f : R →+* S)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I (I.map (f : R →+* S)) f rfl).toEquiv).symm

theorem card_ideals_eq_of_ringEquiv (e : A ≃+* B) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal (𝓞 B) // Ideal.absNorm I = n} := by
  set f : 𝓞 A ≃+* 𝓞 B := RingOfIntegers.mapRingEquiv e
  refine Nat.card_congr
    { toFun := fun I => ⟨I.1.map (f : 𝓞 A →+* 𝓞 B), by rw [absNorm_map_ringEquiv, I.2]⟩
      invFun := fun J => ⟨J.1.map (f.symm : 𝓞 B →+* 𝓞 A), by rw [absNorm_map_ringEquiv, J.2]⟩
      left_inv := fun I => Subtype.ext ?_
      right_inv := fun J => Subtype.ext ?_ }
  · show (I.1.map (f : 𝓞 A →+* 𝓞 B)).map (f.symm : 𝓞 B →+* 𝓞 A) = I.1
    rw [Ideal.map_map]
    simp
  · show (J.1.map (f.symm : 𝓞 B →+* 𝓞 A)).map (f : 𝓞 A →+* 𝓞 B) = J.1
    rw [Ideal.map_map]
    simp

theorem dedekindZeta_eq_of_ringEquiv (e : A ≃+* B) (s : ℂ) :
    dedekindZeta A s = dedekindZeta B s := by
  unfold dedekindZeta
  congr 1
  funext n
  rw [card_ideals_eq_of_ringEquiv e]

/-- The residue of the Dedekind zeta function is an invariant of the isomorphism class (it is
the limit of `(s - 1) ζ(s)`, and `ζ` counts ideals by norm). -/
theorem dedekindZeta_residue_eq_of_ringEquiv (e : A ≃+* B) :
    dedekindZeta_residue A = dedekindZeta_residue B := by
  have hA := tendsto_sub_one_mul_dedekindZeta_nhdsGT A
  have hB := tendsto_sub_one_mul_dedekindZeta_nhdsGT B
  simp_rw [dedekindZeta_eq_of_ringEquiv e] at hA
  exact_mod_cast tendsto_nhds_unique hA hB

end Transport

/-! ## A `CField` with `IsCM` is a CM field in the sense of Mathlib -/

open InfinitePlace NumberField.Units

theorem finrank_K_eq (K : CField) : Module.finrank ℚ K.K = 2 * Module.finrank ℚ K.F := by
  have : Module.Free K.F K.K := Module.Free.of_divisionRing _ _
  rw [← Module.finrank_mul_finrank ℚ K.F K.K, finrank_FK, mul_comm]

theorem isTotallyReal_F (K : CField) (hK : IsCM K) : IsTotallyReal K.F :=
  nrComplexPlaces_eq_zero_iff.1 hK.2

theorem nrRealPlaces_K_eq_zero (K : CField) (hK : IsCM K) : nrRealPlaces K.K = 0 := by
  have h1 := card_add_two_mul_card_eq_rank K.K
  rw [finrank_K_eq] at h1
  have h2 : nrRealPlaces K.K / 2 = 0 := hK.1
  omega

theorem isTotallyComplex_K (K : CField) (hK : IsCM K) : IsTotallyComplex K.K :=
  nrRealPlaces_eq_zero_iff.1 (nrRealPlaces_K_eq_zero K hK)

theorem isQuadraticExtension_FK (K : CField) : Algebra.IsQuadraticExtension K.F K.K :=
  { toFree := Module.Free.of_divisionRing _ _
    finrank_eq_two' := finrank_FK K }

/-- A `CField` that is CM in the sense of `Statements.lean` (`l = s = 0`) is a CM field in the
sense of Mathlib (a totally complex quadratic extension of its maximal totally real subfield). -/
theorem isCMField_of_isCM (K : CField) (hK : IsCM K) : IsCMField K.K := by
  have := isTotallyReal_F K hK
  have := isTotallyComplex_K K hK
  have := isQuadraticExtension_FK K
  exact IsCMField.ofCMExtension K.F K.K

/-- `F = K ∩ ℝ` is isomorphic to the maximal real subfield `K⁺` of Mathlib. -/
noncomputable def equivMaximalReal (K : CField) (hK : IsCM K) :
    K.F ≃+* maximalRealSubfield K.K := by
  have := isTotallyReal_F K hK
  have := isTotallyComplex_K K hK
  have := isQuadraticExtension_FK K
  exact CMExtension.equivMaximalRealSubfield K.F K.K

/-- The degree `g = [F : ℚ]`. -/
noncomputable def degF (K : CField) : ℕ := Module.finrank ℚ K.F

theorem degF_pos (K : CField) : 0 < degF K := Module.finrank_pos

theorem nrRealPlaces_F (K : CField) (hK : IsCM K) : nrRealPlaces K.F = degF K := by
  have h1 := card_add_two_mul_card_eq_rank K.F
  have h2 : nrComplexPlaces K.F = 0 := hK.2
  unfold degF
  omega

theorem nrComplexPlaces_K (K : CField) (hK : IsCM K) : nrComplexPlaces K.K = degF K := by
  have h1 := card_add_two_mul_card_eq_rank K.K
  rw [finrank_K_eq, nrRealPlaces_K_eq_zero K hK] at h1
  unfold degF
  omega

theorem sigE_eq (K : CField) (hK : IsCM K) : sigE K = degF K := by
  unfold sigE
  rw [hK.1, nrRealPlaces_F K hK, Nat.sub_zero]

/-- `ρ_F = 2^g h_F R_F / (2 √d_F)` for the totally real field `F`. -/
theorem residueF_eq (K : CField) (hK : IsCM K) :
    residueF K = 2 ^ degF K * regulator K.F * classNumber K.F / (2 * Real.sqrt (absDiscrF K)) := by
  unfold residueF absDiscrF
  have hpos : 0 < nrRealPlaces K.F := by rw [nrRealPlaces_F K hK]; exact degF_pos K
  rw [dedekindZeta_residue_def, torsionOrder_eq_two_of_nrRealPlaces_pos hpos, nrRealPlaces_F K hK,
    show nrComplexPlaces K.F = 0 from hK.2]
  simp

/-- `ρ_K = (2π)^g h_K R_K / (w √|d_K|)`. -/
theorem residueK_eq (K : CField) (hK : IsCM K) :
    residueK K = (2 * Real.pi) ^ degF K * regulator K.K * classNumber K.K /
      (torsionOrder K.K * Real.sqrt (absDiscrK K)) := by
  unfold residueK absDiscrK
  rw [dedekindZeta_residue_def, nrRealPlaces_K_eq_zero K hK, nrComplexPlaces_K K hK]
  simp

/-- The Hasse unit index `Q = [𝒪_K^× : μ_K 𝒪_F^×] ∈ {1, 2}` (Mathlib's `indexRealUnits`). -/
noncomputable def hasseQ (K : CField) (hK : IsCM K) : ℕ :=
  haveI := isCMField_of_isCM K hK
  IsCMField.indexRealUnits K.K

theorem hasseQ_eq_one_or_two (K : CField) (hK : IsCM K) : hasseQ K hK = 1 ∨ hasseQ K hK = 2 := by
  have := isCMField_of_isCM K hK
  exact IsCMField.indexRealUnits_eq_one_or_two K.K

/-- `R_K / R_F = 2^{g-1} / Q`, for `F = K ∩ ℝ` (Mathlib's theorem for `K⁺`, transported). The
transport of `R_F` uses the class number formula for `F` and for `K⁺`: the residues, class
numbers and discriminants agree. -/
theorem regulator_K_eq (K : CField) (hK : IsCM K) :
    regulator K.K * hasseQ K hK * 2 = 2 ^ degF K * regulator K.F := by
  have := isCMField_of_isCM K hK
  have hreal := isTotallyReal_F K hK
  have e := equivMaximalReal K hK
  -- Mathlib: R_K / R_{K⁺} = 2^{rank K} / Q
  have h1 := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K.K
  have hQ : (0 : ℝ) < hasseQ K hK := by
    rcases hasseQ_eq_one_or_two K hK with h | h <;> rw [h] <;> norm_num
  have hrk : rank K.K + 1 = degF K := by
    have h3 := card_eq_nrRealPlaces_add_nrComplexPlaces K.K
    rw [nrRealPlaces_K_eq_zero K hK, nrComplexPlaces_K K hK, zero_add] at h3
    have := degF_pos K
    unfold rank
    omega
  -- R_{K⁺} = R_F
  have hreg : regulator (maximalRealSubfield K.K) = regulator K.F := by
    have hres := dedekindZeta_residue_eq_of_ringEquiv e
    have hcl := classNumber_eq_of_ringEquiv e
    have hd := discr_eq_discr_of_ringEquiv (K := K.F) e
    have hr1 : nrRealPlaces (maximalRealSubfield K.K) = degF K := by
      have h3 := card_eq_nrRealPlaces_add_nrComplexPlaces (maximalRealSubfield K.K)
      rw [IsCMField.card_infinitePlace_eq_card_infinitePlace,
        card_eq_nrRealPlaces_add_nrComplexPlaces K.K, nrRealPlaces_K_eq_zero K hK,
        nrComplexPlaces_K K hK, IsTotallyReal.nrComplexPlaces_eq_zero] at h3
      omega
    have hpos : 0 < nrRealPlaces (maximalRealSubfield K.K) := by rw [hr1]; exact degF_pos K
    have hposF : 0 < nrRealPlaces K.F := by rw [nrRealPlaces_F K hK]; exact degF_pos K
    rw [dedekindZeta_residue_def, dedekindZeta_residue_def,
      torsionOrder_eq_two_of_nrRealPlaces_pos hpos, torsionOrder_eq_two_of_nrRealPlaces_pos hposF,
      hr1, nrRealPlaces_F K hK, IsTotallyReal.nrComplexPlaces_eq_zero,
      IsTotallyReal.nrComplexPlaces_eq_zero, hcl, hd] at hres
    have hh : (0 : ℝ) < classNumber (maximalRealSubfield K.K) :=
      Nat.cast_pos.2 (classNumber_pos _)
    have hsq : 0 < Real.sqrt |(discr (maximalRealSubfield K.K) : ℝ)| :=
      Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero _)))
    have h2g : (0 : ℝ) < 2 ^ degF K := by positivity
    field_simp at hres
    simpa using hres.symm
  rw [hreg] at h1
  have hRF : 0 < regulator K.F := regulator_pos K.F
  rw [div_eq_iff hRF.ne'] at h1
  rw [h1, ← hrk, pow_succ]
  show _ * ((IsCMField.indexRealUnits K.K : ℕ) : ℝ) * 2 = _
  have hQ' : ((IsCMField.indexRealUnits K.K : ℕ) : ℝ) ≠ 0 := hQ.ne'
  field_simp

/-! ## Lemma `qr:lem:51`: the class number form of `κ_K²` -/

theorem absDiscrK_pos (K : CField) : 0 < absDiscrK K :=
  abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.K))

theorem absDiscrF_pos (K : CField) : 0 < absDiscrF K :=
  abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.F))

theorem residueF_pos (K : CField) : 0 < residueF K := dedekindZeta_residue_pos K.F

theorem residueK_pos (K : CField) : 0 < residueK K := dedekindZeta_residue_pos K.K

/-- Every factor of `E` is at least `1`, so `E ≥ 1` (whether or not the product converges:
a divergent `tprod` is `1`). -/
theorem one_le_tprod_real {ι : Type*} (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏' i, f i := by
  by_cases hm : Multipliable f
  · refine ge_of_tendsto' hm.hasProd fun s => ?_
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact one_le_mul_of_one_le_of_one_le (h i) ih
  · rw [tprod_eq_one_of_not_multipliable hm]

theorem two_le_absNorm (K : CField) (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) :
    2 ≤ Ideal.absNorm 𝔓.asIdeal := by
  have h0 : Ideal.absNorm 𝔓.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 𝔓.ne_bot
  have h1 : Ideal.absNorm 𝔓.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 𝔓.isPrime.ne_top
  omega

theorem one_le_eulerFactor (K : CField) (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K.K)) :
    1 ≤ (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ := by
  have h : (1 : ℝ) < (Ideal.absNorm 𝔓.asIdeal : ℕ) := by
    exact_mod_cast two_le_absNorm K 𝔓
  have h1 : ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have h2 : 0 < ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹ := by positivity
  rw [one_le_inv₀ (by linarith)]
  linarith

theorem one_le_eulerE (K : CField) : 1 ≤ eulerE K :=
  one_le_tprod_real _ fun 𝔓 => one_le_eulerFactor K 𝔓.1

/-- The square of `κ_K` without square roots, for every `CField` (the first line of the proof
of Lemma `qr:lem:51`, and of Proposition `nc:prop:23`). -/
theorem kappa_sq (K : CField) :
    kappa K ^ 2 = (4 : ℝ) ^ (1 - (numRam K : ℤ)) * (residueK K * eulerE K /
      (Real.pi * residueF K ^ 2)) * ((2 / Real.pi) ^ sigE K) ^ 2 * ((3 / Real.pi) ^ sigS K) ^ 2 *
      (absDiscrK K / absDiscrF K) := by
  have hE := one_le_eulerE K
  have hρK := residueK_pos K
  have hρF := residueF_pos K
  have hdK := absDiscrK_pos K
  have hdF := absDiscrF_pos K
  have hpi := Real.pi_pos
  unfold kappa betaK LOneChi
  have h4 : ((2 : ℝ) ^ (1 - (numRam K : ℤ))) ^ 2 = (4 : ℝ) ^ (1 - (numRam K : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [mul_pow, mul_pow, mul_pow, mul_pow, h4, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- **Lemma `qr:lem:51`** (class number form) for the constant `kappa` of `Statements.lean`:
for a CM field `K` of degree `2g`, with `F = K ∩ ℝ`,
`κ_K² = 4^{1-r} · (1/π)(8/π)^g · √N𝔡 · (h_K/h_F) · E / (Q w) · (√d_F / ρ_F)`,
where `√N𝔡 = √|d_K| / d_F`. In the paper's notation this is
`T'(K)/(Q w) · (1/π)(8/π)^g · (√d_F/ρ_F) · E_in`. The proof is the paper's: the class number
formula for `K` and `F` (in Mathlib the residue is defined by it) and `R_K/R_F = 2^{g-1}/Q`. -/
theorem kappa_sq_classNumberForm (K : CField) (hK : IsCM K) :
    kappa K ^ 2 = (4 : ℝ) ^ (1 - (numRam K : ℤ)) * ((8 / Real.pi) ^ degF K / Real.pi) *
      (Real.sqrt (absDiscrK K) / absDiscrF K) * ((classNumber K.K : ℝ) / classNumber K.F) *
      eulerE K / (hasseQ K hK * torsionOrder K.K) * (Real.sqrt (absDiscrF K) / residueF K) := by
  have hpi := Real.pi_pos
  have hdK := absDiscrK_pos K
  have hdF := absDiscrF_pos K
  have hsK : 0 < Real.sqrt (absDiscrK K) := Real.sqrt_pos.2 hdK
  have hsF : 0 < Real.sqrt (absDiscrF K) := Real.sqrt_pos.2 hdF
  have hsK2 : Real.sqrt (absDiscrK K) ^ 2 = absDiscrK K := Real.sq_sqrt hdK.le
  have hsF2 : Real.sqrt (absDiscrF K) ^ 2 = absDiscrF K := Real.sq_sqrt hdF.le
  have hρF := residueF_pos K
  have hhK : (0 : ℝ) < classNumber K.K := Nat.cast_pos.2 (classNumber_pos _)
  have hhF : (0 : ℝ) < classNumber K.F := Nat.cast_pos.2 (classNumber_pos _)
  have hw : (0 : ℝ) < torsionOrder K.K := Nat.cast_pos.2 (torsionOrder_pos _)
  have hQ : (0 : ℝ) < hasseQ K hK := by
    rcases hasseQ_eq_one_or_two K hK with h | h <;> rw [h] <;> norm_num
  have hRF : 0 < regulator K.F := regulator_pos K.F
  have h1 := residueF_eq K hK
  have h2 := residueK_eq K hK
  have h3 := regulator_K_eq K hK
  rw [kappa_sq, sigE_eq K hK, show sigS K = 0 from hK.2, pow_zero, one_pow, mul_one, h2]
  have hp : (8 / Real.pi) ^ degF K = (2 * Real.pi) ^ degF K * ((2 / Real.pi) ^ degF K) ^ 2 := by
    rw [← pow_mul, mul_comm (degF K) 2, pow_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  rw [hp]
  generalize (2 * Real.pi) ^ degF K = P at *
  generalize (2 / Real.pi) ^ degF K = P'
  generalize (4 : ℝ) ^ (1 - (numRam K : ℤ)) = c4
  generalize eulerE K = E
  set G : ℝ := 2 ^ degF K with hG
  have hGpos : 0 < G := by positivity
  set s := Real.sqrt (absDiscrK K)
  set t := Real.sqrt (absDiscrF K)
  set a := residueF K
  -- R_F and R_K in terms of ρ_F
  have hRFeq : regulator K.F = a * (2 * t) / (G * classNumber K.F) := by
    rw [h1]; field_simp
  have hRKeq : regulator K.K = a * t / (classNumber K.F * hasseQ K hK) := by
    have : regulator K.K = G * regulator K.F / (hasseQ K hK * 2) := by
      rw [← h3]; field_simp
    rw [this, hRFeq]; field_simp
  rw [hRKeq, ← hsK2, ← hsF2]
  field_simp

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms isCMField_of_isCM
#print axioms kappa_sq_classNumberForm
end AxiomCheck

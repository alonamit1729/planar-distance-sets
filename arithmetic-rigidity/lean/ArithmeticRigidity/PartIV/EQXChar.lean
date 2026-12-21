import ArithmeticRigidity.PartIV.EQWSteps
import ArithmeticRigidity.PartIV.PFXChar
import ArithmeticRigidity.PartIV.ArchSignature

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQX

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## 1. `ω̃` exists (`TildeExists`) -/

/-- `ν ↦ ω(ν)` as a character of `F^×`. -/
def omegaHom {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω) : K.Fˣ →* Circle where
  toFun ν := ⟨ω (mixedEmbedding K.F (ν : K.F)), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    exact hω.2.2 _ (norm_emb_ne_zero ν.ne_zero)⟩
  map_one' := by
    apply Circle.ext
    have h := hω.2.1 (mixedEmbedding K.F (1 : K.F)) (mixedEmbedding K.F (1 : K.F))
      (norm_emb_ne_zero one_ne_zero) (norm_emb_ne_zero one_ne_zero)
    rw [← map_mul, mul_one] at h
    have h0 := infChar_ne_zero hω (norm_emb_ne_zero (K := K) (one_ne_zero (α := K.F)))
    simpa using (mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)).symm |>.symm
  map_mul' ν ν' := by
    apply Circle.ext
    simp only [Units.val_mul, map_mul]
    exact hω.2.1 _ _ (norm_emb_ne_zero ν.ne_zero) (norm_emb_ne_zero ν'.ne_zero)

theorem omegaHom_coe {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω) (ν : K.Fˣ) :
    ((omegaHom hω ν : Circle) : ℂ) = ω (mixedEmbedding K.F (ν : K.F)) := rfl

theorem omegaHom_wd {ω : mixedSpace K.F → ℂ} (hω : IsTorusChar K ω) {ν ν' : K.Fˣ}
    (h : toPrincipalIdeal (𝓞 K.F) K.F ν = toPrincipalIdeal (𝓞 K.F) K.F ν') :
    omegaHom hω.1.1 ν = omegaHom hω.1.1 ν' := by
  have h1 : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν : K.F) =
      FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν' : K.F) := by
    have := congrArg (fun I : (FractionalIdeal (𝓞 K.F)⁰ K.F)ˣ => (I : FractionalIdeal (𝓞 K.F)⁰ K.F)) h
    simp at this
    exact this
  obtain ⟨u, hu⟩ := (spanSingleton_eq_iff_unit ν.ne_zero).1 h1
  apply Circle.ext
  rw [omegaHom_coe, omegaHom_coe, hu, map_mul, hω.1.1.2.1 _ _
    (norm_emb_ne_zero (by simp)) (norm_emb_ne_zero ν.ne_zero), hω.2 u, one_mul]

/-- **`ω̃` exists**: a character of `𝕋_F` extends from the principal ideals to `I_F`. No literature:
the extension is `PFX.exists_extension` (the circle is divisible). -/
theorem tildeExists (K : CField) : TildeExists K := by
  intro ω hω
  let P := toPrincipalIdeal (𝓞 K.F) K.F
  have hch : ∀ h : P.range, ∃ ν : K.Fˣ, P ν = h := fun h => h.2
  choose rep hrep using hch
  let f : P.range →* Circle :=
    { toFun := fun h => omegaHom hω.1.1 (rep h)
      map_one' := by
        rw [← map_one (omegaHom hω.1.1)]
        exact omegaHom_wd hω (by rw [hrep, map_one]; rfl)
      map_mul' := fun a b => by
        rw [← map_mul]
        exact omegaHom_wd hω (by rw [hrep, map_mul, hrep, hrep]; rfl) }
  obtain ⟨F, hF⟩ := PFX.exists_extension P.range f
  refine ⟨fun 𝔪 => if h : 𝔪 = ⊥ then 0 else
    ((F (Units.mk0 (𝔪 : FractionalIdeal (𝓞 K.F)⁰ K.F)
      (FractionalIdeal.coeIdeal_ne_zero.2 h)) : Circle) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · intro 𝔪 𝔫 h𝔪 h𝔫
    have hmn : 𝔪 * 𝔫 ≠ ⊥ := mul_ne_zero h𝔪 h𝔫
    simp only [hmn, h𝔪, h𝔫, ↓reduceDIte]
    rw [← Circle.coe_mul, ← map_mul]
    congr 2
    exact Units.ext (FractionalIdeal.coeIdeal_mul _ _)
  · intro 𝔪 h𝔪
    simp only [h𝔪, ↓reduceDIte]
    exact Circle.norm_coe _
  · intro a ha
    have hs : Ideal.span {a} ≠ ⊥ := by simpa using ha
    simp only [hs, ↓reduceDIte]
    have hν : (a : K.F) ≠ 0 := by simpa using ha
    have hm : Units.mk0 ((Ideal.span {a} : Ideal (𝓞 K.F)) : FractionalIdeal (𝓞 K.F)⁰ K.F)
        (FractionalIdeal.coeIdeal_ne_zero.2 hs) = P (Units.mk0 (a : K.F) hν) :=
      Units.ext (by simp [P, FractionalIdeal.coeIdeal_span_singleton])
    have h1 := hF ⟨P (Units.mk0 (a : K.F) hν), ⟨_, rfl⟩⟩
    rw [hm]
    simp only at h1
    rw [h1]
    show ((omegaHom hω.1.1 (rep _) : Circle) : ℂ) = _
    rw [omegaHom_wd hω (hrep ⟨P (Units.mk0 (a : K.F) hν), ⟨_, rfl⟩⟩), omegaHom_coe]
    rfl

/-! ## 2. `χ` is a character of `I_F` -/

theorem vcount_support_finite {𝔪 : Ideal (𝓞 K.F)} (h : 𝔪 ≠ ⊥) :
    {v : PrimeF K | vcount K v 𝔪 ≠ 0}.Finite :=
  (Ideal.finite_factors h).subset fun v hv => by
    by_contra hd
    exact hv (vcount_eq_zero_of_not_le K v h fun hle => hd (Ideal.dvd_iff_le.2 hle))

theorem chiF_support {𝔪 : Ideal (𝓞 K.F)} (h : 𝔪 ≠ ⊥) :
    (Function.mulSupport fun v : PrimeF K =>
      if IsInertP K v then (-1 : ℂ) ^ vcount K v 𝔪 else 1).Finite :=
  (vcount_support_finite h).subset fun v hv => by
    intro h0
    apply hv
    simp [h0]

theorem chiF_mul {𝔪 𝔫 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) (h𝔫 : 𝔫 ≠ ⊥) :
    chiF K (𝔪 * 𝔫) = chiF K 𝔪 * chiF K 𝔫 := by
  rw [chiF_eq, chiF_eq, chiF_eq, ← finprod_mul_distrib (chiF_support h𝔪) (chiF_support h𝔫)]
  refine finprod_congr fun v => ?_
  by_cases hv : IsInertP K v
  · simp only [hv, ↓reduceIte, vcount_mul K v h𝔪 h𝔫, pow_add]
  · simp only [hv, ↓reduceIte, mul_one]

theorem norm_chiF (𝔪 : Ideal (𝓞 K.F)) : ‖chiF K 𝔪‖ = 1 := by
  rw [chiF_eq]
  refine finprod_induction (fun z : ℂ => ‖z‖ = 1) norm_one (fun x y hx hy => by
    rw [norm_mul, hx, hy, mul_one]) fun v => ?_
  by_cases hv : IsInertP K v
  · simp [hv]
  · simp [hv]

/-- **`χ` is a character of `I_F`** (multiplicative, of absolute value one), for every `K`. -/
theorem chiF_isIdealChar (K : CField) : IsIdealChar K.F (chiF K) :=
  ⟨fun _ _ h𝔪 h𝔫 => chiF_mul h𝔪 h𝔫, fun 𝔪 _ => norm_chiF 𝔪⟩

/-! ## 3. `sgn_E` on `F_ℝ^×` -/

theorem sgnEinf_eq (x : mixedSpace K.F) :
    sgnEinf K x = ∏ ρ : {ρ : InfinitePlace K.F // IsReal ρ},
      if IsEuclidean K ρ.1 then ((SignType.sign (x.1 ρ) : ℤ) : ℂ) else 1 := by
  unfold sgnEinf
  rw [← finprod_eq_prod_of_fintype]
  exact finprod_congr fun ρ => finprod_eq_if

theorem real_coord_ne_zero {x : mixedSpace K.F} (hx : mixedEmbedding.norm x ≠ 0)
    (ρ : {ρ : InfinitePlace K.F // IsReal ρ}) : x.1 ρ ≠ 0 := by
  intro h
  apply hx
  rw [mixedEmbedding.norm_eq_zero_iff]
  refine ⟨ρ.1, ?_⟩
  rw [normAtPlace_apply_of_isReal ρ.2, h, norm_zero]

theorem signC_mul_self {t : ℝ} (ht : t ≠ 0) :
    ((SignType.sign t : ℤ) : ℂ) = 1 ∨ ((SignType.sign t : ℤ) : ℂ) = -1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · right; rw [sign_neg h]; simp
  · left; rw [sign_pos h]; simp

theorem sgnEinf_isInfChar (K : CField) : IsInfChar K.F (sgnEinf K) := by
  refine ⟨?_, ?_, ?_⟩
  · have : sgnEinf K = fun x : mixedSpace K.F => ∏ ρ : {ρ : InfinitePlace K.F // IsReal ρ},
        if IsEuclidean K ρ.1 then ((SignType.sign (x.1 ρ) : ℤ) : ℂ) else 1 :=
      funext sgnEinf_eq
    rw [this]
    refine continuousOn_finsetProd _ fun ρ _ => ?_
    by_cases hρ : IsEuclidean K ρ.1
    · simp only [hρ, ↓reduceIte]
      intro x hx
      have hx0 : x.1 ρ ≠ 0 := real_coord_ne_zero hx ρ
      have h1 : ContinuousAt (fun t : ℝ => SignType.sign t) (x.1 ρ) := by
        rcases lt_or_gt_of_ne hx0 with h | h
        · exact continuousAt_sign_of_neg h
        · exact continuousAt_sign_of_pos h
      have h2 : Continuous fun s : SignType => ((s : ℤ) : ℂ) := continuous_of_discreteTopology
      have h3 : ContinuousAt (fun y : mixedSpace K.F => y.1 ρ) x :=
        ((continuous_apply ρ).comp continuous_fst).continuousAt
      exact (ContinuousAt.comp (g := fun t : ℝ => ((SignType.sign t : ℤ) : ℂ))
        (f := fun y : mixedSpace K.F => y.1 ρ)
        (ContinuousAt.comp (g := fun s : SignType => ((s : ℤ) : ℂ)) h2.continuousAt h1) h3).continuousWithinAt
    · simp only [hρ, ↓reduceIte]
      exact continuousOn_const
  · intro x y _ _
    rw [sgnEinf_eq, sgnEinf_eq, sgnEinf_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    by_cases hρ : IsEuclidean K ρ.1
    · simp only [hρ, ↓reduceIte, Prod.fst_mul, Pi.mul_apply, sign_mul]
      push_cast
      rfl
    · simp only [hρ, ↓reduceIte, mul_one]
  · intro x hx
    rw [sgnEinf_eq, norm_prod]
    refine Finset.prod_eq_one fun ρ _ => ?_
    by_cases hρ : IsEuclidean K ρ.1
    · simp only [hρ, ↓reduceIte]
      rcases signC_mul_self (real_coord_ne_zero hx ρ) with h | h <;> rw [h] <;> simp
    · simp [hρ]

/-- **The bridge `sgnE = sgnEinf ∘ mixedEmbedding`** on `F^×`. -/
theorem sgnE_eq_sgnEinf {a : K.F} (ha : a ≠ 0) : sgnE K a = sgnEinf K (mixedEmbedding K.F a) := by
  set x := mixedEmbedding K.F a with hxdef
  have hx : mixedEmbedding.norm x ≠ 0 := norm_emb_ne_zero ha
  let T : Finset {ρ : InfinitePlace K.F // IsReal ρ} :=
    Finset.univ.filter fun ρ => IsEuclidean K ρ.1 ∧ x.1 ρ < 0
  have h1 : sgnEinf K x = (-1 : ℂ) ^ T.card := by
    rw [sgnEinf_eq]
    have : ∀ ρ : {ρ : InfinitePlace K.F // IsReal ρ},
        (if IsEuclidean K ρ.1 then ((SignType.sign (x.1 ρ) : ℤ) : ℂ) else 1) =
          if IsEuclidean K ρ.1 ∧ x.1 ρ < 0 then (-1 : ℂ) else 1 := by
      intro ρ
      by_cases hρ : IsEuclidean K ρ.1
      · rcases lt_or_gt_of_ne (real_coord_ne_zero hx ρ) with h | h
        · simp [hρ, h, sign_neg h]
        · simp [hρ, not_lt.2 h.le, sign_pos h]
      · simp [hρ]
    rw [Finset.prod_congr rfl fun ρ _ => this ρ, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
  have h2 : {ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ a} = Subtype.val '' (T : Set {ρ : InfinitePlace K.F // IsReal ρ}) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, IsNormAtInf, not_forall, not_lt, Set.mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and, T]
    constructor
    · rintro ⟨h, hle⟩
      exact ⟨⟨ρ, h.1⟩, ⟨h, lt_of_le_of_ne hle (real_coord_ne_zero hx _)⟩, rfl⟩
    · rintro ⟨ρ', ⟨h, hlt⟩, rfl⟩
      exact ⟨h, hlt.le⟩
  rw [h1, sgnE, h2, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-! ## 4. `ChiSgn` and `SgnNe` -/

/-- **`ChiSgn`** from Lemma `nc:lem:hasse`(c). -/
theorem chiSgn {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (hC : LemHasseC K 𝔞) :
    ChiSgn K := fun h0 =>
  ⟨chiF_isIdealChar K, sgnEinf_isInfChar K, fun a ha => by
    rw [(hC h0).1 a ha]
    exact sgnE_eq_sgnEinf (by simpa using ha)⟩

/-- The place of `F` given by `F ⊂ ℝ`. -/
def rho0 (K : CField) : InfinitePlace K.F := InfinitePlace.mk (algebraMap K.F ℂ)

theorem rho0_isReal_emb (K : CField) : ComplexEmbedding.IsReal (algebraMap K.F ℂ) := by
  rw [ComplexEmbedding.isReal_iff]
  ext x
  exact x.2.2

/-- **`e ≥ 1`**: the place `F ⊂ ℝ` is Euclidean, because `K ⊄ ℝ`. -/
theorem rho0_isEuclidean (K : CField) : IsEuclidean K (rho0 K) := by
  refine ⟨isReal_mk_iff.2 (rho0_isReal_emb K), fun hL => ?_⟩
  have h1 := (Arch.isReal_sig_of_lorentzian K hL).1
  rw [Arch.sig, rho0, embedding_mk_eq_of_isReal (rho0_isReal_emb K)] at h1
  have h2 : ComplexEmbedding.IsReal (algebraMap K.K ℂ) := by
    rcases Arch.ext_cases K (algebraMap K.F ℂ) (algebraMap K.K ℂ) rfl with h | h
    · rw [h]; exact h1
    · rw [h]; exact (Arch.isReal_extEmb'_iff K _).2 h1
  obtain ⟨z, hz, hzim⟩ := K.not_real
  rw [ComplexEmbedding.isReal_iff] at h2
  have h3 := RingHom.congr_fun h2 ⟨z, hz⟩
  exact hzim (Complex.conj_eq_iff_im.1 h3)

/-- **`SgnNe`**: `sgn_E ≠ 1`, for every `K` (not only for `r = 0`). -/
theorem sgnNe' (K : CField) :
    ∃ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 ∧ sgnEinf K x ≠ 1 := by
  let ρ₀ : {ρ : InfinitePlace K.F // IsReal ρ} := ⟨rho0 K, (rho0_isEuclidean K).1⟩
  let x : mixedSpace K.F := (fun ρ => if ρ = ρ₀ then -1 else 1, fun _ => 1)
  have hx : mixedEmbedding.norm x ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff]
    rintro ⟨w, hw⟩
    rcases w.isReal_or_isComplex with h | h
    · rw [normAtPlace_apply_of_isReal h] at hw
      by_cases e : (⟨w, h⟩ : {ρ : InfinitePlace K.F // IsReal ρ}) = ρ₀ <;> simp [x, e] at hw
    · rw [normAtPlace_apply_of_isComplex h] at hw
      simp [x] at hw
  refine ⟨x, hx, ?_⟩
  rw [sgnEinf_eq, Finset.prod_eq_single ρ₀]
  · have : IsEuclidean K ρ₀.1 := rho0_isEuclidean K
    simp [x, this]
    norm_num
  · intro ρ _ hρ
    by_cases h : IsEuclidean K ρ.1 <;> simp [x, h, hρ]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sgnNe (K : CField) : SgnNe K := fun _ => sgnNe' K

end
end EQX
end PartIV
end ArithmeticRigidity

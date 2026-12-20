import Mathlib
import ArithmeticRigidity.PartIII.GapCMBridge

/-!
# The unit index step of Remark `qr:rem:shortgap`

`unitNormIndexCM : UnitNormIndexCM`: for a CM field `K` with `F = K ∩ ℝ`, `U = 𝒪_F^×` and Hasse
unit index `Q`, `[U : U ∩ N(K^×)] · Q ≤ 2^g`.

Proof (the paper's): `U² ⊆ N(𝒪_K^×) ⊆ U ∩ N(K^×)` and `[U : U²] ≤ 2^g` (Dirichlet: `U/{±1}` is
free of rank `g - 1`). If `Q = 2` there is a unit `ε` of `K` outside `μ_K U`; then
`N ε = ε ε̄ ∈ U` is not a square in `U`: if `ε ε̄ = η²`, then `ε/η` has absolute value `1` at
every place, so it is a root of unity (Kronecker), and `ε ∈ μ_K U`. Hence
`[U : N(𝒪_K^×)] ≤ 2^{g-1}`.
-/

open NumberField NumberField.Units NumberField.InfinitePlace

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

/-! ## The index of the squares in the unit group -/

/-- `[U : U²] ≤ 2 · 2^{rank}` (and it is finite) for a number field with `w = 2`. -/
theorem index_sq_units (L : Type*) [Field L] [NumberField L] (hT : torsionOrder L = 2) :
    (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range.index ≠ 0 ∧
      (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range.index ≤ 2 * 2 ^ rank L := by
  set S : Subgroup (𝓞 L)ˣ := (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range with hS
  set q := QuotientGroup.mk' (torsion L) with hq
  set H : Subgroup ((𝓞 L)ˣ ⧸ torsion L) := (powMonoidHom (α := (𝓞 L)ˣ ⧸ torsion L) 2).range with hH
  set C : Subgroup (𝓞 L)ˣ := H.comap q with hC
  have hHidx : H.index = 2 ^ rank L := by
    have h := AddSubgroup.index_range_nsmul (Additive ((𝓞 L)ˣ ⧸ torsion L)) 2
    rw [finrank_modTorsion] at h
    rw [← Subgroup.index_toAddSubgroup]
    exact h
  have hCidx : C.index = 2 ^ rank L := by
    rw [hC, Subgroup.index_comap_of_surjective H (QuotientGroup.mk'_surjective (torsion L)), hHidx]
  have hSC : S ≤ C := by
    rintro _ ⟨u, rfl⟩
    exact ⟨q u, by simp [powMonoidHom_apply]⟩
  have hCST : C ≤ S ⊔ torsion L := by
    intro c hc
    obtain ⟨y, hy⟩ := hc
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (torsion L) y
    have h1 : q (v ^ 2) = q c := by rw [map_pow]; exact hy
    have h2 : (v ^ 2)⁻¹ * c ∈ torsion L := QuotientGroup.eq.1 h1
    have h3 : c = v ^ 2 * ((v ^ 2)⁻¹ * c) := by group
    rw [h3]
    exact Subgroup.mul_mem_sup ⟨v, rfl⟩ h2
  have hS0 : S.index ≠ 0 := by
    have htors : IsMulTorsion ((𝓞 L)ˣ ⧸ S) := by
      intro x
      induction x using QuotientGroup.induction_on with
      | H η =>
        rw [isOfFinOrder_iff_pow_eq_one]
        refine ⟨2, by norm_num, ?_⟩
        rw [← QuotientGroup.mk_pow]
        exact (QuotientGroup.eq_one_iff _).2 ⟨η, rfl⟩
    have hfg : IsMulFG ((𝓞 L)ˣ ⧸ S) :=
      IsMulFG.of_surjective (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective _)
    have : Finite ((𝓞 L)ˣ ⧸ S) := CommGroup.finite_of_fg_isMulTorsion _ htors
    exact Subgroup.index_ne_zero_of_finite
  refine ⟨hS0, ?_⟩
  have hmul := Subgroup.relIndex_mul_index hSC
  have hT2 : S.relIndex (S ⊔ torsion L) ∣ 2 := by
    rw [Subgroup.relIndex_sup_left, ← hT]
    exact Subgroup.relIndex_dvd_card S (torsion L)
  have hne : S.relIndex (S ⊔ torsion L) ≠ 0 := fun h => by rw [h] at hT2; simp at hT2
  have hle : S.relIndex C ≤ 2 :=
    (Subgroup.relIndex_le_of_le_right hCST hne).trans (Nat.le_of_dvd two_pos hT2)
  rw [← hmul, hCidx]
  exact Nat.mul_le_mul_right _ hle

/-! ## Units of `K` fixed by conjugation are units of `F` -/

/-- An integer of `K` fixed by complex conjugation, as an integer of `F = K ∩ ℝ`. -/
noncomputable def liftF (K : CField) (x : 𝓞 K.K)
    (h : (starRingEnd ℂ) ((x : K.K) : ℂ) = ((x : K.K) : ℂ)) : 𝓞 K.F :=
  ⟨⟨((x : K.K) : ℂ), ⟨(x : K.K).2, h⟩⟩, by
    have hx : IsIntegral ℤ ((x : K.K) : ℂ) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := K.K) (B := ℂ) (x := (x : K.K))).2 (RingOfIntegers.isIntegral_coe x)
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := K.F) (B := ℂ)
      (x := (⟨((x : K.K) : ℂ), ⟨(x : K.K).2, h⟩⟩ : K.F))).1 hx⟩

theorem liftF_coe (K : CField) (x : 𝓞 K.K)
    (h : (starRingEnd ℂ) ((x : K.K) : ℂ) = ((x : K.K) : ℂ)) :
    (((liftF K x h : 𝓞 K.F) : K.F) : ℂ) = ((x : K.K) : ℂ) := rfl

theorem exists_unitF_of_conj_fixed (K : CField) (u : (𝓞 K.K)ˣ)
    (h : (starRingEnd ℂ) (((u : 𝓞 K.K) : K.K) : ℂ) = (((u : 𝓞 K.K) : K.K) : ℂ)) :
    ∃ η : (𝓞 K.F)ˣ, (((η : 𝓞 K.F) : K.F) : ℂ) = (((u : 𝓞 K.K) : K.K) : ℂ) := by
  have hmul : (((u : 𝓞 K.K) : K.K) : ℂ) * ((((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) = 1 := by
    have := congrArg (fun t : 𝓞 K.K => ((t : K.K) : ℂ)) u.mul_inv
    exact this
  have hne : (((u : 𝓞 K.K) : K.K) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : ((((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) = ((((u : 𝓞 K.K) : K.K) : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have h' : (starRingEnd ℂ) ((((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) =
      ((((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) := by
    rw [hinv, map_inv₀, h]
  refine ⟨⟨liftF K u h, liftF K (u⁻¹ : (𝓞 K.K)ˣ) h', ?_, ?_⟩, rfl⟩
  · apply RingOfIntegers.ext
    apply Subtype.ext
    show (((u : 𝓞 K.K) : K.K) : ℂ) * ((((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) = 1
    exact hmul
  · apply RingOfIntegers.ext
    apply Subtype.ext
    show ((((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) * (((u : 𝓞 K.K) : K.K) : ℂ) = 1
    rw [mul_comm]; exact hmul

/-! ## Kronecker's step -/

/-- The unit of `K` given by a unit of `F`. -/
noncomputable def unitFK (K : CField) : (𝓞 K.F)ˣ →* (𝓞 K.K)ˣ :=
  Units.map ((RingOfIntegers.mapRingHom (inclFK K : K.F →+* K.K) : 𝓞 K.F →+* 𝓞 K.K) :
    𝓞 K.F →* 𝓞 K.K)

theorem unitFK_coe (K : CField) (η : (𝓞 K.F)ˣ) :
    ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) = (((η : 𝓞 K.F) : K.F) : ℂ) := rfl

/-- If `ε ε̄ = η²` with `ε` a unit of `K` and `η` a unit of `F`, then `ε ∈ μ_K · U`. -/
theorem mem_realUnits_sup_torsion (K : CField) (hK : IsCM K) (ε : (𝓞 K.K)ˣ) (η : (𝓞 K.F)ˣ)
    (h : (((ε : 𝓞 K.K) : K.K) : ℂ) * (starRingEnd ℂ) (((ε : 𝓞 K.K) : K.K) : ℂ) =
      ((((η : 𝓞 K.F) : K.F) : ℂ)) ^ 2) :
    haveI := isCMField_of_isCM K hK
    ε ∈ IsCMField.realUnits K.K ⊔ torsion K.K := by
  have := isCMField_of_isCM K hK
  have hinj : Function.Injective (algebraMap K.K ℂ) := FaithfulSMul.algebraMap_injective K.K ℂ
  have hηreal : unitFK K η ∈ IsCMField.realUnits K.K := by
    rw [← IsCMField.unitsComplexConj_eq_self_iff]
    apply Units.ext
    apply RingOfIntegers.ext
    apply hinj
    show algebraMap K.K ℂ (IsCMField.complexConj K.K (((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) = _
    rw [IsCMField.complexEmbedding_complexConj]
    show (starRingEnd ℂ) (((η : 𝓞 K.F) : K.F) : ℂ) = (((η : 𝓞 K.F) : K.F) : ℂ)
    exact NonCM.conj_F K _
  have hprod : (((ε : 𝓞 K.K) : K.K)) * IsCMField.complexConj K.K (((ε : 𝓞 K.K) : K.K)) =
      ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) ^ 2 := by
    apply hinj
    rw [map_mul, map_pow, IsCMField.complexEmbedding_complexConj]
    exact h
  have htor : ε * (unitFK K η)⁻¹ ∈ torsion K.K := by
    rw [mem_torsion]
    intro w
    have h1 : w (((ε : 𝓞 K.K) : K.K)) ^ 2 = w ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) ^ 2 := by
      calc w (((ε : 𝓞 K.K) : K.K)) ^ 2
          = w (((ε : 𝓞 K.K) : K.K)) * w (IsCMField.complexConj K.K (((ε : 𝓞 K.K) : K.K))) := by
            rw [IsCMField.infinitePlace_complexConj, sq]
        _ = w ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) ^ 2) := by rw [← map_mul, hprod]
        _ = _ := map_pow w _ _
    have h2 : w (((ε : 𝓞 K.K) : K.K)) = w ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) :=
      (sq_eq_sq₀ (apply_nonneg w _) (apply_nonneg w _)).1 h1
    have h3 : (((ε * (unitFK K η)⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) *
        ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) = (((ε : 𝓞 K.K) : K.K)) := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel_right]
    have h4 := congrArg w h3
    rw [map_mul, h2] at h4
    have hne : w ((((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) ≠ 0 := by
      rw [map_ne_zero]
      exact RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)
    exact mul_right_cancel₀ hne (h4.trans (one_mul _).symm)
  have : ε = unitFK K η * (ε * (unitFK K η)⁻¹) := by
    rw [mul_comm, inv_mul_cancel_right]
  rw [this]
  exact Subgroup.mul_mem_sup hηreal htor

/-! ## The unit index step -/

/-- **The unit index step of Remark `qr:rem:shortgap`**: `[U : U ∩ N(K^×)] · Q ≤ 2^g`. -/
theorem unitNormIndexCM : UnitNormIndexCM := by
  intro K hK
  have := isCMField_of_isCM K hK
  set S : Subgroup (𝓞 K.F)ˣ := (powMonoidHom 2 : (𝓞 K.F)ˣ →* (𝓞 K.F)ˣ).range with hS
  have hT : torsionOrder K.F = 2 :=
    torsionOrder_eq_two_of_nrRealPlaces_pos (by rw [nrRealPlaces_F K hK]; exact degF_pos K)
  have hrk : rank K.F + 1 = degF K := by
    have h3 := card_eq_nrRealPlaces_add_nrComplexPlaces K.F
    have h4 : nrComplexPlaces K.F = 0 := hK.2
    rw [nrRealPlaces_F K hK, h4, add_zero] at h3
    have := degF_pos K
    unfold rank
    omega
  obtain ⟨hS0, hSle⟩ := index_sq_units K.F hT
  have hSle' : S.index ≤ 2 ^ degF K := by
    rw [← hrk, pow_succ, mul_comm]; exact hSle
  have hSW : S ≤ NonCM.normUnitUnits K := by
    rintro _ ⟨η, rfl⟩
    exact NonCM.sq_mem_normUnitUnits K η
  have hmul := Subgroup.relIndex_mul_index hSW
  have hW0 : (NonCM.normUnitUnits K).index ≠ 0 := NonCM.normUnitUnits_index_ne_zero K
  have hVW : (NonCM.normFieldUnits K).index ≤ (NonCM.normUnitUnits K).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) (Subgroup.index_dvd_of_le (NonCM.normUnitUnits_le K))
  have hrel0 : S.relIndex (NonCM.normUnitUnits K) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact hS0 hmul.symm
  rcases hasseQ_eq_one_or_two K hK with hQ | hQ
  · rw [hQ, mul_one]
    calc (NonCM.normFieldUnits K).index ≤ (NonCM.normUnitUnits K).index := hVW
      _ ≤ S.relIndex (NonCM.normUnitUnits K) * (NonCM.normUnitUnits K).index :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hrel0)
      _ = S.index := hmul
      _ ≤ 2 ^ degF K := hSle'
  · rw [hQ]
    -- a unit of `K` outside `μ_K U`
    have hne : IsCMField.realUnits K.K ⊔ torsion K.K ≠ ⊤ := by
      intro htop
      have h1 : (IsCMField.realUnits K.K ⊔ torsion K.K).index = 1 := by
        rw [htop]; exact Subgroup.index_top
      have h2 : (IsCMField.realUnits K.K ⊔ torsion K.K).index = 2 := hQ
      omega
    obtain ⟨ε, hε⟩ : ∃ ε : (𝓞 K.K)ˣ, ε ∉ IsCMField.realUnits K.K ⊔ torsion K.K := by
      by_contra hcon
      push Not at hcon
      exact hne (eq_top_iff.2 fun x _ => hcon x)
    -- its norm, as a unit of `F`
    have e1 : ((((ε * IsCMField.unitsComplexConj K.K ε : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) =
        (((ε : 𝓞 K.K) : K.K) : ℂ) * (starRingEnd ℂ) (((ε : 𝓞 K.K) : K.K) : ℂ) := by
      have hc := IsCMField.complexEmbedding_complexConj K.K (algebraMap K.K ℂ) (((ε : 𝓞 K.K) : K.K))
      show (((ε : 𝓞 K.K) : K.K) : ℂ) *
        algebraMap K.K ℂ (IsCMField.complexConj K.K (((ε : 𝓞 K.K) : K.K))) = _
      rw [hc]
      rfl
    have hfix : (starRingEnd ℂ) ((((ε * IsCMField.unitsComplexConj K.K ε : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ)
        = ((((ε * IsCMField.unitsComplexConj K.K ε : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) : ℂ) := by
      rw [e1, map_mul, Complex.conj_conj, mul_comm]
    obtain ⟨v, hv⟩ := exists_unitF_of_conj_fixed K _ hfix
    rw [e1] at hv
    have hvW : v ∈ NonCM.normUnitUnits K := by
      refine ⟨ε, ?_⟩
      apply Units.ext
      show (((ε : 𝓞 K.K) : K.K) : ℂ) * (starRingEnd ℂ) (((ε : 𝓞 K.K) : K.K) : ℂ) =
        (((v : 𝓞 K.F) : K.F) : ℂ)
      exact hv.symm
    have hvS : v ∉ S := by
      rintro ⟨η, hη⟩
      apply hε
      apply mem_realUnits_sup_torsion K hK ε η
      rw [← hv, ← hη]
      rfl
    have hrel1 : S.relIndex (NonCM.normUnitUnits K) ≠ 1 := by
      intro h1
      exact hvS (Subgroup.relIndex_eq_one.1 h1 hvW)
    have hrel2 : 2 ≤ S.relIndex (NonCM.normUnitUnits K) := by omega
    calc (NonCM.normFieldUnits K).index * 2 ≤ (NonCM.normUnitUnits K).index * 2 :=
        Nat.mul_le_mul_right _ hVW
      _ ≤ S.relIndex (NonCM.normUnitUnits K) * (NonCM.normUnitUnits K).index := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hrel2
      _ = S.index := hmul
      _ ≤ 2 ^ degF K := hSle'

/-- Lemma `qr:lem:52`, sharpened (`Q · 2^r · h_F ≤ 2 h_K`), from Chevalley's formula alone. -/
theorem genusBound (hCh : NonCM.ChevalleyAmbiguous) : GenusBound :=
  genusBound_of_chevalley hCh unitNormIndexCM

/-- **The CM gap** from Chevalley's ambiguous class number formula, the monotonicity (Ξ),
`ζ_F(2) ≤ ζ(2)^g`, Dedekind's discriminant theorem, and the numerical statement for the three
fields `ℚ(ζ₈)`, `ℚ(ζ₅)`, `ℚ(ζ₁₂)`. -/
theorem cmGap_of_classical (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) (hCyc : QuarticCyclotomicResidue) :
    CMGap :=
  cmGap_of_literature hCh hΞ hζ hD unitNormIndexCM hCyc

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIII
#print axioms unitNormIndexCM
#print axioms cmGap_of_classical
end AxiomCheck

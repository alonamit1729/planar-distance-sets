/-
Part IV, Section `nc:sub:setting`, for a `CField` `K` and `F = K ∩ ℝ`: the infinite places of `K`
over those of `F`.

* `conjK`     : complex conjugation `τ` on `K`.
* `res w`     : the place of `F` below the place `w` of `K`; `tw w = w ∘ τ`.
* `IsFix w`   : `w ∘ τ = w`; these are the places of `K` above the Euclidean places of `F`
                (`w` complex, `res w` real; `mult w = 2`, `mult (res w) = 1`). At the other
                places `mult (res w) = mult w`.
* `InS w`     : a transversal of the pairs `{w, w ∘ τ}` of places that are not fixed (the
                paper's choice of `σ_ρ` among `σ_ρ, σ'_ρ`); `SPl K` is its type.
* `lift ρ`    : the place of `K` above `ρ` that is fixed or in the transversal.
* `colEquiv`  : `{ρ ≠ ρ₁} ⊕ S ≃ {w ≠ w₁}` (`w₁` the place of the inclusion `K ⊂ ℂ`, which is
                Euclidean): `ρ ↦ lift ρ`, `σ ↦ σ ∘ τ`.
* `rank_K_eq` : `rank 𝒪_K^× = rank 𝒪_F^× + |S|`; `card_SPl`, `card_SReal`, `card_SComplex`:
                `|S| = l + s`, with `l` real and `s` complex places.

No `sorry`. ISSUES: none (the transversal is chosen by an arbitrary enumeration of the places).
-/
import Mathlib
import ArithmeticRigidity.PartIII.GapNonCMSignature

open NumberField NumberField.InfinitePlace

namespace ArithmeticRigidity
namespace PartIII
namespace Reg

attribute [local instance] numberField_K numberField_F

local notation "cj" => starRingEnd ℂ

variable (K : CField)

/-- Complex conjugation on `K`. -/
noncomputable def conjK : K.K →+* K.K where
  toFun z := ⟨cj (z : ℂ), K.conj_mem _ z.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem conjK_coe (z : K.K) : ((conjK K z : K.K) : ℂ) = cj (z : ℂ) := rfl

theorem conjK_conjK (z : K.K) : conjK K (conjK K z) = z := Subtype.ext (by simp)

theorem conjK_comp : (conjK K).comp (conjK K) = RingHom.id _ := RingHom.ext (conjK_conjK K)

theorem conjK_incl (a : K.F) : conjK K (NonCM.inclFK K a) = NonCM.inclFK K a :=
  Subtype.ext (NonCM.conj_F K a)

/-- The inclusion `F → K` as a ring homomorphism. -/
noncomputable abbrev incl : K.F →+* K.K := (NonCM.inclFK K : K.F →+* K.K)

theorem conjK_comp_incl : (conjK K).comp (incl K) = incl K := RingHom.ext (conjK_incl K)

variable {K}

/-- The place of `F` below a place of `K`. -/
noncomputable def res (w : InfinitePlace K.K) : InfinitePlace K.F := w.comap (incl K)

/-- The place `w ∘ τ`. -/
noncomputable def tw (w : InfinitePlace K.K) : InfinitePlace K.K := w.comap (conjK K)

theorem tw_tw (w : InfinitePlace K.K) : tw (tw w) = w := by
  unfold tw
  rw [← comap_comp, conjK_comp, comap_id]

theorem res_tw (w : InfinitePlace K.K) : res (tw w) = res w := by
  unfold res tw
  rw [← comap_comp, conjK_comp_incl]

theorem res_apply (w : InfinitePlace K.K) (a : K.F) : res w a = w (NonCM.inclFK K a) := rfl

theorem tw_apply (w : InfinitePlace K.K) (z : K.K) : tw w z = w (conjK K z) := rfl

theorem tw_injective : Function.Injective (tw : InfinitePlace K.K → InfinitePlace K.K) :=
  fun a b h => by rw [← tw_tw a, h, tw_tw]

/-- Two embeddings of `K` that agree on `F` are equal or differ by `τ`. -/
theorem emb_eq_or (φ ψ : K.K →+* ℂ) (h : ∀ a : K.F, φ (NonCM.inclFK K a) = ψ (NonCM.inclFK K a)) :
    ψ = φ ∨ ψ = φ.comp (conjK K) := by
  obtain ⟨z, hz⟩ := NonCM.exists_nonreal K
  rcases NonCM.emb_root z h with h1 | h1
  · exact Or.inl (NonCM.emb_ext hz h h1.symm).symm
  · right
    have e : NonCM.inclFK K (NonCM.trF z) = z + conjK K z := Subtype.ext rfl
    refine (NonCM.emb_ext hz (φ := φ.comp (conjK K)) (φ' := ψ) ?_ ?_).symm
    · intro a
      rw [RingHom.comp_apply, conjK_incl, h]
    · rw [h1, e, map_add, RingHom.comp_apply]; ring

/-- The places of `K` above a place of `F` are `w` and `w ∘ τ`. -/
theorem eq_or_eq_tw_of_res_eq {w₁ w₂ : InfinitePlace K.K} (h : res w₁ = res w₂) :
    w₂ = w₁ ∨ w₂ = tw w₁ := by
  have key : ∀ φ : K.K →+* ℂ, (∀ a : K.F, φ (NonCM.inclFK K a) = w₂.embedding (NonCM.inclFK K a)) →
      w₂ = mk φ ∨ w₂ = tw (mk φ) := by
    intro φ hφ
    rcases emb_eq_or φ w₂.embedding hφ with h1 | h1
    · left; rw [← h1, mk_embedding]
    · right
      show w₂ = (mk φ).comap (conjK K)
      rw [comap_mk, ← h1, mk_embedding]
  have h' : mk (w₁.embedding.comp (incl K)) = mk (w₂.embedding.comp (incl K)) := by
    rw [← comap_mk, ← comap_mk, mk_embedding, mk_embedding]; exact h
  rcases mk_eq_iff.1 h' with h1 | h1
  · have := key w₁.embedding (fun a => RingHom.congr_fun h1 a)
    rwa [mk_embedding] at this
  · have := key (ComplexEmbedding.conjugate w₁.embedding) (fun a => RingHom.congr_fun h1 a)
    rwa [mk_conjugate_eq, mk_embedding] at this

theorem res_surjective : Function.Surjective (res : InfinitePlace K.K → InfinitePlace K.F) := by
  let : Algebra K.F K.K := (incl K).toAlgebra
  have : Algebra.IsAlgebraic K.F K.K := by
    have : FiniteDimensional ℚ K.K := K.finite
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
    obtain ⟨p, hp0, hp⟩ := hx
    refine ⟨p.map (algebraMap ℚ K.F), (Polynomial.map_ne_zero_iff (algebraMap ℚ K.F).injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hp
    convert hp using 2
    exact RingHom.ext fun q => by simp
  exact comap_surjective (k := K.F) (K := K.K)

/-- `w ∘ τ = w`: the places above the Euclidean places of `F`. -/
def IsFix (w : InfinitePlace K.K) : Prop := tw w = w

theorem embedding_comp_conjK_ne (φ : K.K →+* ℂ) : φ.comp (conjK K) ≠ φ := by
  obtain ⟨z, hz⟩ := NonCM.exists_nonreal K
  intro h
  have := RingHom.congr_fun h z
  rw [RingHom.comp_apply] at this
  exact hz (congrArg Subtype.val (φ.injective this))

theorem not_isFix_of_isReal {w : InfinitePlace K.K} (hw : IsReal w) : ¬ IsFix w := by
  intro h
  have hφ := isReal_iff.1 hw
  have h1 : mk (w.embedding.comp (conjK K)) = mk w.embedding := by
    rw [← comap_mk, mk_embedding]; exact h
  rcases mk_eq_iff.1 h1 with h2 | h2
  · exact embedding_comp_conjK_ne _ h2
  · have h3 : ComplexEmbedding.conjugate (w.embedding.comp (conjK K)) = w.embedding.comp (conjK K) := by
      ext x
      exact NonCM.isReal_apply hφ _
    rw [h3] at h2
    exact embedding_comp_conjK_ne _ h2

theorem isFix_of_isComplex_of_isReal {w : InfinitePlace K.K} (hw : IsComplex w)
    (hr : IsReal (res w)) : IsFix w := by
  have hφ := isComplex_iff.1 hw
  have h1 : ComplexEmbedding.IsReal (w.embedding.comp (incl K)) := by
    have : IsReal (mk (w.embedding.comp (incl K))) := by
      rw [← comap_mk, mk_embedding]; exact hr
    exact isReal_of_mk_isReal this
  rcases emb_eq_or w.embedding (ComplexEmbedding.conjugate w.embedding)
      (fun a => (NonCM.isReal_apply h1 a).symm) with h2 | h2
  · exact absurd (ComplexEmbedding.isReal_iff.2 h2) hφ
  · show w.comap (conjK K) = w
    conv_lhs => rw [← mk_embedding w]
    rw [comap_mk, ← h2, mk_conjugate_eq, mk_embedding]

theorem not_isFix_of_isComplex_res {w : InfinitePlace K.K} (hr : IsComplex (res w)) :
    ¬ IsFix w := by
  intro h
  have h1 : mk (w.embedding.comp (conjK K)) = mk w.embedding := by
    rw [← comap_mk, mk_embedding]; exact h
  have hnr : ¬ ComplexEmbedding.IsReal (w.embedding.comp (incl K)) := by
    have : IsComplex (mk (w.embedding.comp (incl K))) := by
      rw [← comap_mk, mk_embedding]; exact hr
    exact not_isReal_of_mk_isComplex this
  rcases mk_eq_iff.1 h1 with h2 | h2
  · exact embedding_comp_conjK_ne _ h2
  · apply hnr
    rw [ComplexEmbedding.isReal_iff]
    ext a
    have := RingHom.congr_fun h2 (NonCM.inclFK K a)
    rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, conjK_incl] at this
    exact this

theorem isReal_res_of_isReal {w : InfinitePlace K.K} (hw : IsReal w) : IsReal (res w) :=
  IsReal.comap _ hw

theorem mult_of_isFix {w : InfinitePlace K.K} (h : IsFix w) : mult w = 2 ∧ mult (res w) = 1 := by
  have h1 : ¬ IsReal w := fun hr => not_isFix_of_isReal hr h
  have h2 : IsReal (res w) := by
    rw [← not_isComplex_iff_isReal]
    exact fun hc => not_isFix_of_isComplex_res hc h
  exact ⟨by simp [mult, h1], by simp [mult, h2]⟩

theorem mult_res_of_not_isFix {w : InfinitePlace K.K} (h : ¬ IsFix w) : mult (res w) = mult w := by
  by_cases hw : IsReal w
  · simp [mult, hw, isReal_res_of_isReal hw]
  · have hc : ¬ IsReal (res w) := fun hr => h (isFix_of_isComplex_of_isReal (not_isReal_iff_isComplex.1 hw) hr)
    simp [mult, hw, hc]

/-- The place of the inclusion `K ⊂ ℂ`. -/
noncomputable def w₁ (K : CField) : InfinitePlace K.K := mk (algebraMap K.K ℂ)

theorem isFix_w₁ : IsFix (w₁ K) := by
  show (mk (algebraMap K.K ℂ)).comap (conjK K) = mk (algebraMap K.K ℂ)
  rw [comap_mk, ← mk_conjugate_eq]
  congr 1
  ext z
  simp [ComplexEmbedding.conjugate_coe_eq]

/-! ## The transversal -/

/-- An enumeration of the places of `K`. -/
noncomputable def enum (K : CField) :
    InfinitePlace K.K ≃ Fin (Fintype.card (InfinitePlace K.K)) := Fintype.equivFin _

/-- The transversal of the pairs `{w, w ∘ τ}`, `w ∘ τ ≠ w`. -/
def InS (w : InfinitePlace K.K) : Prop := enum K w < enum K (tw w)

/-- Fixed or in the transversal. -/
def Pref (w : InfinitePlace K.K) : Prop := enum K w ≤ enum K (tw w)

theorem pref_iff {w : InfinitePlace K.K} : Pref w ↔ IsFix w ∨ InS w := by
  unfold Pref IsFix InS
  rw [le_iff_eq_or_lt, (enum K).apply_eq_iff_eq, eq_comm]

theorem not_inS_of_isFix {w : InfinitePlace K.K} (h : IsFix w) : ¬ InS w := by
  unfold InS; rw [h]; exact lt_irrefl _

theorem not_isFix_of_inS {w : InfinitePlace K.K} (h : InS w) : ¬ IsFix w :=
  fun h' => not_inS_of_isFix h' h

theorem pref_of_inS {w : InfinitePlace K.K} (h : InS w) : Pref w := pref_iff.2 (Or.inr h)

theorem pref_of_isFix {w : InfinitePlace K.K} (h : IsFix w) : Pref w := pref_iff.2 (Or.inl h)

theorem inS_tw_of_not_pref {w : InfinitePlace K.K} (h : ¬ Pref w) : InS (tw w) := by
  unfold InS; rw [tw_tw]; exact not_le.1 h

theorem not_pref_tw_of_inS {w : InfinitePlace K.K} (h : InS w) : ¬ Pref (tw w) := by
  unfold Pref; rw [tw_tw]; exact not_le.2 h

theorem pref_unique {w₁ w₂ : InfinitePlace K.K} (h1 : Pref w₁) (h2 : Pref w₂)
    (h : res w₁ = res w₂) : w₁ = w₂ := by
  rcases eq_or_eq_tw_of_res_eq h with h3 | h3
  · exact h3.symm
  · subst h3
    unfold Pref at h1 h2
    rw [tw_tw] at h2
    have := le_antisymm h1 h2
    exact (enum K).injective this

theorem exists_pref (ρ : InfinitePlace K.F) : ∃ w : InfinitePlace K.K, Pref w ∧ res w = ρ := by
  obtain ⟨w, rfl⟩ := res_surjective ρ
  by_cases h : Pref w
  · exact ⟨w, h, rfl⟩
  · exact ⟨tw w, pref_of_inS (inS_tw_of_not_pref h), res_tw w⟩

/-- The place of `K` above `ρ` that is fixed or in the transversal (the paper's `σ_ρ`). -/
noncomputable def lift (ρ : InfinitePlace K.F) : InfinitePlace K.K :=
  Classical.choose (exists_pref ρ)

theorem pref_lift (ρ : InfinitePlace K.F) : Pref (lift ρ) := (Classical.choose_spec (exists_pref ρ)).1

@[simp] theorem res_lift (ρ : InfinitePlace K.F) : res (lift ρ) = ρ :=
  (Classical.choose_spec (exists_pref ρ)).2

theorem lift_res {w : InfinitePlace K.K} (h : Pref w) : lift (res w) = w :=
  pref_unique (pref_lift _) h (res_lift _)

variable (K) in
/-- The type of the transversal. -/
abbrev SPl : Type := {w : InfinitePlace K.K // InS w}

variable (K) in
/-- The place of the inclusion `F ⊂ ℝ`. -/
noncomputable def ρ₁ : InfinitePlace K.F := res (w₁ K)

theorem lift_ρ₁ : lift (ρ₁ K) = w₁ K := lift_res (pref_of_isFix isFix_w₁)

/-- `ρ ↦ σ_ρ`, `σ ↦ σ ∘ τ`. -/
noncomputable def colFun :
    {ρ : InfinitePlace K.F // ρ ≠ ρ₁ K} ⊕ SPl K → {w : InfinitePlace K.K // w ≠ w₁ K}
  | Sum.inl ρ => ⟨lift ρ.1, fun h => ρ.2 (by rw [← res_lift ρ.1, h]; rfl)⟩
  | Sum.inr σ => ⟨tw σ.1, fun h => not_isFix_of_inS σ.2 (by
      have : σ.1 = w₁ K := by rw [← tw_tw σ.1, h]; exact isFix_w₁
      rw [this]; exact isFix_w₁)⟩

theorem colFun_bijective : Function.Bijective (colFun (K := K)) := by
  constructor
  · rintro (ρ | σ) (ρ' | σ') h
    · have h1 : lift ρ.1 = lift ρ'.1 := congrArg Subtype.val h
      have h2 := congrArg res h1
      rw [res_lift, res_lift] at h2
      exact congrArg Sum.inl (Subtype.ext h2)
    · have h1 : lift ρ.1 = tw σ'.1 := congrArg Subtype.val h
      exact absurd (h1 ▸ pref_lift ρ.1) (not_pref_tw_of_inS σ'.2)
    · have h1 : tw σ.1 = lift ρ'.1 := congrArg Subtype.val h
      exact absurd (h1 ▸ pref_lift ρ'.1) (not_pref_tw_of_inS σ.2)
    · have h1 : tw σ.1 = tw σ'.1 := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext (tw_injective h1))
  · rintro ⟨w, hw⟩
    by_cases h : Pref w
    · refine ⟨Sum.inl ⟨res w, fun h' => hw ?_⟩, Subtype.ext (lift_res h)⟩
      exact pref_unique h (pref_of_isFix isFix_w₁) h'
    · exact ⟨Sum.inr ⟨tw w, inS_tw_of_not_pref h⟩, Subtype.ext (tw_tw w)⟩

variable (K) in
/-- The places of `K` other than `w₁`: `{ρ ≠ ρ₁} ⊕ S ≃ {w ≠ w₁}`. -/
noncomputable def colEquiv :
    {ρ : InfinitePlace K.F // ρ ≠ ρ₁ K} ⊕ SPl K ≃ {w : InfinitePlace K.K // w ≠ w₁ K} :=
  Equiv.ofBijective colFun colFun_bijective

@[simp] theorem colEquiv_inl (ρ : {ρ : InfinitePlace K.F // ρ ≠ ρ₁ K}) :
    (colEquiv K (Sum.inl ρ)).1 = lift ρ.1 := rfl

@[simp] theorem colEquiv_inr (σ : SPl K) : (colEquiv K (Sum.inr σ)).1 = tw σ.1 := rfl

/-! ## Counting -/

open scoped Classical in
variable (K) in
theorem rank_K_eq : Units.rank K.K = Units.rank K.F + Fintype.card (SPl K) := by
  have h := Fintype.card_congr (colEquiv K)
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl] at h
  simp only [Fintype.card_unique] at h
  have h1 : 0 < Fintype.card (InfinitePlace K.F) := Fintype.card_pos
  unfold Units.rank
  omega

open scoped Classical in
variable (K) in
theorem card_SPl : Fintype.card (SPl K) = sigL K + sigS K := by
  have h := rank_K_eq K
  obtain ⟨h1, h2, h3, h4⟩ := NonCM.signature_facts K
  have h5 := card_eq_nrRealPlaces_add_nrComplexPlaces K.K
  have h6 := card_eq_nrRealPlaces_add_nrComplexPlaces K.F
  have h7 : nrComplexPlaces K.F = sigS K := rfl
  unfold Units.rank at h
  omega

open scoped Classical in
variable (K) in
theorem card_SComplex : Fintype.card {σ : SPl K // IsComplex σ.1} = sigS K := by
  show _ = Fintype.card {ρ : InfinitePlace K.F // IsComplex ρ}
  have hc : ∀ σ : SPl K, IsComplex σ.1 → IsComplex (res σ.1) := by
    intro σ hσ
    have h := mult_res_of_not_isFix (not_isFix_of_inS σ.2)
    by_contra hr
    rw [not_isComplex_iff_isReal] at hr
    have h1 : ¬ IsReal σ.1 := not_isReal_iff_isComplex.2 hσ
    simp [mult, hr, h1] at h
  refine Fintype.card_congr (Equiv.ofBijective
    (fun σ : {σ : SPl K // IsComplex σ.1} => (⟨res σ.1.1, hc σ.1 σ.2⟩ : {ρ : InfinitePlace K.F // IsComplex ρ}))
    ⟨?_, ?_⟩)
  · intro σ σ' h
    have h1 : res σ.1.1 = res σ'.1.1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (pref_unique (pref_of_inS σ.1.2) (pref_of_inS σ'.1.2) h1))
  · rintro ⟨ρ, hρ⟩
    have hres : IsComplex (res (lift ρ)) := by rw [res_lift]; exact hρ
    have h1 : InS (lift ρ) :=
      (pref_iff.1 (pref_lift ρ)).resolve_left (not_isFix_of_isComplex_res hres)
    exact ⟨⟨⟨lift ρ, h1⟩, IsComplex.of_comap _ hres⟩, Subtype.ext (res_lift ρ)⟩

open scoped Classical in
variable (K) in
theorem card_SReal : Fintype.card {σ : SPl K // IsReal σ.1} = sigL K := by
  have h1 : Fintype.card {σ : SPl K // IsReal σ.1} = Fintype.card {σ : SPl K // ¬ IsComplex σ.1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun σ => not_isComplex_iff_isReal.symm)
  rw [h1, Fintype.card_subtype_compl, card_SComplex, card_SPl]
  omega

end Reg
end PartIII
end ArithmeticRigidity

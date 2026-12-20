/-
# Part IV, Section `nc:sub:setting`: the infinite places of `K` over those of `F`

For a `CField` `K` with `F = K ∩ ℝ` and an embedding `ψ : F → ℂ`, the embeddings of `K` that
extend `ψ` are exactly `σ = extEmb K ψ` and `σ' = extEmb' K ψ = σ ∘ τ`, and they are different
(`ext_cases`, `extEmb_ne`). Consequently:

* over a **Lorentzian** place `ρ` of `F` lie two real places of `K`, `mk σ_ρ ≠ mk σ'_ρ`;
* over a **Euclidean** place lies one complex place, and `σ'_ρ = conj ∘ σ_ρ`;
* over a **complex** place of `F` lie two complex places `mk σ_ρ`, `mk σ'_ρ`.

This is made precise as two bijections of index types (`realEquiv`, `complexEquiv`):
`IdxL ⊕ IdxL ≃ {real places of K}` and `(IdxE ⊕ IdxS) ⊕ IdxS ≃ {complex places of K}`.

Main result: **`signatureAgrees K : SignatureAgrees K`** for every `K : CField`: the numbers
`numE`, `numL`, `numS` of Euclidean, Lorentzian and complex places of `F` (`Setting.lean`) are
`sigE`, `sigL`, `sigS` of `PartIII/Statements.lean`, and `r₁(K) = 2l`, `r₂(K) = e + 2s`.
(`SettingGauss.lean` had this for `ℚ(i)` only.) It uses `PartIII.NonCM.signature_facts`.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.Setting
import ArithmeticRigidity.PartIII.GapNonCMSignature

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Arch

open PartIII

attribute [local instance] numberField_K numberField_F

local notation "cj" => starRingEnd ℂ

variable (K : CField)

/-! ## The two extensions of an embedding of `F` -/

theorem extEmb_incl (ψ : K.F →+* ℂ) (a : K.F) : extEmb K ψ (incl K a) = ψ a :=
  RingHom.congr_fun (extEmb_comp K ψ) a

theorem extEmb'_apply (ψ : K.F →+* ℂ) (z : K.K) : extEmb' K ψ z = extEmb K ψ (tau K z) := rfl

theorem extEmb'_incl (ψ : K.F →+* ℂ) (a : K.F) : extEmb' K ψ (incl K a) = ψ a := by
  rw [extEmb'_apply, tau_incl, extEmb_incl]

theorem extEmb'_comp (ψ : K.F →+* ℂ) : (extEmb' K ψ).comp (incl K) = ψ :=
  RingHom.ext fun a => extEmb'_incl K ψ a

/-- The two extensions are different. -/
theorem extEmb_ne (ψ : K.F →+* ℂ) : extEmb K ψ ≠ extEmb' K ψ := by
  obtain ⟨z, hz⟩ := NonCM.exists_nonreal K
  intro h
  have h1 : extEmb K ψ z = extEmb K ψ (tau K z) := RingHom.congr_fun h z
  have h2 : z = tau K z := (extEmb K ψ).injective h1
  exact hz (congrArg (fun x : K.K => (x : ℂ)) h2).symm

/-- **An embedding of `K` that extends `ψ` is `σ_ψ` or `σ'_ψ`.** -/
theorem ext_cases (ψ : K.F →+* ℂ) (φ : K.K →+* ℂ) (h : φ.comp (incl K) = ψ) :
    φ = extEmb K ψ ∨ φ = extEmb' K ψ := by
  obtain ⟨z, hz⟩ := NonCM.exists_nonreal K
  have hφ : ∀ a : K.F, φ (NonCM.inclFK K a) = ψ a := fun a => RingHom.congr_fun h a
  have h1 : ∀ a : K.F, extEmb K ψ (NonCM.inclFK K a) = φ (NonCM.inclFK K a) := fun a => by
    rw [hφ]; exact extEmb_incl K ψ a
  rcases NonCM.emb_root z h1 with h2 | h2
  · exact Or.inl (NonCM.emb_ext hz (fun a => (h1 a).symm) h2)
  · refine Or.inr (NonCM.emb_ext hz (fun a => ?_) ?_)
    · rw [hφ]; exact (extEmb'_incl K ψ a).symm
    · have ht : tau K z = NonCM.inclFK K (NonCM.trF z) - z := Subtype.ext (by
        show cj (z : ℂ) = ((z : ℂ) + cj (z : ℂ)) - (z : ℂ)
        ring)
      rw [h2, extEmb'_apply, ht, map_sub]

theorem conjugate_comp_incl (φ : K.K →+* ℂ) :
    (ComplexEmbedding.conjugate φ).comp (incl K) = ComplexEmbedding.conjugate (φ.comp (incl K)) :=
  rfl

theorem isReal_extEmb'_iff (ψ : K.F →+* ℂ) :
    ComplexEmbedding.IsReal (extEmb' K ψ) ↔ ComplexEmbedding.IsReal (extEmb K ψ) := by
  rw [ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext z
    have := RingHom.congr_fun h (tau K z)
    simpa [ComplexEmbedding.conjugate_coe_eq, extEmb'_apply] using this
  · intro h
    ext z
    have := RingHom.congr_fun h (tau K z)
    simpa [ComplexEmbedding.conjugate_coe_eq, extEmb'_apply] using this

/-- A real embedding of `K` restricts to a real embedding of `F`. -/
theorem isReal_comp_incl {φ : K.K →+* ℂ} (h : ComplexEmbedding.IsReal φ) :
    ComplexEmbedding.IsReal (φ.comp (incl K)) := by
  rw [ComplexEmbedding.isReal_iff] at h ⊢
  rw [← conjugate_comp_incl, h]

/-! ## The three kinds of places -/

/-- `σ_ρ` and `σ'_ρ` for a place `ρ` of `F`. -/
noncomputable def sig (ρ : InfinitePlace K.F) : K.K →+* ℂ := extEmb K ρ.embedding

noncomputable def sig' (ρ : InfinitePlace K.F) : K.K →+* ℂ := extEmb' K ρ.embedding

theorem mk_sig_comap (ρ : InfinitePlace K.F) : (mk (sig K ρ)).comap (incl K) = ρ := by
  rw [comap_mk, sig, extEmb_comp, mk_embedding]

/-- Over a Lorentzian place both extensions are real. -/
theorem isReal_sig_of_lorentzian {ρ : InfinitePlace K.F} (h : IsLorentzian K ρ) :
    ComplexEmbedding.IsReal (sig K ρ) ∧ ComplexEmbedding.IsReal (sig' K ρ) := by
  obtain ⟨w, hw, hwρ⟩ := h
  have hφ : ComplexEmbedding.IsReal w.embedding := isReal_iff.1 hw
  have hψ : ComplexEmbedding.IsReal (w.embedding.comp (incl K)) := isReal_comp_incl K hφ
  have h1 : mk (w.embedding.comp (incl K)) = ρ := by rw [← comap_mk, mk_embedding, hwρ]
  have h2 : w.embedding.comp (incl K) = ρ.embedding := by
    rw [← h1, embedding_mk_eq_of_isReal hψ]
  have key : ComplexEmbedding.IsReal (sig K ρ) := by
    rcases ext_cases K _ _ h2 with h3 | h3
    · rw [sig, ← h3]; exact hφ
    · rw [sig, ← isReal_extEmb'_iff, ← h3]; exact hφ
  exact ⟨key, (isReal_extEmb'_iff K _).2 key⟩

theorem isLorentzian_of_isReal_sig {ρ : InfinitePlace K.F}
    (h : ComplexEmbedding.IsReal (sig K ρ)) : IsLorentzian K ρ :=
  ⟨mk (sig K ρ), isReal_mk_iff.2 h, mk_sig_comap K ρ⟩

theorem isReal_of_lorentzian {ρ : InfinitePlace K.F} (h : IsLorentzian K ρ) : IsReal ρ := by
  have h1 := isReal_comp_incl K (isReal_sig_of_lorentzian K h).1
  rw [sig, extEmb_comp] at h1
  exact isReal_iff.2 h1

/-- Over a Euclidean place the extensions are not real and are conjugate. -/
theorem sig_of_euclidean {ρ : InfinitePlace K.F} (hρ : IsReal ρ) (h : ¬ IsLorentzian K ρ) :
    ¬ ComplexEmbedding.IsReal (sig K ρ) ∧ ComplexEmbedding.conjugate (sig K ρ) = sig' K ρ := by
  have h1 : ¬ ComplexEmbedding.IsReal (sig K ρ) := fun h' => h (isLorentzian_of_isReal_sig K h')
  refine ⟨h1, ?_⟩
  have h2 : (ComplexEmbedding.conjugate (sig K ρ)).comp (incl K) = ρ.embedding := by
    rw [conjugate_comp_incl, sig, extEmb_comp]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 hρ)
  rcases ext_cases K _ _ h2 with h3 | h3
  · exact absurd (ComplexEmbedding.isReal_iff.2 h3) h1
  · exact h3

/-- Over a complex place of `F` the extensions are not real. -/
theorem sig_of_complex {ρ : InfinitePlace K.F} (hρ : IsComplex ρ) :
    ¬ ComplexEmbedding.IsReal (sig K ρ) ∧ ¬ ComplexEmbedding.IsReal (sig' K ρ) := by
  have h1 : ¬ ComplexEmbedding.IsReal (sig K ρ) := by
    intro h
    have h2 := isReal_comp_incl K h
    rw [sig, extEmb_comp] at h2
    exact (isComplex_iff.1 hρ) h2
  exact ⟨h1, fun h => h1 ((isReal_extEmb'_iff K _).1 h)⟩

/-! ## Index types and the two bijections -/

/-- The Lorentzian, Euclidean and complex places of `F`, as index types. -/
abbrev IdxL : Type := {i : {ρ : InfinitePlace K.F // IsReal ρ} // IsLorentzian K i.1}

abbrev IdxE : Type := {i : {ρ : InfinitePlace K.F // IsReal ρ} // ¬ IsLorentzian K i.1}

abbrev IdxS : Type := {ρ : InfinitePlace K.F // IsComplex ρ}

/-- The embedding of `K` attached to an index: `σ_ρ`, `σ'_ρ` over a Lorentzian place. -/
noncomputable def embR : IdxL K ⊕ IdxL K → (K.K →+* ℂ) :=
  Sum.elim (fun i => sig K i.1.1) (fun i => sig' K i.1.1)

/-- `σ_ρ` over a Euclidean place; `σ_ρ`, `σ'_ρ` over a complex place. -/
noncomputable def embC : (IdxE K ⊕ IdxS K) ⊕ IdxS K → (K.K →+* ℂ) :=
  Sum.elim (Sum.elim (fun i => sig K i.1.1) (fun ρ => sig K ρ.1)) (fun ρ => sig' K ρ.1)

theorem embR_isReal (j : IdxL K ⊕ IdxL K) : ComplexEmbedding.IsReal (embR K j) := by
  rcases j with i | i
  · exact (isReal_sig_of_lorentzian K i.2).1
  · exact (isReal_sig_of_lorentzian K i.2).2

theorem embC_not_isReal (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) :
    ¬ ComplexEmbedding.IsReal (embC K j) := by
  rcases j with (i | ρ) | ρ
  · exact (sig_of_euclidean K i.1.2 i.2).1
  · exact (sig_of_complex K ρ.2).1
  · exact (sig_of_complex K ρ.2).2

/-- The real place of `K` of an index. -/
noncomputable def fR (j : IdxL K ⊕ IdxL K) : {w : InfinitePlace K.K // IsReal w} :=
  ⟨mk (embR K j), isReal_mk_iff.2 (embR_isReal K j)⟩

/-- The complex place of `K` of an index. -/
noncomputable def fC (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) : {w : InfinitePlace K.K // IsComplex w} :=
  ⟨mk (embC K j), isComplex_mk_iff.2 (embC_not_isReal K j)⟩

theorem fR_injective : Function.Injective (fR K) := by
  have hrestr : ∀ j : IdxL K ⊕ IdxL K, (embR K j).comp (incl K)
      = (Sum.elim (fun i : IdxL K => i.1.1) (fun i => i.1.1) j).embedding := by
    rintro (i | i)
    · exact extEmb_comp K _
    · exact extEmb'_comp K _
  intro j j' h
  have h1 : mk (embR K j) = mk (embR K j') := congrArg Subtype.val h
  have h2 : embR K j = embR K j' := by
    rcases mk_eq_iff.1 h1 with h2 | h2
    · exact h2
    · rw [← h2]; exact (ComplexEmbedding.isReal_iff.1 (embR_isReal K j)).symm
  have h3 : (Sum.elim (fun i : IdxL K => i.1.1) (fun i => i.1.1) j)
      = (Sum.elim (fun i : IdxL K => i.1.1) (fun i => i.1.1) j') := by
    have := hrestr j
    rw [h2, hrestr j'] at this
    rw [← mk_embedding (Sum.elim (fun i : IdxL K => i.1.1) (fun i => i.1.1) j), ← this,
      mk_embedding]
  rcases j with i | i <;> rcases j' with i' | i'
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h3))
  · have hi : i = i' := Subtype.ext (Subtype.ext h3)
    subst hi
    exact absurd h2 (extEmb_ne K _)
  · have hi : i = i' := Subtype.ext (Subtype.ext h3)
    subst hi
    exact absurd h2.symm (extEmb_ne K _)
  · exact congrArg Sum.inr (Subtype.ext (Subtype.ext h3))

theorem fR_surjective : Function.Surjective (fR K) := by
  rintro ⟨w, hw⟩
  have hφ : ComplexEmbedding.IsReal w.embedding := isReal_iff.1 hw
  have hψ : ComplexEmbedding.IsReal (w.embedding.comp (incl K)) := isReal_comp_incl K hφ
  set ρ : InfinitePlace K.F := mk (w.embedding.comp (incl K)) with hρ
  have hρr : IsReal ρ := isReal_mk_iff.2 hψ
  have hemb : w.embedding.comp (incl K) = ρ.embedding := (embedding_mk_eq_of_isReal hψ).symm
  have hL : IsLorentzian K ρ := ⟨w, hw, by rw [hρ, ← comap_mk, mk_embedding]⟩
  rcases ext_cases K _ _ hemb with h | h
  · refine ⟨Sum.inl ⟨⟨ρ, hρr⟩, hL⟩, Subtype.ext ?_⟩
    show mk (sig K ρ) = w
    rw [sig, ← h, mk_embedding]
  · refine ⟨Sum.inr ⟨⟨ρ, hρr⟩, hL⟩, Subtype.ext ?_⟩
    show mk (sig' K ρ) = w
    rw [sig', ← h, mk_embedding]

theorem fC_surjective : Function.Surjective (fC K) := by
  rintro ⟨w, hw⟩
  have hφ : ¬ ComplexEmbedding.IsReal w.embedding := isComplex_iff.1 hw
  set ρ : InfinitePlace K.F := mk (w.embedding.comp (incl K)) with hρ
  -- an embedding `φ` with `mk φ = w` that extends `ρ.embedding`
  obtain ⟨φ, hφw, hφρ⟩ : ∃ φ : K.K →+* ℂ, mk φ = w ∧ φ.comp (incl K) = ρ.embedding := by
    rcases embedding_mk_eq (w.embedding.comp (incl K)) with h | h
    · exact ⟨w.embedding, mk_embedding w, h.symm⟩
    · refine ⟨ComplexEmbedding.conjugate w.embedding, ?_, ?_⟩
      · rw [mk_conjugate_eq, mk_embedding]
      · rw [conjugate_comp_incl]; exact h.symm
  have hφ' : ¬ ComplexEmbedding.IsReal φ := by
    rw [← isComplex_mk_iff, hφw]; exact hw
  have hcase := ext_cases K _ _ hφρ
  by_cases hρc : IsComplex ρ
  · rcases hcase with h | h
    · refine ⟨Sum.inl (Sum.inr ⟨ρ, hρc⟩), Subtype.ext ?_⟩
      show mk (sig K ρ) = w
      rw [sig, ← h, hφw]
    · refine ⟨Sum.inr ⟨ρ, hρc⟩, Subtype.ext ?_⟩
      show mk (sig' K ρ) = w
      rw [sig', ← h, hφw]
  · have hρr : IsReal ρ := not_isComplex_iff_isReal.1 hρc
    have hnL : ¬ IsLorentzian K ρ := by
      intro hL
      have h2 := isReal_sig_of_lorentzian K hL
      rcases hcase with h | h
      · exact hφ' (h ▸ h2.1)
      · exact hφ' (h ▸ h2.2)
    refine ⟨Sum.inl (Sum.inl ⟨⟨ρ, hρr⟩, hnL⟩), Subtype.ext ?_⟩
    show mk (sig K ρ) = w
    rcases hcase with h | h
    · rw [sig, ← h, hφw]
    · rw [← mk_conjugate_eq, (sig_of_euclidean K hρr hnL).2, sig', ← h, hφw]

/-- `IdxL ⊕ IdxL ≃ {real places of K}`: two real places over each Lorentzian place. -/
noncomputable def realEquiv : IdxL K ⊕ IdxL K ≃ {w : InfinitePlace K.K // IsReal w} :=
  Equiv.ofBijective (fR K) ⟨fR_injective K, fR_surjective K⟩

@[simp] theorem realEquiv_apply (j : IdxL K ⊕ IdxL K) : realEquiv K j = fR K j := rfl

/-! ## The signature -/

theorem card_idxL_add_idxE :
    Fintype.card (IdxL K) + Fintype.card (IdxE K) = nrRealPlaces K.F := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr
    (Equiv.sumCompl fun i : {ρ : InfinitePlace K.F // IsReal ρ} => IsLorentzian K i.1)

theorem two_mul_card_idxL : 2 * Fintype.card (IdxL K) = nrRealPlaces K.K := by
  rw [two_mul, ← Fintype.card_sum]
  exact Fintype.card_congr (realEquiv K)

theorem card_idxL : Fintype.card (IdxL K) = sigL K := by
  have h1 := two_mul_card_idxL K
  have h2 := (NonCM.signature_facts K).1
  omega

theorem card_idxE : Fintype.card (IdxE K) = sigE K := by
  have h1 := card_idxL_add_idxE K
  have h2 := (NonCM.signature_facts K).2.2.1
  have h3 := card_idxL K
  omega

theorem card_idxS : Fintype.card (IdxS K) = sigS K := rfl

theorem fC_bijective : Function.Bijective (fC K) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fC_surjective K, ?_⟩
  have h2 := (NonCM.signature_facts K).2.1
  rw [Fintype.card_sum, Fintype.card_sum, card_idxE, card_idxS]
  have : Fintype.card {w : InfinitePlace K.K // IsComplex w} = nrComplexPlaces K.K := rfl
  omega

/-- `(IdxE ⊕ IdxS) ⊕ IdxS ≃ {complex places of K}`: one complex place over each Euclidean
place, two over each complex place of `F`. -/
noncomputable def complexEquiv :
    (IdxE K ⊕ IdxS K) ⊕ IdxS K ≃ {w : InfinitePlace K.K // IsComplex w} :=
  Equiv.ofBijective (fC K) (fC_bijective K)

@[simp] theorem complexEquiv_apply (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) :
    complexEquiv K j = fC K j := rfl

theorem numL_eq : numL K = Fintype.card (IdxL K) := by
  unfold numL
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ρ => ⟨⟨ρ.1, isReal_of_lorentzian K ρ.2⟩, ρ.2⟩
      invFun := fun i => ⟨i.1.1, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem numE_eq : numE K = Fintype.card (IdxE K) := by
  unfold numE
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ρ => ⟨⟨ρ.1, ρ.2.1⟩, ρ.2.2⟩
      invFun := fun i => ⟨i.1.1, i.1.2, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem numS_eq : numS K = Fintype.card (IdxS K) := by
  unfold numS
  rw [Nat.card_eq_fintype_card]

/-- **The signature counted from the places of `F` is the signature of `Statements.lean`**,
for every `CField` (`Setting.lean`, ISSUES 4): `numE = sigE`, `numL = sigL`, `numS = sigS`,
`r₁(K) = 2l`, `r₂(K) = e + 2s`. -/
theorem signatureAgrees : SignatureAgrees K :=
  ⟨by rw [numE_eq, card_idxE], by rw [numL_eq, card_idxL], by rw [numS_eq, card_idxS],
    (NonCM.signature_facts K).1, (NonCM.signature_facts K).2.1⟩

end Arch
end PartIV
end ArithmeticRigidity

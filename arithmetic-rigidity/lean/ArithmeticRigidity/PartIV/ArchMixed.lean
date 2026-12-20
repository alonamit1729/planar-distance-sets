/-
# Part IV: `K_ℝ = (ℝ²)^l × ℂ^e × (ℂ²)^s` and the norm at infinity in these coordinates

`K_ℝ` is Mathlib's `mixedSpace K = ℝ^{real places} × ℂ^{complex places}` and
`𝐍 = normInf K : K_ℝ → F_ℝ` (`Setting.lean`) is defined through the chosen extensions
`σ_ρ = extEmb`, `σ'_ρ = extEmb'` of the embeddings of `F`. This file gives the coordinates of
Section `nc:sub:setting`:

* `mixedCoord K : K_ℝ ≃ᵐ (ℝ²)^{IdxL} × (ℂ^{IdxE} × (ℂ²)^{IdxS})`,
  `w ↦ ((w_{σ_ρ}, w_{σ'_ρ})_{ρ Lorentzian}, (w_{σ_ρ})_{ρ Euclidean}, (w_{σ_ρ}, w_{σ'_ρ})_{ρ complex})`,
  a volume-preserving, continuous, additive bijection (a permutation of the coordinates
  followed by complex conjugation of some of them);
* `targetCoord K : (ℝ^{IdxL} × ℝ^{IdxE}) × ℂ^{IdxS} ≃ᵐ F_ℝ`, volume-preserving;
* `normInf_eq`: in these coordinates `𝐍` is `(x, y) ↦ xy` at the Lorentzian places,
  `z ↦ |z|²` at the Euclidean places and `(z₁, z₂) ↦ z₁ z₂` at the complex places.

This also settles `Setting.lean`, ISSUES 3, in the form needed here: the coordinates are
built from the chosen extensions, and the result (`ArchNKinf.lean`) does not mention them.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.ArchSignature
import ArithmeticRigidity.PartIV.ArchModel

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Arch

open PartIII

attribute [local instance] numberField_K numberField_F

local notation "cj" => starRingEnd ℂ

variable (K : CField)

/-! ## `evalAt` at the chosen embeddings -/

theorem evalAt_of_real (x : mixedSpace K.K) (w : {w : InfinitePlace K.K // IsReal w})
    (φ : K.K →+* ℂ) (h : mk φ = w.1) : evalAt K.K x φ = ((x.1 w : ℝ) : ℂ) := by
  obtain ⟨w, hw⟩ := w
  subst h
  unfold evalAt
  simp only [hw, ↓reduceDIte]

theorem evalAt_of_complex (x : mixedSpace K.K) (w : {w : InfinitePlace K.K // IsComplex w})
    (φ : K.K →+* ℂ) (h : mk φ = w.1) :
    evalAt K.K x φ = if w.1.embedding = φ then x.2 w else cj (x.2 w) := by
  obtain ⟨w, hw⟩ := w
  subst h
  unfold evalAt
  simp only [not_isReal_iff_isComplex.2 hw, ↓reduceDIte]

/-- `w_{φ̄} = conj(w_φ)` at a complex place. -/
theorem evalAt_conjugate (x : mixedSpace K.K) {φ : K.K →+* ℂ}
    (hφ : ¬ ComplexEmbedding.IsReal φ) :
    evalAt K.K x (ComplexEmbedding.conjugate φ) = cj (evalAt K.K x φ) := by
  have hw : IsComplex (mk φ) := isComplex_mk_iff.2 hφ
  have hne : ComplexEmbedding.conjugate φ ≠ φ := fun h => hφ (ComplexEmbedding.isReal_iff.2 h)
  rw [evalAt_of_complex K x ⟨mk φ, hw⟩ φ rfl,
    evalAt_of_complex K x ⟨mk φ, hw⟩ (ComplexEmbedding.conjugate φ) (mk_conjugate_eq φ)]
  rcases embedding_mk_eq φ with h | h
  · simp [h, hne.symm]
  · simp [h, hne]

/-! ## The coordinates of `K_ℝ` -/

/-- The real coordinates: `(w_{σ_ρ}, w_{σ'_ρ})` for `ρ` Lorentzian. -/
noncomputable def realCoord : ({w : InfinitePlace K.K // IsReal w} → ℝ) ≃ᵐ (IdxL K → ℝ × ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (realEquiv K)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : IdxL K ⊕ IdxL K => ℝ)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (IdxL K)).symm

theorem realCoord_apply (x : {w : InfinitePlace K.K // IsReal w} → ℝ) (i : IdxL K) :
    realCoord K x i = (x (fR K (Sum.inl i)), x (fR K (Sum.inr i))) := rfl

theorem measurePreserving_realCoord : MeasurePreserving (realCoord K) volume volume :=
  ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (realEquiv K)).symm.trans
    (volume_measurePreserving_sumPiEquivProdPi fun _ : IdxL K ⊕ IdxL K => ℝ)).trans
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (IdxL K)).symm

/-- Complex conjugation as a measurable equivalence. -/
noncomputable def conjME : ℂ ≃ᵐ ℂ := Complex.conjLIE.toHomeomorph.toMeasurableEquiv

theorem conjME_apply (z : ℂ) : conjME z = cj z := rfl

theorem measurePreserving_conjME : MeasurePreserving conjME volume volume :=
  Complex.conjLIE.measurePreserving

/-- The identity or complex conjugation, according to whether the chosen embedding of the index
`j` is the embedding `w.embedding` of its place that Mathlib's `mixedSpace` uses. -/
noncomputable def twist (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) : ℂ ≃ᵐ ℂ :=
  if (fC K j).1.embedding = embC K j then MeasurableEquiv.refl ℂ else conjME

theorem twist_apply (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) (z : ℂ) :
    twist K j z = if (fC K j).1.embedding = embC K j then z else cj z := by
  unfold twist
  split_ifs <;> rfl

theorem measurePreserving_twist (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) :
    MeasurePreserving (twist K j) volume volume := by
  unfold twist
  split_ifs
  · exact MeasurePreserving.id _
  · exact measurePreserving_conjME

/-- The coordinate of `x ∈ K_ℝ` at the embedding of the index `j`. -/
theorem twist_eq_evalAt (x : mixedSpace K.K) (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) :
    twist K j (x.2 (fC K j)) = evalAt K.K x (embC K j) := by
  rw [twist_apply, evalAt_of_complex K x (fC K j) (embC K j) rfl]

theorem evalAt_embR (x : mixedSpace K.K) (j : IdxL K ⊕ IdxL K) :
    evalAt K.K x (embR K j) = ((x.1 (fR K j) : ℝ) : ℂ) :=
  evalAt_of_real K x (fR K j) (embR K j) rfl

/-- The complex coordinates: `w_{σ_ρ}` for `ρ` Euclidean, `(w_{σ_ρ}, w_{σ'_ρ})` for `ρ`
complex. -/
noncomputable def complexCoord :
    ({w : InfinitePlace K.K // IsComplex w} → ℂ) ≃ᵐ (IdxE K → ℂ) × (IdxS K → ℂ × ℂ) :=
  (((((MeasurableEquiv.piCongrLeft (fun _ => ℂ) (complexEquiv K)).symm.trans
    (MeasurableEquiv.piCongrRight (twist K))).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : (IdxE K ⊕ IdxS K) ⊕ IdxS K => ℂ)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.sumPiEquivProdPi fun _ : IdxE K ⊕ IdxS K => ℂ)
      (MeasurableEquiv.refl _))).trans MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (IdxS K)).symm)

theorem complexCoord_apply (x : {w : InfinitePlace K.K // IsComplex w} → ℂ) :
    complexCoord K x =
      (fun i => twist K (Sum.inl (Sum.inl i)) (x (fC K (Sum.inl (Sum.inl i)))),
       fun ρ => (twist K (Sum.inl (Sum.inr ρ)) (x (fC K (Sum.inl (Sum.inr ρ)))),
                 twist K (Sum.inr ρ) (x (fC K (Sum.inr ρ))))) := rfl

theorem measurePreserving_complexCoord : MeasurePreserving (complexCoord K) volume volume := by
  unfold complexCoord
  refine MeasurePreserving.trans ?_ ((MeasurePreserving.id _).prod
    (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ (IdxS K)).symm)
  refine MeasurePreserving.trans ?_ (measurePreserving_prodAssoc _ _ _)
  refine MeasurePreserving.trans ?_
    ((volume_measurePreserving_sumPiEquivProdPi fun _ : IdxE K ⊕ IdxS K => ℂ).prod
      (MeasurePreserving.id _))
  refine MeasurePreserving.trans ?_
    (volume_measurePreserving_sumPiEquivProdPi fun _ : (IdxE K ⊕ IdxS K) ⊕ IdxS K => ℂ)
  refine MeasurePreserving.trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (complexEquiv K)).symm ?_
  exact volume_preserving_pi fun j => measurePreserving_twist K j

/-- **The coordinates `K_ℝ ≃ (ℝ²)^l × (ℂ^e × (ℂ²)^s)`.** -/
noncomputable def mixedCoord :
    mixedSpace K.K ≃ᵐ (IdxL K → ℝ × ℝ) × ((IdxE K → ℂ) × (IdxS K → ℂ × ℂ)) :=
  MeasurableEquiv.prodCongr (realCoord K) (complexCoord K)

theorem mixedCoord_apply (x : mixedSpace K.K) :
    mixedCoord K x = (realCoord K x.1, complexCoord K x.2) := rfl

theorem measurePreserving_mixedCoord : MeasurePreserving (mixedCoord K) volume volume :=
  (measurePreserving_realCoord K).prod (measurePreserving_complexCoord K)

theorem continuous_twist (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) : Continuous (twist K j) := by
  have : (twist K j : ℂ → ℂ) = fun z => if (fC K j).1.embedding = embC K j then z else cj z :=
    funext (twist_apply K j)
  rw [this]
  split_ifs
  · exact continuous_id
  · exact Complex.continuous_conj

theorem continuous_mixedCoord : Continuous (mixedCoord K) := by
  have h1 : Continuous fun x : mixedSpace K.K => realCoord K x.1 := by
    refine continuous_pi fun i => ?_
    simp only [realCoord_apply]
    fun_prop
  have h2 : Continuous fun x : mixedSpace K.K => complexCoord K x.2 := by
    simp only [complexCoord_apply]
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun ρ => ?_)
    · exact (continuous_twist K _).comp (by fun_prop)
    · exact ((continuous_twist K _).comp (by fun_prop)).prodMk
        ((continuous_twist K _).comp (by fun_prop))
  exact h1.prodMk h2

theorem twist_sub (j : (IdxE K ⊕ IdxS K) ⊕ IdxS K) (a b : ℂ) :
    twist K j (a - b) = twist K j a - twist K j b := by
  simp only [twist_apply]
  split_ifs
  · rfl
  · exact map_sub _ _ _

theorem mixedCoord_sub (a b : mixedSpace K.K) :
    mixedCoord K (a - b) = mixedCoord K a - mixedCoord K b := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun ρ => ?_))
  · rfl
  · exact twist_sub K _ _ _
  · exact Prod.ext (twist_sub K _ _ _) (twist_sub K _ _ _)

/-! ## The coordinates of `F_ℝ` -/

/-- `(ℝ^{IdxL} × ℝ^{IdxE}) × ℂ^{IdxS} ≃ F_ℝ`. -/
noncomputable def targetCoord :
    ((IdxL K → ℝ) × (IdxE K → ℝ)) × (IdxS K → ℂ) ≃ᵐ mixedSpace K.F :=
  MeasurableEquiv.prodCongr
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {ρ : InfinitePlace K.F // IsReal ρ} => ℝ)
      fun i => IsLorentzian K i.1).symm (MeasurableEquiv.refl _)

theorem measurePreserving_targetCoord : MeasurePreserving (targetCoord K) volume volume :=
  (volume_preserving_piEquivPiSubtypeProd (fun _ : {ρ : InfinitePlace K.F // IsReal ρ} => ℝ)
    fun i => IsLorentzian K i.1).symm.prod (MeasurePreserving.id _)

theorem targetCoord_apply_real (t : ((IdxL K → ℝ) × (IdxE K → ℝ)) × (IdxS K → ℂ))
    (ρ : {ρ : InfinitePlace K.F // IsReal ρ}) :
    (targetCoord K t).1 ρ = if h : IsLorentzian K ρ.1 then t.1.1 ⟨ρ, h⟩ else t.1.2 ⟨ρ, h⟩ := rfl

theorem targetCoord_apply_complex (t : ((IdxL K → ℝ) × (IdxE K → ℝ)) × (IdxS K → ℂ)) :
    (targetCoord K t).2 = t.2 := rfl

/-! ## The norm at infinity in coordinates -/

/-- The norm on `(ℝ²)^l × (ℂ^e × (ℂ²)^s)`: `xy`, `|z|²`, `z₁ z₂`. -/
noncomputable def coordNorm (p : (IdxL K → ℝ × ℝ) × ((IdxE K → ℂ) × (IdxS K → ℂ × ℂ))) :
    ((IdxL K → ℝ) × (IdxE K → ℝ)) × (IdxS K → ℂ) :=
  ((fun i => (p.1 i).1 * (p.1 i).2, fun i => ‖p.2.1 i‖ ^ 2), fun ρ => (p.2.2 ρ).1 * (p.2.2 ρ).2)

/-- **`𝐍` in coordinates** (Section `nc:sub:setting`): `𝐍 = targetCoord ∘ coordNorm ∘ mixedCoord`. -/
theorem normInf_eq (x : mixedSpace K.K) :
    normInf K x = targetCoord K (coordNorm K (mixedCoord K x)) := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · rw [targetCoord_apply_real]
    show Complex.re (evalAt K.K x (extEmb K ρ.1.embedding) *
      evalAt K.K x (extEmb' K ρ.1.embedding)) = _
    split_ifs with h
    · have h1 := evalAt_embR K x (Sum.inl ⟨ρ, h⟩)
      have h2 := evalAt_embR K x (Sum.inr ⟨ρ, h⟩)
      have h1' : evalAt K.K x (extEmb K ρ.1.embedding)
          = ((x.1 (fR K (Sum.inl ⟨ρ, h⟩)) : ℝ) : ℂ) := h1
      have h2' : evalAt K.K x (extEmb' K ρ.1.embedding)
          = ((x.1 (fR K (Sum.inr ⟨ρ, h⟩)) : ℝ) : ℂ) := h2
      rw [h1', h2', ← Complex.ofReal_mul, Complex.ofReal_re]
      rfl
    · have h1 : twist K (Sum.inl (Sum.inl ⟨ρ, h⟩)) (x.2 (fC K (Sum.inl (Sum.inl ⟨ρ, h⟩))))
          = evalAt K.K x (extEmb K ρ.1.embedding) := twist_eq_evalAt K x _
      have h3 := sig_of_euclidean K ρ.2 h
      have h2 : evalAt K.K x (extEmb' K ρ.1.embedding)
          = cj (evalAt K.K x (extEmb K ρ.1.embedding)) := by
        have := evalAt_conjugate K x h3.1
        rw [h3.2] at this
        exact this
      rw [h2, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← h1]
      rfl
  · rw [targetCoord_apply_complex]
    show evalAt K.K x (extEmb K ρ.1.embedding) * evalAt K.K x (extEmb' K ρ.1.embedding) = _
    have h1 : twist K (Sum.inl (Sum.inr ρ)) (x.2 (fC K (Sum.inl (Sum.inr ρ))))
        = evalAt K.K x (extEmb K ρ.1.embedding) := twist_eq_evalAt K x _
    have h2 : twist K (Sum.inr ρ) (x.2 (fC K (Sum.inr ρ)))
        = evalAt K.K x (extEmb' K ρ.1.embedding) := twist_eq_evalAt K x _
    rw [← h1, ← h2]
    rfl

/-- `𝐍 : K_ℝ → F_ℝ` is continuous. -/
theorem continuous_normInf : Continuous (normInf K) := by
  have hev : ∀ φ : K.K →+* ℂ, Continuous fun x : mixedSpace K.K => evalAt K.K x φ := by
    intro φ
    unfold evalAt
    split_ifs <;> fun_prop
  unfold normInf
  refine Continuous.prodMk (continuous_pi fun ρ => ?_) (continuous_pi fun ρ => ?_)
  · exact Complex.continuous_re.comp ((hev _).mul (hev _))
  · exact (hev _).mul (hev _)

end Arch
end PartIV
end ArithmeticRigidity

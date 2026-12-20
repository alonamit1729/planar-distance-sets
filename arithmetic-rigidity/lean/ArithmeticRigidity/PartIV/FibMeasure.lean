/-
# Part IV, Section `nc:sub:fibre`: the fibre measure (general `K : CField`)

Paper: `hexagon/part4.tex`, Section 8.3 (`nc:sub:fibre`): Definition `nc:def:fibre`,
`nc:eq:sigmabox`, Lemma `nc:lem:fibreprops`(a), (b).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

Archimedean algebra (`K_ℝ = mixedSpace K`, `𝐍 = normInf`):
* `evalAt_mul`, `evalAt_add`, `evalAt_inv`, `ext_evalAt`: the values at the embeddings are ring
  homomorphisms and determine a point of `K_ℝ`.
* `ppE`, `ppE_eq_of_normInf_eq`, `normInf_mul`, `normInf_one`, `norm_ppE`: `𝐍` in terms of the
  pair products `w_φ w_{φ∘τ}` over all embeddings `φ` of `K`; `𝐍` is multiplicative.
* `exists_K1R_mul`: `K¹_ℝ` acts transitively on the fibres of `𝐍` over `F_ℝ^•`.

The measure `σ_{∞,t}`:
* `sigmaInf_eq`: `σ_{∞,t}` is the image of `Haar¹` under `γ ↦ wγ` for **every** `w` with
  `𝐍(w) = t` (Definition `nc:def:fibre`: "it does not depend on `w`").
* `sigmaInf_box_le`, `sigmaInf_box_lt_top`: `σ_{∞,t}(𝔅_c) ≤ Haar¹(K¹_ℝ ∩ 𝔅_B) < ∞`
  (`nc:eq:sigmabox`, without the explicit value).
* `sigmaBoxFinite : FibN.SigmaBoxFinite K 𝔞` (no hypothesis).
* **`fibrePropsB : FibrePropsB K 𝔞`** (Lemma `nc:lem:fibreprops`(b); no hypothesis).
* `sigmaInf_compl`, `sigmaInf_pos`: Lemma `nc:lem:fibreprops`(a) at the infinite places.
* **`fibrePropsA_of : HaarOneNeZero K → FibrePropsAFin K 𝔞 → FibrePropsA K 𝔞`**.

## Hypotheses (P)

* `HaarOneNeZero K`: the measure `Haar¹` characterised by `IsHaarOne` exists and is not `0`
  (part4.tex, "The measure on the norm one group"; needs a measurable fundamental domain of `U¹`
  in `K¹_ℝ`, Lemma `nc:lem:U1`(b), which belongs to Section 2).
* `FibrePropsAFin K 𝔞`: Lemma `nc:lem:fibreprops`(a) at the finite places
  (Lemma `cm:lem:fibreprops`(a), `cm:lem:local`(e)).

## ISSUES

1. **`haarOne` (characterised, not constructed).** For (b) and for `nc:eq:sigmabox` no
   construction is needed: the statements hold both if `Haar¹` exists and if it does not (then
   `haarOne = 0`). For (a) one needs `haarOne ≠ 0`. `IsHaarOne` determines the measure if a
   measurable fundamental domain exists (uniqueness of Haar measure); if none existed, the last
   clause of `IsHaarOne` would be empty and `0` would satisfy it. So the correct existence
   statement is `HaarOneNeZero`, not `∃ μ, IsHaarOne K μ`.
2. **Lemma `nc:lem:fibreprops`(b), the constant.** The paper's
   `Λ_3(η₀) = (w_K / covol Λ)(log(9/η₀))^k` comes from the explicit formula `nc:eq:sigmabox`.
   Here `Λ_3(η₀) = Haar¹({γ ∈ K¹_ℝ : |γ_σ| ≤ max(1, 9/η₀) for all σ})`: if `wγ, wγ₀ ∈ 𝔅_3` and
   `|𝐍(w)_ρ| ≥ η₀`, then `|γ_σ/γ_{0,σ}| ≤ 9/|𝐍(w)_ρ|`, so `{γ : wγ ∈ 𝔅_3} ⊆ γ₀ · (K¹_ℝ ∩ 𝔅_B)`.
   This is all `SettingStatements.FibrePropsB` asks for ("there is `Λ_3`").
3. **Paper, `nc:eq:sigmabox`** (part4.tex, displayed formula after Definition `nc:def:fibre`):
   the formula is stated "for `t ∈ F_ℝ^•` with `t_ρ ≤ c²` at the Euclidean places", and gives
   `(w_K / covol Λ) ∏_{ρ not Euclidean} log⁺(c²/|t_ρ|)`. With the normalisations of the text
   (`h_ρ(\{|x| ≤ c, |t/x| ≤ c\}) = 2 log⁺(c²/|t_ρ|)` at a Lorentzian place, `2π log⁺` at a complex
   place, and `ℛ = 2^l (2π)^s covol(Λ)/w_K`) the product of the local factors divided by `ℛ` is
   indeed `w_K / covol(Λ) · ∏ log⁺`; no discrepancy found. Not formalized (the explicit `h_ρ`
   are not in the model).
4. `FibrePropsB` in `SettingStatements.lean` is true as stated; `H, H'` need not be assumed
   bounded (a continuous function that vanishes outside `𝔅_3 × 𝔞̂` is bounded:
   `exists_bound_of_suppInBox`).
-/
import ArithmeticRigidity.PartIV.FibAlgebra
import ArithmeticRigidity.PartIV.FibPropN

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace FibM

open PartIII PartII.Fibres FibAlg

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## `evalAt` is a ring homomorphism -/

section Eval

variable (L : Type*) [Field L] [NumberField L]

theorem evalAt_real (x : mixedSpace L) {φ : L →+* ℂ} (h : IsReal (mk φ)) :
    evalAt L x φ = ((x.1 ⟨mk φ, h⟩ : ℝ) : ℂ) := by
  unfold evalAt; rw [dif_pos h]

theorem evalAt_complex (x : mixedSpace L) {φ : L →+* ℂ} (h : ¬ IsReal (mk φ)) :
    evalAt L x φ = if (mk φ).embedding = φ then x.2 ⟨mk φ, not_isReal_iff_isComplex.1 h⟩
      else (starRingEnd ℂ) (x.2 ⟨mk φ, not_isReal_iff_isComplex.1 h⟩) := by
  unfold evalAt; rw [dif_neg h]

theorem evalAt_mul (x y : mixedSpace L) (φ : L →+* ℂ) :
    evalAt L (x * y) φ = evalAt L x φ * evalAt L y φ := by
  by_cases h : IsReal (mk φ)
  · simp [evalAt_real L _ h]
  · rw [evalAt_complex L _ h, evalAt_complex L _ h, evalAt_complex L _ h]
    split_ifs <;> simp

theorem evalAt_add (x y : mixedSpace L) (φ : L →+* ℂ) :
    evalAt L (x + y) φ = evalAt L x φ + evalAt L y φ := by
  by_cases h : IsReal (mk φ)
  · simp [evalAt_real L _ h]
  · rw [evalAt_complex L _ h, evalAt_complex L _ h, evalAt_complex L _ h]
    split_ifs <;> simp

theorem evalAt_one (φ : L →+* ℂ) : evalAt L (1 : mixedSpace L) φ = 1 := by
  by_cases h : IsReal (mk φ)
  · simp [evalAt_real L _ h]
  · rw [evalAt_complex L _ h]
    split_ifs <;> simp

theorem evalAt_zero (φ : L →+* ℂ) : evalAt L (0 : mixedSpace L) φ = 0 := by
  by_cases h : IsReal (mk φ)
  · simp [evalAt_real L _ h]
  · rw [evalAt_complex L _ h]
    split_ifs <;> simp

theorem evalAt_neg (x : mixedSpace L) (φ : L →+* ℂ) :
    evalAt L (-x) φ = -evalAt L x φ := by
  by_cases h : IsReal (mk φ)
  · simp [evalAt_real L _ h]
  · rw [evalAt_complex L _ h, evalAt_complex L _ h]
    split_ifs <;> simp

theorem evalAt_sub (x y : mixedSpace L) (φ : L →+* ℂ) :
    evalAt L (x - y) φ = evalAt L x φ - evalAt L y φ := by
  rw [sub_eq_add_neg, evalAt_add, evalAt_neg, sub_eq_add_neg]

theorem evalAt_inv (x : mixedSpace L) (φ : L →+* ℂ) :
    evalAt L x⁻¹ φ = (evalAt L x φ)⁻¹ := by
  by_cases h : IsReal (mk φ)
  · simp [evalAt_real L _ h]
  · rw [evalAt_complex L _ h, evalAt_complex L _ h]
    split_ifs <;> simp

/-- The coordinate at a real place. -/
theorem evalAt_embedding_real (x : mixedSpace L) {v : InfinitePlace L} (hv : IsReal v) :
    evalAt L x v.embedding = ((x.1 ⟨v, hv⟩ : ℝ) : ℂ) := by
  have hm : mk v.embedding = v := mk_embedding v
  have h : IsReal (mk v.embedding) := hm.symm ▸ hv
  rw [evalAt_real L x h]
  exact congrArg (fun w => ((x.1 w : ℝ) : ℂ)) (Subtype.ext hm)

/-- The coordinate at a complex place. -/
theorem evalAt_embedding_complex (x : mixedSpace L) {v : InfinitePlace L} (hv : IsComplex v) :
    evalAt L x v.embedding = x.2 ⟨v, hv⟩ := by
  have hm : mk v.embedding = v := mk_embedding v
  have h : ¬ IsReal (mk v.embedding) := by
    rw [hm]; exact not_isReal_iff_isComplex.2 hv
  rw [evalAt_complex L x h, if_pos (by rw [hm])]
  exact congrArg x.2 (Subtype.ext hm)

/-- A point of `L_ℝ` is determined by its values at the embeddings. -/
theorem ext_evalAt {x y : mixedSpace L} (h : ∀ φ : L →+* ℂ, evalAt L x φ = evalAt L y φ) :
    x = y := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · have := h v.1.embedding
    rw [evalAt_embedding_real L x v.2, evalAt_embedding_real L y v.2] at this
    exact_mod_cast this
  · have := h v.1.embedding
    rwa [evalAt_embedding_complex L x v.2, evalAt_embedding_complex L y v.2] at this

theorem normAtPlace_eq_norm_evalAt (x : mixedSpace L) (v : InfinitePlace L) :
    normAtPlace v x = ‖evalAt L x v.embedding‖ := by
  rw [norm_evalAt, mk_embedding]

end Eval

/-! ## Pair products: `𝐍` in terms of the embeddings of `K` -/

variable (K : CField)

/-- `w_φ · w_{φ∘τ}` for an embedding `φ` of `K`. -/
def ppE (x : mixedSpace K.K) (φ : K.K →+* ℂ) : ℂ :=
  evalAt K.K x φ * evalAt K.K x (φ.comp (tau K).toRingHom)

theorem comp_tau_tau (φ : K.K →+* ℂ) :
    (φ.comp (tau K).toRingHom).comp (tau K).toRingHom = φ :=
  RingHom.ext fun z => by simp

theorem conj_conj' {L : Type*} [Field L] (φ : L →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ :=
  RingHom.ext fun z => by simp

theorem conj_comp_tau (φ : K.K →+* ℂ) :
    (ComplexEmbedding.conjugate φ).comp (tau K).toRingHom
      = ComplexEmbedding.conjugate (φ.comp (tau K).toRingHom) := rfl

theorem ppE_comp_tau (x : mixedSpace K.K) (φ : K.K →+* ℂ) :
    ppE K x (φ.comp (tau K).toRingHom) = ppE K x φ := by
  unfold ppE; rw [comp_tau_tau, mul_comm]

theorem ppE_conj (x : mixedSpace K.K) (φ : K.K →+* ℂ) :
    ppE K x (ComplexEmbedding.conjugate φ) = (starRingEnd ℂ) (ppE K x φ) := by
  unfold ppE; rw [conj_comp_tau, evalAt_conjugate, evalAt_conjugate, map_mul]

theorem ppE_mul (x y : mixedSpace K.K) (φ : K.K →+* ℂ) :
    ppE K (x * y) φ = ppE K x φ * ppE K y φ := by
  unfold ppE; rw [evalAt_mul, evalAt_mul]; ring

theorem ppE_one (φ : K.K →+* ℂ) : ppE K 1 φ = 1 := by
  unfold ppE; rw [evalAt_one, evalAt_one, one_mul]

theorem ppE_inv (x : mixedSpace K.K) (φ : K.K →+* ℂ) : ppE K x⁻¹ φ = (ppE K x φ)⁻¹ := by
  unfold ppE; rw [evalAt_inv, evalAt_inv, mul_inv]

theorem normInf_snd (x : mixedSpace K.K) (ρ : {ρ : InfinitePlace K.F // IsComplex ρ}) :
    (normInf K x).2 ρ = ppE K x (extEmb K ρ.1.embedding) := rfl

theorem normInf_fst (x : mixedSpace K.K) (ρ : {ρ : InfinitePlace K.F // IsReal ρ}) :
    (normInf K x).1 ρ = (ppE K x (extEmb K ρ.1.embedding)).re := rfl

/-- At a Lorentzian place both extensions are real embeddings. -/
theorem lorentzian_real {ρ : InfinitePlace K.F} (h : IsLorentzian K ρ) :
    ComplexEmbedding.conjugate (extEmb K ρ.embedding) = extEmb K ρ.embedding ∧
    ComplexEmbedding.conjugate (extEmb' K ρ.embedding) = extEmb' K ρ.embedding := by
  obtain ⟨v, hv, hvρ⟩ := h
  have hvr : ComplexEmbedding.conjugate v.embedding = v.embedding :=
    ComplexEmbedding.isReal_iff.1 (isReal_iff.1 hv)
  have hcr : ComplexEmbedding.IsReal (v.embedding.comp (incl K)) := by
    rw [ComplexEmbedding.isReal_iff]
    ext f
    have := RingHom.congr_fun hvr (incl K f)
    simpa using this
  have hemb : ρ.embedding = v.embedding.comp (incl K) := by
    have hc : v.comap (incl K) = mk (v.embedding.comp (incl K)) := by
      conv_lhs => rw [← mk_embedding v, comap_mk]
    rw [← hvρ, hc, embedding_mk_eq_of_isReal hcr]
  have hext : v.embedding.comp (incl K) = (extEmb K ρ.embedding).comp (incl K) := by
    rw [extEmb_comp, hemb]
  rcases ext_eq_or K _ _ hext with h1 | h1
  · have hσ : ComplexEmbedding.conjugate (extEmb K ρ.embedding) = extEmb K ρ.embedding := by
      rw [← h1]; exact hvr
    refine ⟨hσ, ?_⟩
    unfold extEmb'
    rw [← conj_comp_tau, hσ]
  · have hσ' : ComplexEmbedding.conjugate (extEmb' K ρ.embedding) = extEmb' K ρ.embedding := by
      unfold extEmb'; rw [← h1]; exact hvr
    refine ⟨?_, hσ'⟩
    have : extEmb K ρ.embedding = (extEmb' K ρ.embedding).comp (tau K).toRingHom := by
      unfold extEmb'; rw [comp_tau_tau]
    rw [this, ← conj_comp_tau, hσ']

/-- At a real place of `F` the pair product is a real number. -/
theorem ppE_im_of_isReal (x : mixedSpace K.K) {ρ : InfinitePlace K.F} (hρ : IsReal ρ) :
    (ppE K x (extEmb K ρ.embedding)).im = 0 := by
  by_cases hL : IsLorentzian K ρ
  · obtain ⟨h1, h2⟩ := lorentzian_real K hL
    have e1 : (starRingEnd ℂ) (evalAt K.K x (extEmb K ρ.embedding))
        = evalAt K.K x (extEmb K ρ.embedding) := by
      rw [← evalAt_conjugate, h1]
    have e2 : (starRingEnd ℂ) (evalAt K.K x (extEmb' K ρ.embedding))
        = evalAt K.K x (extEmb' K ρ.embedding) := by
      rw [← evalAt_conjugate, h2]
    have : (starRingEnd ℂ) (ppE K x (extEmb K ρ.embedding)) = ppE K x (extEmb K ρ.embedding) := by
      unfold ppE
      rw [map_mul, e1]
      congr 1
    exact Complex.conj_eq_iff_im.1 this
  · have hE : IsEuclidean K ρ := ⟨hρ, hL⟩
    have : ppE K x (extEmb K ρ.embedding)
        = (Complex.normSq (evalAt K.K x (extEmb K ρ.embedding)) : ℂ) := by
      show evalAt K.K x (extEmb K ρ.embedding) * evalAt K.K x (extEmb' K ρ.embedding) = _
      rw [extEmb'_eq_conj K hE, evalAt_conjugate, Complex.mul_conj]
    rw [this, Complex.ofReal_im]

/-- Every embedding `φ` of `K` is, for the place `ρ` of `F` below it, one of
`σ_ρ, σ_ρ∘τ, \overline{σ_ρ}, \overline{σ_ρ∘τ}`. -/
theorem embedding_cases (φ : K.K →+* ℂ) :
    let σ := extEmb K (mk (φ.comp (incl K))).embedding
    φ = σ ∨ φ = σ.comp (tau K).toRingHom ∨ φ = ComplexEmbedding.conjugate σ ∨
      φ = ComplexEmbedding.conjugate (σ.comp (tau K).toRingHom) := by
  intro σ
  have hσ : σ.comp (incl K) = (mk (φ.comp (incl K))).embedding := extEmb_comp K _
  rcases embedding_mk_eq (φ.comp (incl K)) with h | h
  · have : φ.comp (incl K) = σ.comp (incl K) := by rw [hσ, h]
    rcases ext_eq_or K σ φ this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · have : (ComplexEmbedding.conjugate φ).comp (incl K) = σ.comp (incl K) := by
      rw [hσ, h]; rfl
    rcases ext_eq_or K σ _ this with h1 | h1
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [← h1, conj_conj']
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [← h1, conj_conj']

/-- `𝐍(x) = 𝐍(y)` iff all pair products agree. -/
theorem ppE_eq_of_normInf_eq {x y : mixedSpace K.K} (h : normInf K x = normInf K y)
    (φ : K.K →+* ℂ) : ppE K x φ = ppE K y φ := by
  have key : ∀ ρ : InfinitePlace K.F,
      ppE K x (extEmb K ρ.embedding) = ppE K y (extEmb K ρ.embedding) := by
    intro ρ
    rcases ρ.isReal_or_isComplex with hρ | hρ
    · refine Complex.ext ?_ ?_
      · have := congrFun (congrArg Prod.fst h) ⟨ρ, hρ⟩
        rwa [normInf_fst, normInf_fst] at this
      · rw [ppE_im_of_isReal K x hρ, ppE_im_of_isReal K y hρ]
    · have := congrFun (congrArg Prod.snd h) ⟨ρ, hρ⟩
      rwa [normInf_snd, normInf_snd] at this
  have hk := key (mk (φ.comp (incl K)))
  rcases embedding_cases K φ with h1 | h1 | h1 | h1
  · rw [h1]; exact hk
  · rw [h1, ppE_comp_tau, ppE_comp_tau]; exact hk
  · rw [h1, ppE_conj, ppE_conj, hk]
  · rw [h1, ppE_conj, ppE_conj, ppE_comp_tau, ppE_comp_tau, hk]

theorem normInf_eq_of_ppE_eq {x y : mixedSpace K.K}
    (h : ∀ φ : K.K →+* ℂ, ppE K x φ = ppE K y φ) : normInf K x = normInf K y := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · rw [normInf_fst, normInf_fst, h]
  · rw [normInf_snd, normInf_snd, h]

theorem normInf_one : normInf K 1 = 1 := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · rw [normInf_fst, ppE_one]; rfl
  · rw [normInf_snd, ppE_one]; rfl

theorem normInf_mul (x y : mixedSpace K.K) : normInf K (x * y) = normInf K x * normInf K y := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · show (normInf K (x * y)).1 ρ = (normInf K x).1 ρ * (normInf K y).1 ρ
    rw [normInf_fst, normInf_fst, normInf_fst, ppE_mul, Complex.mul_re,
      ppE_im_of_isReal K x ρ.2, zero_mul, sub_zero]
  · show (normInf K (x * y)).2 ρ = (normInf K x).2 ρ * (normInf K y).2 ρ
    rw [normInf_snd, normInf_snd, normInf_snd, ppE_mul]

/-- `|w_φ| |w_{φτ}| = |𝐍(w)_ρ|` for the place `ρ` of `F` below `φ`. -/
theorem norm_ppE (x : mixedSpace K.K) (φ : K.K →+* ℂ) :
    ‖ppE K x φ‖ = normAtPlace (mk (φ.comp (incl K))) (normInf K x) := by
  set ρ := mk (φ.comp (incl K)) with hρdef
  have h0 : ‖ppE K x φ‖ = ‖ppE K x (extEmb K ρ.embedding)‖ := by
    rcases embedding_cases K φ with h1 | h1 | h1 | h1
    · rw [h1]
    · rw [h1, ppE_comp_tau]
    · rw [h1, ppE_conj, RCLike.norm_conj]
    · rw [h1, ppE_conj, RCLike.norm_conj, ppE_comp_tau]
  rw [h0]
  rcases ρ.isReal_or_isComplex with hρ | hρ
  · rw [normAtPlace_apply_of_isReal hρ, normInf_fst, Real.norm_eq_abs]
    have him := ppE_im_of_isReal K x hρ
    have : ppE K x (extEmb K ρ.embedding)
        = (((ppE K x (extEmb K ρ.embedding)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_eq_abs]
  · rw [normAtPlace_apply_of_isComplex hρ, normInf_snd]

/-- Above a Euclidean place, `φ ∘ τ = \overline{φ}`. -/
theorem comp_tau_eq_conj_of_euclid (φ : K.K →+* ℂ) (h : IsEuclidean K (mk (φ.comp (incl K)))) :
    φ.comp (tau K).toRingHom = ComplexEmbedding.conjugate φ := by
  have hσ : (extEmb K (mk (φ.comp (incl K))).embedding).comp (tau K).toRingHom
      = ComplexEmbedding.conjugate (extEmb K (mk (φ.comp (incl K))).embedding) :=
    extEmb'_eq_conj K h
  rcases embedding_cases K φ with h1 | h1 | h1 | h1
  · rw [h1]; exact hσ
  · rw [h1, comp_tau_tau, hσ, conj_conj']
  · rw [h1, conj_comp_tau, hσ]
  · rw [h1, conj_comp_tau, comp_tau_tau, hσ, conj_conj']

/-! ## The group `K¹_ℝ` and its action on the fibres of `𝐍` -/

variable {K}

theorem K1R_mul {γ γ' : mixedSpace K.K} (h : γ ∈ K1R K) (h' : γ' ∈ K1R K) : γ * γ' ∈ K1R K := by
  show normInf K (γ * γ') = 1
  rw [normInf_mul, show normInf K γ = 1 from h, show normInf K γ' = 1 from h', one_mul]

theorem one_mem_K1R : (1 : mixedSpace K.K) ∈ K1R K := normInf_one K

theorem ppE_K1R {γ : mixedSpace K.K} (h : γ ∈ K1R K) (φ : K.K →+* ℂ) : ppE K γ φ = 1 := by
  rw [ppE_eq_of_normInf_eq K ((show normInf K γ = 1 from h).trans (normInf_one K).symm), ppE_one]

theorem evalAt_ne_zero_of_K1R {γ : mixedSpace K.K} (h : γ ∈ K1R K) (φ : K.K →+* ℂ) :
    evalAt K.K γ φ ≠ 0 := by
  intro h0
  have := ppE_K1R h φ
  unfold ppE at this
  rw [h0, zero_mul] at this
  exact zero_ne_one this

theorem K1R_inv {γ : mixedSpace K.K} (h : γ ∈ K1R K) : γ⁻¹ ∈ K1R K := by
  show normInf K γ⁻¹ = 1
  rw [← normInf_one K]
  refine normInf_eq_of_ppE_eq K fun φ => ?_
  rw [ppE_inv, ppE_K1R h, ppE_one, inv_one]

theorem K1R_inv_mul {γ : mixedSpace K.K} (h : γ ∈ K1R K) : γ⁻¹ * γ = 1 := by
  refine ext_evalAt K.K fun φ => ?_
  rw [evalAt_mul, evalAt_inv, evalAt_one, inv_mul_cancel₀ (evalAt_ne_zero_of_K1R h φ)]

theorem isClosed_K1R : IsClosed (K1R K) :=
  isClosed_singleton.preimage (FibN.continuous_normInf K)

/-- If `w_φ = 0` and `𝐍(w) ∈ F_ℝ^•`, then the place below `φ` is Euclidean. -/
theorem euclid_of_evalAt_zero {w : mixedSpace K.K} (ht : normInf K w ∈ FRbullet K)
    {φ : K.K →+* ℂ} (h0 : evalAt K.K w φ = 0) : IsEuclidean K (mk (φ.comp (incl K))) := by
  by_contra hE
  have h1 := norm_ppE K w φ
  unfold ppE at h1
  rw [h0, zero_mul, norm_zero] at h1
  exact ht.2 _ hE h1.symm

/-- **`K¹_ℝ` acts transitively on the fibres of `𝐍` over `F_ℝ^•`** (Definition `nc:def:fibre`:
"for any `w_ρ` with `𝐍_ρ(w_ρ) = t_ρ`; it does not depend on `w_ρ`"). -/
theorem exists_K1R_mul {w w' : mixedSpace K.K} (ht : normInf K w ∈ FRbullet K)
    (h : normInf K w' = normInf K w) : ∃ γ ∈ K1R K, w' = w * γ := by
  have hpp : ∀ φ, ppE K w' φ = ppE K w φ := ppE_eq_of_normInf_eq K h
  -- zeros of `w` are zeros of `w'`, and come in pairs
  have hzero : ∀ φ : K.K →+* ℂ, evalAt K.K w φ = 0 →
      evalAt K.K w' φ = 0 ∧ evalAt K.K w (φ.comp (tau K).toRingHom) = 0 := by
    intro φ h0
    have hE := euclid_of_evalAt_zero ht h0
    have hc := comp_tau_eq_conj_of_euclid K φ hE
    refine ⟨?_, ?_⟩
    · have h1 := hpp φ
      unfold ppE at h1
      rw [h0, zero_mul, hc, evalAt_conjugate, Complex.mul_conj] at h1
      have h2 : Complex.normSq (evalAt K.K w' φ) = 0 := by exact_mod_cast h1
      exact Complex.normSq_eq_zero.1 h2
    · rw [hc, evalAt_conjugate, h0, map_zero]
  set γ : mixedSpace K.K := w' * w⁻¹ + (1 - w * w⁻¹) with hγ
  have hev : ∀ φ : K.K →+* ℂ, evalAt K.K γ φ
      = evalAt K.K w' φ / evalAt K.K w φ + (1 - evalAt K.K w φ / evalAt K.K w φ) := by
    intro φ
    rw [hγ, evalAt_add, evalAt_sub, evalAt_mul, evalAt_mul, evalAt_inv, evalAt_one]
    rfl
  refine ⟨γ, ?_, ?_⟩
  · show normInf K γ = 1
    rw [← normInf_one K]
    refine normInf_eq_of_ppE_eq K fun φ => ?_
    rw [ppE_one]
    unfold ppE
    rw [hev, hev]
    by_cases ha : evalAt K.K w φ = 0
    · obtain ⟨ha', hb⟩ := hzero φ ha
      rw [ha, hb]; simp
    by_cases hb : evalAt K.K w (φ.comp (tau K).toRingHom) = 0
    · have := (hzero _ hb).2
      rw [comp_tau_tau] at this
      exact absurd this ha
    have h1 := hpp φ
    unfold ppE at h1
    rw [div_self ha, div_self hb, sub_self, add_zero, add_zero, div_mul_div_comm, h1]
    exact div_self (mul_ne_zero ha hb)
  · refine ext_evalAt K.K fun φ => ?_
    rw [evalAt_mul, hev]
    by_cases ha : evalAt K.K w φ = 0
    · rw [ha, (hzero φ ha).1]; simp
    · field_simp
      ring

/-! ## The measure `σ_{∞,t}` -/

variable (K)

theorem measurable_mulLeft (w : mixedSpace K.K) : Measurable fun γ : mixedSpace K.K => w * γ :=
  (continuous_const.mul continuous_id).measurable

/-- `haarOne` is `Haar¹` or `0`. -/
theorem haarOne_spec : IsHaarOne K (haarOne K) ∨ haarOne K = 0 := by
  unfold haarOne
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr rfl

theorem isHaarOne_of_ne (h : haarOne K ≠ 0) : IsHaarOne K (haarOne K) :=
  (haarOne_spec K).resolve_right h

variable {K}

/-- `σ_{∞,t}` is the image of `Haar¹` under `γ ↦ wγ` for **any** `w` with `𝐍(w) = t`
(Definition `nc:def:fibre`). -/
theorem sigmaInf_eq (hH : IsHaarOne K (haarOne K)) {t : mixedSpace K.F} (ht : t ∈ FRbullet K)
    {w : mixedSpace K.K} (hw : normInf K w = t) :
    sigmaInf K t = (haarOne K).map (fun γ => w * γ) := by
  have hex : ∃ w, normInf K w = t := ⟨w, hw⟩
  unfold sigmaInf
  rw [dif_pos hex]
  have hw0 := hex.choose_spec
  obtain ⟨γ, hγ, hwγ⟩ := exists_K1R_mul (w := hex.choose) (w' := w) (by rw [hw0]; exact ht)
    (hw.trans hw0.symm)
  have hcomp : (fun x : mixedSpace K.K => w * x)
      = (fun x => hex.choose * x) ∘ (fun x => γ * x) := by
    funext x
    show w * x = hex.choose * (γ * x)
    rw [hwγ, mul_assoc]
  rw [hcomp, ← Measure.map_map (measurable_mulLeft K _) (measurable_mulLeft K _), hH.2.1 γ hγ]

theorem sigmaInf_eq_zero {t : mixedSpace K.F} (h : ¬ ∃ w, normInf K w = t) :
    sigmaInf K t = 0 := by
  unfold sigmaInf; rw [dif_neg h]

/-- `K¹_ℝ ∩ 𝔅_B`. -/
def K1Rbox (K : CField) (B : ℝ) : Set (mixedSpace K.K) := K1R K ∩ boxC K B

theorem isClosed_boxC (c : ℝ) : IsClosed (boxC K c) := by
  have : boxC K c = ⋂ v : InfinitePlace K.K,
      {x : mixedSpace K.K | ‖evalAt K.K x v.embedding‖ ≤ c} := by
    ext x
    simp only [boxC, box, Set.mem_ofPred_eq, Set.mem_iInter, normAtPlace_eq_norm_evalAt]
  rw [this]
  exact isClosed_iInter fun v =>
    isClosed_le (FibN.continuous_evalAt K.K _).norm continuous_const

theorem isCompact_boxC (c : ℝ) : IsCompact (boxC K c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxC c)
    (Metric.isBounded_closedBall.subset (FibN.boxC_subset_closedBall c))

theorem isCompact_K1Rbox (B : ℝ) : IsCompact (K1Rbox K B) :=
  (isCompact_boxC B).inter_left isClosed_K1R

/-- The comparison of two points of `K¹_ℝ` that both move `w` into `𝔅_c`
(the computation behind `nc:eq:sigmabox`). -/
theorem mem_K1Rbox_of {w γ γ₀ : mixedSpace K.K} {c B : ℝ} (ht : normInf K w ∈ FRbullet K)
    (hγ : γ ∈ K1R K) (hγ₀ : γ₀ ∈ K1R K) (h1 : w * γ ∈ boxC K c) (h2 : w * γ₀ ∈ boxC K c)
    (hB1 : 1 ≤ B)
    (hB : ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → c ^ 2 ≤ B * normAtPlace ρ (normInf K w)) :
    γ₀⁻¹ * γ ∈ K1Rbox K B := by
  refine ⟨K1R_mul (K1R_inv hγ₀) hγ, fun v => ?_⟩
  show normAtPlace v (γ₀⁻¹ * γ) ≤ B
  set φ := v.embedding with hφ
  set φ' := φ.comp (tau K).toRingHom with hφ'
  rw [normAtPlace_eq_norm_evalAt, evalAt_mul, evalAt_inv, norm_mul, norm_inv]
  have hg0 : evalAt K.K γ₀ φ * evalAt K.K γ₀ φ' = 1 := ppE_K1R hγ₀ φ
  have hg : evalAt K.K γ φ * evalAt K.K γ φ' = 1 := ppE_K1R hγ φ
  have hn0 : ‖evalAt K.K γ₀ φ‖ * ‖evalAt K.K γ₀ φ'‖ = 1 := by rw [← norm_mul, hg0, norm_one]
  have hpos0 : 0 < ‖evalAt K.K γ₀ φ‖ := norm_pos_iff.2 (evalAt_ne_zero_of_K1R hγ₀ φ)
  have hinv : ‖evalAt K.K γ₀ φ‖⁻¹ = ‖evalAt K.K γ₀ φ'‖ := by
    field_simp
    linarith
  rw [hinv, mul_comm]
  by_cases hE : IsEuclidean K (mk (φ.comp (incl K)))
  · have hc := comp_tau_eq_conj_of_euclid K φ hE
    have e1 : ‖evalAt K.K γ φ‖ = 1 := by
      rw [hφ', hc, evalAt_conjugate] at hg
      have : ‖evalAt K.K γ φ‖ * ‖evalAt K.K γ φ‖ = 1 := by
        have h3 := congrArg norm hg
        rwa [norm_mul, RCLike.norm_conj, norm_one] at h3
      nlinarith [norm_nonneg (evalAt K.K γ φ)]
    have e2 : ‖evalAt K.K γ₀ φ'‖ = 1 := by
      have h4 : ‖evalAt K.K γ₀ φ'‖ = ‖evalAt K.K γ₀ φ‖ := by
        rw [hφ', hc, evalAt_conjugate, RCLike.norm_conj]
      rw [h4] at hn0
      rw [h4]
      nlinarith [norm_nonneg (evalAt K.K γ₀ φ)]
    rw [e1, e2, one_mul]; exact hB1
  · set T := normAtPlace (mk (φ.comp (incl K))) (normInf K w) with hT
    have hTpos : 0 < T :=
      lt_of_le_of_ne (normAtPlace_nonneg _ _) (Ne.symm (ht.2 _ hE))
    have hT' : ‖evalAt K.K w φ‖ * ‖evalAt K.K w φ'‖ = T := by
      rw [hT, ← norm_ppE, ppE, norm_mul]
    have ha : ‖evalAt K.K w φ‖ * ‖evalAt K.K γ φ‖ ≤ c := by
      have := h1 v
      rwa [normAtPlace_eq_norm_evalAt, evalAt_mul, norm_mul] at this
    have hb : ‖evalAt K.K w φ'‖ * ‖evalAt K.K γ₀ φ'‖ ≤ c := by
      have := h2 (mk φ')
      rwa [← norm_evalAt, evalAt_mul, norm_mul] at this
    have hprod : (‖evalAt K.K γ φ‖ * ‖evalAt K.K γ₀ φ'‖) * T ≤ B * T := by
      calc (‖evalAt K.K γ φ‖ * ‖evalAt K.K γ₀ φ'‖) * T
          = (‖evalAt K.K w φ‖ * ‖evalAt K.K γ φ‖) * (‖evalAt K.K w φ'‖ * ‖evalAt K.K γ₀ φ'‖) := by
            rw [← hT']; ring
        _ ≤ c * c := mul_le_mul ha hb (by positivity) ((by positivity : (0:ℝ) ≤ _).trans ha)
        _ = c ^ 2 := (sq c).symm
        _ ≤ B * T := hB _ hE
    exact le_of_mul_le_mul_right hprod hTpos

/-- `σ_{∞,t}(𝔅_c) ≤ Haar¹(K¹_ℝ ∩ 𝔅_B)` if `B ≥ 1` and `B ≥ c²/|t_ρ|` at the places that are not
Euclidean (the estimate that replaces the explicit formula `nc:eq:sigmabox`). -/
theorem sigmaInf_box_le (hH : IsHaarOne K (haarOne K)) {t : mixedSpace K.F} (ht : t ∈ FRbullet K)
    {c B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ → c ^ 2 ≤ B * normAtPlace ρ t) :
    sigmaInf K t (boxC K c) ≤ haarOne K (K1Rbox K B) := by
  by_cases hex : ∃ w, normInf K w = t
  swap
  · rw [sigmaInf_eq_zero hex]; simp
  obtain ⟨w, hw⟩ := hex
  rw [sigmaInf_eq hH ht hw, Measure.map_apply (measurable_mulLeft K w)
    (isClosed_boxC c).measurableSet]
  set A : Set (mixedSpace K.K) := (fun γ => w * γ) ⁻¹' boxC K c with hA
  have h1 : haarOne K A ≤ haarOne K (A ∩ K1R K) := by
    calc haarOne K A ≤ haarOne K (A ∩ K1R K ∪ (K1R K)ᶜ) := measure_mono fun x hx => by
          by_cases hk : x ∈ K1R K
          · exact Or.inl ⟨hx, hk⟩
          · exact Or.inr hk
      _ ≤ haarOne K (A ∩ K1R K) + haarOne K (K1R K)ᶜ := measure_union_le _ _
      _ = haarOne K (A ∩ K1R K) := by rw [hH.1, add_zero]
  refine h1.trans ?_
  rcases (A ∩ K1R K).eq_empty_or_nonempty with he | ⟨γ₀, hγ₀A, hγ₀⟩
  · rw [he]; simp
  have hsub : A ∩ K1R K ⊆ (fun γ => γ₀⁻¹ * γ) ⁻¹' K1Rbox K B := by
    rintro γ ⟨hγA, hγ⟩
    exact mem_K1Rbox_of (hw ▸ ht) hγ hγ₀ hγA hγ₀A hB1 (hw ▸ hB)
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_mulLeft K _) (isCompact_K1Rbox B).isClosed.measurableSet,
    hH.2.1 _ (K1R_inv hγ₀)]

theorem sigmaInf_box_lt_top (hH : IsHaarOne K (haarOne K)) {t : mixedSpace K.F}
    (ht : t ∈ FRbullet K) (c : ℝ) : sigmaInf K t (boxC K c) < ⊤ := by
  set B : ℝ := 1 + ∑ ρ : InfinitePlace K.F, c ^ 2 / normAtPlace ρ t with hB
  have hnn : ∀ ρ : InfinitePlace K.F, 0 ≤ c ^ 2 / normAtPlace ρ t := fun ρ =>
    div_nonneg (sq_nonneg c) (normAtPlace_nonneg _ _)
  have hB1 : 1 ≤ B := by
    rw [hB]; linarith [Finset.sum_nonneg fun ρ (_ : ρ ∈ Finset.univ) => hnn ρ]
  refine lt_of_le_of_lt (sigmaInf_box_le hH ht hB1 fun ρ hρ => ?_)
    (hH.2.2.1 _ (isCompact_K1Rbox B))
  have hT : 0 < normAtPlace ρ t := lt_of_le_of_ne (normAtPlace_nonneg _ _) (Ne.symm (ht.2 ρ hρ))
  have h1 : c ^ 2 / normAtPlace ρ t ≤ B := by
    have := Finset.single_le_sum (fun ρ (_ : ρ ∈ Finset.univ) => hnn ρ) (Finset.mem_univ ρ)
    rw [hB]; linarith
  calc c ^ 2 = c ^ 2 / normAtPlace ρ t * normAtPlace ρ t := by field_simp
    _ ≤ B * normAtPlace ρ t := mul_le_mul_of_nonneg_right h1 hT.le

/-! ## `nc:eq:sigmabox` (finiteness) and Lemma `nc:lem:fibreprops`(b) -/

variable (K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

instance instSigmaFinProb (δ : NHat K 𝔞) : IsProbabilityMeasure (sigmaFin K 𝔞 δ) := by
  unfold sigmaFin; infer_instance

theorem sigma_box (x : mixedSpace K.F × NHat K 𝔞) (c : ℝ) :
    sigma K 𝔞 x (boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞))) = sigmaInf K x.1 (boxC K c) := by
  unfold sigma
  rw [Measure.prod_prod, measure_univ, mul_one]

/-- **`nc:eq:sigmabox`, finiteness**: `σ_{t,δ}(𝔅_c × 𝔞̂) < ∞` for `t ∈ F_ℝ^•`. Holds in the model
without hypothesis (if `Haar¹` does not exist, `haarOne = 0`). -/
theorem sigmaBoxFinite : FibN.SigmaBoxFinite K 𝔞 := by
  intro x hx c
  rw [sigma_box]
  rcases haarOne_spec K with hH | h0
  · exact sigmaInf_box_lt_top hH hx.1 c
  · have : sigmaInf K x.1 = 0 := by
      unfold sigmaInf
      split_ifs
      · rw [h0, Measure.map_zero]
      · rfl
    rw [this]; simp

/-- A continuous function that vanishes outside `𝔅_c × 𝔞̂` is bounded. -/
theorem exists_bound_of_suppInBox {H : G K 𝔞 → ℝ} (hH : Continuous H) {c : ℝ}
    (hs : SuppInBox K 𝔞 c H) : ∃ C : ℝ, ∀ x, |H x| ≤ C := by
  have hcomp : IsCompact (boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞))) :=
    (isCompact_boxC c).prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x.1 ∈ boxC K c
  · exact (hC x ⟨hx, trivial⟩).trans (le_max_left _ _)
  · rw [hs x hx, abs_zero]; exact le_max_right _ _

theorem integrable_sigma {H : G K 𝔞 → ℝ} (hH : Continuous H) {c : ℝ}
    (hs : SuppInBox K 𝔞 c H) (x : mixedSpace K.F × NHat K 𝔞)
    (hfin : sigma K 𝔞 x (boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞))) < ⊤) :
    Integrable H (sigma K 𝔞 x) := by
  obtain ⟨C, hC⟩ := exists_bound_of_suppInBox K 𝔞 hH hs
  have hsub : Function.support H ⊆ boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞)) := by
    intro y hy
    refine ⟨?_, trivial⟩
    by_contra hb
    exact hy (hs y hb)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact Measure.integrableOn_of_bounded hfin.ne hH.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using hC z)

/-- **Lemma `nc:lem:fibreprops`(b)**, with `Λ_3(η₀) = Haar¹(K¹_ℝ ∩ 𝔅_B)`, `B = max(1, 9/η₀)`,
in place of the paper's explicit constant. No hypothesis. -/
theorem fibrePropsB : FibrePropsB K 𝔞 := by
  intro η₀ hη₀ _
  set B : ℝ := max 1 (9 / η₀) with hB
  refine ⟨(haarOne K (K1Rbox K B)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro H H' c hH hH' hs hs' hc x hx hη
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  rcases haarOne_spec K with hHaar | h0
  swap
  · have hz : sigma K 𝔞 x = 0 := by
      have : sigmaInf K x.1 = 0 := by
        unfold sigmaInf
        split_ifs
        · rw [h0, Measure.map_zero]
        · rfl
      unfold sigma
      rw [this, Measure.zero_prod]
    unfold Psi
    rw [hz, integral_zero_measure, integral_zero_measure, sub_zero, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg hc0
  set S : Set (G K 𝔞) := boxC K 3 ×ˢ (Set.univ : Set (AHat K 𝔞)) with hS
  have hSm : MeasurableSet S := ((isClosed_boxC 3).prod isClosed_univ).measurableSet
  have hle : sigma K 𝔞 x S ≤ haarOne K (K1Rbox K B) := by
    rw [hS, sigma_box]
    refine sigmaInf_box_le hHaar hx (le_max_left _ _) fun ρ hρ => ?_
    have h1 : 9 / η₀ ≤ B := le_max_right _ _
    have h2 : (9 : ℝ) ≤ B * η₀ := by
      have := mul_le_mul_of_nonneg_right h1 hη₀.le
      rwa [div_mul_cancel₀ _ hη₀.ne'] at this
    have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    calc (3 : ℝ) ^ 2 = 9 := by norm_num
      _ ≤ B * η₀ := h2
      _ ≤ B * normAtPlace ρ x.1 := mul_le_mul_of_nonneg_left (hη ρ hρ) hB0
  have hfinB : haarOne K (K1Rbox K B) < ⊤ := hHaar.2.2.1 _ (isCompact_K1Rbox B)
  have hfin : sigma K 𝔞 x S < ⊤ := lt_of_le_of_lt hle hfinB
  have hi := integrable_sigma K 𝔞 hH hs x hfin
  have hi' := integrable_sigma K 𝔞 hH' hs' x hfin
  unfold Psi
  rw [← integral_sub hi hi', ← Real.norm_eq_abs]
  have hind : Integrable (S.indicator fun _ : G K 𝔞 => c) (sigma K 𝔞 x) :=
    (integrable_indicator_iff hSm).2 (integrableOn_const hfin.ne)
  have h1 := norm_integral_le_of_norm_le hind (f := fun y => H y - H' y)
    (ae_of_all _ fun y => by
      by_cases hy : y.1 ∈ boxC K 3
      · have : y ∈ S := ⟨hy, trivial⟩
        simpa [Set.indicator, this] using hc y
      · have : y ∉ S := fun h => hy h.1
        simp [Set.indicator, this, hs y hy, hs' y hy])
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul] at h1
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hfinB.ne hle) hc0

/-! ## Lemma `nc:lem:fibreprops`(a) at the infinite places -/

variable {K}

/-- `σ_{∞,t}` is carried by the fibre `𝐍⁻¹(t)`. -/
theorem sigmaInf_compl {t : mixedSpace K.F} (ht : t ∈ FRbullet K) :
    sigmaInf K t {w | normInf K w ≠ t} = 0 := by
  rcases haarOne_spec K with hH | h0
  swap
  · have : sigmaInf K t = 0 := by
      unfold sigmaInf
      split_ifs
      · rw [h0, Measure.map_zero]
      · rfl
    rw [this]; simp
  by_cases hex : ∃ w, normInf K w = t
  swap
  · rw [sigmaInf_eq_zero hex]; simp
  obtain ⟨w, hw⟩ := hex
  have hm : MeasurableSet {w : mixedSpace K.K | normInf K w ≠ t} :=
    (isOpen_ne_fun (FibN.continuous_normInf K) continuous_const).measurableSet
  rw [sigmaInf_eq hH ht hw, Measure.map_apply (measurable_mulLeft K w) hm]
  refine measure_mono_null ?_ hH.1
  intro γ hγ hk
  apply hγ
  show normInf K (w * γ) = t
  rw [normInf_mul, hw, show normInf K γ = 1 from hk, mul_one]

/-- A nonzero `Haar¹` charges every open set that meets `K¹_ℝ`. -/
theorem haarOne_pos (hne : haarOne K ≠ 0) {V : Set (mixedSpace K.K)} (hV : IsOpen V)
    {γ₁ : mixedSpace K.K} (hγ₁ : γ₁ ∈ K1R K) (hγ₁V : γ₁ ∈ V) : 0 < haarOne K V := by
  have hH := isHaarOne_of_ne K hne
  by_contra hcon
  have hV0 : haarOne K V = 0 := le_antisymm (not_lt.1 hcon) bot_le
  let W : K1R K → Set (mixedSpace K.K) := fun γ => (fun x => γ₁ * (γ : mixedSpace K.K)⁻¹ * x) ⁻¹' V
  have hWo : ∀ γ, IsOpen (W γ) := fun γ => hV.preimage (continuous_const.mul continuous_id)
  have hW0 : ∀ γ, haarOne K (W γ) = 0 := fun γ => by
    show haarOne K ((fun x => γ₁ * (γ : mixedSpace K.K)⁻¹ * x) ⁻¹' V) = 0
    rw [← Measure.map_apply (measurable_mulLeft K _) hV.measurableSet,
      hH.2.1 _ (K1R_mul hγ₁ (K1R_inv γ.2)), hV0]
  have hmem : ∀ γ : K1R K, (γ : mixedSpace K.K) ∈ W γ := fun γ => by
    show γ₁ * (γ : mixedSpace K.K)⁻¹ * γ ∈ V
    rw [mul_assoc, K1R_inv_mul γ.2, mul_one]; exact hγ₁V
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have hcover : K1R K ⊆ ⋃ i ∈ T, W i := by
    rw [hTU]
    intro γ hγ
    exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, hmem ⟨γ, hγ⟩⟩
  have hK0 : haarOne K (K1R K) = 0 :=
    measure_mono_null hcover ((measure_biUnion_null_iff hT).2 fun i _ => hW0 i)
  apply hne
  rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self (K1R K)]
  exact measure_union_null hK0 hH.1

/-- **Lemma `nc:lem:fibreprops`(a), infinite places**: `σ_{∞,t}` charges every neighbourhood of
every point of the fibre. -/
theorem sigmaInf_pos (hne : haarOne K ≠ 0) (d : mixedSpace K.K) (ht : normInf K d ∈ FRbullet K)
    {U : Set (mixedSpace K.K)} (hU : IsOpen U) (hd : d ∈ U) : 0 < sigmaInf K (normInf K d) U := by
  have hH := isHaarOne_of_ne K hne
  rw [sigmaInf_eq hH ht rfl, Measure.map_apply (measurable_mulLeft K d) hU.measurableSet]
  refine haarOne_pos hne (hU.preimage (continuous_const.mul continuous_id)) one_mem_K1R ?_
  show d * 1 ∈ U
  rw [mul_one]; exact hd

/-! ## Lemma `nc:lem:fibreprops`(a) -/

variable (K)

/-- **(P), existence of `Haar¹`** (part4.tex, Section `nc:sub:fibre`, "The measure on the norm
one group"): the measure characterised by `IsHaarOne` exists and is not zero. (It is
`ℛ⁻¹ ∏_ρ h_ρ`; that it gives mass one to a fundamental domain of `U¹` uses
Lemma `nc:lem:U1`.) -/
def HaarOneNeZero : Prop := haarOne K ≠ 0

/-- **(P), Lemma `nc:lem:fibreprops`(a) at the finite places** (= Lemma `cm:lem:fibreprops`(a),
Lemma `cm:lem:local`(e)), for the product over `v ∣ p`: for `δ ∈ N(𝔞_p)` with all `δ_v ≠ 0`,
`∏_{v ∣ p} σ_{v,δ_v}` is carried by `N⁻¹(δ)` and charges every neighbourhood of every point
of it. -/
def FibrePropsAFin : Prop :=
  ∀ (p : Nat.Primes) (δ : NHatP K 𝔞 p), δ ∈ normSetP K 𝔞 p →
    sigmaP K 𝔞 p δ {y | normHatP K 𝔞 p y ≠ δ} = 0 ∧
    ∀ y : AHatP K 𝔞 p, normHatP K 𝔞 p y = δ → ∀ U : Set (AHatP K 𝔞 p), IsOpen U → y ∈ U →
      0 < sigmaP K 𝔞 p δ U

variable {K} {𝔞}

/-- **Lemma `nc:lem:fibreprops`(a)**: the support of `σ_{t,δ}` is the whole fibre, from the
existence of `Haar¹` and the statement at the finite places. -/
theorem fibrePropsA_of (hne : HaarOneNeZero K) (hfin : FibrePropsAFin K 𝔞) :
    FibrePropsA K 𝔞 := by
  rintro ⟨t, δ⟩ ⟨ht, hδ⟩
  have ht : t ∈ FRbullet K := ht
  have hδ : ∀ p : Nat.Primes, δ p ∈ normSetP K 𝔞 p := hδ
  constructor
  · have hsub : (normHat K 𝔞 ⁻¹' {(t, δ)})ᶜ
        ⊆ ({w : mixedSpace K.K | normInf K w ≠ t} ×ˢ (Set.univ : Set (AHat K 𝔞))) ∪
          ⋃ p : Nat.Primes, (Set.univ : Set (mixedSpace K.K)) ×ˢ
            {y : AHat K 𝔞 | normHatP K 𝔞 p (y p) ≠ δ p} := by
      intro d hd
      by_contra hcon
      simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true,
        true_and, Set.mem_iUnion, not_or, not_not, not_exists] at hcon
      refine hd ?_
      show normHat K 𝔞 d = (t, δ)
      exact Prod.ext hcon.1 (funext hcon.2)
    refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun p => ?_))
    · unfold sigma
      rw [Measure.prod_prod, sigmaInf_compl ht, zero_mul]
    · unfold sigma
      rw [Measure.prod_prod]
      have hmeas : MeasurableSet {a : AHatP K 𝔞 p | normHatP K 𝔞 p a ≠ δ p} :=
        (isOpen_ne_fun (FibN.continuous_normHatP K 𝔞 p) continuous_const).measurableSet
      have : sigmaFin K 𝔞 δ {y : AHat K 𝔞 | normHatP K 𝔞 p (y p) ≠ δ p} = 0 := by
        have h1 : {y : AHat K 𝔞 | normHatP K 𝔞 p (y p) ≠ δ p}
            = (fun y : AHat K 𝔞 => y p) ⁻¹' {a | normHatP K 𝔞 p a ≠ δ p} := rfl
        rw [h1, ← Measure.map_apply (measurable_pi_apply p) hmeas]
        unfold sigmaFin
        rw [Measure.infinitePi_map_eval]
        exact (hfin p (δ p) (hδ p)).1
      rw [this, mul_zero]
  · rintro ⟨w, y⟩ hd U hU hdU
    have hw : normInf K w = t := congrArg Prod.fst hd
    have hy : ∀ p : Nat.Primes, normHatP K 𝔞 p (y p) = δ p :=
      fun p => congrFun (congrArg Prod.snd hd) p
    obtain ⟨U1, U2, hU1, hU2, hw1, hy2, hsub⟩ := isOpen_prod_iff.1 hU w y hdU
    obtain ⟨I, V, hV, hpi⟩ := isOpen_pi_iff.1 hU2 y hy2
    refine lt_of_lt_of_le ?_ (measure_mono ((Set.prod_mono (Set.Subset.refl U1) hpi).trans hsub))
    unfold sigma
    rw [Measure.prod_prod]
    refine ENNReal.mul_pos ?_ ?_
    · show sigmaInf K t U1 ≠ 0
      rw [← hw]; exact (sigmaInf_pos hne w (hw ▸ ht) hU1 hw1).ne'
    · unfold sigmaFin
      rw [Measure.infinitePi_pi _ (fun i hi => (hV i hi).1.measurableSet), Finset.prod_ne_zero_iff]
      intro i hi
      exact ((hfin i (δ i) (hδ i)).2 (y i) (hy i) _ (hV i hi).1 (hV i hi).2).ne'

end
end FibM
end PartIV
end ArithmeticRigidity

/-
# Part IV: a continuous section of the norm `𝐍 : K_ℝ → F_ℝ` over `F_ℝ^•`

The paper's parametrisation of the fibres of `𝐍` at `γ = 1` (`part4.tex`, proof of Lemma
`nc:lem:fibreprops`(c)): `sec t` has the coordinate `√t_ρ` at the complex place of `K` over a
Euclidean place `ρ` of `F`, and the coordinates `(t_ρ, 1)` at the two places of `K` over a
Lorentzian or complex place `ρ`.

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `normInfSection : NormInfSection K` (`continuous_sec`, `normInf_sec`).
* `psiContT : PsiContT K 𝔞`: for `H` continuous with compact support, `t ↦ Ψ_H(t, δ)` is
  continuous on `F_ℝ^•` (unconditional).
* `fibrePropsC_final : NormSetOpen K 𝔞 → SigmaLocMap K 𝔞 → FibrePropsC K 𝔞`: Lemma
  `nc:lem:fibreprops`(c) from the two facts at the finite places.
-/
import ArithmeticRigidity.PartIV.FibCont

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace FibS

open PartIII PartII.Fibres FibAlg FibM FibP FibC

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

local notation "cj" => ComplexEmbedding.conjugate

theorem cj_inj {φ ψ : K.K →+* ℂ} (h : cj φ = cj ψ) : φ = ψ := by
  rw [← conj_conj' φ, h, conj_conj']

/-- `τ` is not the identity: `σ ∘ τ ≠ σ`. -/
theorem comp_tau_ne (σ : K.K →+* ℂ) : σ.comp (tau K).toRingHom ≠ σ := by
  obtain ⟨z, hz, him⟩ := K.not_real
  intro h
  have h1 := RingHom.congr_fun h ⟨z, hz⟩
  have h2 : tau K ⟨z, hz⟩ = ⟨z, hz⟩ := σ.injective h1
  have h3 := congrArg (fun t : K.K => (t : ℂ)) h2
  simp only [coe_tau] at h3
  exact him (Complex.conj_eq_iff_im.1 h3)

/-- The place of `F` under an embedding of `K`. -/
def pl (φ : K.K →+* ℂ) : InfinitePlace K.F := mk (φ.comp (incl K))

theorem pl_conj (φ : K.K →+* ℂ) : pl K (cj φ) = pl K φ :=
  mk_conjugate_eq (φ.comp (incl K))

theorem pl_extEmb (ρ : InfinitePlace K.F) : pl K (extEmb K ρ.embedding) = ρ := by
  unfold pl; rw [extEmb_comp, mk_embedding]

theorem pl_comp_tau (φ : K.K →+* ℂ) : pl K (φ.comp (tau K).toRingHom) = pl K φ := by
  unfold pl
  congr 1
  exact RingHom.ext fun x => by simp [tau_incl]

/-- At a place that is not Euclidean, `σ ∘ τ` is not the conjugate of `σ`. -/
theorem comp_tau_ne_conj {ρ : InfinitePlace K.F} (hρ : ¬ IsEuclidean K ρ) :
    (extEmb K ρ.embedding).comp (tau K).toRingHom ≠ cj (extEmb K ρ.embedding) := by
  intro h
  have key : (extEmb K ρ.embedding).comp (incl K) = ρ.embedding := extEmb_comp K ρ.embedding
  have hreal : IsReal ρ := by
    rw [isReal_iff, ComplexEmbedding.isReal_iff]
    have h1 := congrArg (fun ψ : K.K →+* ℂ => ψ.comp (incl K)) h
    have h2 : ((extEmb K ρ.embedding).comp (tau K).toRingHom).comp (incl K)
        = (extEmb K ρ.embedding).comp (incl K) :=
      RingHom.ext fun x => by simp [tau_incl]
    have h3 : (cj (extEmb K ρ.embedding)).comp (incl K)
        = cj ((extEmb K ρ.embedding).comp (incl K)) := rfl
    have h4 : (extEmb K ρ.embedding).comp (incl K)
        = cj ((extEmb K ρ.embedding).comp (incl K)) := h2.symm.trans (h1.trans h3)
    rw [key] at h4
    exact h4.symm
  by_cases hL : IsLorentzian K ρ
  · rw [(lorentzian_real K hL).1] at h
    exact comp_tau_ne K _ h
  · exact hρ ⟨hreal, hL⟩

/-- The coordinate of the section at the embedding `φ` of `K`, over the place `ρ` of `F`. -/
def gval (t : mixedSpace K.F) (ρ : InfinitePlace K.F) (φ : K.K →+* ℂ) : ℂ :=
  if IsEuclidean K ρ then ((Real.sqrt (evalAt K.F t ρ.embedding).re : ℝ) : ℂ)
  else if φ = extEmb K ρ.embedding then evalAt K.F t ρ.embedding
  else if φ = cj (extEmb K ρ.embedding) then (starRingEnd ℂ) (evalAt K.F t ρ.embedding)
  else 1

theorem gval_conj (t : mixedSpace K.F) (ρ : InfinitePlace K.F) (φ : K.K →+* ℂ) :
    gval K t ρ (cj φ) = (starRingEnd ℂ) (gval K t ρ φ) := by
  unfold gval
  by_cases hE : IsEuclidean K ρ
  · simp only [ite_eq_left hE, Complex.conj_ofReal]
  simp only [ite_eq_right hE]
  set σ := extEmb K ρ.embedding with hσ
  have key : ρ.embedding = σ.comp (incl K) := (extEmb_comp K ρ.embedding).symm
  by_cases h1 : φ = σ
  · by_cases h3 : cj σ = σ
    · rw [h1, ite_eq_left h3, ite_eq_left rfl]
      have hρe : cj ρ.embedding = ρ.embedding := by
        have e1 : cj (σ.comp (incl K)) = (cj σ).comp (incl K) := rfl
        rw [key, e1, h3]
      rw [← evalAt_conjugate, hρe]
    · rw [h1, ite_eq_right h3, ite_eq_left rfl, ite_eq_left rfl]
  · by_cases h2 : φ = cj σ
    · subst h2
      rw [conj_conj', ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, Complex.conj_conj]
    · have h4 : cj φ ≠ σ := fun h => h2 (by rw [← h, conj_conj'])
      have h5 : cj φ ≠ cj σ := fun h => h1 (cj_inj K h)
      rw [ite_eq_right h4, ite_eq_right h5, ite_eq_right h1, ite_eq_right h2, map_one]

theorem continuous_gval (ρ : InfinitePlace K.F) (φ : K.K →+* ℂ) :
    Continuous fun t : mixedSpace K.F => gval K t ρ φ := by
  have h := FibN.continuous_evalAt K.F ρ.embedding
  unfold gval
  split_ifs
  · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_re.comp h))
  · exact h
  · exact Complex.continuous_conj.comp h
  · exact continuous_const

/-- The section of the norm. -/
def sec (t : mixedSpace K.F) : mixedSpace K.K :=
  (fun v => (gval K t (pl K v.1.embedding) v.1.embedding).re,
   fun v => gval K t (pl K v.1.embedding) v.1.embedding)

theorem continuous_sec : Continuous (sec K) :=
  Continuous.prodMk
    (continuous_pi fun _ => Complex.continuous_re.comp (continuous_gval K _ _))
    (continuous_pi fun _ => continuous_gval K _ _)

theorem evalAt_sec (t : mixedSpace K.F) (φ : K.K →+* ℂ) :
    evalAt K.K (sec K t) φ = gval K t (pl K φ) φ := by
  unfold evalAt
  split_ifs with h h'
  · have hφ : (mk φ).embedding = φ := embedding_mk_eq_of_isReal (isReal_mk_iff.1 h)
    have hc : cj φ = φ := ComplexEmbedding.isReal_iff.1 (isReal_mk_iff.1 h)
    have hreal : (starRingEnd ℂ) (gval K t (pl K φ) φ) = gval K t (pl K φ) φ := by
      rw [← gval_conj, hc]
    show (((gval K t (pl K (mk φ).embedding) (mk φ).embedding).re : ℝ) : ℂ) = _
    rw [hφ]
    exact Complex.conj_eq_iff_re.1 hreal
  · show gval K t (pl K (mk φ).embedding) (mk φ).embedding = _
    rw [h']
  · show (starRingEnd ℂ) (gval K t (pl K (mk φ).embedding) (mk φ).embedding) = _
    rcases embedding_mk_eq φ with h1 | h1
    · exact absurd h1 h'
    · rw [h1, pl_conj, gval_conj, Complex.conj_conj]

theorem ppE_sec {t : mixedSpace K.F} (ht : t ∈ FRbullet K) (ρ : InfinitePlace K.F) :
    ppE K (sec K t) (extEmb K ρ.embedding) = evalAt K.F t ρ.embedding := by
  unfold ppE
  rw [evalAt_sec, evalAt_sec, pl_comp_tau, pl_extEmb]
  unfold gval
  by_cases hE : IsEuclidean K ρ
  · rw [ite_eq_left hE, ite_eq_left hE]
    have h1 : evalAt K.F t ρ.embedding = ((t.1 ⟨ρ, hE.1⟩ : ℝ) : ℂ) :=
      evalAt_embedding_real K.F t hE.1
    rw [h1, Complex.ofReal_re, ← Complex.ofReal_mul, Real.mul_self_sqrt (ht.1 ρ hE)]
  · rw [ite_eq_right hE, ite_eq_right hE, ite_eq_left rfl, ite_eq_right (comp_tau_ne K _), ite_eq_right (comp_tau_ne_conj K hE),
      mul_one]

theorem normInf_sec {t : mixedSpace K.F} (ht : t ∈ FRbullet K) : normInf K (sec K t) = t := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · rw [normInf_fst, ppE_sec K ht, evalAt_embedding_real K.F t ρ.2, Complex.ofReal_re]
  · rw [normInf_snd, ppE_sec K ht, evalAt_embedding_complex K.F t ρ.2]

/-- The norm `𝐍 : K_ℝ → F_ℝ` has a continuous section over `F_ℝ^•`. -/
theorem normInfSection : NormInfSection K :=
  ⟨sec K, (continuous_sec K).continuousOn, fun _ ht => normInf_sec K ht⟩

variable (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **Lemma `nc:lem:fibreprops`(c), dependence on `t`**: for `H` continuous with compact
support, `t ↦ Ψ_H(t, δ)` is continuous on `F_ℝ^•`. -/
theorem psiContT : PsiContT K 𝔞 := psiContT_of (normInfSection K)

/-- **Lemma `nc:lem:fibreprops`(c)** from the two facts at the finite places. -/
theorem fibrePropsC_final (hopen : NormSetOpen K 𝔞) (hloc : SigmaLocMap K 𝔞) :
    FibrePropsC K 𝔞 :=
  fibrePropsC_of hopen hloc (psiContT K 𝔞)

end
end FibS
end PartIV
end ArithmeticRigidity

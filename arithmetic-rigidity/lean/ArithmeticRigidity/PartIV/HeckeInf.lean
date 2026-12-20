import ArithmeticRigidity.PartIV.HeckeStatement
import ArithmeticRigidity.PartIV.PFWWithin

/-!
# The infinity type of `ψ(τ𝔠/𝔠)`

Complex conjugation `conjR` on the mixed space of `K`, `qR x = conj x / x`, and the character
`omegaInf ξ x = ξ(conj x / x)` (`isInfChar_omegaInf`, `omegaInf_mixedEmbedding`).
No hypotheses; no issues.
-/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII FibM HaarOne PFW

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The conjugation `τ` on `K_ℝ` -/

/-- `φ ∘ τ`. -/
def tauEmb (φ : K.K →+* ℂ) : K.K →+* ℂ := φ.comp (tau K).toRingHom

theorem tauEmb_apply (φ : K.K →+* ℂ) (z : K.K) : tauEmb K φ z = φ (tau K z) := rfl

theorem tauEmb_tauEmb (φ : K.K →+* ℂ) : tauEmb K (tauEmb K φ) = φ := by
  ext z
  rw [tauEmb_apply, tauEmb_apply, tau_tau]

/-- `τ` on `K_ℝ`: `(τx)_φ = x_{φ∘τ}`. -/
def conjR (x : mixedSpace K.K) : mixedSpace K.K :=
  (fun w => (evalAt K.K x (tauEmb K w.1.embedding)).re,
   fun w => evalAt K.K x (tauEmb K w.1.embedding))

theorem evalAt_conjR (x : mixedSpace K.K) (φ : K.K →+* ℂ) :
    evalAt K.K (conjR K x) φ = evalAt K.K x (tauEmb K φ) := by
  by_cases h : IsReal (mk φ)
  · rw [evalAt_real K.K _ h]
    show (((evalAt K.K x (tauEmb K (mk φ).embedding)).re : ℝ) : ℂ) = _
    have hφ : ComplexEmbedding.IsReal φ := isReal_mk_iff.1 h
    rw [embedding_mk_eq_of_isReal hφ]
    have hreal : ComplexEmbedding.conjugate (tauEmb K φ) = tauEmb K φ := by
      ext z
      rw [ComplexEmbedding.conjugate_coe_eq, tauEmb_apply]
      have := congrArg (fun ψ : K.K →+* ℂ => ψ (tau K z)) (ComplexEmbedding.isReal_iff.1 hφ)
      simpa [ComplexEmbedding.conjugate_coe_eq] using this
    have h1 := FibAlg.evalAt_conjugate K.K x (tauEmb K φ)
    rw [hreal] at h1
    exact Complex.conj_eq_iff_re.1 h1.symm
  · rw [evalAt_complex K.K _ h]
    show (if (mk φ).embedding = φ then evalAt K.K x (tauEmb K (mk φ).embedding)
      else (starRingEnd ℂ) (evalAt K.K x (tauEmb K (mk φ).embedding))) = _
    split_ifs with he
    · rw [he]
    · have he' : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
        (embedding_mk_eq φ).resolve_left he
      rw [he']
      have : tauEmb K (ComplexEmbedding.conjugate φ) = ComplexEmbedding.conjugate (tauEmb K φ) :=
        rfl
      rw [this, FibAlg.evalAt_conjugate, Complex.conj_conj]

theorem conjR_mul (x y : mixedSpace K.K) : conjR K (x * y) = conjR K x * conjR K y := by
  refine ext_evalAt K.K fun φ => ?_
  rw [evalAt_conjR, evalAt_mul, evalAt_mul, evalAt_conjR, evalAt_conjR]

theorem conjR_mixedEmbedding (z : K.K) :
    conjR K (mixedEmbedding K.K z) = mixedEmbedding K.K (tau K z) := by
  refine ext_evalAt K.K fun φ => ?_
  rw [evalAt_conjR, evalAt_mixedEmbedding, evalAt_mixedEmbedding, tauEmb_apply]

theorem normInf_conjR (x : mixedSpace K.K) : normInf K (conjR K x) = normInf K x := by
  have h1 : ∀ ψ : K.F →+* ℂ, tauEmb K (extEmb K ψ) = extEmb' K ψ := fun _ => rfl
  have h2 : ∀ ψ : K.F →+* ℂ, tauEmb K (extEmb' K ψ) = extEmb K ψ := fun ψ => by
    rw [← h1, tauEmb_tauEmb]
  unfold normInf
  simp only [evalAt_conjR, h1, h2]
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · simp only; rw [mul_comm]
  · simp only; rw [mul_comm]

theorem continuous_conjR : Continuous (conjR K) :=
  Continuous.prodMk
    (continuous_pi fun _ => Complex.continuous_re.comp (FibN.continuous_evalAt K.K _))
    (continuous_pi fun _ => FibN.continuous_evalAt K.K _)

/-! ## Invertible elements of `K_ℝ` -/

variable {K}

theorem real_coord_ne_zero' {x : mixedSpace K.K} (h : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K.K // IsReal w}) : x.1 w ≠ 0 := by
  have := mixedEmbedding.norm_ne_zero_iff.1 h w.1
  rw [normAtPlace_apply_of_isReal w.2] at this
  exact norm_ne_zero_iff.1 this

theorem complex_coord_ne_zero' {x : mixedSpace K.K} (h : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K.K // IsComplex w}) : x.2 w ≠ 0 := by
  have := mixedEmbedding.norm_ne_zero_iff.1 h w.1
  rw [normAtPlace_apply_of_isComplex w.2] at this
  exact norm_ne_zero_iff.1 this

theorem evalAt_ne_zero {x : mixedSpace K.K} (h : mixedEmbedding.norm x ≠ 0) (φ : K.K →+* ℂ) :
    evalAt K.K x φ ≠ 0 := by
  by_cases hr : IsReal (mk φ)
  · rw [evalAt_real K.K _ hr]
    exact_mod_cast real_coord_ne_zero' h ⟨mk φ, hr⟩
  · rw [evalAt_complex K.K _ hr]
    have := complex_coord_ne_zero' h ⟨mk φ, not_isReal_iff_isComplex.1 hr⟩
    split_ifs
    · exact this
    · exact (map_ne_zero _).2 this

theorem mul_inv_self' {x : mixedSpace K.K} (h : mixedEmbedding.norm x ≠ 0) : x * x⁻¹ = 1 := by
  refine ext_evalAt K.K fun φ => ?_
  rw [evalAt_mul, evalAt_inv, evalAt_one, mul_inv_cancel₀ (evalAt_ne_zero h φ)]

theorem conj_div_mem {x : mixedSpace K.K} (h : mixedEmbedding.norm x ≠ 0) :
    conjR K x * x⁻¹ ∈ K1R K := by
  show normInf K (conjR K x * x⁻¹) = 1
  rw [normInf_mul, normInf_conjR, ← normInf_mul, mul_inv_self' h, normInf_one]

/-- `x ↦ τx/x`, from the invertible elements of `K_ℝ` to `K¹_ℝ`. -/
def qR (x : mixedSpace K.K) (h : mixedEmbedding.norm x ≠ 0) : G1 K :=
  ⟨conjR K x * x⁻¹, conj_div_mem h⟩

theorem qR_mul {x y : mixedSpace K.K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (hxy : mixedEmbedding.norm (x * y) ≠ 0) :
    qR (x * y) hxy = qR x hx * qR y hy := by
  apply Subtype.ext
  show conjR K (x * y) * (x * y)⁻¹ = conjR K x * x⁻¹ * (conjR K y * y⁻¹)
  refine ext_evalAt K.K fun φ => ?_
  simp only [evalAt_mul, evalAt_inv, conjR_mul, mul_inv]
  ring

theorem continuous_qR : Continuous fun x : {x : mixedSpace K.K // mixedEmbedding.norm x ≠ 0} =>
    qR x.1 x.2 := by
  refine Continuous.subtype_mk (((continuous_conjR K).comp continuous_subtype_val).mul ?_) _
  refine Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
  · exact Continuous.inv₀ ((continuous_apply w).comp (continuous_fst.comp continuous_subtype_val))
      fun a => real_coord_ne_zero' a.2 w
  · exact Continuous.inv₀ ((continuous_apply w).comp (continuous_snd.comp continuous_subtype_val))
      fun a => complex_coord_ne_zero' a.2 w

/-! ## The character at infinity -/

/-- `ω_∞(x) = ξ_∞(τx/x)`. -/
def omegaInf (ξ : G1 K →* Circle) (x : mixedSpace K.K) : ℂ :=
  if h : mixedEmbedding.norm x ≠ 0 then ((ξ (qR x h) : Circle) : ℂ) else 1

theorem isInfChar_omegaInf {ξ : G1 K →* Circle} (hξ : Continuous ξ) :
    EQ.IsInfChar K.K (omegaInf ξ) := by
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp (hξ.comp continuous_qR)).congr fun x => ?_
    show _ = omegaInf ξ x.1
    unfold omegaInf
    rw [dif_pos (show mixedEmbedding.norm x.1 ≠ 0 from x.2)]
    rfl
  · have hxy : mixedEmbedding.norm (x * y) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hx hy
    unfold omegaInf
    rw [dif_pos hx, dif_pos hy, dif_pos hxy, qR_mul hx hy hxy, map_mul, Circle.coe_mul]
  · unfold omegaInf
    rw [dif_pos hx, Circle.norm_coe]

theorem mixedEmbedding_inv (z : K.K) :
    mixedEmbedding K.K z⁻¹ = (mixedEmbedding K.K z)⁻¹ := by
  refine ext_evalAt K.K fun φ => ?_
  rw [evalAt_inv, evalAt_mixedEmbedding, evalAt_mixedEmbedding, map_inv₀]

/-- `ω_∞(α) = ξ_∞(κ_∞(τα/α))`. -/
theorem omegaInf_mixedEmbedding (ξ : G1 K →* Circle) {z : K.K} (hz : z ≠ 0) :
    omegaInf ξ (mixedEmbedding K.K z) = ((ξ (kapInf K (tau K z / z)) : Circle) : ℂ) := by
  have hn : mixedEmbedding.norm (mixedEmbedding K.K z) ≠ 0 := by
    rw [norm_eq_norm]
    exact_mod_cast abs_ne_zero.2 ((Algebra.norm_ne_zero_iff (R := ℚ)).2 hz)
  have hs1 : relNorm K (tau K z / z) = 1 := (PF.hilbert90 K _).2 ⟨z, hz, rfl⟩
  unfold omegaInf
  rw [dif_pos hn]
  congr 2
  apply Subtype.ext
  rw [kapInf_coe hs1]
  show conjR K (mixedEmbedding K.K z) * (mixedEmbedding K.K z)⁻¹ = _
  rw [conjR_mixedEmbedding, ← mixedEmbedding_inv, ← map_mul, div_eq_mul_inv]

end

end Hecke
end PartIV
end ArithmeticRigidity

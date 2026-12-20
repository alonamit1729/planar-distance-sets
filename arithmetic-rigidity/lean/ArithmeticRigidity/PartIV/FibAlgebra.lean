/-
# Part IV, Section `nc:sec:alg`: the algebra of the fibres modulo `U¹` (general `K : CField`)

Paper: `hexagon/part4.tex`, Section 4 (`nc:sec:alg`), Lemma `nc:lem:fibre`; and the facts about
the two extensions `σ_ρ, σ_ρ ∘ τ` of an embedding of `F` that the archimedean fibre measure needs
(Section `nc:sec:not`, "the three kinds of places").

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `ext_eq_or`: an embedding of `K` that agrees with `σ` on `F` is `σ` or `σ ∘ τ`.
* `extEmb'_eq_conj`: at a Euclidean place `σ_ρ ∘ τ = \overline{σ_ρ}`; `evalAt_conjugate`;
  `normInf_euclid`: `𝐍(w)_ρ = |w_σ|²`; `euclidNonneg`.
* Lemma `nc:lem:fibre`(b): `orbitU1_subset_fibre` (`Φ_ν` is stable under `U¹`), `U1_free`
  (the action is free), `orbitU1_eq` (for `d ∈ Φ_ν`, `ν ≠ 0`, the orbit `dU¹` is the set of
  elements of `Φ_ν` generating the ideal `(d)`), `orbitU1_injective` (orbits ↔ ideals, injective),
  `fibreFinite : FibreFinite K 𝔞` (`r_*(ν) < ∞`), `rStar_pos`.
* `norm_sq_eq`: `N_{K/ℚ}(d)² = N_{K/ℚ}(N_{K/F} d)`.

## Not formalized

Lemma `nc:lem:fibre`(a) (Hilbert 90 for `K/F`, the group `𝒥`, finiteness of `𝒢`), the surjectivity
half of (b) (the description of the image as a box of exponents with a class condition), the
bound `r_*(ν) ≤ ∏(v_𝔭(𝔪_ν)+1)`, (c) (Lemma G), and Lemma `nc:lem:reduced`. They are used only
inside the proof of Proposition `nc:prop:F` (Steps 2, 5, 7) and of Theorem `nc:thm:E`.

## ISSUES

1. Paper, proof of `nc:lem:fibre`(b) (part4.tex, "The ideal `(s)` determines `s` up to
   `𝒪_K^× ∩ K¹ = U¹`"): correct; the Lean proof of finiteness does not use (a), it uses only that
   the ideals `(d)𝔞⁻¹`, `d ∈ Φ_ν`, are integral of the same absolute norm.
2. `FibreFinite` holds for every `𝔞` including `𝔞 = 0` and every `ν` including `ν = 0`
   (then `Φ_0 = {0}` is one orbit).
-/
import ArithmeticRigidity.PartIV.SettingStatements

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace ArithmeticRigidity
namespace PartIV
namespace FibAlg

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## The two extensions of an embedding of `F` -/

theorem incl_relTrace (K : CField) (z : K.K) : incl K (relTrace K z) = z + tau K z :=
  Subtype.ext rfl

/-- An embedding of `K` takes at each `z` one of the two values `σ z`, `σ (τ z)`, if it agrees
with `σ` on `F`. -/
theorem ext_pointwise (K : CField) (σ ψ : K.K →+* ℂ) (h : ψ.comp (incl K) = σ.comp (incl K))
    (z : K.K) : ψ z = σ z ∨ ψ z = σ (tau K z) := by
  have hF : ∀ f : K.F, ψ (incl K f) = σ (incl K f) := fun f => RingHom.congr_fun h f
  have h1 := hF (relTrace K z)
  have h2 := hF (relNorm K z)
  rw [incl_relTrace, map_add, map_add] at h1
  rw [incl_relNorm, map_mul, map_mul] at h2
  have : (ψ z - σ z) * (ψ z - σ (tau K z)) = 0 := by
    linear_combination (ψ z) * h1 - h2
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- The two extensions to `K` of an embedding of `F`: `σ` and `σ ∘ τ`. -/
theorem ext_eq_or (K : CField) (σ ψ : K.K →+* ℂ) (h : ψ.comp (incl K) = σ.comp (incl K)) :
    ψ = σ ∨ ψ = σ.comp (tau K).toRingHom := by
  by_cases h1 : ψ = σ
  · exact Or.inl h1
  right
  obtain ⟨z0, hz0⟩ : ∃ z0, ψ z0 ≠ σ z0 := by
    by_contra hcon
    push Not at hcon
    exact h1 (RingHom.ext hcon)
  have hz0' : ψ z0 = σ (tau K z0) := (ext_pointwise K σ ψ h z0).resolve_left hz0
  refine RingHom.ext fun z => ?_
  show ψ z = σ (tau K z)
  rcases ext_pointwise K σ ψ h z with hz | hz
  · rcases ext_pointwise K σ ψ h (z + z0) with hs | hs
    · rw [map_add, map_add, hz] at hs
      exact absurd (add_left_cancel hs) hz0
    · rw [map_add, map_add, map_add, hz0'] at hs
      exact add_right_cancel hs
  · exact hz

theorem extEmb'_eq_conj (K : CField) {ρ : InfinitePlace K.F} (hρ : IsEuclidean K ρ) :
    extEmb' K ρ.embedding = ComplexEmbedding.conjugate (extEmb K ρ.embedding) := by
  set σ := extEmb K ρ.embedding with hσ
  have hσF : σ.comp (incl K) = ρ.embedding := extEmb_comp K _
  have hreal : ComplexEmbedding.IsReal ρ.embedding := isReal_iff.1 hρ.1
  have hc : (ComplexEmbedding.conjugate σ).comp (incl K) = σ.comp (incl K) := by
    rw [hσF]
    ext f
    have := RingHom.congr_fun hσF f
    simp only [RingHom.comp_apply] at this
    simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq, this]
    exact ComplexEmbedding.IsReal.coe_embedding_apply hreal f ▸ Complex.conj_ofReal _
  rcases ext_eq_or K σ _ hc with h | h
  · exfalso
    apply hρ.2
    refine ⟨mk σ, isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 h), ?_⟩
    rw [comap_mk, hσF, mk_embedding]
  · exact h.symm

theorem evalAt_conjugate (L : Type*) [Field L] [NumberField L] (x : mixedSpace L) (φ : L →+* ℂ) :
    evalAt L x (ComplexEmbedding.conjugate φ) = (starRingEnd ℂ) (evalAt L x φ) := by
  have hm : mk (ComplexEmbedding.conjugate φ) = mk φ := mk_conjugate_eq φ
  by_cases h : IsReal (mk φ)
  · have h2 : IsReal (mk (ComplexEmbedding.conjugate φ)) := hm ▸ h
    rw [evalAt, dif_pos h2, evalAt, dif_pos h, Complex.conj_ofReal]
    exact congrArg (fun w => ((x.1 w : ℝ) : ℂ)) (Subtype.ext hm)
  · have h2 : ¬ IsReal (mk (ComplexEmbedding.conjugate φ)) := hm ▸ h
    have hne : ComplexEmbedding.conjugate φ ≠ φ := fun hc =>
      h (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 hc))
    have hx : x.2 ⟨mk (ComplexEmbedding.conjugate φ), not_isReal_iff_isComplex.1 h2⟩
        = x.2 ⟨mk φ, not_isReal_iff_isComplex.1 h⟩ := congrArg x.2 (Subtype.ext hm)
    rw [evalAt, dif_neg h2, evalAt, dif_neg h, hx]
    rcases embedding_mk_eq φ with h1 | h1
    · have h1' : (mk (ComplexEmbedding.conjugate φ)).embedding ≠ ComplexEmbedding.conjugate φ := by
        rw [hm, h1]; exact fun hc => hne hc.symm
      rw [if_neg h1', if_pos h1]
    · have h1' : (mk (ComplexEmbedding.conjugate φ)).embedding = ComplexEmbedding.conjugate φ := by
        rw [hm, h1]
      have h1'' : (mk φ).embedding ≠ φ := by rw [h1]; exact hne
      rw [if_pos h1', if_neg h1'', Complex.conj_conj]

/-- At a Euclidean place `𝐍(w)_ρ = |w_σ|² ≥ 0`. -/
theorem normInf_euclid (K : CField) (w : mixedSpace K.K) {ρ : InfinitePlace K.F}
    (h : IsEuclidean K ρ) :
    (normInf K w).1 ⟨ρ, h.1⟩ = ‖evalAt K.K w (extEmb K ρ.embedding)‖ ^ 2 := by
  show Complex.re (evalAt K.K w (extEmb K ρ.embedding) * evalAt K.K w (extEmb' K ρ.embedding)) = _
  rw [extEmb'_eq_conj K h, evalAt_conjugate, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem euclidNonneg (K : CField) (w : mixedSpace K.K) (ρ : InfinitePlace K.F)
    (h : IsEuclidean K ρ) : 0 ≤ (normInf K w).1 ⟨ρ, h.1⟩ := by
  rw [normInf_euclid K w h]; positivity

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## The fibre `Φ_ν` and the action of `U¹` (Lemma `nc:lem:fibre`(b)) -/

theorem mem_U1_iff (u : (𝓞 K.K)ˣ) : u ∈ U1 K ↔ relNorm K ((u : 𝓞 K.K) : K.K) = 1 := Iff.rfl

theorem relNorm_unit_mul {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (d : K.K) :
    relNorm K (((u : 𝓞 K.K) : K.K) * d) = relNorm K d := by
  rw [relNorm_mul, (mem_U1_iff K u).1 hu, one_mul]

theorem unit_mul_mem (u : (𝓞 K.K)ˣ) {d : K.K} (hd : d ∈ 𝔞) : ((u : 𝓞 K.K) : K.K) * d ∈ 𝔞 := by
  have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (u : 𝓞 K.K) hd
  rwa [Algebra.smul_def] at this

/-- `Φ_ν` is stable under `U¹`. -/
theorem orbitU1_subset_fibre {ν : K.F} {d : K.K} (hd : d ∈ fibre K 𝔞 ν) :
    orbitU1 K d ⊆ fibre K 𝔞 ν := by
  rintro y ⟨u, hu, rfl⟩
  exact ⟨unit_mul_mem K 𝔞 u hd.1, by rw [relNorm_unit_mul K hu, hd.2]⟩

/-- `U¹` acts freely on `K^×`. -/
theorem U1_free {u : (𝓞 K.K)ˣ} {d : K.K} (hd : d ≠ 0) (h : ((u : 𝓞 K.K) : K.K) * d = d) :
    u = 1 := by
  have h1 : ((u : 𝓞 K.K) : K.K) = 1 := by
    have : ((u : 𝓞 K.K) : K.K) * d = 1 * d := by rw [h, one_mul]
    exact mul_right_cancel₀ hd this
  exact Units.ext (RingOfIntegers.ext (by simpa using h1))

theorem mem_orbitU1_self (d : K.K) : d ∈ orbitU1 K d := ⟨1, one_mem _, by simp⟩

theorem orbitU1_eq_of_mem {d y : K.K} (h : y ∈ orbitU1 K d) : orbitU1 K y = orbitU1 K d := by
  obtain ⟨u, hu, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v * u, mul_mem hv hu, by push_cast; ring⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * u⁻¹, mul_mem hv (inv_mem hu), ?_⟩
    have : (((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * ((u : 𝓞 K.K) : K.K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel]; simp
    push_cast
    rw [mul_assoc, ← mul_assoc _ _ d, this, one_mul]

/-- Two elements of the same norm that generate the same ideal differ by an element of `U¹`. -/
theorem mem_orbitU1_of_span_eq {d d' : K.K} (hd : d ≠ 0) (hN : relNorm K d' = relNorm K d)
    (h : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d') : d' ∈ orbitU1 K d := by
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.1 h
  have hz' : ((z : 𝓞 K.K) : K.K) * d = d' := by
    rw [← hz, Units.smul_def, Algebra.smul_def]
  refine ⟨z, ?_, hz'.symm⟩
  rw [mem_U1_iff]
  have h1 : relNorm K ((z : 𝓞 K.K) : K.K) * relNorm K d = 1 * relNorm K d := by
    rw [← relNorm_mul, hz', hN, one_mul]
  exact mul_right_cancel₀ (fun h0 => hd ((relNorm_eq_zero K).1 h0)) h1

theorem span_eq_of_mem_orbitU1 {d d' : K.K} (h : d' ∈ orbitU1 K d) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d' := by
  obtain ⟨u, -, rfl⟩ := h
  refine FractionalIdeal.spanSingleton_eq_spanSingleton.2 ⟨u, ?_⟩
  rw [Units.smul_def, Algebra.smul_def]

/-- **Lemma `nc:lem:fibre`(b)**, the orbit as a set of generators: for `d ∈ Φ_ν`, `ν ≠ 0`, the
orbit `d U¹` is the set of elements of `Φ_ν` that generate the ideal `(d)`. -/
theorem orbitU1_eq {ν : K.F} (hν : ν ≠ 0) {d : K.K} (hd : d ∈ fibre K 𝔞 ν) :
    orbitU1 K d = {y | y ∈ fibre K 𝔞 ν ∧
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y
        = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d} := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hν (by rw [← hd.2, relNorm_zero])
  ext y
  constructor
  · intro hy
    exact ⟨orbitU1_subset_fibre K 𝔞 hd hy, (span_eq_of_mem_orbitU1 K hy).symm⟩
  · rintro ⟨hy, hs⟩
    exact mem_orbitU1_of_span_eq K hd0 (by rw [hy.2, hd.2]) hs.symm

/-- `τ` as a `ℚ`-algebra automorphism. -/
def tauAlg : K.K ≃ₐ[ℚ] K.K := AlgEquiv.ofCommutes (tau K) (fun q => by simp)

theorem norm_tau (z : K.K) : Algebra.norm ℚ (tau K z) = Algebra.norm ℚ z :=
  Algebra.norm_eq_of_algEquiv (tauAlg K) z

/-- `N_{K/ℚ}(d)² = N_{K/ℚ}(N_{K/F}(d))`: the absolute norm of `d` is determined, up to sign, by
its relative norm. -/
theorem norm_sq_eq (d : K.K) : Algebra.norm ℚ d ^ 2 = Algebra.norm ℚ (incl K (relNorm K d)) := by
  rw [incl_relNorm, map_mul, norm_tau, sq]

theorem abs_norm_eq_of_relNorm_eq {d d' : K.K} (h : relNorm K d = relNorm K d') :
    |Algebra.norm ℚ d| = |Algebra.norm ℚ d'| := by
  have h1 := norm_sq_eq K d
  rw [h, ← norm_sq_eq K d'] at h1
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h1

/-- For `d ∈ 𝔞`, `𝔞 ≠ 0`: the integral ideal `(d) 𝔞⁻¹`. -/
theorem exists_ideal (h𝔞 : 𝔞 ≠ 0) {d : K.K} (hd : d ∈ 𝔞) :
    ∃ J : Ideal (𝓞 K.K), (J : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d * 𝔞⁻¹ := by
  refine FractionalIdeal.le_one_iff_exists_coeIdeal.1 ?_
  calc FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d * 𝔞⁻¹ ≤ 𝔞 * 𝔞⁻¹ :=
        mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.2 hd) _
    _ = 1 := mul_inv_cancel₀ h𝔞

/-- **Lemma `nc:lem:fibre`(b)**, finiteness: `Φ_ν` is a finite union of orbits of `U¹`
(`FibreFinite`). The orbits of `Φ_ν` (`ν ≠ 0`) inject into the integral ideals `(d) 𝔞⁻¹`, all of
the same absolute norm. -/
theorem fibreFinite : FibreFinite K 𝔞 := by
  intro ν
  by_cases hν : ν = 0
  · refine (Set.finite_singleton (orbitU1 K 0)).subset ?_
    rintro o ⟨d, hd, rfl⟩
    have : d = 0 := (relNorm_eq_zero K).1 (by rw [hd.2, hν])
    rw [this]; rfl
  by_cases hne : (fibre K 𝔞 ν).Nonempty
  swap
  · refine Set.finite_empty.subset ?_
    rintro o ⟨d, hd, rfl⟩
    exact absurd ⟨d, hd⟩ hne
  obtain ⟨d0, hd0⟩ := hne
  have hd00 : d0 ≠ 0 := by
    rintro rfl
    exact hν (by rw [← hd0.2, relNorm_zero])
  have h𝔞 : 𝔞 ≠ 0 := by
    rintro rfl
    exact hd00 (by simpa using hd0.1)
  obtain ⟨J0, hJ0⟩ := exists_ideal K 𝔞 h𝔞 hd0.1
  have hT : {J : Ideal (𝓞 K.K) | Ideal.absNorm J = Ideal.absNorm J0}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_eq _
  refine (hT.image fun J : Ideal (𝓞 K.K) => {y | y ∈ fibre K 𝔞 ν ∧
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y
        = (J : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞}).subset ?_
  rintro o ⟨d, hd, rfl⟩
  obtain ⟨J, hJ⟩ := exists_ideal K 𝔞 h𝔞 hd.1
  have hspan : (J : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d := by
    rw [hJ, mul_assoc, inv_mul_cancel₀ h𝔞, mul_one]
  refine ⟨J, ?_, ?_⟩
  · show Ideal.absNorm J = Ideal.absNorm J0
    have h1 : (FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : ℚ)
        = FractionalIdeal.absNorm (J0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) := by
      rw [hJ, hJ0, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton,
        FractionalIdeal.absNorm_span_singleton,
        abs_norm_eq_of_relNorm_eq K (hd.2.trans hd0.2.symm)]
    rw [FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm] at h1
    exact_mod_cast h1
  · show {y | y ∈ fibre K 𝔞 ν ∧ _} = orbitU1 K d
    rw [hspan, orbitU1_eq K 𝔞 hν hd]

/-- `r_*(ν) ≥ 1` for `ν ∈ 𝒩_𝔞`. -/
theorem rStar_pos {ν : K.F} (hν : ν ∈ normSetA K 𝔞) : 0 < rStar K 𝔞 ν := by
  obtain ⟨y, hy, -, hN⟩ := hν
  exact (Set.ncard_pos (fibreFinite K 𝔞 ν)).2 ⟨orbitU1 K y, y, ⟨hy, hN⟩, rfl⟩

/-- The orbits of `U¹` in `Φ_ν`, `ν ≠ 0`, correspond injectively to the integral ideals
`(d) 𝔞⁻¹` (Lemma `nc:lem:fibre`(b); Lemma `nc:lem:fibre`(a) is not needed for injectivity). -/
theorem orbitU1_injective {ν : K.F} (hν : ν ≠ 0) {d d' : K.K} (hd : d ∈ fibre K 𝔞 ν)
    (hd' : d' ∈ fibre K 𝔞 ν) :
    orbitU1 K d = orbitU1 K d' ↔
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d
        = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d' := by
  constructor
  · intro h
    have : d' ∈ orbitU1 K d := h ▸ mem_orbitU1_self K d'
    exact span_eq_of_mem_orbitU1 K this
  · intro h
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hν (by rw [← hd.2, relNorm_zero])
    exact (orbitU1_eq_of_mem K (mem_orbitU1_of_span_eq K hd0 (by rw [hd'.2, hd.2]) h)).symm

end

end FibAlg
end PartIV
end ArithmeticRigidity

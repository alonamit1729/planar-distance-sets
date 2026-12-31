module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraicity from finitely many embeddings

Translate an entire transcendence basis by the same scalar and extend
the embedding of the polynomial algebra to the original field.
-/

public section
open MvPolynomial

variable {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω]

private theorem extend_to_closed {R : Type*} [CommRing R] [IsDomain R] [Algebra R K]
    [Module.IsTorsionFree R K] [Algebra.IsAlgebraic R K]
    (g : R →+* Ω) (hg : Function.Injective g) :
    ∃ h : K →+* Ω, ∀ t, h (algebraMap R K t) = g t := by
  let := g.toAlgebra
  let : Module.IsTorsionFree R Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let h : K →ₐ[R] Ω := IsAlgClosed.lift
  exact ⟨h.toRingHom, h.commutes⟩

/-- If a field embeds into an algebraically closed field in only finitely
many ways, then it is algebraic over any infinite subfield. The given
embedding prevents a vacuous finiteness assumption. -/
theorem RingHom.isAlgebraic_of_finite_embeddings
    (e : K →+* Ω) [_root_.Finite (K →+* Ω)] (F : Type*) [Field F] [Infinite F] [Algebra F K] :
    Algebra.IsAlgebraic F K := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' F K
  apply hv.isEmpty_iff_isAlgebraic.mp
  refine ⟨fun i => ?_⟩
  let A := Algebra.adjoin F (Set.range v)
  let : Algebra.IsAlgebraic A K := hv.isAlgebraic
  let σ := hv.1.aevalEquiv
  let t (c : F) : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
    aeval fun j => X j + C c
  have ht (c : F) : Function.Injective (t c) := by
    have hi : (t (-c)).comp (t c) = AlgHom.id F _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [t, algebraMap_eq]
    exact Function.LeftInverse.injective (g := t (-c)) fun p => DFunLike.congr_fun hi p
  have h (c : F) : ∃ g : K →+* Ω, g (v i) = e (v i + algebraMap F K c) := by
    let r : A →+* Ω :=
      e.comp ((aeval v).toRingHom.comp ((t c).toRingHom.comp σ.symm.toAlgHom.toRingHom))
    have hr : Function.Injective r := e.injective.comp
      ((algebraicIndependent_iff_injective_aeval.mp hv.1).comp ((ht c).comp σ.symm.injective))
    obtain ⟨g,hg⟩ := extend_to_closed (K := K) r hr
    refine ⟨g,?_⟩
    have he := hg (σ (X i))
    rw [hv.1.algebraMap_aevalEquiv,aeval_X] at he
    rw [he]
    change e (aeval v (t c (σ.symm (σ (X i))))) = _
    simp [t]
  choose g hg using h
  have hj : Function.Injective g := by
    intro b c he
    have he' := DFunLike.congr_fun he (v i)
    rw [hg,hg] at he'
    exact (algebraMap F K).injective (add_left_cancel (e.injective he'))
  have := _root_.Finite.of_injective g hj
  exact not_finite F


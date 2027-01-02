module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Mathlib

@[expose] public section

/-!
# Counting complex embeddings

The contrapositive needed for the degree argument also holds for subfields
of infinite transcendence degree. We use permutations of a transcendence
basis in the transcendental case, and separability in the algebraic case.
-/

noncomputable section
open scoped Classical
open Cardinal

namespace Erdos89

theorem extend_to_complex {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : K →+* ℂ) :
    ∃ g : L →+* ℂ, ∀ x, g (algebraMap K L x) = f x := by
  let : Algebra K ℂ := f.toAlgebra
  let g : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom,fun x => g.commutes x⟩

theorem permute_basis {F : Type} [Field F] [Algebra F ℂ] {ι : Type} {v : ι → ℂ} (h : IsTranscendenceBasis F v)
    (p : Equiv.Perm ι) : ∃ g : ℂ →+* ℂ, ∀ i, g (v i) = v (p i) := by
  let E := IntermediateField.adjoin F (Set.range v)
  let E' := IntermediateField.adjoin F (Set.range (v ∘ p))
  have hv := h.1
  have hw := hv.comp p p.injective
  let e : E ≃ₐ[F] E' := hv.aevalEquivField.symm.trans hw.aevalEquivField
  let f := (E'.val.comp e.toAlgHom).toRingHom
  let : Algebra.IsAlgebraic E ℂ := h.isAlgebraic_field
  obtain ⟨g,hg⟩ := extend_to_complex (L := ℂ) f
  refine ⟨g, fun i => ?_⟩
  let a := algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)
  have hi := hg (hv.aevalEquivField a)
  change g (hv.aevalEquivField a : ℂ) =
    (hw.aevalEquivField (hv.aevalEquivField.symm (hv.aevalEquivField a)) : ℂ) at hi
  rw [AlgEquiv.symm_apply_apply] at hi
  simpa only [a, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    MvPolynomial.aeval_X, Function.comp_apply] using hi

theorem infinite_embeddings_of_transcendental {K : Subfield ℂ} {x : K}
    (h : Transcendental ℚ x) : Infinite (K →+* ℂ) := by
  have h' : Transcendental ℚ (x:ℂ) := fun e =>
    h ((isAlgebraic_algHom_iff K.subtype.toRatAlgHom K.subtype.toRatAlgHom.injective).mp e)
  have hi : AlgebraicIndepOn ℚ id {(x:ℂ)} :=
    (algebraicIndependent_singleton_iff (x := id ∘ ((↑) : ({(x:ℂ)} : Set ℂ) → ℂ))
      (⟨x,rfl⟩ : ({(x:ℂ)} : Set ℂ))).mpr h'
  obtain ⟨S,hs,hv⟩ := exists_isTranscendenceBasis_superset hi
  let j : S := ⟨x,hs rfl⟩
  let : Nonempty S := ⟨j⟩
  have : Infinite S := by
    by_contra! hh
    have hr := hv.lift_rank_eq_max_lift
    simp only [lift_id, Complex.rank_rat_complex] at hr
    exact aleph0_lt_continuum.not_ge (hr.le.trans
      (max_le (max_le mk_le_aleph0 (mk_lt_aleph0 _).le) le_rfl))
  choose f hf using fun k : S => permute_basis hv (Equiv.swap j k)
  have hx (k : S) : f k ↑x = k := by simpa using hf k j
  apply Infinite.of_injective (fun k => (f k).comp K.subtype)
  intro i k e
  have he : f i ↑x = f k ↑x := DFunLike.congr_fun e x
  exact Subtype.ext ((hx i).symm.trans (he.trans (hx k)))

theorem numberField_of_finite_embeddings (K : Subfield ℂ) [Finite (K →+* ℂ)] :
    NumberField K := by
  have : Algebra.IsAlgebraic ℚ K := by
    constructor
    intro x
    by_contra hx
    have := infinite_embeddings_of_transcendental (x := x) hx
    exact not_finite (K →+* ℂ)
  have : Module.Finite ℚ K := by
    apply Module.rank_lt_aleph0_iff.mp
    by_contra! h
    obtain ⟨g,_⟩ := extend_to_complex (L := AlgebraicClosure K) K.subtype
    have he : Function.Injective (fun e : Field.Emb ℚ K => g.comp e.toRingHom) := by
      intro e f hef
      exact AlgHom.ext (fun x => g.injective (DFunLike.congr_fun hef x))
    have hc := (mk_le_of_injective he).trans_lt (mk_lt_aleph0 _)
    rw [Field.Emb.cardinal_eq_two_pow_rank h] at hc
    exact (h.trans_lt (Cardinal.cantor _)).not_ge hc.le
  exact ⟨⟩

end Erdos89

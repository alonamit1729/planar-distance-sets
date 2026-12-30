/-
# Section 22.3 of Price's manuscript: the discriminant of the basis and integer coordinates

Section 22.3 of Price, *Distinct distances in the plane* (Hexagon 2612.03581v1), has chosen a
rational basis `γ_j` of the field `E` of rotations that consists of algebraic integers whose
conjugates are bounded (file `ModuleOverE.lean`). It continues:

> By the basis determinant, the integer span of these elements has index in `𝒪_E` of log at
> most `O((d + 2)⁵ (R² + 1))`, also a bound for `log |disc E|`.

and, in the count of evaluations that follows,

> Indeed each `x_i` in the rational basis `γ_j` has fixed common denominator given by the
> lattice index and coefficients of absolute value at most `e^{2R⁶} M_i` by cofactors.

This file proves these statements for any basis `γ` of a number field `E` over `ℚ` that
consists of algebraic integers with all conjugates at most `G` in absolute value, `G ≥ 1`.
Write `d = [E : ℚ]` and `Δ` for the discriminant of the basis, the determinant of the matrix
of the traces `Tr(γ_i γ_j)`.

* `exists_discr_int`: `Δ` is a nonzero integer and `|Δ| ≤ d! (d G²)^d` (`discrBound d G`).
* `exists_int_coords`: for every algebraic integer `z` of `E` whose conjugates are at most `X`,
  `Δ z = ∑_j a_j γ_j` with integers `a_j`, `|a_j| ≤ d² · d! (d G²)^d · G · X`. So `Δ` is a
  common denominator for the coordinates of all integers of `E`, and the coordinates grow
  linearly with the size of `z`. The proof is Cramer's rule for the trace form, which is the
  "cofactors" of the manuscript.
* `discr_eq_index_sq_mul`: the integer span of the basis has finite index `I` in `𝒪_E`, and
  `Δ = I² · disc E`. Hence `|disc E| ≤ |Δ|` (`abs_numberField_discr_le`) and
  `I² ≤ d! (d G²)^d` (`index_span_sq_le`).

The manuscript takes the index as common denominator. The discriminant `Δ` is a multiple of
the index and serves the same purpose; its logarithm is at most `log d! + d log d + 2 d log G`,
which for `G = e^{2 d² R²}` is `O(d³ R² + d log d)`, within the `O((d + 2)⁵ (R² + 1))` of the
manuscript.
-/
import ArithmeticRigidity.AssertionB.ModuleOverE

open Finset Module
open scoped Matrix NumberField

namespace ArithmeticRigidity.AssertionB

section Trace

variable {E : Type*} [Field E] [NumberField E]

/-- The trace of an element of a number field whose conjugates are at most `B` in absolute
value is at most `[E : ℚ] · B` in absolute value. -/
theorem abs_trace_le {w : E} {B : ℝ} (h : ∀ σ : E →+* ℂ, ‖σ w‖ ≤ B) :
    |((Algebra.trace ℚ E w : ℚ) : ℝ)| ≤ finrank ℚ E * B := by
  have h1 : algebraMap ℚ ℂ (Algebra.trace ℚ E w) = ∑ σ : E →ₐ[ℚ] ℂ, σ w :=
    trace_eq_sum_embeddings ℂ
  have h2 : ∑ σ : E →+* ℂ, ‖σ w‖ = ∑ σ : E →ₐ[ℚ] ℂ, ‖σ w‖ :=
    Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ) _ _ (fun σ => rfl)
  have h3 : ‖algebraMap ℚ ℂ (Algebra.trace ℚ E w)‖ ≤ ∑ σ : E →+* ℂ, ‖σ w‖ := by
    rw [h1, h2]
    exact norm_sum_le _ _
  have h4 : ∑ σ : E →+* ℂ, ‖σ w‖ ≤ ∑ _σ : E →+* ℂ, B := Finset.sum_le_sum fun σ _ => h σ
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card E ℂ, nsmul_eq_mul] at h4
  have h5 : ‖algebraMap ℚ ℂ (Algebra.trace ℚ E w)‖ = |((Algebra.trace ℚ E w : ℚ) : ℝ)| := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [← h5]
  exact h3.trans h4

/-- The trace of an algebraic integer of a number field is an integer. -/
theorem exists_int_eq_trace {w : E} (hw : IsIntegral ℤ w) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ E w := by
  have h : IsIntegral ℤ (Algebra.trace ℚ E w) := Algebra.isIntegral_trace hw
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨n, by simpa using hn⟩

end Trace

section Determinant

/-- A crude bound for the determinant of a rational matrix: if all entries are at most `x` in
absolute value, the determinant is at most `m! x^m`, where `m` is the order. -/
theorem abs_det_le_of_rat {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) {x : ℝ}
    (hx : ∀ i j, |((A i j : ℚ) : ℝ)| ≤ x) :
    |((A.det : ℚ) : ℝ)| ≤ (Fintype.card n).factorial * x ^ Fintype.card n := by
  have h := Matrix.det_le (A := (Rat.castHom ℝ).mapMatrix A) (abv := AbsoluteValue.abs)
    (x := x) (fun i j => by simpa using hx i j)
  rw [← RingHom.map_det] at h
  simpa [nsmul_eq_mul] using h

end Determinant

/-- The bound `d! (d G²)^d` for the discriminant of a basis of `d` algebraic integers with
conjugates at most `G`. -/
noncomputable def discrBound (d : ℕ) (G : ℝ) : ℝ := d.factorial * ((d : ℝ) * G ^ 2) ^ d

theorem discrBound_nonneg (d : ℕ) (G : ℝ) : 0 ≤ discrBound d G := by
  unfold discrBound
  positivity

section Basis

variable {E : Type*} [Field E] [NumberField E]

/-- The entries `Tr(γ_i γ_j)` of the trace matrix of a family with conjugates at most `G`. -/
theorem abs_traceMatrix_le {J : Type*} (γ : J → E) {G : ℝ} (hG : ∀ j (σ : E →+* ℂ), ‖σ (γ j)‖ ≤ G)
    (i j : J) : |((Algebra.traceMatrix ℚ γ i j : ℚ) : ℝ)| ≤ finrank ℚ E * G ^ 2 := by
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  refine abs_trace_le fun σ => ?_
  rw [map_mul, norm_mul, sq]
  exact mul_le_mul (hG i σ) (hG j σ) (norm_nonneg _) ((norm_nonneg _).trans (hG i σ))

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Section 22.3, the basis determinant.** The discriminant `Δ` of a basis of a number
field that consists of algebraic integers with conjugates at most `G` is a nonzero integer
with `|Δ| ≤ d! (d G²)^d`. -/
theorem exists_discr_int (γ : Basis J ℚ E) (hint : ∀ j, IsIntegral ℤ (γ j)) {G : ℝ}
    (hG : ∀ j (σ : E →+* ℂ), ‖σ (γ j)‖ ≤ G) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (Δ : ℚ) = Algebra.discr ℚ γ ∧
      (|Δ| : ℝ) ≤ discrBound (Fintype.card J) G := by
  have h : IsIntegral ℤ (Algebra.discr ℚ γ) := Algebra.discr_isIntegral ℚ hint
  obtain ⟨Δ, hΔ⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  have hΔ' : (Δ : ℚ) = Algebra.discr ℚ γ := by simpa using hΔ
  refine ⟨Δ, ?_, hΔ', ?_⟩
  · intro h0
    apply Algebra.discr_not_zero_of_basis ℚ γ
    rw [← hΔ', h0]
    simp
  · have h1 : (|Δ| : ℝ) = |((Algebra.discr ℚ γ : ℚ) : ℝ)| := by
      rw [← hΔ']
      push_cast
      rfl
    rw [h1, Algebra.discr_def, discrBound, ← Module.finrank_eq_card_basis γ]
    have h2 := abs_det_le_of_rat (Algebra.traceMatrix ℚ γ) (abs_traceMatrix_le γ hG)
    rwa [← Module.finrank_eq_card_basis γ] at h2

/-- **Section 22.3, coordinates by cofactors.** Let `γ` be a basis of the number field `E`
over `ℚ` that consists of algebraic integers with conjugates at most `G ≥ 1`, and let `Δ` be
its discriminant. Every algebraic integer `z` of `E` whose conjugates are at most `X` has
`Δ z = ∑_j a_j γ_j` with integers `a_j`, `|a_j| ≤ d² · d! (d G²)^d · G · X`. -/
theorem exists_int_coords (γ : Basis J ℚ E) (hint : ∀ j, IsIntegral ℤ (γ j)) {G : ℝ}
    (hG1 : 1 ≤ G) (hG : ∀ j (σ : E →+* ℂ), ‖σ (γ j)‖ ≤ G) {Δ : ℤ}
    (hΔ : (Δ : ℚ) = Algebra.discr ℚ γ) {z : E} (hz : IsIntegral ℤ z) {X : ℝ}
    (hX : ∀ σ : E →+* ℂ, ‖σ z‖ ≤ X) :
    ∃ a : J → ℤ, (Δ : E) * z = ∑ j, (a j : E) * γ j ∧
      ∀ j, (|a j| : ℝ) ≤
        (Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G * X := by
  set T : Matrix J J ℚ := Algebra.traceMatrix ℚ γ with hT
  set t : J → ℚ := fun i => Algebra.trace ℚ E (z * γ i) with ht
  set c : J → ℚ := γ.equivFun z with hc
  have hmul : T *ᵥ c = t := Algebra.traceMatrix_of_basis_mulVec γ z
  have hcr : T.cramer t = T.det • c := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hintj : ∀ j, IsIntegral ℤ (T.cramer t j) := by
    intro j
    rw [Matrix.cramer_apply]
    refine IsIntegral.det fun i k => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact Algebra.isIntegral_trace (hz.mul (hint i))
    · rw [hT, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      exact Algebra.isIntegral_trace ((hint i).mul (hint k))
  choose a ha using fun j => IsIntegrallyClosed.isIntegral_iff.1 (hintj j)
  have ha' : ∀ j, ((a j : ℤ) : ℚ) = T.cramer t j := fun j => by simpa using ha j
  obtain ⟨σ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX σ₀)
  have hd : finrank ℚ E = Fintype.card J := Module.finrank_eq_card_basis γ
  have hd1 : (1 : ℝ) ≤ Fintype.card J := by
    have h : 0 < Fintype.card J := by
      rw [← hd]
      exact Module.finrank_pos
    exact_mod_cast h
  refine ⟨a, ?_, ?_⟩
  · have hca : ∀ j, ((a j : ℤ) : ℚ) = (Δ : ℚ) * c j := by
      intro j
      have h := congrFun hcr j
      rw [Pi.smul_apply, smul_eq_mul, hT, ← Algebra.discr_def, ← hΔ] at h
      rw [ha' j, h]
    calc (Δ : E) * z = (Δ : E) * ∑ j, c j • γ j := by rw [hc, γ.sum_equivFun z]
      _ = ∑ j, ((Δ : ℚ) * c j) • γ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_smul, Algebra.smul_def ((Δ : ℚ)) (c j • γ j)]
          simp
      _ = ∑ j, (a j : E) * γ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hca j, Algebra.smul_def]
          simp
  · intro j
    have hentry : (1 : ℝ) ≤ (Fintype.card J : ℝ) * G ^ 2 := by nlinarith
    have hadj : ∀ i, |((T.adjugate j i : ℚ) : ℝ)| ≤ discrBound (Fintype.card J) G := by
      intro i
      rw [Matrix.adjugate_apply, discrBound]
      refine abs_det_le_of_rat _ fun k l => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hl : l = j
        · rw [hl, Pi.single_eq_same]
          simpa using hentry
        · rw [Pi.single_eq_of_ne hl]
          simp only [Rat.cast_zero, abs_zero]
          positivity
      · have h := abs_traceMatrix_le γ hG k l
        rwa [hd] at h
    have htb : ∀ i, |((t i : ℚ) : ℝ)| ≤ (Fintype.card J : ℝ) * (X * G) := by
      intro i
      rw [← hd]
      refine abs_trace_le fun σ => ?_
      rw [map_mul, norm_mul]
      exact mul_le_mul (hX σ) (hG i σ) (norm_nonneg _) hX0
    have hsum : ((a j : ℤ) : ℝ) = ∑ i, ((T.adjugate j i : ℚ) : ℝ) * ((t i : ℚ) : ℝ) := by
      have h1 : ((a j : ℤ) : ℚ) = ∑ i, T.adjugate j i * t i := by
        rw [ha' j, Matrix.cramer_eq_adjugate_mulVec]
        rfl
      have h2 := congrArg (Rat.cast : ℚ → ℝ) h1
      push_cast at h2
      exact h2
    have hB0 : 0 ≤ discrBound (Fintype.card J) G := discrBound_nonneg _ _
    calc (|a j| : ℝ) = |∑ i, ((T.adjugate j i : ℚ) : ℝ) * ((t i : ℚ) : ℝ)| := by rw [← hsum]
      _ ≤ ∑ i, |((T.adjugate j i : ℚ) : ℝ) * ((t i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : J, discrBound (Fintype.card J) G * ((Fintype.card J : ℝ) * (X * G)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hadj i) (htb i) (abs_nonneg _) hB0
      _ = (Fintype.card J : ℝ) ^ 2 * discrBound (Fintype.card J) G * G * X := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- **Section 22.3, the index of the integer span.** Let `γ` be a basis of the number field
`E` over `ℚ` that consists of algebraic integers, `γ_j = γ₀_j` with `γ₀_j ∈ 𝒪_E`, and let `Δ`
be its discriminant. The integer span of the `γ₀_j` has finite index `I` in `𝒪_E`, and
`Δ = I² · disc E`. -/
theorem discr_eq_index_sq_mul (γ : Basis J ℚ E) (γ₀ : J → 𝓞 E)
    (hγ₀ : ∀ j, algebraMap (𝓞 E) E (γ₀ j) = γ j) {Δ : ℤ} (hΔ : (Δ : ℚ) = Algebra.discr ℚ γ) :
    Δ = (Nat.card (𝓞 E ⧸ Submodule.span ℤ (Set.range γ₀)) : ℤ) ^ 2 * NumberField.discr E := by
  classical
  set ω := NumberField.integralBasis E with hω
  set e : J ≃ Free.ChooseBasisIndex ℤ (𝓞 E) := γ.indexEquiv ω with he
  set ω' : Basis J ℚ E := ω.reindex e.symm with hω'
  set P : Matrix J J ℚ := ω'.toMatrix γ with hP
  set b : Basis J ℤ (𝓞 E) := (NumberField.RingOfIntegers.basis E).reindex e.symm with hb
  set N : Matrix J J ℤ := b.toMatrix γ₀ with hN
  have hγ : (ω' : J → E) ᵥ* P.map (algebraMap ℚ E) = γ := Basis.toMatrix_map_vecMul ω' γ
  have h1 : Algebra.discr ℚ γ = P.det ^ 2 * Algebra.discr ℚ ω' := by
    rw [← Algebra.discr_of_matrix_vecMul, hγ]
  have h2 : Algebra.discr ℚ ω' = (NumberField.discr E : ℚ) := by
    rw [NumberField.coe_discr, hω', Basis.coe_reindex, Algebra.discr_reindex]
  have hPN : ∀ i j, P i j = ((N i j : ℤ) : ℚ) := by
    intro i j
    have h3 : P i j = ω.repr (γ j) (e i) := by
      rw [hP, Basis.toMatrix_apply, hω', Basis.repr_reindex_apply]
      rfl
    have h4 : N i j = (NumberField.RingOfIntegers.basis E).repr (γ₀ j) (e i) := by
      rw [hN, Basis.toMatrix_apply, hb, Basis.repr_reindex_apply]
      rfl
    rw [h3, ← hγ₀ j, hω, NumberField.integralBasis_repr_apply, h4]
    simp
  have hq : ((N.det : ℤ) : ℚ) = P.det := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hPN]
  have hΔq : Δ = N.det ^ 2 * NumberField.discr E := by
    have h3 : (Δ : ℚ) = ((N.det ^ 2 * NumberField.discr E : ℤ) : ℚ) := by
      rw [hΔ, h1, h2, ← hq]
      push_cast
      ring
    exact_mod_cast h3
  -- the index of the span is `|det N|`
  have hliE : LinearIndependent ℤ (γ : J → E) :=
    γ.linearIndependent.restrict_scalars (by
      intro m n h
      simpa using h)
  have hli : LinearIndependent ℤ γ₀ := by
    refine LinearIndependent.of_comp ((Algebra.linearMap (𝓞 E) E).restrictScalars ℤ) ?_
    have h3 : (((Algebra.linearMap (𝓞 E) E).restrictScalars ℤ) ∘ γ₀ : J → E) = γ :=
      funext fun j => hγ₀ j
    rw [h3]
    exact hliE
  have hidx := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (Set.range γ₀))
    (Basis.span hli)
  have h5 : (((↑) : Submodule.span ℤ (Set.range γ₀) → 𝓞 E) ∘ Basis.span hli) = γ₀ :=
    funext fun j => Basis.coe_span_apply hli j
  rw [h5, Basis.det_apply, ← hN] at hidx
  rw [hΔq, ← hidx, Int.natCast_natAbs, sq_abs]

/-- **Section 22.3, "also a bound for `log |disc E|`".** The discriminant of the field divides
the discriminant of any basis of algebraic integers, with a square as quotient. In
particular `|disc E| ≤ |Δ|`. -/
theorem abs_numberField_discr_le (γ : Basis J ℚ E) (hint : ∀ j, IsIntegral ℤ (γ j)) {Δ : ℤ}
    (hΔ : (Δ : ℚ) = Algebra.discr ℚ γ) : |NumberField.discr E| ≤ |Δ| := by
  set γ₀ : J → 𝓞 E := fun j => IsIntegralClosure.mk' (𝓞 E) (γ j) (hint j) with hγ₀def
  have hγ₀ : ∀ j, algebraMap (𝓞 E) E (γ₀ j) = γ j := fun j =>
    IsIntegralClosure.algebraMap_mk' _ _ _
  have h := discr_eq_index_sq_mul γ γ₀ hγ₀ hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ γ
    rw [← hΔ, h0]
    simp
  set I : ℤ := (Nat.card (𝓞 E ⧸ Submodule.span ℤ (Set.range γ₀)) : ℤ) with hI
  have hI0 : I ≠ 0 := by
    intro h0
    apply hΔ0
    rw [h, h0]
    simp
  rw [h, abs_mul]
  have h4 : 1 ≤ |I ^ 2| := Int.one_le_abs (pow_ne_zero 2 hI0)
  nlinarith [abs_nonneg (NumberField.discr E)]

/-- **Section 22.3, the bound for the index.** The integer span of a basis of algebraic
integers `γ₀_j` of `E` with conjugates at most `G` has index `I` in `𝒪_E` with
`I² ≤ d! (d G²)^d`. -/
theorem index_span_sq_le (γ : Basis J ℚ E) (γ₀ : J → 𝓞 E)
    (hγ₀ : ∀ j, algebraMap (𝓞 E) E (γ₀ j) = γ j) {G : ℝ}
    (hG : ∀ j (σ : E →+* ℂ), ‖σ (γ j)‖ ≤ G) :
    ((Nat.card (𝓞 E ⧸ Submodule.span ℤ (Set.range γ₀)) : ℝ)) ^ 2 ≤
      discrBound (Fintype.card J) G := by
  have hint : ∀ j, IsIntegral ℤ (γ j) := fun j => by
    rw [← hγ₀ j]
    exact NumberField.RingOfIntegers.isIntegral_coe _
  obtain ⟨Δ, -, hΔ, hΔb⟩ := exists_discr_int γ hint hG
  have h := discr_eq_index_sq_mul γ γ₀ hγ₀ hΔ
  have hdisc : (1 : ℝ) ≤ |(NumberField.discr E : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr E| := Int.one_le_abs (NumberField.discr_ne_zero E)
    exact_mod_cast h1
  have h2 : (|Δ| : ℝ) =
      ((Nat.card (𝓞 E ⧸ Submodule.span ℤ (Set.range γ₀)) : ℝ)) ^ 2 *
        |(NumberField.discr E : ℝ)| := by
    have h3 : |Δ| =
        (Nat.card (𝓞 E ⧸ Submodule.span ℤ (Set.range γ₀)) : ℤ) ^ 2 * |NumberField.discr E| := by
      rw [h, abs_mul, abs_of_nonneg (by positivity)]
    have h4 := congrArg (Int.cast : ℤ → ℝ) h3
    push_cast at h4
    exact h4
  have h5 : (0 : ℝ) ≤ ((Nat.card (𝓞 E ⧸ Submodule.span ℤ (Set.range γ₀)) : ℝ)) ^ 2 := by
    positivity
  nlinarith

end Basis

end ArithmeticRigidity.AssertionB

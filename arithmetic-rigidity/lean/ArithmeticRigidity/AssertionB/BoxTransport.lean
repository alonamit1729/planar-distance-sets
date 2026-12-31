/-
The box of Section 22.7 of Price's manuscript (Hexagon 2612.03581v1) as a property of a set of
elements of a number field, and its invariance under isomorphisms of number fields.

Proposition 22.1 puts the differences of many pairs of points, divided by one generator of the
progression, "into a box of parameter `R²⁰` in a conjugation-stable subfield `E ⊆ K`, using `n`
in the box volume bound". Section 22.7 produces the box with finer parameters: a fractional
ideal `𝔞` and radii `T_σ` with `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞` and `log |disc E| ≤ R¹⁰`, such
that each of the numbers `z` has `|σ z| ≤ e^{2R³} T_σ` and `m z ∈ 𝔞` for an integer
`1 ≤ m ≤ e^{R³}`.

* `InBox E n R Z`: the elements of the set `Z` of the number field `E` lie in such a box,
  with the number `n` in the volume bound. The radii are indexed by the infinite places of
  `E`, so that conjugate embeddings have the same radius. `InBox.mono`: a subset of `Z` lies
  in the same box.
* `absNorm_map_ringOfIntegers`: an isomorphism of number fields preserves the norms of the
  ideals of the rings of integers. `exists_fractionalIdeal_map`: **a fractional ideal is
  carried along an isomorphism** `e : E ≃ E'` of number fields: there is a nonzero fractional
  ideal `𝔞'` of `E'` of the same norm that contains `e x` for every `x` of `𝔞`.
* `InBox.map`: **a box is carried along an isomorphism of number fields**: if the elements
  of `Z` lie in a box of `E` and `e : E ≃ E'`, then the elements `e z` lie in a box of `E'`
  with the same `n` and `R`. The discriminant is that of `E`
  (`NumberField.discr_eq_discr_of_algEquiv`), and the embeddings of `E'` are those of `E`
  composed with `e⁻¹` (`embEquiv`).

The manuscript works inside one field `K ⊂ ℂ` and has no need for this. It is used here to
pass from the subfield `E` of an abstract number field `K` with an embedding in `ℂ`, where
Sections 22.2 to 22.7 are formalized, to the copy of `E` inside `ℂ`.
-/
import Mathlib

open NumberField
open scoped nonZeroDivisors Pointwise

namespace ArithmeticRigidity.AssertionB

section Transport

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']

/-- The norm of an ideal of the ring of integers does not change under an isomorphism of
number fields. -/
theorem absNorm_map_ringOfIntegers (e : E ≃+* E') (I : Ideal (𝓞 E)) :
    Ideal.absNorm (I.map (RingOfIntegers.mapRingEquiv e : 𝓞 E →+* 𝓞 E')) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I _ (RingOfIntegers.mapRingEquiv e) rfl).toEquiv).symm

/-- **A fractional ideal carried along an isomorphism of number fields.** -/
theorem exists_fractionalIdeal_map (e : E ≃ₐ[ℚ] E') (𝔞 : FractionalIdeal (𝓞 E)⁰ E)
    (h𝔞 : 𝔞 ≠ 0) :
    ∃ 𝔞' : FractionalIdeal (𝓞 E')⁰ E', 𝔞' ≠ 0 ∧
      FractionalIdeal.absNorm 𝔞' = FractionalIdeal.absNorm 𝔞 ∧ ∀ x ∈ 𝔞, e x ∈ 𝔞' := by
  have hd0 : algebraMap (𝓞 E) E 𝔞.den ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.coe_ne_zero _
  have h1 := FractionalIdeal.den_mul_self_eq_num' (𝓞 E)⁰ E 𝔞
  have h2 := congrArg FractionalIdeal.absNorm h1
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm] at h2
  have hN0 : |Algebra.norm ℚ (algebraMap (𝓞 E) E 𝔞.den)| ≠ 0 := by
    rw [ne_eq, abs_eq_zero, Algebra.norm_eq_zero_iff]
    exact hd0
  have hnorm : FractionalIdeal.absNorm
      (FractionalIdeal.spanSingleton (𝓞 E')⁰ (e (algebraMap (𝓞 E) E 𝔞.den))⁻¹ *
        ((𝔞.num.map (RingOfIntegers.mapRingEquiv e.toRingEquiv : 𝓞 E →+* 𝓞 E') :
          Ideal (𝓞 E')) : FractionalIdeal (𝓞 E')⁰ E')) = FractionalIdeal.absNorm 𝔞 := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      absNorm_map_ringOfIntegers, Algebra.norm_inv, Algebra.norm_eq_of_algEquiv,
      abs_inv, ← h2]
    field_simp
  refine ⟨_, ?_, hnorm, fun x hx => ?_⟩
  · intro h0
    rw [h0, map_zero] at hnorm
    exact h𝔞 (FractionalIdeal.absNorm_eq_zero_iff.1 hnorm.symm)
  · have h3 : 𝔞.den • x ∈ 𝔞.den • (𝔞 : Submodule (𝓞 E) E) :=
      Submodule.smul_mem_pointwise_smul _ _ _ hx
    rw [FractionalIdeal.den_mul_self_eq_num] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    have hyx' : algebraMap (𝓞 E) E y = algebraMap (𝓞 E) E 𝔞.den * x := by
      rw [Algebra.linearMap_apply] at hyx
      rw [hyx, Submonoid.smul_def, Algebra.smul_def]
    have h4 : e x = (e (algebraMap (𝓞 E) E 𝔞.den))⁻¹ *
        algebraMap (𝓞 E') E' (RingOfIntegers.mapRingEquiv e.toRingEquiv y) := by
      have h5 : algebraMap (𝓞 E') E' (RingOfIntegers.mapRingEquiv e.toRingEquiv y) =
          e (algebraMap (𝓞 E) E y) := rfl
      have h6 : e (algebraMap (𝓞 E) E 𝔞.den) ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff e e.injective]
        exact hd0
      rw [h5, hyx', map_mul]
      field_simp
    rw [h4]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.mem_map_of_mem _ hy))

/-- **The elements of `Z` lie in a box of the number field `E`**, for the parameter `R`,
with the number `n` in the volume bound (Section 22.7 of the manuscript):

* `log |disc E| ≤ R¹⁰`;
* there are a nonzero fractional ideal `𝔞` of `E` and positive radii `T_w`, one for each
  infinite place `w` of `E`, with `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`, the product over all
  embeddings `σ` of `E` in `ℂ`;
* every `z` in `Z` has `|z|_w ≤ e^{2R³} T_w` at every place `w`, and `m z ∈ 𝔞` for an
  integer `1 ≤ m ≤ e^{R³}`. -/
def InBox (E : Type*) [Field E] [NumberField E] (n R : ℝ) (Z : Set E) : Prop :=
  Real.log |(discr E : ℝ)| ≤ R ^ 10 ∧
    ∃ 𝔞 : FractionalIdeal (𝓞 E)⁰ E, 𝔞 ≠ 0 ∧ ∃ T : InfinitePlace E → ℝ, (∀ w, 0 < T w) ∧
      ∏ σ : E →+* ℂ, T (InfinitePlace.mk σ) ≤
        n * Real.exp (R ^ 7) * Real.sqrt |(discr E : ℝ)| * (FractionalIdeal.absNorm 𝔞 : ℝ) ∧
      ∀ z ∈ Z, (∀ w : InfinitePlace E, w z ≤ Real.exp (2 * R ^ 3) * T w) ∧
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp (R ^ 3) ∧ (m : E) * z ∈ 𝔞

theorem InBox.mono {n R : ℝ} {Z Z' : Set E} (h : InBox E n R Z) (hZ : Z' ⊆ Z) :
    InBox E n R Z' := by
  obtain ⟨hdisc, 𝔞, h𝔞, T, hT, hprod, hpts⟩ := h
  exact ⟨hdisc, 𝔞, h𝔞, T, hT, hprod, fun z hz => hpts z (hZ hz)⟩

/-- The embeddings of two isomorphic fields correspond. -/
def embEquiv (e : E ≃+* E') : (E' →+* ℂ) ≃ (E →+* ℂ) where
  toFun σ := σ.comp (e : E →+* E')
  invFun σ := σ.comp (e.symm : E' →+* E)
  left_inv σ := by
    ext x
    simp
  right_inv σ := by
    ext x
    simp

/-- **A box is carried along an isomorphism of number fields.** -/
theorem InBox.map {n R : ℝ} {Z : Set E} (h : InBox E n R Z) (e : E ≃ₐ[ℚ] E') :
    InBox E' n R (e '' Z) := by
  obtain ⟨hdisc, 𝔞, h𝔞, T, hT, hprod, hpts⟩ := h
  obtain ⟨𝔞', h𝔞', hnorm, hmem⟩ := exists_fractionalIdeal_map e 𝔞 h𝔞
  have hd : discr E' = discr E := (discr_eq_discr_of_algEquiv E e).symm
  refine ⟨by rw [hd]; exact hdisc, 𝔞', h𝔞',
    fun w => T (w.comap (e.toRingEquiv : E →+* E')), fun w => hT _, ?_, ?_⟩
  · have h1 : ∏ σ' : E' →+* ℂ,
        T ((InfinitePlace.mk σ').comap (e.toRingEquiv : E →+* E')) =
        ∏ σ : E →+* ℂ, T (InfinitePlace.mk σ) :=
      Fintype.prod_equiv (embEquiv e.toRingEquiv) _ _ fun σ' => by
        rw [InfinitePlace.comap_mk]
        rfl
    rw [h1, hd, hnorm]
    exact hprod
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hsize, m, hm1, hm2, hm3⟩ := hpts z hz
    refine ⟨fun w => ?_, m, hm1, hm2, ?_⟩
    · have h2 := hsize (w.comap (e.toRingEquiv : E →+* E'))
      rwa [InfinitePlace.comap_apply] at h2
    · have h3 := hmem _ hm3
      rwa [map_mul, map_natCast] at h3

end Transport

end ArithmeticRigidity.AssertionB

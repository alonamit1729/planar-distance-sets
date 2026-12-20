/-
# Part IV: embeddings of `K` above an embedding of `F`, the radii `X_ρ`, and types

Small structural facts about the setting of `Setting.lean`, used in `SieveCount.lean` and
`SieveTheoremE.lean`. All proved; no `sorry`, no axioms beyond the three standard ones.

* `emb_eq_or_eq_comp_tau`: two embeddings of `K` that agree on `F` are equal or differ by `τ`.
* `Xrad_mk`: `X_ρ(R) = R_σ R_{σ∘τ}` for every embedding `σ` of `K` above the place `ρ` of `F`.
  (So `Xrad`, which is defined with the chosen extension `extEmb`, does not depend on the choice;
  this was noted as "not proved" in `Setting.lean`, ISSUES 3.)
* `normAtPlace_typeAt`: `|t_R(ν)_ρ| = |ρ(ν)| / X_ρ(R)`.
* `geoRadii c R`: the radii `σ ↦ √(c R_σ R_{σ∘τ})` (the radii `R'` of Lemma `nc:lem:count` for
  `c = c₁ e^{2C_Λ}`), with `x(geoRadii c R) = √(c^{2g}) x(R)` (`xR_geoRadii`).
* `orbitU1_smul`, `smul_mem_fibre`: orbits of `U¹`.
-/
import ArithmeticRigidity.PartIV.SieveMean

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## Embeddings -/

theorem incl_relTrace (z : K.K) : incl K (relTrace K z) = z + tau K z := Subtype.ext rfl

/-- `σ ∘ τ`. -/
def compTau (σ : K.K →+* ℂ) : K.K →+* ℂ := σ.comp (tau K).toRingHom

@[simp] theorem compTau_apply (σ : K.K →+* ℂ) (z : K.K) : compTau K σ z = σ (tau K z) := rfl

@[simp] theorem compTau_compTau (σ : K.K →+* ℂ) : compTau K (compTau K σ) = σ :=
  RingHom.ext fun z => by simp

theorem compTau_conjugate (σ : K.K →+* ℂ) :
    compTau K (ComplexEmbedding.conjugate σ) = ComplexEmbedding.conjugate (compTau K σ) := rfl

/-- `σ ↦ σ ∘ τ` as a permutation of the embeddings. -/
def compTauEquiv : (K.K →+* ℂ) ≃ (K.K →+* ℂ) :=
  Function.Involutive.toPerm (compTau K) (compTau_compTau K)

/-- Two embeddings of `K` that agree on `F` are equal or differ by `τ`. -/
theorem emb_eq_or_eq_comp_tau (σ₁ σ₂ : K.K →+* ℂ)
    (h : σ₁.comp (incl K) = σ₂.comp (incl K)) : σ₂ = σ₁ ∨ σ₂ = compTau K σ₁ := by
  have hF : ∀ t : K.F, σ₁ (incl K t) = σ₂ (incl K t) := fun t => RingHom.congr_fun h t
  have pt : ∀ z : K.K, σ₂ z = σ₁ z ∨ σ₂ z = σ₁ (tau K z) := by
    intro z
    have h0 : (σ₂ z - σ₁ z) * (σ₂ z - σ₁ (tau K z)) = 0 := by
      have e1 : σ₁ z + σ₁ (tau K z) = σ₂ z + σ₂ (tau K z) := by
        rw [← map_add, ← map_add, ← incl_relTrace, hF]
      have e2 : σ₁ z * σ₁ (tau K z) = σ₂ z * σ₂ (tau K z) := by
        rw [← map_mul, ← map_mul, ← incl_relNorm, hF]
      linear_combination (-σ₂ z) * e1 + e2
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h1)
  by_contra hne
  rw [not_or] at hne
  obtain ⟨a, ha⟩ : ∃ a, σ₂ a ≠ σ₁ a := by
    by_contra hall
    exact hne.1 (RingHom.ext fun z => not_not.1 fun hz => hall ⟨z, hz⟩)
  obtain ⟨b, hb⟩ : ∃ b, σ₂ b ≠ σ₁ (tau K b) := by
    by_contra hall
    exact hne.2 (RingHom.ext fun z => not_not.1 fun hz => hall ⟨z, hz⟩)
  have ha' : σ₂ a = σ₁ (tau K a) := (pt a).resolve_left ha
  have hb' : σ₂ b = σ₁ b := (pt b).resolve_right hb
  rcases pt (a + b) with hab | hab
  · rw [map_add, map_add, hb'] at hab
    exact ha (add_right_cancel hab)
  · rw [map_add, map_add, map_add, ha'] at hab
    exact hb (add_left_cancel hab)

variable {K}

theorem Xrad_aux {R : (K.K →+* ℂ) → ℝ} (σ : K.K →+* ℂ) (φ : K.F →+* ℂ)
    (h : σ.comp (incl K) = φ) :
    R (extEmb K φ) * R (extEmb' K φ) = R σ * R (compTau K σ) := by
  have h1 : (extEmb K φ).comp (incl K) = σ.comp (incl K) := by rw [extEmb_comp, h]
  rcases emb_eq_or_eq_comp_tau K (extEmb K φ) σ h1 with h2 | h2
  · rw [h2]; rfl
  · have h3 : compTau K σ = extEmb K φ := by rw [h2, compTau_compTau]
    rw [h3, h2, mul_comm]; rfl

/-- `X_ρ(R) = R_σ R_{σ∘τ}` for every embedding `σ` of `K` above `ρ`. -/
theorem Xrad_mk {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (σ : K.K →+* ℂ) :
    Xrad K R (mk (σ.comp (incl K))) = R σ * R (compTau K σ) := by
  unfold Xrad
  rcases embedding_mk_eq (σ.comp (incl K)) with h | h
  · rw [h]; exact Xrad_aux σ _ rfl
  · rw [h]
    have h2 : (ComplexEmbedding.conjugate σ).comp (incl K)
        = ComplexEmbedding.conjugate (σ.comp (incl K)) := rfl
    rw [Xrad_aux (ComplexEmbedding.conjugate σ) _ h2, hR.2, compTau_conjugate, hR.2]

theorem Xrad_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (ρ : InfinitePlace K.F) :
    0 < Xrad K R ρ := mul_pos (hR.1 _) (hR.1 _)

/-- `|t_R(ν)_ρ| = |ρ(ν)| / X_ρ(R)`. -/
theorem normAtPlace_typeAt {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (ν : K.F)
    (ρ : InfinitePlace K.F) : normAtPlace ρ (typeAt K R ν) = ρ ν / Xrad K R ρ := by
  have hX := Xrad_pos hR ρ
  rw [← normAtPlace_apply ρ ν]
  rcases ρ.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h, normAtPlace_apply_of_isReal h]
    unfold typeAt
    simp only
    rw [norm_div, Real.norm_of_nonneg hX.le]
  · rw [normAtPlace_apply_of_isComplex h, normAtPlace_apply_of_isComplex h]
    unfold typeAt
    simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le]

/-- `|σ(N y)| = |σ y| |σ(τ y)|`, and it is the value at `y`'s norm of the place of `F` under
`σ`. -/
theorem place_relNorm (σ : K.K →+* ℂ) (y : K.K) :
    (mk (σ.comp (incl K))) (relNorm K y) = ‖σ y‖ * ‖σ (tau K y)‖ := by
  rw [InfinitePlace.apply, RingHom.comp_apply, incl_relNorm, map_mul, norm_mul]

/-! ## The radii `√(c R_σ R_{σ∘τ})` -/

variable (K)

/-- The radii `σ ↦ √(c · R_σ R_{σ∘τ})`. For `c = c₁ e^{2C_Λ}` these are the radii `R'` of
Lemma `nc:lem:count`; for `R` replaced by `3R/…` they are the radii `Y^m` of Theorem E. -/
def geoRadii (c : ℝ) (R : (K.K →+* ℂ) → ℝ) : (K.K →+* ℂ) → ℝ :=
  fun σ => Real.sqrt (c * (R σ * R (compTau K σ)))

variable {K}

theorem isRadii_geoRadii {c : ℝ} (hc : 0 < c) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    IsRadii K.K (geoRadii K c R) := by
  refine ⟨fun σ => Real.sqrt_pos.2 (mul_pos hc (mul_pos (hR.1 _) (hR.1 _))), fun σ => ?_⟩
  unfold geoRadii
  rw [compTau_conjugate, hR.2, hR.2]

theorem prod_compTau (R : (K.K →+* ℂ) → ℝ) : ∏ σ, R (compTau K σ) = ∏ σ, R σ :=
  Equiv.prod_comp (compTauEquiv K) R

/-- `x(R') = √(c^{2g}) x(R)`. -/
theorem xR_geoRadii {c : ℝ} (hc : 0 < c) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    xR K (geoRadii K c R) = Real.sqrt (c ^ Fintype.card (K.K →+* ℂ)) * xR K R := by
  have hx : 0 < xR K R := Finset.prod_pos fun σ _ => hR.1 σ
  have h1 : 0 ≤ xR K (geoRadii K c R) := Finset.prod_nonneg fun σ _ => Real.sqrt_nonneg _
  have h2 : xR K (geoRadii K c R) ^ 2 = c ^ Fintype.card (K.K →+* ℂ) * xR K R ^ 2 := by
    unfold xR geoRadii
    rw [← Finset.prod_pow]
    have : ∀ σ : K.K →+* ℂ, Real.sqrt (c * (R σ * R (compTau K σ))) ^ 2
        = c * (R σ * R (compTau K σ)) := fun σ =>
      Real.sq_sqrt (mul_pos hc (mul_pos (hR.1 _) (hR.1 _))).le
    rw [Finset.prod_congr rfl fun σ _ => this σ, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, prod_compTau, Finset.prod_const, Finset.card_univ]
    ring
  rw [← Real.sqrt_sq h1, h2, Real.sqrt_mul (pow_pos hc _).le, Real.sqrt_sq hx.le]

/-! ## Orbits of `U¹` -/

theorem orbitU1_smul {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (d : K.K) :
    orbitU1 K (((u : 𝓞 K.K) : K.K) * d) = orbitU1 K d := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v * u, (U1 K).mul_mem hv hu, by push_cast; ring⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * u⁻¹, (U1 K).mul_mem hv ((U1 K).inv_mem hu), ?_⟩
    have h1 : (((u⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * ((u : 𝓞 K.K) : K.K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel]; simp
    push_cast
    rw [mul_assoc, ← mul_assoc _ _ d, h1, one_mul]

theorem smul_mem_fibre {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} {u : (𝓞 K.K)ˣ}
    (hu : u ∈ U1 K) {d : K.K} {ν : K.F} (hd : d ∈ fibre K 𝔞 ν) :
    ((u : 𝓞 K.K) : K.K) * d ∈ fibre K 𝔞 ν := by
  refine ⟨?_, ?_⟩
  · have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (u : 𝓞 K.K) hd.1
    rwa [Algebra.smul_def] at this
  · rw [relNorm_mul, hd.2]
    have : relNorm K ((u : 𝓞 K.K) : K.K) = 1 := hu
    rw [this, one_mul]

end

end Sieve
end PartIV
end ArithmeticRigidity

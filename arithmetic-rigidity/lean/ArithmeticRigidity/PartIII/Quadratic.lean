/-
Part III, work package B (see `PARTS-III-IV-PLAN.md`): the statement `MS*` at the two quadratic
fields `ℚ(i)` and `ℚ(ω)`, for all ideals and all radii, from the Main Theorems of Part II.

Paper: the remark after Definition `qr:def:MSstar` (`MS*` is invariant under `𝔞 ↦ α𝔞`, because
`z ↦ αz` is a similarity and `∏_σ |σα| R_σ / N(α𝔞) = ∏_σ R_σ / N𝔞`) and Remark
`qr:rem:quadraticMS` (`𝒪` is a principal ideal domain, the two radii are equal, and `M(𝒪, R)`
is a lattice disc).

Proved here (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):

* `prod_norm_embeddings` : `∏_σ |σ α| = |N_{K/ℚ} α|`, the product over all embeddings `K → ℂ`;
* `msstar_of_one`        : if `𝒪_K` is a principal ideal domain, then `MS*(K, κ)` follows from its
                           case `𝔞 = 𝒪_K` (all radii);
* `isPrincipalIdealRing_Qi`, `isPrincipalIdealRing_Qω`, `finrank_Qi`, `finrank_Qω` : the rings
                           of integers of the subfields `ℚ(i)`, `ℚ(ω)` of `ℂ` are principal
                           (Mathlib's bound for the discriminant; `three_pid`), and the degrees
                           are `2`;
* `radii_eq_of_degree_two` : a field of degree `2` has two embeddings, so the radii are one number;
* `msstar_of_intBox_bound` : Remark `qr:rem:quadraticMS` in general form;
* `msstar_Qi`, `msstar_Qω` : `MS*(ℚ(i), κ')` for `κ' < c_□` from `MainTheoremGauss`, and
                           `MS*(ℚ(ω), κ')` for `κ' < c_△` from `MainTheoremEisenstein`;
* `inputs_of_partII_and_other_fields` : the three inputs `DenseSubsetBound`,
                           `DenseSubsetBoundGeneral`, `Gap` (for `κ = kappaMin`) from the two Main
                           Theorems of Part II and `MS*(K, κ')`, `κ' < 1.066`, for every field
                           `K` other than `ℚ(i)`, `ℚ(ω)`. The last hypothesis is what Parts III
                           and IV have to supply.
-/
import ArithmeticRigidity.PartIII.Statements
import ArithmeticRigidity.PartII.Reduction

open NumberField

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K

open PartII

/-- `∏_σ |σ α| = |N_{K/ℚ} α|`, the product over all embeddings `σ : K → ℂ`. -/
theorem prod_norm_embeddings (K : IntermediateField ℚ ℂ) [NumberField K] (α : K) :
    ∏ σ : K →+* ℂ, ‖σ α‖ = ((|Algebra.norm ℚ α| : ℚ) : ℝ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ α
  have h2 : ∏ σ : K →+* ℂ, σ α = ∏ σ : K →ₐ[ℚ] ℂ, σ α :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun σ => rfl)
  rw [← norm_prod, h2, ← h]
  simp

/-- **Reduction to the ideal `𝒪_K`** (remark after Definition `qr:def:MSstar`): if `𝒪_K` is a
principal ideal domain, `MS*(K, κ)` follows from its case `𝔞 = 𝒪_K`. -/
theorem msstar_of_one (K : CField) [IsPrincipalIdealRing (𝓞 K.K)] {κ : ℝ}
    (h : ∀ δ' : ℝ, 0 < δ' → ∃ n₁ : ℕ, ∀ (R : (K.K →+* ℂ) → ℝ) (S : Finset ℂ), IsRadii K.K R →
      (S : Set ℂ) ⊆ modelSet K.K 1 R → n₁ ≤ S.card → δ' * (∏ σ : K.K →+* ℂ, R σ) ≤ S.card →
      κ * S.card / Real.sqrt (Real.log S.card) ≤ D S) : MSstar K κ := by
  intro 𝔞 h𝔞 δ' hδ'
  obtain ⟨n₁, hn₁⟩ := h δ' hδ'
  refine ⟨n₁, fun R S hR hS hcard hdens => ?_⟩
  obtain ⟨α, hgen⟩ : ∃ α : K.K, 𝔞 = FractionalIdeal.spanSingleton _ α :=
    ⟨_, FractionalIdeal.eq_spanSingleton_of_principal 𝔞⟩
  subst hgen
  have hα0 : α ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.1 h𝔞
  have hαC : (α : ℂ) ≠ 0 := by
    intro h0
    exact hα0 (Subtype.ext h0)
  have hσα : ∀ σ : K.K →+* ℂ, 0 < ‖σ α‖ := fun σ =>
    norm_pos_iff.2 ((map_ne_zero σ).2 hα0)
  have hinj : Function.Injective fun z : ℂ => (α : ℂ)⁻¹ * z + 0 := by
    intro x y hxy
    simpa [hαC] using hxy
  have hD : D (S.image fun z => (α : ℂ)⁻¹ * z + 0) = D S :=
    D_image_similarity S _ 0 (inv_ne_zero hαC)
  have hc : (S.image fun z => (α : ℂ)⁻¹ * z + 0).card = S.card :=
    Finset.card_image_of_injective _ hinj
  have hR' : IsRadii K.K fun σ => R σ / ‖σ α‖ := by
    refine ⟨fun σ => div_pos (hR.1 σ) (hσα σ), fun σ => ?_⟩
    simp only [hR.2 σ, ComplexEmbedding.conjugate_coe_eq, RCLike.norm_conj]
  have key := hn₁ (fun σ => R σ / ‖σ α‖) (S.image fun z => (α : ℂ)⁻¹ * z + 0) hR' ?_ ?_ ?_
  · rwa [hc, hD] at key
  · -- the image lies in `M(𝒪_K, R')`
    intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨hzK, hz𝔞, hσ⟩ := hS hz
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_spanSingleton _).1 hz𝔞
    have hyz : ((y : K.K) : ℂ) * (α : ℂ) = z := by
      have := congrArg (fun t : K.K => (t : ℂ)) hy
      simpa [Algebra.smul_def] using this
    have hw : (α : ℂ)⁻¹ * z + 0 = ((y : K.K) : ℂ) := by
      rw [← hyz, add_zero, mul_comm ((y : K.K) : ℂ), inv_mul_cancel_left₀ hαC]
    rw [hw]
    refine ⟨(y : K.K).2, FractionalIdeal.coe_mem_one _ y, fun σ => ?_⟩
    have h1 : σ ⟨z, hzK⟩ = σ (y : K.K) * σ α := by
      rw [← map_mul]
      congr 1
      rw [← hy, Algebra.smul_def]
    have h2 := hσ σ
    rw [h1, norm_mul] at h2
    rw [le_div_iff₀ (hσα σ)]
    exact h2
  · rwa [hc]
  · rw [hc, Finset.prod_div_distrib, prod_norm_embeddings, ← mul_div_assoc]
    have := FractionalIdeal.absNorm_span_singleton (R := 𝓞 K.K) (K := K.K) α
    rw [this] at hdens
    exact hdens

/-! ## The two quadratic fields have principal rings of integers -/

theorem isCyclotomicExtension_Qω : IsCyclotomicExtension {3} ℚ Qω := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sq
  have h1 : ω ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [ω] at this
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hprim : IsPrimitiveRoot ω 3 := by
    have := IsPrimitiveRoot.orderOf ω
    rwa [orderOf_eq_prime h3 h1] at this
  exact hprim.intermediateField_adjoin_isCyclotomicExtension ℚ

theorem isCyclotomicExtension_Qi : IsCyclotomicExtension {4} ℚ Qi :=
  Complex.isPrimitiveRoot_I.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- `ℤ[ω]`, as the ring of integers of the subfield `ℚ(ω)` of `ℂ`, is a principal ideal domain. -/
theorem isPrincipalIdealRing_Qω : IsPrincipalIdealRing (𝓞 Qω) := by
  have := isCyclotomicExtension_Qω
  have : NumberField Qω := IsCyclotomicExtension.numberField {3} ℚ Qω
  exact IsCyclotomicExtension.Rat.three_pid Qω

theorem finrank_Qi : Module.finrank ℚ Qi = 2 := by
  have := isCyclotomicExtension_Qi
  rw [IsCyclotomicExtension.Rat.finrank 4 Qi]
  decide

theorem finrank_Qω : Module.finrank ℚ Qω = 2 := by
  have := isCyclotomicExtension_Qω
  rw [IsCyclotomicExtension.Rat.finrank 3 Qω]
  decide

/-- `ℤ[i]`, as the ring of integers of the subfield `ℚ(i)` of `ℂ`, is a principal ideal domain. -/
theorem isPrincipalIdealRing_Qi : IsPrincipalIdealRing (𝓞 Qi) := by
  have h4 := isCyclotomicExtension_Qi
  have : NumberField Qi := IsCyclotomicExtension.numberField {4} ℚ Qi
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {2 ^ 2} ℚ Qi := h4
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [IsCyclotomicExtension.Rat.discr_prime_pow 2 2 Qi, finrank_Qi,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4]
  have hpi := Real.pi_gt_three
  have ht : Nat.totient 4 = 2 := by decide
  rw [ht]
  norm_num [Nat.factorial]
  nlinarith

/-! ## A quadratic field has two embeddings -/

/-- In a field of the paper of degree `2`, radii that are equal at conjugate embeddings are all
equal to the radius at the inclusion `K ⊂ ℂ`. -/
theorem radii_eq_of_degree_two (K : CField) (hdeg : K.degree = 2) {R : (K.K →+* ℂ) → ℝ}
    (hR : IsRadii K.K R) (σ : K.K →+* ℂ) : R σ = R (algebraMap K.K ℂ) := by
  classical
  set ι : K.K →+* ℂ := algebraMap K.K ℂ with hι
  have hne : ι ≠ ComplexEmbedding.conjugate ι := by
    obtain ⟨z, hz, him⟩ := K.not_real
    intro h
    have h1 := congrArg (fun f : K.K →+* ℂ => f ⟨z, hz⟩) h
    simp only [ComplexEmbedding.conjugate_coe_eq] at h1
    have h2 : ι ⟨z, hz⟩ = z := rfl
    rw [h2] at h1
    exact him (Complex.conj_eq_iff_im.1 h1.symm)
  have hcard : Fintype.card (K.K →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card]
    exact hdeg
  have huniv : ({ι, ComplexEmbedding.conjugate ι} : Finset (K.K →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have hσ : σ ∈ ({ι, ComplexEmbedding.conjugate ι} : Finset (K.K →+* ℂ)) := by
    rw [huniv]; exact Finset.mem_univ σ
  rw [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · rfl
  · exact hR.2 ι

/-- **Remark `qr:rem:quadraticMS`**, general form: for a field of degree `2` whose ring of
integers is principal, the dense-subset bound for boxes of integers with constant `c` (the
statement inside `DenseSubsetBound`) gives `MS*(K, κ')` for every `κ' < c`. -/
theorem msstar_of_intBox_bound (K : CField) [IsPrincipalIdealRing (𝓞 K.K)]
    (hdeg : K.degree = 2) {c κ' : ℝ} (hκ' : κ' < c)
    (h : ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∃ n₁ : ℕ, ∀ (R : ℝ) (S : Finset ℂ), 0 < R →
      (S : Set ℂ) ⊆ intBox K.K R → n₁ ≤ S.card → δ * R ^ K.degree ≤ S.card →
        (1 - τ) * c * S.card / Real.sqrt (Real.log S.card) ≤ D S) : MSstar K κ' := by
  rcases le_or_gt κ' 0 with h0 | h0
  · exact msstar_of_nonpos K h0
  have hc : 0 < c := h0.trans hκ'
  apply msstar_of_one
  intro δ' hδ'
  have hτ : 0 < 1 - κ' / c := by rw [sub_pos, div_lt_one hc]; exact hκ'
  obtain ⟨n₁, hn₁⟩ := h δ' (1 - κ' / c) hδ' hτ
  refine ⟨n₁, fun R S hR hS hcard hdens => ?_⟩
  have hall := radii_eq_of_degree_two K hdeg hR
  have key := hn₁ (R (algebraMap K.K ℂ)) S (hR.1 _) ?_ hcard ?_
  · have e : (1 - (1 - κ' / c)) * c = κ' := by
      field_simp
      ring
    rwa [e] at key
  · intro z hz
    obtain ⟨hzK, hone, hσ⟩ := hS hz
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hone
    refine ⟨hzK, ?_, fun σ => (hσ σ).trans (hall σ).le⟩
    have hint : IsIntegral ℤ (⟨z, hzK⟩ : K.K) := hy ▸ y.2
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := K.K) (B := ℂ) (x := ⟨z, hzK⟩)).2 hint
  · have hprod : ∏ σ : K.K →+* ℂ, R σ = R (algebraMap K.K ℂ) ^ K.degree := by
      rw [Finset.prod_congr rfl (fun σ _ => hall σ), Finset.prod_const, Finset.card_univ,
        NumberField.Embeddings.card]
      rfl
    rw [← hprod]
    exact hdens

/-- **`MS*` at `ℚ(i)`** from the Main Theorem of Part II for `ℤ[i]` (Remark
`qr:rem:quadraticMS`): the hypothesis `hi` of `inputs_of_minimal`. -/
theorem msstar_Qi (h : MainTheoremGauss) (K : CField) (hK : K.K = Qi) (κ' : ℝ)
    (hκ' : κ' < cSq) : MSstar K κ' := by
  have : IsPrincipalIdealRing (𝓞 K.K) := by rw [hK]; exact isPrincipalIdealRing_Qi
  have hdeg : K.degree = 2 := by unfold CField.degree; rw [hK]; exact finrank_Qi
  exact msstar_of_intBox_bound K hdeg hκ' (denseSubsetBound_gauss h K hK)

/-- **`MS*` at `ℚ(ω)`** from the Main Theorem of Part II for `ℤ[ω]`: the hypothesis `hω` of
`inputs_of_minimal`. -/
theorem msstar_Qω (h : MainTheoremEisenstein) (K : CField) (hK : K.K = Qω) (κ' : ℝ)
    (hκ' : κ' < cTri) : MSstar K κ' := by
  have : IsPrincipalIdealRing (𝓞 K.K) := by rw [hK]; exact isPrincipalIdealRing_Qω
  have hdeg : K.degree = 2 := by unfold CField.degree; rw [hK]; exact finrank_Qω
  exact msstar_of_intBox_bound K hdeg hκ' (denseSubsetBound_eisenstein h K hK)

/-- **The two `sorry`s of `Inputs.lean` and `Price.lean`, reduced to Part IV.** From the Main
Theorems of Part II for `ℤ[i]` and `ℤ[ω]`, and `MS*(K, κ')` for every other field and every
`κ' < 1.066`, the three inputs of the rigidity theorems hold (for `κ = kappaMin`). -/
theorem inputs_of_partII_and_other_fields (hG : MainTheoremGauss) (hE : MainTheoremEisenstein)
    (hother : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ') :
    DenseSubsetBound kappaMin ∧ DenseSubsetBoundGeneral kappaMin ∧ Gap kappaMin :=
  inputs_of_minimal (msstar_Qω hE) (msstar_Qi hG) hother

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms msstar_of_one
#print axioms inputs_of_partII_and_other_fields
end AxiomCheck

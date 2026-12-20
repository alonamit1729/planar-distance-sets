/-
The extension `K/F`, `F = K ∩ ℝ`, of a `CField` (Section `nc:sub:setting`): `[K : F] = 2`
and the signature. Proved here (no `sorry`):

* `finrank_K_eq`     : `[K : ℚ] = 2 [F : ℚ]`.
* `signature_facts`  : `r₁(K) = 2l`, `r₂(K) = e + 2s`, `r₁(F) = e + l` and `e ≥ 1`, for the
                       natural numbers `e, l, s` of `Statements.lean` (which are defined by
                       truncated subtraction and division).

The proof: fix `z ∈ K` not real. Every `x ∈ K` is `a + b z` with unique `a, b ∈ F`
(`b = (x - x̄)/(z - z̄)`). An embedding `φ` of `K` is determined by its restriction to `F`
and by `φ(z)`, a root of `X² - ψ(z + z̄) X + ψ(z z̄)`; so a real embedding of `F` has at most
two extensions, and the inclusion `F ⊂ ℝ` has no real extension.
-/
import ArithmeticRigidity.PartIII.Statements

open NumberField

namespace ArithmeticRigidity
namespace PartIII
namespace NonCM

attribute [local instance] numberField_K numberField_F

local notation "cj" => starRingEnd ℂ

variable (K : CField)

/-- The inclusion `F → K`. -/
noncomputable def inclFK : K.F →ₐ[ℚ] K.K := IntermediateField.inclusion (realSubfield_le K.K)

theorem inclFK_coe (a : K.F) : ((inclFK K a : K.K) : ℂ) = (a : ℂ) := rfl

theorem conj_F (a : K.F) : cj (a : ℂ) = a := a.2.2

theorem exists_nonreal : ∃ z : K.K, cj (z : ℂ) ≠ z := by
  obtain ⟨z, hz, him⟩ := K.not_real
  exact ⟨⟨z, hz⟩, fun h => him (Complex.conj_eq_iff_im.1 h)⟩

variable {K}

theorem decomp {z : K.K} (hz : cj (z : ℂ) ≠ z) (x : K.K) :
    ∃ a b : K.F, x = inclFK K a + inclFK K b * z := by
  have hd : (z : ℂ) - cj (z : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ((x : ℂ) - cj (x : ℂ)) / ((z : ℂ) - cj (z : ℂ)) := ⟨_, rfl⟩
  have hbK : b ∈ K.K := by
    rw [hb]
    exact div_mem (sub_mem x.2 (K.conj_mem _ x.2)) (sub_mem z.2 (K.conj_mem _ z.2))
  have hbz : b * ((z : ℂ) - cj (z : ℂ)) = (x : ℂ) - cj (x : ℂ) := by
    rw [hb]; field_simp
  have hbc : cj b = b := by
    have h1 : cj b * (cj (z : ℂ) - (z : ℂ)) = cj (x : ℂ) - (x : ℂ) := by
      have := congrArg cj hbz
      simpa [map_mul, map_sub] using this
    have h2 : (cj b - b) * ((z : ℂ) - cj (z : ℂ)) = 0 := by linear_combination -h1 - hbz
    rcases mul_eq_zero.1 h2 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hd
  have haK : (x : ℂ) - b * z ∈ K.K := sub_mem x.2 (mul_mem hbK z.2)
  have hac : cj ((x : ℂ) - b * z) = (x : ℂ) - b * z := by
    rw [map_sub, map_mul, hbc]
    linear_combination hbz
  refine ⟨⟨_, haK, hac⟩, ⟨b, hbK, hbc⟩, Subtype.ext ?_⟩
  show (x : ℂ) = ((x : ℂ) - b * z) + b * z
  ring

theorem decomp_unique {z : K.K} (hz : cj (z : ℂ) ≠ z) {a b a' b' : K.F}
    (h : inclFK K a + inclFK K b * z = inclFK K a' + inclFK K b' * z) : a = a' ∧ b = b' := by
  have hd : (z : ℂ) - cj (z : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have h1 : (a : ℂ) + b * z = a' + b' * z := congrArg (fun x : K.K => (x : ℂ)) h
  have h2 : (a : ℂ) + b * cj (z : ℂ) = a' + b' * cj (z : ℂ) := by
    have := congrArg cj h1
    simpa [map_add, map_mul, conj_F] using this
  have h3 : ((b : ℂ) - b') * ((z : ℂ) - cj (z : ℂ)) = 0 := by linear_combination h1 - h2
  have hb : (b : ℂ) = b' := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hd
  have ha : (a : ℂ) = a' := by
    rw [hb] at h1
    exact add_right_cancel h1
  exact ⟨Subtype.ext ha, Subtype.ext hb⟩

/-- The `ℚ`-linear bijection `F × F → K`, `(a, b) ↦ a + b z`. -/
noncomputable def basisMap (z : K.K) : (K.F × K.F) →ₗ[ℚ] K.K where
  toFun p := inclFK K p.1 + inclFK K p.2 * z
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' q p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]
    rw [map_rat_smul (inclFK K), map_rat_smul (inclFK K), smul_mul_assoc]

variable (K) in
/-- `[K : ℚ] = 2 [F : ℚ]`. -/
theorem finrank_K_eq : Module.finrank ℚ K.K = 2 * Module.finrank ℚ K.F := by
  obtain ⟨z, hz⟩ := exists_nonreal K
  have hbij : Function.Bijective (basisMap z) := by
    constructor
    · intro p q h
      obtain ⟨h1, h2⟩ := decomp_unique hz h
      exact Prod.ext h1 h2
    · intro x
      obtain ⟨a, b, h⟩ := decomp hz x
      exact ⟨(a, b), h.symm⟩
  have := K.F_finite
  have h := (LinearEquiv.ofBijective (basisMap z) hbij).finrank_eq
  rw [Module.finrank_prod] at h
  omega

/-- The trace and norm of `z` over `F`. -/
noncomputable def trF (z : K.K) : K.F :=
  ⟨(z : ℂ) + cj (z : ℂ), add_mem z.2 (K.conj_mem _ z.2), by
    rw [map_add, Complex.conj_conj, add_comm]⟩

noncomputable def nmF (z : K.K) : K.F :=
  ⟨(z : ℂ) * cj (z : ℂ), mul_mem z.2 (K.conj_mem _ z.2), by
    rw [map_mul, Complex.conj_conj, mul_comm]⟩

theorem quad (z : K.K) : z * z = inclFK K (trF z) * z - inclFK K (nmF z) := by
  apply Subtype.ext
  show (z : ℂ) * z = ((z : ℂ) + cj (z : ℂ)) * z - (z : ℂ) * cj (z : ℂ)
  ring

theorem emb_quad (z : K.K) (φ : K.K →+* ℂ) :
    φ z * φ z = φ (inclFK K (trF z)) * φ z - φ (inclFK K (nmF z)) := by
  rw [← map_mul, ← map_mul, ← map_sub, ← quad]

theorem emb_ext {z : K.K} (hz : cj (z : ℂ) ≠ z) {φ φ' : K.K →+* ℂ}
    (h1 : ∀ a : K.F, φ (inclFK K a) = φ' (inclFK K a)) (h2 : φ z = φ' z) : φ = φ' := by
  ext x
  obtain ⟨a, b, rfl⟩ := decomp hz x
  simp only [map_add, map_mul, h1, h2]

theorem emb_root (z : K.K) {φ φ' : K.K →+* ℂ}
    (h1 : ∀ a : K.F, φ (inclFK K a) = φ' (inclFK K a)) :
    φ' z = φ z ∨ φ' z = φ (inclFK K (trF z)) - φ z := by
  have e1 := emb_quad z φ
  have e2 := emb_quad z φ'
  rw [← h1, ← h1] at e2
  have h : (φ' z - φ z) * (φ' z - (φ (inclFK K (trF z)) - φ z)) = 0 := by
    linear_combination e2 - e1
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

theorem isReal_apply {k : Type*} [Field k] {φ : k →+* ℂ} (hφ : ComplexEmbedding.IsReal φ)
    (x : k) : cj (φ x) = φ x :=
  RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hφ) x

/-- An embedding of `K` that is the inclusion on `F` is not real. -/
theorem not_isReal_of_restrict {z : K.K} (hz : cj (z : ℂ) ≠ z) {φ : K.K →+* ℂ}
    (h : ∀ a : K.F, φ (inclFK K a) = (a : ℂ)) : ¬ ComplexEmbedding.IsReal φ := by
  intro hφ
  have hr := isReal_apply hφ z
  have h0 : ∀ a : K.F, (algebraMap K.K ℂ) (inclFK K a) = φ (inclFK K a) := fun a => (h a).symm
  rcases emb_root z h0 with h1 | h1
  · rw [h1] at hr
    exact hz hr
  · have e : φ z = cj (z : ℂ) := by
      rw [h1]
      show ((z : ℂ) + cj (z : ℂ)) - (z : ℂ) = cj (z : ℂ)
      ring
    rw [e, Complex.conj_conj] at hr
    exact hz hr.symm

variable (K)

/-- `r₁(K) < 2 r₁(F)`. -/
theorem nrRealPlaces_K_lt :
    InfinitePlace.nrRealPlaces K.K < 2 * InfinitePlace.nrRealPlaces K.F := by
  classical
  obtain ⟨z, hz⟩ := exists_nonreal K
  rw [← InfinitePlace.card_real_embeddings K.K, ← InfinitePlace.card_real_embeddings K.F]
  let g : {φ : K.K →+* ℂ // ComplexEmbedding.IsReal φ} →
      {ψ : K.F →+* ℂ // ComplexEmbedding.IsReal ψ} × Bool := fun φ =>
    (⟨φ.1.comp (inclFK K : K.F →+* K.K), by
        rw [ComplexEmbedding.isReal_iff]
        ext a
        exact isReal_apply φ.2 _⟩,
      decide (2 * (φ.1 z).re ≤ (φ.1 (inclFK K (trF z))).re))
  have hg : Function.Injective g := by
    intro φ φ' h
    have h1 : ∀ a : K.F, φ.1 (inclFK K a) = φ'.1 (inclFK K a) := by
      intro a
      have := congrArg (fun p => (p.1 : K.F →+* ℂ) a) h
      exact this
    have h2 : (2 * (φ.1 z).re ≤ (φ.1 (inclFK K (trF z))).re) ↔
        (2 * (φ'.1 z).re ≤ (φ'.1 (inclFK K (trF z))).re) := by
      have := congrArg Prod.snd h
      simpa [g] using this
    apply Subtype.ext
    refine emb_ext hz h1 ?_
    rcases emb_root z h1 with h3 | h3
    · exact h3.symm
    · have i1 : (φ.1 z).im = 0 := Complex.conj_eq_iff_im.1 (isReal_apply φ.2 z)
      have i2 : (φ'.1 z).im = 0 := Complex.conj_eq_iff_im.1 (isReal_apply φ'.2 z)
      have hre : (φ'.1 z).re = (φ.1 (inclFK K (trF z))).re - (φ.1 z).re := by
        rw [h3, Complex.sub_re]
      rw [← h1] at h2
      apply Complex.ext
      · by_cases hc : 2 * (φ.1 z).re ≤ (φ.1 (inclFK K (trF z))).re
        · have := h2.1 hc
          linarith
        · have := mt h2.2 hc
          linarith
      · rw [i1, i2]
  have hreal : ComplexEmbedding.IsReal (algebraMap K.F ℂ) := by
    rw [ComplexEmbedding.isReal_iff]
    ext a
    exact conj_F K a
  have hnot : ((⟨algebraMap K.F ℂ, hreal⟩ : {ψ : K.F →+* ℂ // ComplexEmbedding.IsReal ψ}), true)
      ∉ Set.range g := by
    rintro ⟨φ, hφ⟩
    have h1 : ∀ a : K.F, φ.1 (inclFK K a) = (a : ℂ) := by
      intro a
      have := congrArg (fun p => (p.1 : K.F →+* ℂ) a) hφ
      exact this
    exact not_isReal_of_restrict hz h1 φ.2
  have := Fintype.card_lt_of_injective_of_notMem g hg hnot
  rwa [Fintype.card_prod, Fintype.card_bool, mul_comm] at this

/-- **The signature**: `r₁(K) = 2l`, `r₂(K) = e + 2s`, `r₁(F) = e + l`, `e ≥ 1`. -/
theorem signature_facts : InfinitePlace.nrRealPlaces K.K = 2 * sigL K ∧
    InfinitePlace.nrComplexPlaces K.K = sigE K + 2 * sigS K ∧
    InfinitePlace.nrRealPlaces K.F = sigE K + sigL K ∧ 1 ≤ sigE K := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K.K
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K.F
  have h3 := finrank_K_eq K
  have h4 := nrRealPlaces_K_lt K
  unfold sigE sigL sigS
  omega

end NonCM
end PartIII
end ArithmeticRigidity

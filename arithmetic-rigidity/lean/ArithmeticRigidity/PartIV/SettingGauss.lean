/-
# Part IV, general setting: the case `K = ℚ(i)`

Sanity checks: for a `CField` `K` with `K.K = Qi` the general definitions of `Setting.lean`
are the objects of Part II.

* `modelSetK_Qi`: the model set `𝒪_K ∩ 𝔅(R)` (defined in `mixedSpace K`) with equal radii is
  `latticeDisc gaussLattice R` (through `modelSet_eq`, `modelSet_one_eq_intBox`, `intBox_Qi_eq`).
* `relNorm_eq_N`, `relNorm_add_mul_I`: the relative norm is `N(z) = |z|²`, `N(a + bi) = a² + b²`.
* `normSetA_Qi`: `𝒩_𝔞` for `𝔞 = 𝒪_K` is `normSet gaussLattice` (sums of two squares).
* `fibre_Qi`: `Φ_ν` is `Phi gaussLattice n`.
* `F_eq_bot_Qi`: `F = ℚ`.
* `signatureAgrees_Qi`: `(e, l, s) = (1, 0, 0)` by both definitions; `SignatureAgrees K` holds.

Not checked: `rStar` against `r` (here `U¹ = 𝒪_K^×` has four elements, so `r = 4 r_*`); the
kinds of the primes (`kindOf`) against `p mod 4`; `levelFactor` against
`NormFactor.pi (LocalFactor.level …)` (Chinese remainder theorem); the adelic model of
`SettingAdelic.lean` against `Fibres.lean` (`𝔞_p = ℤ_p²` in both, up to the choice of basis).
-/
import ArithmeticRigidity.PartIV.Setting
import ArithmeticRigidity.PartIII.Quadratic

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex

namespace ArithmeticRigidity
namespace PartIV

open PartIII PartII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The elements of the unit ideal are the integral elements. -/
theorem mem_one_iff_isIntegral (z : K.K) :
    z ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) ↔ IsIntegral ℤ (z : ℂ) := by
  rw [isIntegral_coe_iff, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro h
    exact ⟨⟨z, h⟩, rfl⟩

/-- For every field: the model set `M(𝒪_K, R)` with equal radii is Goel's box `intBox`. -/
theorem modelSet_one_eq_intBox (R : ℝ) : modelSet K.K 1 (fun _ => R) = intBox K.K R := by
  ext z
  constructor
  · rintro ⟨h, h1, hσ⟩
    exact ⟨h, (mem_one_iff_isIntegral K ⟨z, h⟩).1 h1, hσ⟩
  · rintro ⟨h, hi, hσ⟩
    exact ⟨h, (mem_one_iff_isIntegral K ⟨z, h⟩).2 hi, hσ⟩

/-- **Sanity check, the box.** For `K = ℚ(i)` the general model set `𝔞 ∩ 𝔅(R)` of this part
(defined in `K_ℝ = mixedSpace K`) with `𝔞 = 𝒪_K` and equal radii is the lattice disc
`{z ∈ ℤ[i] : |z| ≤ R}` of Part II. -/
theorem modelSetK_Qi (hK : K.K = Qi) {R : ℝ} (hR : 0 < R) :
    (fun z : K.K => (z : ℂ)) '' modelSetK K 1 (fun _ => R) = latticeDisc gaussLattice R := by
  rw [← modelSet_eq K 1 ⟨fun _ => hR, fun _ => rfl⟩, modelSet_one_eq_intBox, hK, intBox_Qi_eq]

/-- **Sanity check, the norm.** The relative norm is the function `N(z) = |z|²` of Part II. -/
theorem relNorm_eq_N (z : K.K) : ((relNorm K z : K.F) : ℂ) = ((PartII.N (z : ℂ) : ℝ) : ℂ) := by
  rw [coe_relNorm, Complex.mul_conj]
  rfl

/-- `N(a + b i) = a² + b²`. -/
theorem relNorm_add_mul_I (z : K.K) (a b : ℝ) (h : (z : ℂ) = a + b * I) :
    ((relNorm K z : K.F) : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  rw [relNorm_eq_N, h]
  congr 1
  unfold PartII.N
  rw [Complex.normSq_add_mul_I]

/-- **Sanity check, the set of norms.** For `K = ℚ(i)`, `𝔞 = 𝒪_K`: `𝒩_𝔞` is the set of sums of
two squares `normSet gaussLattice` of Part II. -/
theorem normSetA_Qi (hK : K.K = Qi) (ν : K.F) :
    ν ∈ normSetA K 1 ↔ ∃ n ∈ PartII.normSet gaussLattice, (ν : ℂ) = (n : ℂ) := by
  constructor
  · rintro ⟨y, hy1, hy0, rfl⟩
    have hmem : (y : ℂ) ∈ gaussLattice :=
      mem_gaussLattice_of_isIntegral (hK ▸ y.2) ((mem_one_iff_isIntegral K y).1 hy1)
    obtain ⟨a, b, hab⟩ := hmem
    have hN : PartII.N (y : ℂ) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
      unfold PartII.N
      rw [hab]
      have := Complex.normSq_add_mul_I (a : ℝ) (b : ℝ)
      push_cast at this ⊢
      exact this
    have hnn : (0 : ℤ) ≤ a ^ 2 + b ^ 2 := by positivity
    have hcast : (((a ^ 2 + b ^ 2 : ℤ).natAbs : ℕ) : ℝ) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
      have h1 : (((a ^ 2 + b ^ 2 : ℤ).natAbs : ℕ) : ℤ) = a ^ 2 + b ^ 2 := Int.natAbs_of_nonneg hnn
      rw [← h1]
      exact (Int.cast_natCast _).symm
    refine ⟨(a ^ 2 + b ^ 2 : ℤ).natAbs, ⟨(y : ℂ), ⟨a, b, hab⟩, ?_, ?_⟩, ?_⟩
    · intro h0
      exact hy0 (Subtype.ext h0)
    · rw [hN, hcast]
    · rw [relNorm_eq_N, hN, ← hcast]
      exact Complex.ofReal_natCast _
  · rintro ⟨n, ⟨z, hz, hz0, hNz⟩, hν⟩
    obtain ⟨hQ, hint, -⟩ := latticeDisc_gauss_subset_intBox ‖z‖ ⟨hz, le_rfl⟩
    refine ⟨⟨z, hK ▸ hQ⟩, (mem_one_iff_isIntegral K _).2 hint, ?_, ?_⟩
    · intro h0
      exact hz0 (congrArg (fun y : K.K => (y : ℂ)) h0)
    · apply Subtype.ext
      rw [relNorm_eq_N, hν]
      show ((PartII.N z : ℝ) : ℂ) = n
      rw [hNz]
      simp

/-- **Sanity check, the fibres.** For `K = ℚ(i)`, `𝔞 = 𝒪_K`: `Φ_ν` is the fibre `Φ_n` of
Part II. -/
theorem fibre_Qi (hK : K.K = Qi) (ν : K.F) (n : ℕ) (hν : (ν : ℂ) = (n : ℂ)) :
    (fun z : K.K => (z : ℂ)) '' fibre K 1 ν = PartII.Phi gaussLattice n := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy1, hyν⟩, rfl⟩
    refine ⟨mem_gaussLattice_of_isIntegral (hK ▸ y.2) ((mem_one_iff_isIntegral K y).1 hy1), ?_⟩
    have h := relNorm_eq_N K y
    rw [hyν, hν] at h
    exact_mod_cast h.symm
  · rintro ⟨hz, hNz⟩
    obtain ⟨hQ, hint, -⟩ := latticeDisc_gauss_subset_intBox ‖z‖ ⟨hz, le_rfl⟩
    refine ⟨⟨z, hK ▸ hQ⟩, ⟨(mem_one_iff_isIntegral K _).2 hint, ?_⟩, rfl⟩
    apply Subtype.ext
    rw [relNorm_eq_N, hν]
    show ((PartII.N z : ℝ) : ℂ) = n
    rw [hNz]
    simp

/-- **Sanity check, `F`.** For `K = ℚ(i)`: `F = K ∩ ℝ = ℚ`. -/
theorem F_eq_bot_Qi (hK : K.K = Qi) : K.F = ⊥ := by
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨p, q, rfl⟩ := exists_rat_of_mem_Qi (hK ▸ hz)
    have him := Complex.conj_eq_iff_im.1 hc
    have hq : (q : ℝ) = 0 := by simpa using him
    have hq' : (q : ℂ) = 0 := by exact_mod_cast hq
    rw [IntermediateField.mem_bot]
    exact ⟨p, by simp [hq']⟩
  · intro hz
    rw [IntermediateField.mem_bot] at hz
    obtain ⟨p, rfl⟩ := hz
    exact ⟨K.K.algebraMap_mem p, by simp⟩

theorem finrank_F_Qi (hK : K.K = Qi) : Module.finrank ℚ K.F = 1 := by
  rw [F_eq_bot_Qi K hK]
  exact IntermediateField.finrank_bot

/-- `ℚ(i)` has no real place. -/
theorem no_real_place_Qi (hK : K.K = Qi) (w : InfinitePlace K.K) : ¬ w.IsReal := by
  intro hw
  have h1 := ComplexEmbedding.isReal_iff.1 (isReal_iff.1 hw)
  let j : K.K := ⟨I, hK ▸ I_mem⟩
  have hj2 : j ^ 2 = -1 := Subtype.ext (by simp [j])
  have h2 : (w.embedding j) ^ 2 = -1 := by rw [← map_pow, hj2]; simp
  have h3 : (starRingEnd ℂ) (w.embedding j) = w.embedding j := by
    have := congrArg (fun φ : K.K →+* ℂ => φ j) h1
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  have him := Complex.conj_eq_iff_im.1 h3
  have h4 := congrArg Complex.re h2
  simp [sq, him] at h4
  nlinarith [mul_self_nonneg (w.embedding j).re]

/-- **Sanity check, the signature.** For `K = ℚ(i)` the signature counted from the places of
`F` (this file's `numE`, `numL`, `numS`) is `(1, 0, 0)`, it agrees with `sigE`, `sigL`, `sigS` of
`Statements.lean`, and `r₁(K) = 2l`, `r₂(K) = e + 2s`: `SignatureAgrees` holds. -/
theorem signatureAgrees_Qi (hK : K.K = Qi) : SignatureAgrees K := by
  classical
  have hr1K : nrRealPlaces K.K = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun w => no_real_place_Qi K hK w.1 w.2⟩
  have hdeg : Module.finrank ℚ K.K = 2 := by rw [hK]; exact finrank_Qi
  have hr2K : nrComplexPlaces K.K = 1 := by
    have := card_add_two_mul_card_eq_rank K.K
    omega
  have hF := finrank_F_Qi K hK
  have hr1F : nrRealPlaces K.F = 1 := nrRealPlaces_eq_one_of_finrank_eq_one hF
  have hr2F : nrComplexPlaces K.F = 0 := nrComplexPlaces_eq_zero_of_finrank_eq_one hF
  have hL : sigL K = 0 := by unfold sigL; rw [hr1K]
  have hS : sigS K = 0 := hr2F
  have hE : sigE K = 1 := by unfold sigE; rw [hr1F, hL]
  have hnoL : ∀ ρ, ¬ IsLorentzian K ρ := fun ρ ⟨σ, hσ, _⟩ => no_real_place_Qi K hK σ hσ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]
    unfold numE
    have e : {ρ : InfinitePlace K.F // IsEuclidean K ρ} ≃ {ρ : InfinitePlace K.F // ρ.IsReal} :=
      Equiv.subtypeEquivRight fun ρ => ⟨fun h => h.1, fun h => ⟨h, hnoL ρ⟩⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    convert hr1F
  · rw [hL]
    unfold numL
    haveI : IsEmpty {ρ : InfinitePlace K.F // IsLorentzian K ρ} := ⟨fun ρ => hnoL ρ.1 ρ.2⟩
    exact Nat.card_of_isEmpty
  · rw [hS]
    unfold numS
    rw [Nat.card_eq_fintype_card]
    convert hr2F
  · rw [hr1K, hL]
  · rw [hr2K, hE, hS]

end

end PartIV
end ArithmeticRigidity

import Mathlib
import ArithmeticRigidity.PartIII.EulerE
import ArithmeticRigidity.PartIII.Quadratic

/-!
# The gap for imaginary quadratic fields (`g = 1`)

`imagQuadraticRamification`: the hypothesis `ImagQuadraticRamification` of `GapCM.lean` follows
from `DedekindRamified` (and the convergence of `E`, `EulerE.lean`). The steps:

* `torsionOrder_eq_two_of_quadratic` : a quadratic `CField` other than `ℚ(i)`, `ℚ(ω)` has `w = 2`;
* `seven_le_absDiscrK`               : and `|d_K| ≥ 7` (its discriminant is a negative fundamental
                                       discriminant, and `ℚ(√-3)`, `ℚ(√-4)` are the two fields);
* then `2^{-r} √|d_K| E ≥ 1.5` by cases on the number `r` of ramified primes
  (the paper: `T' ≥ 2 ∏ t'(p)`, `∏ t'(p) ≥ 1.5434`).
-/

open NumberField NumberField.Units NumberField.InfinitePlace IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

/-! ## Fields of degree one and two -/

theorem discr_eq_one_of_finrank_eq_one (M : Type*) [Field M] [NumberField M]
    (h : Module.finrank ℚ M = 1) : discr M = 1 := by
  have hbt := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let e : M ≃ₐ[ℚ] ℚ :=
    (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ hbt.symm)).trans
      (Algebra.botEquiv ℚ M)
  rw [discr_eq_discr_of_algEquiv M e, Rat.numberField_discr]

theorem absDiscrF_eq_one (K : CField) (h : degF K = 1) : absDiscrF K = 1 := by
  unfold absDiscrF
  rw [discr_eq_one_of_finrank_eq_one K.F h]
  simp

theorem eq_Qi_of_I_mem (K : CField) (hdeg : Module.finrank ℚ K.K = 2) (h : Complex.I ∈ K.K) :
    K.K = Qi := by
  have := K.finite
  have hle : Qi ≤ K.K := IntermediateField.adjoin_le_iff.2 (by simpa using h)
  exact (IntermediateField.eq_of_le_of_finrank_eq hle (by rw [finrank_Qi, hdeg])).symm

theorem eq_Qω_of_ω_mem (K : CField) (hdeg : Module.finrank ℚ K.K = 2) (h : ω ∈ K.K) :
    K.K = Qω := by
  have := K.finite
  have hle : Qω ≤ K.K := IntermediateField.adjoin_le_iff.2 (by simpa using h)
  exact (IntermediateField.eq_of_le_of_finrank_eq hle (by rw [finrank_Qω, hdeg])).symm

/-- A number field contains a primitive `w`-th root of unity, `w` its number of roots of unity. -/
theorem exists_isPrimitiveRoot_torsionOrder (L : Type*) [Field L] [NumberField L] :
    ∃ μ : L, IsPrimitiveRoot μ (torsionOrder L) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion L, orderOf μ = torsionOrder L :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  exact ⟨_, hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) L)⟩

/-- A quadratic field in `ℂ` other than `ℚ(i)` and `ℚ(ω)` has only the roots of unity `±1`. -/
theorem torsionOrder_eq_two_of_quadratic (K : CField) (hdeg : Module.finrank ℚ K.K = 2)
    (h1 : K.K ≠ Qω) (h2 : K.K ≠ Qi) : torsionOrder K.K = 2 := by
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_torsionOrder K.K
  have hφ := totient_torsionOrder_le K.K
  rw [hdeg] at hφ
  have heven := even_torsionOrder K.K
  have hw0 := torsionOrder_ne_zero K.K
  have hz : IsPrimitiveRoot ((μ : K.K) : ℂ) (torsionOrder K.K) :=
    hμ.map_of_injective (f := K.K.val) Subtype.val_injective
  generalize torsionOrder K.K = w at *
  have hw8 : w ≤ 8 := by
    have := le_two_mul_totient_sq w hw0
    nlinarith
  set z : ℂ := ((μ : K.K) : ℂ) with hzdef
  have hzmem : z ∈ K.K := μ.2
  obtain ⟨k, hk⟩ := heven
  have hcases : w = 2 ∨ w = 4 ∨ w = 6 := by
    have h8 : w ≠ 8 := by
      rintro rfl
      revert hφ
      decide
    omega
  rcases hcases with rfl | rfl | rfl
  · rfl
  · exfalso
    apply h2
    apply eq_Qi_of_I_mem K hdeg
    have h4 : z ^ 4 = 1 := hz.pow_eq_one
    have h2' : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h3 : z ^ 2 = -1 := by
      have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linear_combination h) h2'
      · linear_combination h
    have h5 : (z - Complex.I) * (z + Complex.I) = 0 := by
      linear_combination h3 - Complex.I_sq
    rcases mul_eq_zero.1 h5 with h | h
    · have : Complex.I = z := by linear_combination -h
      rw [this]; exact hzmem
    · have : Complex.I = -z := by linear_combination h
      rw [this]; exact neg_mem hzmem
  · exfalso
    apply h1
    apply eq_Qω_of_ω_mem K hdeg
    have h6 : z ^ 6 = 1 := hz.pow_eq_one
    have h2' : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h3' : z ^ 3 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h3 : z ^ 3 = -1 := by
      have : (z ^ 3 - 1) * (z ^ 3 + 1) = 0 := by linear_combination h6
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linear_combination h) h3'
      · linear_combination h
    have hq : z ^ 2 - z + 1 = 0 := by
      have : (z + 1) * (z ^ 2 - z + 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.1 this with h | h
      · exfalso
        apply h2'
        have : z = -1 := by linear_combination h
        rw [this]; norm_num
      · exact h
    have h5 : (z - 1 - ω) * (z + ω) = 0 := by
      linear_combination hq - ω_sq
    rcases mul_eq_zero.1 h5 with h | h
    · have : ω = z - 1 := by linear_combination -h
      rw [this]; exact sub_mem hzmem (one_mem _)
    · have : ω = -z := by linear_combination h
      rw [this]; exact neg_mem hzmem

/-- An imaginary quadratic field other than `ℚ(i)`, `ℚ(√-3)` has `|d_K| ≥ 7`. -/
theorem seven_le_absDiscrK (K : CField) (hK : IsCM K) (hdeg : degF K = 1) (h1 : K.K ≠ Qω)
    (h2 : K.K ≠ Qi) : 7 ≤ absDiscrK K := by
  have hdegK : Module.finrank ℚ K.K = 2 := by rw [finrank_K_eq]; unfold degF at hdeg; omega
  haveI : Algebra.IsQuadraticExtension ℚ K.K :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := hdegK }
  have hfund := QuadraticField.isFundamentalDiscr_discr K.K
  have hsign := sign_discr K.K
  rw [nrComplexPlaces_K K hK, hdeg, pow_one] at hsign
  have hneg : discr K.K < 0 := Int.sign_eq_neg_one_iff_neg.1 hsign
  obtain ⟨x, hx⟩ := QuadraticField.exists_sq_eq_discr K.K
  have hxc : ((x : K.K) : ℂ) ^ 2 = ((discr K.K : ℤ) : ℂ) := by
    have := congrArg (fun t : K.K => (t : ℂ)) hx
    simpa using this
  have hmod := hfund.1
  have hle : discr K.K ≤ -7 := by
    by_contra hcon
    have hd : discr K.K = -3 ∨ discr K.K = -4 := by omega
    rcases hd with hd | hd
    · apply h1
      apply eq_Qω_of_ω_mem K hdegK
      rw [hd] at hxc
      have h5 : ((x : ℂ) - (2 * ω + 1)) * ((x : ℂ) + (2 * ω + 1)) = 0 := by
        push_cast at hxc
        linear_combination hxc - 4 * ω_sq
      have h2mem : (2 : ℂ) ∈ K.K := by exact_mod_cast K.K.algebraMap_mem 2
      rcases mul_eq_zero.1 h5 with h | h
      · have : ω = ((x : ℂ) - 1) / 2 := by linear_combination -h / 2
        rw [this]; exact div_mem (sub_mem x.2 (one_mem _)) h2mem
      · have : ω = (-(x : ℂ) - 1) / 2 := by linear_combination h / 2
        rw [this]; exact div_mem (sub_mem (neg_mem x.2) (one_mem _)) h2mem
    · apply h2
      apply eq_Qi_of_I_mem K hdegK
      rw [hd] at hxc
      have h5 : ((x : ℂ) - 2 * Complex.I) * ((x : ℂ) + 2 * Complex.I) = 0 := by
        push_cast at hxc
        linear_combination hxc - 4 * Complex.I_sq
      have h2mem : (2 : ℂ) ∈ K.K := by exact_mod_cast K.K.algebraMap_mem 2
      rcases mul_eq_zero.1 h5 with h | h
      · have : Complex.I = (x : ℂ) / 2 := by linear_combination -h / 2
        rw [this]; exact div_mem x.2 h2mem
      · have : Complex.I = -(x : ℂ) / 2 := by linear_combination h / 2
        rw [this]; exact div_mem (neg_mem x.2) h2mem
  unfold absDiscrK
  have : (discr K.K : ℝ) ≤ -7 := by exact_mod_cast hle
  rw [abs_of_neg (by linarith)]
  linarith

/-! ## The ramified primes of an imaginary quadratic field -/

theorem five_halves_le_sqrt_mul (N : ℝ) (hN : 2 ≤ N) : 2.5 ≤ Real.sqrt N * (1 - N⁻¹)⁻¹ := by
  have hN0 : 0 < N := by linarith
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg N
  have hs2 : s ^ 2 = N := Real.sq_sqrt hN0.le
  have h1 : (1 - N⁻¹)⁻¹ = N / (N - 1) := by
    field_simp
  rw [h1, ← mul_div_assoc, le_div_iff₀ (by linarith), ← hs2]
  nlinarith [mul_nonneg (sq_nonneg (s - 5 / 3)) (by linarith : (0 : ℝ) ≤ s + 5 / 6)]

/-- One ramified prime of norm `N ≤ d`, `d ≥ 7`: `√d · N/(N-1) ≥ 3`. -/
theorem one_prime_bound (N d : ℝ) (hN : 2 ≤ N) (hd : 7 ≤ d) (hNd : N ≤ d) :
    3 ≤ Real.sqrt d * (1 - N⁻¹)⁻¹ := by
  have hN0 : 0 < N := by linarith
  set s := Real.sqrt d with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg d
  have hs2 : s ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs264 : 2.64 ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h1 : (1 - N⁻¹)⁻¹ = N / (N - 1) := by
    field_simp
  rw [h1, ← mul_div_assoc, le_div_iff₀ (by linarith)]
  -- goal: 3 (N - 1) ≤ s N, i.e. N (3 - s) ≤ 3
  rcases le_or_gt 3 s with h3 | h3
  · nlinarith
  · have hN9 : N ≤ s ^ 2 := by rw [hs2]; exact hNd
    rcases le_or_gt s 2.8 with h28 | h28
    · have : N * (3 - s) ≤ 7.84 * 0.36 := by
        have hA : N ≤ 7.84 := by nlinarith
        have hB : 3 - s ≤ 0.36 := by linarith
        exact mul_le_mul hA hB (by linarith) (by norm_num)
      nlinarith
    · have : N * (3 - s) ≤ 9 * 0.2 := by
        have hA : N ≤ 9 := by nlinarith
        have hB : 3 - s ≤ 0.2 := by linarith
        exact mul_le_mul hA hB (by linarith) (by norm_num)
      nlinarith

/-- **The case `g = 1`**: the hypothesis `ImagQuadraticRamification` of `GapCM.lean`, from
Dedekind's discriminant theorem. For an imaginary quadratic field other than `ℚ(i)`, `ℚ(√-3)`:
`w = 2`, `|d_K| ≥ 7`, and `2^{-r} √|d_K| E ≥ 1.5` by cases on `r`:
`r = 0`: `√7`; `r = 1`: `√|d_K| N/(2(N-1)) ≥ 1.5` for `N ≤ |d_K|`; `r ≥ 2`: `1.25^r`. -/
theorem imagQuadraticRamification (hD : DedekindRamified) : ImagQuadraticRamification := by
  classical
  intro K hK hdeg h1 h2
  have hdegK : Module.finrank ℚ K.K = 2 := by rw [finrank_K_eq]; unfold degF at hdeg; omega
  have hw := torsionOrder_eq_two_of_quadratic K hdegK h1 h2
  have hdF := absDiscrF_eq_one K hdeg
  have hd7 := seven_le_absDiscrK K hK hdeg h1 h2
  have hE1 := one_le_eulerE K
  have hs264 : 2.64 ≤ Real.sqrt (absDiscrK K) :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [hw, hdF, div_one]
  push_cast
  rcases Nat.lt_or_ge (numRam K) 2 with hr | hr
  · have hfin := ramSet_finite K
    have hD' := hD K
    have hE' := eulerERamified K
    rw [finprod_mem_eq_finite_toFinset_prod _ hfin] at hD' hE'
    have hcard : numRam K = hfin.toFinset.card := by
      rw [numRam_eq, Set.ncard_eq_toFinset_card _ hfin]
    rw [hdF, one_pow, div_one] at hD'
    interval_cases hr' : numRam K
    · -- r = 0
      nlinarith
    · -- r = 1
      obtain ⟨𝔓, h𝔓⟩ := Finset.card_eq_one.1 hcard.symm
      rw [h𝔓, Finset.prod_singleton] at hD' hE'
      have hN : (2 : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℕ) := by
        exact_mod_cast two_le_absNorm K 𝔓
      have h3 := one_prime_bound _ _ hN hd7 hD'
      have hs0 : 0 ≤ Real.sqrt (absDiscrK K) := Real.sqrt_nonneg _
      have : Real.sqrt (absDiscrK K) * (1 - ((Ideal.absNorm 𝔓.asIdeal : ℕ) : ℝ)⁻¹)⁻¹ ≤
          Real.sqrt (absDiscrK K) * eulerE K := mul_le_mul_of_nonneg_left hE' hs0
      linarith
  · have h := ramifiedFactorBound_gen hD eulerERamified K 2.5 (by norm_num)
      five_halves_le_sqrt_mul
    rw [hdF, div_one] at h
    have h125 : (1.5 : ℝ) ≤ 1.25 ^ numRam K :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.25) hr)
    have hsplit : (2.5 : ℝ) ^ numRam K = 2 ^ numRam K * 1.25 ^ numRam K := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ numRam K := by positivity
    nlinarith

/-- `CMGap` from the literature statements and the three real quadratic fields: the convergence
of `E` and the case `g = 1` are proved. -/
theorem cmGap_of' (hG : GenusBound) (hD : DedekindRamified) (hXi : XiResidueBound)
    (hZ : ZetaTwoBound) (hCyc : QuarticCyclotomicResidue) : CMGap :=
  cmGap_of hG hD eulerERamified hXi hZ (imagQuadraticRamification hD) hCyc

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms imagQuadraticRamification
#print axioms cmGap_of'
end AxiomCheck

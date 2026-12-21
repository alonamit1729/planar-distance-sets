/-
# Part IV, Proposition `nc:prop:F`, Step 1 (density of `κ`): the archimedean part

Paper: `hexagon/part4.tex`, lines 2572-2582 ("`u ↦ τu/u` maps `K_ℝ^×` onto `K¹_ℝ`, continuously";
(WA) for `K`).

## Proved (axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`exists_qR_eq`** (Hilbert 90 at infinity): every `γ ∈ K¹_ℝ` (`HaarOne.G1 K`) is `τy/y`
  (`Hecke.qR y`) for an invertible `y ∈ K_ℝ`. Not place by place as in the paper but by the
  uniform formula `y = c + γ⁻¹ τc`, `c = 1 + nδ` with `τδ = -δ` and `n ∈ ℕ` outside a finite set.
* `isOpen_qR_preimage`: `{y ∈ K_ℝ^× : τy/y ∈ V}` is open for `V` open (`Hecke.continuous_qR`).
* `qR_mixedEmbedding`: `τx/x` in `K_ℝ` is `κ_∞(τx/x)` for `x ∈ K^×`.
* `exists_int_near` (`𝒪_K` is cocompact in `K_ℝ`), **`exists_approx_cong`**: for `u ∈ K_ℝ`,
  `y₀ ∈ 𝒪_K`, `L ≥ 1`, `ε > 0` there are `m ≥ 1` and `y ∈ y₀ + L𝒪_K` with `|y/m - u| < ε`.
  This replaces (WA): `τ(y/m)/(y/m) = τy/y`, so the denominator `m` costs nothing and need not
  be prime to `M`.

No hypotheses. No issue found in the paper.
-/
import ArithmeticRigidity.PartIV.HeckeInf
import ArithmeticRigidity.PartIV.PFXKappa

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace KDG

open PartIII FibM HaarOne PFW Hecke

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## Hilbert 90 at infinity -/

variable {K} in
theorem norm_ne_zero_of_evalAt {y : mixedSpace K.K} (h : ∀ φ : K.K →+* ℂ, evalAt K.K y φ ≠ 0) :
    mixedEmbedding.norm y ≠ 0 := by
  rw [mixedEmbedding.norm_ne_zero_iff]
  intro w
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    have := h w.embedding
    rw [evalAt_embedding_real K.K y hw] at this
    exact norm_ne_zero_iff.2 (by exact_mod_cast this)
  · rw [normAtPlace_apply_of_isComplex hw]
    have := h w.embedding
    rw [evalAt_embedding_complex K.K y hw] at this
    exact norm_ne_zero_iff.2 this

theorem evalAt_tauEmb_G1 (γ : G1 K) (φ : K.K →+* ℂ) :
    evalAt K.K γ.1 (tauEmb K φ) = (evalAt K.K γ.1 φ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (ppE_K1R γ.2 φ)

/-- **Hilbert 90 at infinity**: every `γ ∈ K¹_ℝ` is `τy/y` with `y ∈ K_ℝ^×`
(`y = c + γ⁻¹ τc`, `c = 1 + nδ`, `τδ = -δ`, `n` a natural number outside a finite set). -/
theorem exists_qR_eq (γ : G1 K) :
    ∃ (y : mixedSpace K.K) (h : mixedEmbedding.norm y ≠ 0), qR y h = γ := by
  obtain ⟨δ, hδ, hτ⟩ := PF.exists_tau_eq_neg K
  set g : (K.K →+* ℂ) → ℂ := fun φ => evalAt K.K γ.1 φ with hg
  have hg0 : ∀ φ, g φ ≠ 0 := fun φ => evalAt_ne_zero_of_K1R γ.2 φ
  have hgτ : ∀ φ, g (tauEmb K φ) = (g φ)⁻¹ := evalAt_tauEmb_G1 K γ
  let bad : (K.K →+* ℂ) → Set ℕ := fun φ =>
    {n | (1 + (n : ℂ) * φ δ) + (g φ)⁻¹ * (1 - (n : ℂ) * φ δ) = 0}
  have hsub : ∀ φ, (bad φ).Subsingleton := by
    intro φ n hn m hm
    have hφδ : φ δ ≠ 0 := (map_ne_zero φ).2 hδ
    by_contra hne
    simp only [bad, Set.mem_ofPred_eq] at hn hm
    have h1 : ((n : ℂ) - m) * (φ δ * (1 - (g φ)⁻¹)) = 0 := by linear_combination hn - hm
    have hnm : (n : ℂ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    have h2 : (g φ)⁻¹ = 1 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hnm
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hφδ
        · linear_combination -h
    rw [h2] at hn
    have : (2 : ℂ) = 0 := by linear_combination hn
    norm_num at this
  have hfin : (⋃ φ, bad φ).Finite := Set.finite_iUnion fun φ => (hsub φ).finite
  obtain ⟨n, hn⟩ := hfin.exists_notMem
  set z : K.K := 1 + (n : K.K) * δ with hz
  set y : mixedSpace K.K := mixedEmbedding K.K z + γ.1⁻¹ * mixedEmbedding K.K (tau K z) with hy
  have hye : ∀ φ : K.K →+* ℂ,
      evalAt K.K y φ = (1 + (n : ℂ) * φ δ) + (g φ)⁻¹ * (1 - (n : ℂ) * φ δ) := by
    intro φ
    rw [hy, evalAt_add, evalAt_mul, evalAt_inv, evalAt_mixedEmbedding, evalAt_mixedEmbedding, hz]
    simp only [map_add, map_mul, map_one, map_natCast, hτ, map_neg]
    ring
  have hy0 : ∀ φ : K.K →+* ℂ, evalAt K.K y φ ≠ 0 := by
    intro φ h0
    rw [hye] at h0
    exact hn (Set.mem_iUnion.2 ⟨φ, h0⟩)
  refine ⟨y, norm_ne_zero_of_evalAt hy0, Subtype.ext (ext_evalAt K.K fun φ => ?_)⟩
  show evalAt K.K (conjR K y * y⁻¹) φ = g φ
  have h0 := hy0 φ
  rw [hye] at h0
  rw [evalAt_mul, evalAt_conjR, evalAt_inv, hye, hye, hgτ, tauEmb_apply, hτ, map_neg, inv_inv]
  have hgφ := hg0 φ
  have hA : (1 + (n : ℂ) * -φ δ) + g φ * (1 - (n : ℂ) * -φ δ)
      = g φ * ((1 + (n : ℂ) * φ δ) + (g φ)⁻¹ * (1 - (n : ℂ) * φ δ)) := by
    field_simp
    ring
  rw [hA, mul_assoc, mul_inv_cancel₀ h0, mul_one]

/-- `qR` at a point of `K` is `κ_∞(τx/x)`. -/
theorem qR_mixedEmbedding {x : K.K} (hx : x ≠ 0)
    (h : mixedEmbedding.norm (mixedEmbedding K.K x) ≠ 0) :
    qR (mixedEmbedding K.K x) h = kapInf K (tau K x / x) := by
  have hs1 : relNorm K (tau K x / x) = 1 := (PF.hilbert90 K _).2 ⟨x, hx, rfl⟩
  apply Subtype.ext
  rw [kapInf_coe hs1]
  show conjR K (mixedEmbedding K.K x) * (mixedEmbedding K.K x)⁻¹ = _
  rw [conjR_mixedEmbedding, ← mixedEmbedding_inv, ← map_mul, div_eq_mul_inv]

/-- The set of invertible `y ∈ K_ℝ` with `τy/y ∈ V` is open. -/
theorem isOpen_qR_preimage {V : Set (G1 K)} (hV : IsOpen V) :
    IsOpen {y : mixedSpace K.K | ∃ h : mixedEmbedding.norm y ≠ 0, qR y h ∈ V} := by
  have hS : IsOpen {y : mixedSpace K.K | mixedEmbedding.norm y ≠ 0} :=
    isOpen_ne_fun (mixedEmbedding.continuous_norm K.K) continuous_const
  have h1 := hS.isOpenMap_subtypeVal _ (hV.preimage (continuous_qR (K := K)))
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨⟨y, h⟩, hy, rfl⟩
  · rintro ⟨⟨y', h⟩, hy, rfl⟩
    exact ⟨h, hy⟩

/-! ## Approximation in `K_ℝ` by elements of `𝒪_K/m` in a congruence class -/

theorem exists_int_near : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : mixedSpace K.K,
    ∃ z : 𝓞 K.K, ‖mixedEmbedding K.K (z : K.K) - t‖ ≤ D := by
  refine ⟨∑ i, ‖latticeBasis K.K i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
  have hmem := (mem_span_latticeBasis (K := K.K)).1 (ZSpan.floor (latticeBasis K.K) t).2
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, ?_⟩
  have hz' : mixedEmbedding K.K (z : K.K) = (ZSpan.floor (latticeBasis K.K) t : mixedSpace K.K) := hz
  rw [hz', ← norm_neg, neg_sub]
  exact ZSpan.norm_fract_le (latticeBasis K.K) t

theorem mixedEmbedding_natCast_mul (n : ℕ) (a : K.K) :
    mixedEmbedding K.K ((n : K.K) * a) = (n : ℝ) • mixedEmbedding K.K a := by
  rw [map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

theorem mixedEmbedding_div_natCast (a : K.K) {m : ℕ} (hm : 0 < m) :
    mixedEmbedding K.K (a / (m : K.K)) = (m : ℝ)⁻¹ • mixedEmbedding K.K a := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [eq_inv_smul_iff₀ hm', ← mixedEmbedding_natCast_mul]
  congr 1
  have : (m : K.K) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- **Simultaneous approximation**: for `u ∈ K_ℝ`, `y₀ ∈ 𝒪_K`, `L ≥ 1` and `ε > 0` there are
`m ≥ 1` and `y ∈ y₀ + L𝒪_K` with `|y/m - u| < ε`. -/
theorem exists_approx_cong (u : mixedSpace K.K) (y₀ : 𝓞 K.K) {L : ℕ} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (z : 𝓞 K.K), 0 < m ∧
      ‖mixedEmbedding K.K (((y₀ + (L : 𝓞 K.K) * z : 𝓞 K.K) : K.K) / (m : K.K)) - u‖ < ε := by
  obtain ⟨D, hD, hDz⟩ := exists_int_near K
  obtain ⟨m, hm⟩ := exists_nat_gt ((L : ℝ) * D / ε)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hmN : 0 < m := by exact_mod_cast hm0
  set t : mixedSpace K.K := (L : ℝ)⁻¹ • ((m : ℝ) • u - mixedEmbedding K.K (y₀ : K.K)) with ht
  obtain ⟨z, hz⟩ := hDz t
  refine ⟨m, z, hmN, ?_⟩
  have e1 : mixedEmbedding K.K (((y₀ + (L : 𝓞 K.K) * z : 𝓞 K.K) : K.K) / (m : K.K)) - u
      = ((L : ℝ) / m) • (mixedEmbedding K.K (z : K.K) - t) := by
    rw [mixedEmbedding_div_natCast K _ hmN]
    push_cast
    rw [map_add, mixedEmbedding_natCast_mul, ht]
    match_scalars <;> field_simp
  rw [e1, _root_.norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (L : ℝ) / m * ‖mixedEmbedding K.K (z : K.K) - t‖ ≤ (L : ℝ) / m * D :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ < ε := by
        rw [div_lt_iff₀ hε] at hm
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm0]
        linarith

end
end KDG
end PartIV
end ArithmeticRigidity

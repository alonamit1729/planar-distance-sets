/-
# Part IV, Section `nc:sec:EQ`: the lattice point count of Step 3 (`EQO.LatticeCount`)

Field `lattice` of `EQO.Chain K 𝔞` (`EQOChain.lean`); paper: `hexagon/part4.tex`, Step 3 of the
proof of Proposition `nc:prop:onecell` ("`𝒟` is bounded with null boundary, so
`#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)`").

## Result (no hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `EQL.latticeCount : EQO.LatticeCount K 𝔞` (every `𝔞`, also `𝔞 = 0`).

## Files of the package `EQLat*`

* `EQLatDilate.lean`: `tendsto_real_of_nat`, the passage from integer to real dilations for bounded
  measurable sets with null frontier (general normed space; thickenings with null frontier).
* `EQLatNorm.lean`: `absNorm_n0 : N_{F/ℚ}(𝔫₀) = N_{K/ℚ}(𝔞)` (was open: ISSUE 3 of
  `SettingAdelic.lean`).
* `EQLatCell.lean`: cells are bounded and measurable with null frontier (`isCell_bounded`,
  `isCell_measurable`, `isCell_frontier`), polar rectangles included.
* `EQLatCount.lean` (this file): `idealLattice_count` (any number field `F`, any nonzero fractional
  ideal `I`, any bounded measurable `s ⊆ F_ℝ` with null frontier:
  `#{l ∈ I : l/x ∈ s}/x^{[F:ℚ]} → vol(s)/covol(I)` as `x → ∞` over the reals; from Mathlib's
  `ZLattice.covolume.tendsto_card_div_pow'` for integer dilations);
  `covolume_n0 : covol(𝔫₀) = covolN K 𝔞` (so the formula `2^{-s} √|d_F| N𝔞` of `SettingAdelic.lean`
  is the covolume, Mathlib's `covolume_idealLattice`); `latticeCount`.

## ISSUES

None in the paper. Lean: `covolN K 0 = 0`, and `LatticeCount K 0` holds with limit `0` (division by
zero), as in `EQOStep3.lean`.
-/
import ArithmeticRigidity.PartIV.EQLatDilate
import ArithmeticRigidity.PartIV.EQLatNorm
import ArithmeticRigidity.PartIV.EQLatCell
import ArithmeticRigidity.PartIV.EQOStep3

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.euclidean Bornology
open scoped Classical Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

open PartIII

noncomputable section

section General

variable (F : Type*) [Field F] [NumberField F] (I : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ)

theorem lattice_finite (R : ℝ) :
    {l : mixedSpace F | l ∈ (idealLattice F I : Set (mixedSpace F)) ∧ ‖l‖ ≤ R}.Finite := by
  have : DiscreteTopology (idealLattice F I) := inferInstance
  have h : (Metric.closedBall (0 : mixedSpace F) R ∩
      (idealLattice F I : Set (mixedSpace F))).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall ?_
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  refine h.subset fun l hl => ⟨?_, hl.1⟩
  rw [mem_closedBall_zero_iff]; exact hl.2

/-- The count for integer dilations, in the mixed space (Mathlib's
`ZLattice.covolume.tendsto_card_div_pow'`, transported from the Euclidean mixed space). -/
theorem idealLattice_count_nat {s : Set (mixedSpace F)} (hs₁ : IsBounded s)
    (hs₂ : MeasurableSet s) (hs₃ : volume (frontier s) = 0) :
    Tendsto (fun n : ℕ => ((pts (idealLattice F I : Set (mixedSpace F)) n s).ncard : ℝ) /
      (n : ℝ) ^ Module.finrank ℚ F) atTop
      (𝓝 (volume.real s * (ZLattice.covolume (idealLattice F I))⁻¹)) := by
  have h := ZLattice.covolume.tendsto_card_div_pow'
    (ZLattice.comap ℝ (idealLattice F I) (toMixed F).toLinearMap) (s := toMixed F ⁻¹' s)
    ((toMixed F).antilipschitzWith.isBounded_preimage hs₁)
    ((toMixed F).continuous.measurable hs₂) (by
      rw [← (toMixed F).coe_toHomeomorph, ← Homeomorph.preimage_frontier,
        (toMixed F).coe_toHomeomorph, (volumePreserving_toMixed F).measure_preimage
        measurableSet_frontier.nullMeasurableSet, hs₃])
  rw [euclidean.finrank, measureReal_def, (volumePreserving_toMixed F).measure_preimage
    hs₂.nullMeasurableSet, ZLattice.covolume_comap _ _ _ (volumePreserving_toMixed F),
    div_eq_mul_inv] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 2
  rw [Nat.card_coe_set_eq]
  have himg : (toMixed F ⁻¹' s ∩ (n : ℝ)⁻¹ • (ZLattice.comap ℝ (idealLattice F I)
      (toMixed F).toLinearMap : Set (euclidean.mixedSpace F))) =
      (fun l => (toMixed F).symm ((n : ℝ)⁻¹ • l)) ''
        (pts (idealLattice F I : Set (mixedSpace F)) n s) := by
    ext y
    rw [Set.mem_inter_iff, Set.mem_inv_smul_set_iff₀ hn', ZLattice.coe_comap]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨toMixed F ((n : ℝ) • y), ⟨h2, ?_⟩, ?_⟩
      · rw [map_smul, inv_smul_smul₀ hn']; exact h1
      · simp only [map_smul, inv_smul_smul₀ hn', ContinuousLinearEquiv.symm_apply_apply]
    · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
      refine ⟨by simpa using hl2, ?_⟩
      simp only [Set.mem_preimage, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
        map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ hn']
      exact hl1
  rw [himg, Set.ncard_image_of_injective]
  intro a b hab
  have := (toMixed F).symm.injective hab
  exact smul_right_injective _ (inv_ne_zero hn') this

/-- **Lattice points of a fractional ideal in real dilates of a Jordan measurable set.** -/
theorem idealLattice_count {s : Set (mixedSpace F)} (hs₁ : IsBounded s)
    (hs₂ : MeasurableSet s) (hs₃ : volume (frontier s) = 0) :
    Tendsto (fun x : ℝ => ((pts (idealLattice F I : Set (mixedSpace F)) x s).ncard : ℝ) /
      x ^ Module.finrank ℚ F) atTop
      (𝓝 (volume.real s * (ZLattice.covolume (idealLattice F I))⁻¹)) :=
  tendsto_real_of_nat volume (inv_nonneg.2 (ZLattice.covolume_pos _ _).le) (lattice_finite F I)
    (fun _ h1 h2 h3 => idealLattice_count_nat F I h1 h2 h3) hs₁ hs₂ hs₃

end General

/-! ## The lattice `𝔫₀` -/

section Project

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- `𝔫₀` as a unit of the monoid of fractional ideals of `F`. -/
def n0U (h𝔞 : 𝔞 ≠ 0) : (FractionalIdeal (nonZeroDivisors (𝓞 K.F)) K.F)ˣ :=
  Units.mk0 (n0 K 𝔞) (EQS.n0_ne_zero K 𝔞 h𝔞)

/-- **`covol(𝔫₀) = 2^{-s} √|d_F| N𝔞`**: the formula `covolN` is the covolume of the image of `𝔫₀`
in `F_ℝ`. -/
theorem covolume_n0 (h𝔞 : 𝔞 ≠ 0) :
    ZLattice.covolume (idealLattice K.F (n0U K 𝔞 h𝔞)) = covolN K 𝔞 := by
  rw [covolume_idealLattice]
  unfold n0U covolN absDiscrF
  rw [Units.val_mk0, absNorm_n0]
  ring

theorem dv_const (c : ℝ) (t : mixedSpace K.F) : EQ.dv K (fun _ => c) t = c⁻¹ • t := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · show t.1 ρ / c = c⁻¹ * t.1 ρ
    rw [div_eq_inv_mul]
  · show t.2 ρ / (c : ℂ) = c⁻¹ • t.2 ρ
    rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]

/-- The elements of `𝔫₀ ∩ λ𝒟` are the lattice points of `𝔫₀` in `λ𝒟`. -/
theorem image_dilSet (h𝔞 : 𝔞 ≠ 0) (x : ℝ) (𝒟 : Set (mixedSpace K.F)) :
    mixedEmbedding K.F '' (EQ.dilSet K 𝔞 Set.univ x 𝒟 Set.univ) =
      pts (idealLattice K.F (n0U K 𝔞 h𝔞) : Set (mixedSpace K.F)) (EQ.lam K x) 𝒟 := by
  ext l
  simp only [Set.mem_image, EQ.dilSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, and_true, pts,
    SetLike.mem_coe, mem_idealLattice, dv_const]
  constructor
  · rintro ⟨ν, ⟨ν', hν', hν⟩, rfl⟩
    exact ⟨⟨ν, by rw [← hν']; exact ν'.2, rfl⟩, hν⟩
  · rintro ⟨⟨ν, hν, rfl⟩, h⟩
    exact ⟨ν, ⟨⟨ν, hν⟩, rfl, h⟩, rfl⟩

theorem lam_pow {x : ℝ} (hx : 0 < x) : EQ.lam K x ^ Module.finrank ℚ K.F = x := by
  have hg : 0 < Module.finrank ℚ K.F := Module.finrank_pos
  have hg' : (Module.finrank ℚ K.F : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  unfold EQ.lam CField.degree
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, finrank_K_eq K]
  push_cast
  have : 2 / (2 * (Module.finrank ℚ K.F : ℝ)) * (Module.finrank ℚ K.F : ℝ) = 1 := by
    field_simp
  rw [this, Real.rpow_one]

theorem tendsto_lam : Tendsto (EQ.lam K) atTop atTop := by
  have hg : 0 < K.degree := by
    unfold CField.degree; exact Module.finrank_pos
  have : (0 : ℝ) < 2 / (K.degree : ℝ) := by positivity
  exact tendsto_rpow_atTop this

/-- **The lattice point count of Step 3** (`EQO.LatticeCount`):
`#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)`, `λ^g = x → ∞`, for every cell `𝒟`. -/
theorem latticeCount : EQO.LatticeCount K 𝔞 := by
  intro 𝒟 h𝒟
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞
    have hc : covolN K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) = 0 := by
      unfold covolN; simp
    rw [hc, div_zero]
    have hle : ∀ x : ℝ, (EQ.dilSet K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
        Set.univ x 𝒟 Set.univ).ncard ≤ 1 := by
      intro x
      have hsub : EQ.dilSet K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
          Set.univ x 𝒟 Set.univ ⊆ {0} := by
        rintro ν ⟨-, ν', hν', -⟩
        rw [Set.mem_singleton_iff, ← hν']
        exact EQS.n0_zero_eq K _ ν'.2
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    refine squeeze_zero' ?_ ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      positivity
    · filter_upwards [eventually_gt_atTop 0] with x hx
      apply div_le_div_of_nonneg_right _ hx.le
      exact_mod_cast hle x
  · have h := (idealLattice_count K.F (n0U K 𝔞 h𝔞) (isCell_bounded h𝒟) (isCell_measurable h𝒟)
      (isCell_frontier h𝒟)).comp (tendsto_lam K)
    rw [covolume_n0, measureReal_def, ← div_eq_mul_inv] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, lam_pow K hx, ← image_dilSet K 𝔞 h𝔞,
      Set.ncard_image_of_injective _ (mixedEmbedding_injective K.F)]

end Project

end

end EQL
end PartIV
end ArithmeticRigidity

/-
# Part IV, Step 2 of Proposition `nc:prop:onecell`: the sandwich for the truncated cell

Paper: `hexagon/part4.tex`, Lemma `nc:lem:G0`(b) and the last lines of the proof of Lemma
`nc:lem:weak` (`|m^ξ_y(f)| ≤ |m^ξ_y(f₁)| + m^1_y(f₂ - f₁)`). See `EQVFinal.lean`.

* `TruncRiemann K 𝔞` (statement; proved in `EQVRiemann.lean` from `EQT.Core`): the
  boundary of a truncated cell `𝒟_ζ = {t ∈ 𝒟 : |N t| ≥ ζ}` carries no mass in the limit: for every
  `ε > 0` there is `δ > 0` such that the number of `ν ∈ 𝔫₀` with `𝔪_ν ∈ S_a` and `ν/λ` in the
  `δ`-neighbourhood of `∂𝒟_ζ` is at most `ε λ^g/√(log λ^g)` for large `λ`, and the number of all
  `ν ∈ 𝔫₀` there is at most `ε λ^g`. (Lemma `nc:lem:G0`(b): the boundary is `𝗆`-null; with Lemma
  `nc:lem:weak`(i), (iii): the limit measures have bounded densities.)
* `exists_bumps`: continuous `β₁ ≤ 1_D ≤ β₂` with `β₂ - β₁` supported in the `δ`-neighbourhood of
  `∂D` (distance functions; a segment from `D` to its complement meets `∂D`);
* `trunc_negl_real`, `trunc_negl`: **Lemma `nc:lem:weak`(ii) for `f = h 1_{𝒟_ζ}`**, `h` continuous
  on `F_ℝ^×` and bounded, in the form
  `∑_{ν ∈ 𝔫₀ ∩ λ𝒟_ζ, 𝔪_ν ∈ S_a} ξ(𝔪_ν) h(ν/λ) = o(λ^g/√(log λ^g))`.

Hypotheses: (L) `EQ.CharactersDense`; (P) `EQO.LemDirichlet`(a); `TruncRiemann` (first half;
proved in `EQVRiemann.lean`).
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQVAvg
import ArithmeticRigidity.PartIV.EQLatCell

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW EQT

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P) The boundary of a truncated cell carries no mass** (Lemma `nc:lem:G0`(b): the set of
discontinuities of `G_{h₀} 1[ζ ≥ ζ₀]` is `𝗆`-null; with Lemma `nc:lem:weak`(i), (iii): the limits
of `m^1_y` and `m^{all}_y` have bounded densities with respect to `𝗆`). For a cell `𝒟`, `ζ > 0`
and `ε > 0` there is `δ > 0` such that, for large `λ` (`x = λ^g`),
`#{ν ∈ 𝔫₀ : 𝔪_ν ∈ S_a, dist(ν/λ, ∂𝒟_ζ) < δ} ≤ ε x/√(log x)` and
`#{ν ∈ 𝔫₀ : dist(ν/λ, ∂𝒟_ζ) < δ} ≤ ε x`, where `𝒟_ζ = {t ∈ 𝒟 : |N t| ≥ ζ}`.
(The second inequality is used for `EQW.WeakTrunc` only, not in this package.) -/
def TruncRiemann : Prop :=
  𝔞 ≠ 0 → ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (𝒟 : Set (mixedSpace K.F)), IsCell K 𝒟 →
    ∀ ζ : ℝ, 0 < ζ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x
        (Metric.thickening δ (frontier (truncSet K 𝒟 ζ))) Set.univ).ncard : ℝ) ≤ ε * sa x ∧
      ((dilSet K 𝔞 Set.univ x
        (Metric.thickening δ (frontier (truncSet K 𝒟 ζ))) Set.univ).ncard : ℝ) ≤ ε * x

variable {K 𝔞}

/-! ## 1. Bump functions of a set -/

/-- A segment from a point of `D` to a point outside `D` meets the boundary of `D`. -/
theorem exists_frontier_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    {t t' : E} (ht : t ∈ D) (ht' : t' ∉ D) :
    ∃ p ∈ frontier D, dist t p ≤ dist t t' ∧ dist p t' ≤ dist t t' := by
  by_contra hcon
  push Not at hcon
  have hseg : segment ℝ t t' ⊆ interior D ∪ interior Dᶜ := by
    intro p hp
    have hd := dist_add_dist_of_mem_segment hp
    have hpf : p ∉ frontier D := fun h => absurd
      (hcon p h (by linarith [dist_nonneg (x := p) (y := t')]))
      (not_lt.2 (by linarith [dist_nonneg (x := t) (y := p)]))
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hpf
    rcases hpf with h | h
    · right; rw [interior_compl]; exact h
    · left; exact h
  rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior
    (Set.disjoint_left.2 fun p h1 h2 => (interior_subset h2 : p ∈ Dᶜ) (interior_subset h1)) hseg
    (convex_segment t t').isPreconnected with h | h
  · exact ht' (interior_subset (h (right_mem_segment ℝ t t')))
  · exact (interior_subset (h (left_mem_segment ℝ t t')) : t ∈ Dᶜ) ht

/-- Continuous `β₁ ≤ 1_D ≤ β₂` with values in `[0, 1]` such that `β₁` vanishes outside `D`, `β₂`
vanishes outside the `δ`-neighbourhood of `D`, and `β₂ - β₁` vanishes outside the
`δ`-neighbourhood of the boundary of `D`. -/
theorem exists_bumps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    (hD : D.Nonempty) (hDc : Dᶜ.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β₁ β₂ : E → ℝ, Continuous β₁ ∧ Continuous β₂ ∧ (∀ t, 0 ≤ β₁ t ∧ β₁ t ≤ β₂ t ∧ β₂ t ≤ 1) ∧
      (∀ t, t ∈ D → β₂ t = 1) ∧ (∀ t, t ∉ D → β₁ t = 0) ∧
      (∀ t, β₂ t ≠ 0 → ∃ t' ∈ D, dist t t' < δ) ∧
      ∀ t, β₂ t - β₁ t ≠ 0 → t ∈ Metric.thickening δ (frontier D) := by
  refine ⟨fun t => min 1 (Metric.infDist t Dᶜ / δ), fun t => max 0 (1 - Metric.infDist t D / δ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.min ((Metric.continuous_infDist_pt _).div_const _)
  · exact continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt _).div_const _))
  · intro t
    have h1 : 0 ≤ Metric.infDist t Dᶜ / δ := div_nonneg Metric.infDist_nonneg hδ.le
    have h2 : 0 ≤ Metric.infDist t D / δ := div_nonneg Metric.infDist_nonneg hδ.le
    refine ⟨le_min zero_le_one h1, ?_, max_le zero_le_one (by linarith)⟩
    show min 1 (Metric.infDist t Dᶜ / δ) ≤ max 0 (1 - Metric.infDist t D / δ)
    by_cases ht : t ∈ D
    · rw [Metric.infDist_zero_of_mem ht, zero_div, sub_zero, max_eq_right zero_le_one]
      exact min_le_left _ _
    · have : Metric.infDist t Dᶜ = 0 := Metric.infDist_zero_of_mem ht
      rw [this, zero_div, min_eq_right zero_le_one]
      exact le_max_left _ _
  · intro t ht
    show max 0 (1 - Metric.infDist t D / δ) = 1
    rw [Metric.infDist_zero_of_mem ht, zero_div, sub_zero, max_eq_right zero_le_one]
  · intro t ht
    show min 1 (Metric.infDist t Dᶜ / δ) = 0
    have : Metric.infDist t Dᶜ = 0 := Metric.infDist_zero_of_mem ht
    rw [this, zero_div, min_eq_right zero_le_one]
  · intro t ht
    have h1 : Metric.infDist t D < δ := by
      by_contra hcon
      apply ht
      show max 0 (1 - Metric.infDist t D / δ) = 0
      have : 1 ≤ Metric.infDist t D / δ := (one_le_div hδ).2 (not_lt.1 hcon)
      exact max_eq_left (by linarith)
    exact (Metric.infDist_lt_iff hD).1 h1
  · intro t ht
    rw [Metric.mem_thickening_iff]
    by_cases htD : t ∈ D
    · have h1 : Metric.infDist t Dᶜ < δ := by
        by_contra hcon
        apply ht
        show max 0 (1 - Metric.infDist t D / δ) - min 1 (Metric.infDist t Dᶜ / δ) = 0
        have : 1 ≤ Metric.infDist t Dᶜ / δ := (one_le_div hδ).2 (not_lt.1 hcon)
        rw [Metric.infDist_zero_of_mem htD, zero_div, sub_zero, max_eq_right zero_le_one,
          min_eq_left this, sub_self]
      obtain ⟨t', ht', hd⟩ := (Metric.infDist_lt_iff hDc).1 h1
      obtain ⟨p, hp, hpd, -⟩ := exists_frontier_near htD ht'
      exact ⟨p, hp, lt_of_le_of_lt hpd hd⟩
    · have h0 : Metric.infDist t Dᶜ = 0 := Metric.infDist_zero_of_mem htD
      have h1 : Metric.infDist t D < δ := by
        by_contra hcon
        apply ht
        show max 0 (1 - Metric.infDist t D / δ) - min 1 (Metric.infDist t Dᶜ / δ) = 0
        have : 1 ≤ Metric.infDist t D / δ := (one_le_div hδ).2 (not_lt.1 hcon)
        rw [h0, zero_div, min_eq_right zero_le_one, max_eq_left (by linarith), sub_self]
      obtain ⟨t', ht', hd⟩ := (Metric.infDist_lt_iff hD).1 h1
      obtain ⟨p, hp, -, hpd⟩ := exists_frontier_near ht' htD
      refine ⟨p, hp, ?_⟩
      rw [dist_comm t p]
      rw [dist_comm t' t] at hpd
      exact lt_of_le_of_lt hpd hd

/-! ## 2. Sums over elements as finite sums -/

theorem esum_eq_sum (𝒜 : Set (Ideal (𝓞 K.F))) (ξ : Ideal (𝓞 K.F) → ℂ) {q : mixedSpace K.F → ℝ}
    {B : ℝ} (hq : ∀ t, q t ≠ 0 → ‖t‖ ≤ B) {x : ℝ} (hx : 0 < x) :
    esum K 𝔞 𝒜 ξ q x = ∑ ν ∈ (dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ
      (placeBounded_ball B)).toFinset, ξ (mId K 𝔞 ν) * (q (pt K x ν) : ℂ) := by
  unfold esum
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext ν
  simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    have hq0 : q (pt K x ν) ≠ 0 := fun h0 => h2 (by rw [h0]; simp)
    obtain ⟨𝔪, h𝔪A, h𝔪⟩ := h1
    exact ⟨⟨⟨𝔪, h𝔪A, h𝔪⟩, ⟨ν, mem_n0_of_mIdeal h𝔪⟩, rfl, hq _ hq0, trivial⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.1, h2⟩

/-- The sum of `h 1_D` over the elements is the sum of `h` over the elements in `λ D`. -/
theorem esum_indicator (𝒜 : Set (Ideal (𝓞 K.F))) (ξ : Ideal (𝓞 K.F) → ℂ)
    (D : Set (mixedSpace K.F)) (h : mixedSpace K.F → ℝ) (x : ℝ) :
    esum K 𝔞 𝒜 ξ (D.indicator h) x =
      ∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x D Set.univ, ξ (mId K 𝔞 ν) * (h (pt K x ν) : ℂ) := by
  unfold esum
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun ν => ?_
  by_cases h1 : ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x D Set.univ
  · obtain ⟨h2, ν', rfl, h4, -⟩ := h1
    have h5 : pt K x (ν' : K.F) ∈ D := h4
    have h6 : (ν' : K.F) ∈ dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x D Set.univ :=
      ⟨h2, ν', rfl, h4, trivial⟩
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h6, Set.indicator_of_mem h5]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : ν ∈ withIdeal K 𝔞 𝒜
    · rw [Set.indicator_of_mem h2]
      have h3 : pt K x ν ∉ D := by
        intro h3
        obtain ⟨𝔪, h𝔪A, h𝔪⟩ := h2
        exact h1 ⟨⟨𝔪, h𝔪A, h𝔪⟩, ⟨ν, mem_n0_of_mIdeal h𝔪⟩, rfl, h3, trivial⟩
      rw [Set.indicator_of_notMem h3]
      simp
    · rw [Set.indicator_of_notMem h2]

/-! ## 3. The sandwich -/

/-- **Lemma `nc:lem:weak`(ii) for `f = h 1_{𝒟_ζ}`, `h` real, continuous on `F_ℝ^×`, `|h| ≤ 1`.** -/
theorem trunc_negl_real (hSW : CharactersDense) (hD : LemDirichlet K) (h𝔞 : 𝔞 ≠ 0)
    (hTR : TruncRiemann K 𝔞) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)
    (ξ : Ideal (𝓞 K.F) → ℂ) (hξ1 : ∀ 𝔪, ‖ξ 𝔪‖ ≤ 1)
    (Hξ : ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪))
    {𝒟 : Set (mixedSpace K.F)} (h𝒟 : IsCell K 𝒟) {ζ : ℝ} (hζ : 0 < ζ)
    {h : mixedSpace K.F → ℝ} (hc : ContinuousOn h (Om K)) (hb : ∀ t, |h t| ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ‖esum K 𝔞 (Sa K V a) ξ ((truncSet K 𝒟 ζ).indicator h) x‖ ≤ ε * sa x := by
  intro ε hε
  set D : Set (mixedSpace K.F) := truncSet K 𝒟 ζ with hDdef
  by_cases hDne : D.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hDne
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have : esum K 𝔞 (Sa K V a) ξ (D.indicator h) x = 0 := by
      unfold esum
      rw [hDne]
      simp
    rw [this, norm_zero]
    exact mul_nonneg hε.le (sa_pos hx).le
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.1 (EQL.isCell_bounded h𝒟)
  have hDB : ∀ t ∈ D, ‖t‖ ≤ B₀ := fun t ht => hB₀ t ht.1
  have hDN : ∀ t ∈ D, ζ ≤ mixedEmbedding.norm t := fun t ht => ht.2
  have hDc : Dᶜ.Nonempty := by
    refine ⟨0, fun h0 => ?_⟩
    have := hDN 0 h0
    rw [map_zero] at this
    linarith
  have hB₀0 : 0 ≤ B₀ := by
    obtain ⟨t, ht⟩ := hDne
    exact (norm_nonneg t).trans (hDB t ht)
  -- the norm on a ball
  have hKb : IsCompact (Metric.closedBall (0 : mixedSpace K.F) (B₀ + 1)) :=
    isCompact_closedBall _ _
  have hUC := hKb.uniformContinuousOn_of_continuous
    (mixedEmbedding.continuous_norm K.F).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hUC (ζ / 2) (by positivity)
  obtain ⟨R₀, hR₀⟩ := hKb.bddAbove_image (mixedEmbedding.continuous_norm K.F).continuousOn
  have hR₀' : ∀ t : mixedSpace K.F, ‖t‖ ≤ B₀ + 1 → mixedEmbedding.norm t ≤ R₀ := fun t ht =>
    hR₀ ⟨t, mem_closedBall_zero_iff.2 ht, rfl⟩
  obtain ⟨δ₀, hδ₀, hcount⟩ := hTR h𝔞 V a 𝒟 h𝒟 ζ hζ (ε / 4) (by positivity)
  set δ : ℝ := min δ₀ (min δ₁ 1) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ one_pos)
  obtain ⟨β₁, β₂, hβ₁c, hβ₂c, hβ, hβ₂D, hβ₁D, hβ₂near, hβT⟩ := exists_bumps hDne hDc hδ
  have near : ∀ t, β₂ t ≠ 0 →
      ζ / 2 ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ R₀ ∧ ‖t‖ ≤ B₀ + 1 := by
    intro t ht
    obtain ⟨t', ht', hd⟩ := hβ₂near t ht
    have h1 : ‖t‖ ≤ B₀ + 1 := by
      have h2 : ‖t‖ ≤ ‖t'‖ + ‖t - t'‖ := norm_le_norm_add_norm_sub' t t'
      rw [← dist_eq_norm] at h2
      have h3 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hDB t' ht']
    have h4 := hδ₁' t (mem_closedBall_zero_iff.2 h1) t'
      (mem_closedBall_zero_iff.2 ((hDB t' ht').trans (by linarith)))
      (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq] at h4
    have h5 := hDN t' ht'
    exact ⟨by linarith [(abs_lt.1 h4).1], hR₀' t h1, h1⟩
  have hβ₁2 : ∀ t, β₁ t ≠ 0 → β₂ t ≠ 0 := by
    intro t ht h0
    have h1 : t ∈ D := by
      by_contra hcon
      exact ht (hβ₁D t hcon)
    rw [hβ₂D t h1] at h0
    exact one_ne_zero h0
  -- the lower test function
  set g₁ : mixedSpace K.F → ℝ := fun t => h t * β₁ t - (β₂ t - β₁ t) with hg₁
  have hhβ : Continuous fun t => h t * β₁ t := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t ∈ Om K
    · exact (hc.continuousAt (isOpen_Om.mem_nhds ht)).mul hβ₁c.continuousAt
    · have ht0 : mixedEmbedding.norm t = 0 := not_not.1 ht
      have hopen : IsOpen {s : mixedSpace K.F | mixedEmbedding.norm s < ζ} :=
        isOpen_lt (mixedEmbedding.continuous_norm K.F) continuous_const
      have hmem : t ∈ {s : mixedSpace K.F | mixedEmbedding.norm s < ζ} := by
        show mixedEmbedding.norm t < ζ
        rw [ht0]; exact hζ
      refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hopen.mem_nhds hmem] with s hs
      have hsD : s ∉ D := fun h0 => absurd (hDN s h0) (not_le.2 hs)
      rw [hβ₁D s hsD, mul_zero]
  have hg₁c : Continuous g₁ := hhβ.sub (hβ₂c.sub hβ₁c)
  have hg₁s : ∀ t, g₁ t ≠ 0 →
      ζ / 2 ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ R₀ ∧ ‖t‖ ≤ B₀ + 1 := by
    intro t ht
    apply near
    intro h0
    apply ht
    have h1 : β₁ t = 0 := by
      by_contra hcon
      exact hβ₁2 t hcon h0
    simp only [hg₁, h0, h1, mul_zero, sub_self]
  have hg₁T : TestFn K g₁ := ⟨hg₁c, ζ / 2, R₀, B₀ + 1, by positivity, hg₁s⟩
  have hneg := isum_negl hSW hD h𝔞 V a ξ hξ1 Hξ (continuousOn_sym hg₁T) (sym_um g₁)
    (r := ζ / 2) (R := R₀) (by positivity)
    (fun t ht => sym_support (fun s hs => ⟨(hg₁s s hs).1, (hg₁s s hs).2.1⟩) ht) (ε / 2)
    (by positivity)
  -- the pointwise comparison
  have hdiff : ∀ t, |D.indicator h t - g₁ t| ≤ 2 ∧
      (D.indicator h t - g₁ t ≠ 0 → t ∈ Metric.thickening δ₀ (frontier D)) := by
    intro t
    obtain ⟨h0, h1, h2⟩ := hβ t
    have hh := abs_le.1 (hb t)
    by_cases ht : t ∈ D
    · have e : D.indicator h t - g₁ t = (1 - β₁ t) * (1 + h t) := by
        rw [Set.indicator_of_mem ht]
        simp only [hg₁, hβ₂D t ht]
        ring
      rw [e]
      refine ⟨?_, fun hne => ?_⟩
      · rw [abs_le]
        constructor <;> nlinarith [hβ₂D t ht]
      · refine Metric.thickening_mono (min_le_left _ _) _ (hβT t ?_)
        rw [hβ₂D t ht]
        exact fun h3 => hne (by rw [h3, zero_mul])
    · have e : D.indicator h t - g₁ t = β₂ t := by
        rw [Set.indicator_of_notMem ht]
        simp only [hg₁, hβ₁D t ht]
        ring
      rw [e]
      refine ⟨?_, fun hne => ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · refine Metric.thickening_mono (min_le_left _ _) _ (hβT t ?_)
        rw [hβ₁D t ht, sub_zero]
        exact hne
  have hfB : ∀ t, D.indicator h t ≠ 0 → ‖t‖ ≤ B₀ + 1 := by
    intro t ht
    have : t ∈ D := by
      by_contra hcon
      exact ht (Set.indicator_of_notMem hcon _)
    linarith [hDB t this]
  -- the thickening is bounded
  have hTb : PlaceBounded K (Metric.thickening δ₀ (frontier D)) := by
    refine placeBounded_mono (𝒟 := {t : mixedSpace K.F | ‖t‖ ≤ B₀ + δ₀}) ?_ (placeBounded_ball _)
    intro t ht
    obtain ⟨p, hp, hd⟩ := Metric.mem_thickening_iff.1 ht
    have hp' : p ∈ Metric.closedBall (0 : mixedSpace K.F) B₀ :=
      closure_minimal (fun s hs => mem_closedBall_zero_iff.2 (hDB s hs)) Metric.isClosed_closedBall
        (frontier_subset_closure hp)
    have h2 : ‖t‖ ≤ ‖p‖ + ‖t - p‖ := norm_le_norm_add_norm_sub' t p
    rw [← dist_eq_norm] at h2
    show ‖t‖ ≤ B₀ + δ₀
    linarith [mem_closedBall_zero_iff.1 hp']
  filter_upwards [hneg, hcount, eventually_gt_atTop (1 : ℝ)] with x h1 h2 hx1
  have hx0 : 0 < x := by linarith
  have hSa : ∀ 𝔪 ∈ Sa K V a, 𝔪 ≠ ⊥ := fun 𝔪 h => h.1.1
  have e1 : esum K 𝔞 (Sa K V a) ξ g₁ x = isum K 𝔞 (Sa K V a) ξ (sym K g₁) x :=
    esum_eq_isum h𝔞 (Sa K V a) hSa ξ (fun t ht => (hg₁s t ht).2.2) hx0
  have e2 := esum_eq_sum (𝔞 := 𝔞) (Sa K V a) ξ (fun t ht => (hg₁s t ht).2.2) hx0
  have e3 := esum_eq_sum (𝔞 := 𝔞) (Sa K V a) ξ hfB hx0
  set A : Finset K.F := (dilSet_finite K 𝔞 (withIdeal K 𝔞 (Sa K V a)) hx0 Set.univ
    (placeBounded_ball (B₀ + 1))).toFinset with hA
  have e4 : ‖esum K 𝔞 (Sa K V a) ξ (D.indicator h) x - esum K 𝔞 (Sa K V a) ξ g₁ x‖ ≤
      2 * (ε / 4 * sa x) := by
    rw [e2, e3, ← Finset.sum_sub_distrib]
    have h3 : ∀ ν ∈ A, ‖ξ (mId K 𝔞 ν) * ((D.indicator h (pt K x ν) : ℝ) : ℂ) -
        ξ (mId K 𝔞 ν) * ((g₁ (pt K x ν) : ℝ) : ℂ)‖ ≤
        if pt K x ν ∈ Metric.thickening δ₀ (frontier D) then (2 : ℝ) else 0 := by
      intro ν _
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨h4, h5⟩ := hdiff (pt K x ν)
      split_ifs with hT
      · calc ‖ξ (mId K 𝔞 ν)‖ * |D.indicator h (pt K x ν) - g₁ (pt K x ν)| ≤ 1 * 2 :=
              mul_le_mul (hξ1 _) h4 (abs_nonneg _) zero_le_one
          _ = 2 := one_mul _
      · have : D.indicator h (pt K x ν) - g₁ (pt K x ν) = 0 := by
          by_contra hne
          exact hT (h5 hne)
        rw [this, abs_zero, mul_zero]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h2.1) (by norm_num)
    have hsub : ((A.filter fun ν => pt K x ν ∈ Metric.thickening δ₀ (frontier D) : Finset K.F) :
        Set K.F) ⊆ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x
          (Metric.thickening δ₀ (frontier D)) Set.univ := by
      intro ν hν
      rw [Finset.mem_coe, Finset.mem_filter, hA, Set.Finite.mem_toFinset] at hν
      obtain ⟨⟨h5, ν', rfl, -, -⟩, h7⟩ := hν
      exact ⟨h5, ν', rfl, h7, trivial⟩
    have := Set.ncard_le_ncard hsub (dilSet_finite K 𝔞 _ hx0 _ hTb)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  rw [e1] at e4
  calc ‖esum K 𝔞 (Sa K V a) ξ (D.indicator h) x‖
      = ‖(esum K 𝔞 (Sa K V a) ξ (D.indicator h) x - isum K 𝔞 (Sa K V a) ξ (sym K g₁) x) +
          isum K 𝔞 (Sa K V a) ξ (sym K g₁) x‖ := by congr 1; ring
    _ ≤ 2 * (ε / 4 * sa x) + ε / 2 * sa x := (norm_add_le _ _).trans (add_le_add e4 h1)
    _ = ε * sa x := by ring

/-- **Lemma `nc:lem:weak`(ii) for `f = h 1_{𝒟_ζ}`**, `h` continuous on `F_ℝ^×` with `|h| ≤ 1`,
transported to the elements of `𝔫₀` by `nc:eq:group`:
`∑_{ν ∈ 𝔫₀ ∩ λ𝒟_ζ, 𝔪_ν ∈ S_a} ξ(𝔪_ν) h(ν/λ) = o(λ^g/√(log λ^g))` if the sums of `ξ ω(θ)` over
`S_a ∩ 𝒞` are `o(y/√(log y))` for all characters `ω` of `𝕋_F`. -/
theorem trunc_negl (hSW : CharactersDense) (hD : LemDirichlet K) (h𝔞 : 𝔞 ≠ 0)
    (hTR : TruncRiemann K 𝔞) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)
    (ξ : Ideal (𝓞 K.F) → ℂ) (hξ1 : ∀ 𝔪, ‖ξ 𝔪‖ ≤ 1)
    (Hξ : ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪))
    {𝒟 : Set (mixedSpace K.F)} (h𝒟 : IsCell K 𝒟) {ζ : ℝ} (hζ : 0 < ζ)
    {h : mixedSpace K.F → ℂ} (hc : ContinuousOn h (Om K)) (hb : ∀ t, ‖h t‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ‖∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ,
        ξ (mId K 𝔞 ν) * h (pt K x ν)‖ ≤ ε * sa x := by
  intro ε hε
  have hre := trunc_negl_real hSW hD h𝔞 hTR V a ξ hξ1 Hξ h𝒟 hζ (h := fun t => (h t).re)
    (Complex.continuous_re.comp_continuousOn hc)
    (fun t => (Complex.abs_re_le_norm _).trans (hb t)) (ε / 2) (by positivity)
  have him := trunc_negl_real hSW hD h𝔞 hTR V a ξ hξ1 Hξ h𝒟 hζ (h := fun t => (h t).im)
    (Complex.continuous_im.comp_continuousOn hc)
    (fun t => (Complex.abs_im_le_norm _).trans (hb t)) (ε / 2) (by positivity)
  filter_upwards [hre, him, eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx0
  have hfin := dilSet_finite K 𝔞 (withIdeal K 𝔞 (Sa K V a)) hx0 Set.univ
    (placeBounded_mono (fun t (ht : t ∈ truncSet K 𝒟 ζ) => ht.1) (isCell_placeBounded K h𝒟))
  rw [esum_indicator] at h1 h2
  have e : (∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ,
      ξ (mId K 𝔞 ν) * h (pt K x ν)) =
      (∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ,
        ξ (mId K 𝔞 ν) * (((h (pt K x ν)).re : ℝ) : ℂ)) + Complex.I *
      (∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ,
        ξ (mId K 𝔞 ν) * (((h (pt K x ν)).im : ℝ) : ℂ)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    conv_lhs => rw [← Complex.re_add_im (h (pt K x ν))]
    ring
  rw [e]
  calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ ε / 2 * sa x + ε / 2 * sa x := by
        refine add_le_add h1 ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        exact h2
    _ = ε * sa x := by ring

end
end EQV
end PartIV
end ArithmeticRigidity

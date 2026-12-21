/-
# Part IV: `EQV.TruncRiemann` from the comparison `EQT.Core`

Paper: `hexagon/part4.tex`, Lemma `nc:lem:G0`(b) ("the set of discontinuities is `𝗆`-null") as it
is used in the last paragraph of the proof of Lemma `nc:lem:weak`. See `EQVFinal.lean`.

`truncRiemann_of_core : EQT.Core K 𝔞 → TruncRiemann K 𝔞`: the frontier `F` of a truncated cell is
compact and Lebesgue-null (`EQT.truncSet_frontier`), so it has open neighbourhoods `T_r` of
arbitrarily small volume with null frontier (`EQT.exists_outer`), on which `|N| ≥ ζ/2`; the
number of all `ν ∈ 𝔫₀` with `ν/λ ∈ T_r` is `(Leb(T_r)/covol 𝔫₀ + o(1)) λ^g`
(`EQT.count_jordan`), and the number of those with `𝔪_ν ∈ S_a` and `ν/λ` in the
`r/2`-neighbourhood of `F` is bounded through a continuous bump and `EQT.Core` by
`(d_a b_K/ρ_F)(1 + 1[r = 0])` times that, times `1/√(log λ^g)`.

This file imports the package `EQT*` of the parallel worker (`EQTFinal.lean`); nothing else in
`EQV*` except `EQVMain.lean` depends on it. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQVSqueeze
import ArithmeticRigidity.PartIV.EQTFinal

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding Metric Bornology
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- **The frontier of a truncated cell has thin neighbourhoods with few points** (`TruncRiemann`),
from Lemma `nc:lem:weak`(i), (iii) for continuous functions of compact support in `F_ℝ^×`
(`EQT.Core`) and the lattice point count on Jordan measurable sets. -/
theorem truncRiemann_of_core (hC : EQT.Core K 𝔞) : TruncRiemann K 𝔞 := by
  intro h𝔞 V a 𝒟 h𝒟 ζ hζ ε hε
  set F : Set (mixedSpace K.F) := frontier (truncSet K 𝒟 ζ) with hF
  have hTb := EQT.truncSet_bounded h𝒟 ζ
  have hFb : IsBounded F := hTb.closure.subset frontier_subset_closure
  have hFc : IsClosed F := isClosed_frontier
  have hF0 : volume F = 0 := EQT.truncSet_frontier h𝒟 hζ
  have hFF : volume (frontier F) = 0 := measure_mono_null hFc.frontier_subset hF0
  have hFn : ∀ p ∈ F, ζ ≤ mixedEmbedding.norm p := by
    intro p hp
    have h1 : p ∈ closure {t : mixedSpace K.F | ζ ≤ mixedEmbedding.norm t} :=
      closure_mono (fun t (ht : t ∈ truncSet K 𝒟 ζ) => ht.2) (frontier_subset_closure hp)
    rwa [(isClosed_le continuous_const (mixedEmbedding.continuous_norm K.F)).closure_eq] at h1
  -- the norm is at least `ζ/2` on a thin neighbourhood of `F`
  have hK : IsCompact (cthickening 1 F) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hFb.cthickening
  have huc := hK.uniformContinuousOn_of_continuous
    (mixedEmbedding.continuous_norm K.F).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ₀, hρ₀, hρ⟩ := huc (ζ / 2) (by positivity)
  have hρpos : 0 < min ρ₀ 1 := lt_min hρ₀ one_pos
  have hthick : ∀ r : ℝ, r ≤ min ρ₀ 1 → ∀ t ∈ thickening r F, ζ / 2 ≤ mixedEmbedding.norm t := by
    intro r hr t ht
    obtain ⟨p, hp, hd⟩ := Metric.mem_thickening_iff.1 ht
    have ht1 : t ∈ cthickening 1 F :=
      thickening_subset_cthickening_of_le (hr.trans (min_le_right _ _)) F ht
    have hp1 : p ∈ cthickening 1 F := self_subset_cthickening F hp
    have h1 := hρ t ht1 p hp1 (lt_of_lt_of_le hd (hr.trans (min_le_left _ _)))
    rw [Real.dist_eq] at h1
    have h2 := hFn p hp
    have h3 := (abs_lt.1 h1).1
    linarith
  -- constants
  have hres : 0 < residueF K := NumberField.dedekindZeta_residue_pos K.F
  set c₁ : ℝ := dProd K V a * bK K / residueF K with hc₁def
  have hc₁ : 0 ≤ c₁ :=
    div_nonneg (mul_nonneg (EQT.dProd_nonneg V a) (Real.sqrt_nonneg _)) hres.le
  have he : 0 < EQT.epsR K := EQT.epsR_pos
  have hcv : 0 < covolN K 𝔞 := EQT.covolN_pos h𝔞
  set B : ℝ := c₁ * EQT.epsR K with hBdef
  have hB : 0 ≤ B := mul_nonneg hc₁ he.le
  set η : ℝ := min (ε / (2 * (B / covolN K 𝔞 + 1))) (ε * covolN K 𝔞 / 2) with hηdef
  have hBc : 0 ≤ B / covolN K 𝔞 := div_nonneg hB hcv.le
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  set η₂ : ℝ := ε / (4 * (B + 1)) with hη₂def
  have hη₂ : 0 < η₂ := by positivity
  obtain ⟨r, hr0, hrρ, hrf, hrv⟩ := EQT.exists_outer volume hFb hFF hη hρpos
  have hvF : volume.real F = 0 := by simp [Measure.real, hF0]
  rw [hvF, zero_add] at hrv
  set Tr : Set (mixedSpace K.F) := thickening r F with hTrdef
  have hTrb : IsBounded Tr := hFb.thickening
  have hTrm : MeasurableSet Tr := isOpen_thickening.measurableSet
  have hpbTr : PlaceBounded K Tr := EQT.placeBounded_of_bounded hTrb
  have hTrn : ∀ t ∈ Tr, ζ / 2 ≤ mixedEmbedding.norm t := hthick r hrρ.le
  obtain ⟨φ, hφc, hφ01, hφ1, hφs⟩ := EQT.exists_bump (thickening (r / 2) F) (half_pos hr0)
  have hsupp : ∀ t, φ t ≠ 0 → t ∈ Tr := fun t ht => by
    have := thickening_thickening_subset (r / 2) (r / 2) F (hφs t ht)
    rwa [add_halves] at this
  have hsub : thickening (r / 2) F ⊆ Tr := thickening_mono (by linarith) F
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hTrb
  have hcore := hC h𝔞 V a φ hφc ⟨R, ζ / 2, by positivity, fun t ht =>
    ⟨hR t (hsupp t ht), hTrn t (hsupp t ht)⟩⟩
  have hcj := EQT.count_jordan h𝔞 hTrb hTrm hrf
  have ev1 := Metric.tendsto_nhds.1 hcore (ε / 4) (by positivity)
  have ev2 := hcj.eventually (eventually_lt_nhds
    (show volume.real Tr / covolN K 𝔞 < volume.real Tr / covolN K 𝔞 + η₂ by linarith))
  refine ⟨r / 2, half_pos hr0, ?_⟩
  filter_upwards [ev1, ev2, eventually_gt_atTop (1 : ℝ)] with x h1 h2 hx1
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 (Real.log_pos hx1)
  have hw : 0 < Real.sqrt (Real.log x) / x := div_pos hlog hx0
  have hvol : volume.real Tr / covolN K 𝔞 ≤ η / covolN K 𝔞 :=
    div_le_div_of_nonneg_right hrv hcv.le
  have hBn : ((dilSet K 𝔞 Set.univ x Tr Set.univ).ncard : ℝ) / x ≤ η / covolN K 𝔞 + η₂ := by
    linarith
  have hη1 : B * (η / covolN K 𝔞) ≤ ε / 2 := by
    have h3 : η ≤ ε / (2 * (B / covolN K 𝔞 + 1)) := min_le_left _ _
    calc B * (η / covolN K 𝔞) = B / covolN K 𝔞 * η := by ring
      _ ≤ B / covolN K 𝔞 * (ε / (2 * (B / covolN K 𝔞 + 1))) :=
          mul_le_mul_of_nonneg_left h3 hBc
      _ = ε / 2 * (B / covolN K 𝔞 / (B / covolN K 𝔞 + 1)) := by field_simp
      _ ≤ ε / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = ε / 2 := mul_one _
  have hη2 : η / covolN K 𝔞 ≤ ε / 2 := by
    rw [div_le_iff₀ hcv]
    have h3 : η ≤ ε * covolN K 𝔞 / 2 := min_le_right _ _
    linarith
  have hη3 : B * η₂ ≤ ε / 4 := by
    calc B * η₂ = ε / 4 * (B / (B + 1)) := by rw [hη₂def]; field_simp
      _ ≤ ε / 4 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = ε / 4 := mul_one _
  have hη4 : η₂ ≤ ε / 4 := by
    rw [hη₂def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  constructor
  · have hA : (1 : ℝ) * ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (thickening (r / 2) F)
        Set.univ).ncard : ℝ) ≤ EQT.nuSum K 𝔞 (Sa K V a) x φ :=
      EQT.ncard_le_nuSum (Sa K V a) hx0 hpbTr hsupp hsub (fun t => (hφ01 t).1)
        (fun t ht => (hφ1 t ht).ge)
    have hBs : EQT.nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ t * EQT.sigR K t) ≤
        EQT.epsR K * ((dilSet K 𝔞 (withIdeal K 𝔞 {𝔪 | 𝔪 ≠ ⊥}) x Tr Set.univ).ncard : ℝ) :=
      EQT.nuSum_le_ncard {𝔪 | 𝔪 ≠ ⊥} hx0 hpbTr (fun t ht => hsupp t (left_ne_zero_of_mul ht))
        (fun t => by
          calc φ t * EQT.sigR K t ≤ 1 * EQT.epsR K :=
                mul_le_mul (hφ01 t).2 (EQT.sigR_le t) (EQT.sigR_nonneg t) zero_le_one
            _ = EQT.epsR K := one_mul _)
    rw [← EQT.dilSet_univ_eq h𝔞 hx0 (fun t ht => by
      have := hTrn t ht
      have : 0 < mixedEmbedding.norm t := by linarith
      exact this.ne')] at hBs
    rw [Real.dist_eq, sub_zero] at h1
    have h1' := (abs_lt.1 h1).2
    rw [one_mul] at hA
    set A : ℝ := ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (thickening (r / 2) F)
        Set.univ).ncard : ℝ) with hAdef
    have h5 : A * (Real.sqrt (Real.log x) / x) ≤ ε := by
      have h6 : A * (Real.sqrt (Real.log x) / x) ≤
          EQT.nuSum K 𝔞 (Sa K V a) x φ * (Real.sqrt (Real.log x) / x) :=
        mul_le_mul_of_nonneg_right hA hw.le
      have h7 : c₁ * (EQT.nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ t * EQT.sigR K t) / x) ≤
          B * (η / covolN K 𝔞 + η₂) := by
        calc c₁ * (EQT.nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ t * EQT.sigR K t) / x)
            ≤ c₁ * (EQT.epsR K * ((dilSet K 𝔞 Set.univ x Tr Set.univ).ncard : ℝ) / x) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBs hx0.le) hc₁
          _ = B * (((dilSet K 𝔞 Set.univ x Tr Set.univ).ncard : ℝ) / x) := by
              rw [hBdef]; ring
          _ ≤ B * (η / covolN K 𝔞 + η₂) := mul_le_mul_of_nonneg_left hBn hB
      have h8 : B * (η / covolN K 𝔞 + η₂) ≤ ε / 2 + ε / 4 := by
        rw [mul_add]; linarith
      linarith
    unfold sa
    have h9 : A ≤ ε / (Real.sqrt (Real.log x) / x) := (le_div_iff₀ hw).2 h5
    calc A ≤ ε / (Real.sqrt (Real.log x) / x) := h9
      _ = ε * (x / Real.sqrt (Real.log x)) := by field_simp
  · have hfinTr : (dilSet K 𝔞 Set.univ x Tr Set.univ).Finite :=
      dilSet_finite K 𝔞 _ hx0 _ hpbTr
    have hmono : ((dilSet K 𝔞 Set.univ x (thickening (r / 2) F) Set.univ).ncard : ℝ) ≤
        ((dilSet K 𝔞 Set.univ x Tr Set.univ).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (dilSet_mono K 𝔞 _ x Set.univ hsub) hfinTr
    have h10 : ((dilSet K 𝔞 Set.univ x Tr Set.univ).ncard : ℝ) ≤ (η / covolN K 𝔞 + η₂) * x :=
      (div_le_iff₀ hx0).1 hBn
    calc ((dilSet K 𝔞 Set.univ x (thickening (r / 2) F) Set.univ).ncard : ℝ)
        ≤ (η / covolN K 𝔞 + η₂) * x := hmono.trans h10
      _ ≤ ε * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le

end
end EQV
end PartIV
end ArithmeticRigidity

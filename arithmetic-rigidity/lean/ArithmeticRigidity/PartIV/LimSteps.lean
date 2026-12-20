/-
# Part IV, Proposition `nc:prop:limit`: Step 1 and the limit theorem

`Lim.step1`: Step 1 of the proof of Proposition `nc:prop:limit` (`Lim.Step1` of `LimMain.lean`),
from the smoothing kernel (`LimKernel.exists_smoothing`) and the transfer
(`LimTransfer.transfer`), given the verification of the hypothesis on `μ̂` of Theorem E
(`MuHatStep`, the display after `nc:eq:Hk`, `part4.tex` lines 2866-2869).

`Lim.limitStep_of_muHat`: hence `LimitStep K 𝔞 c` from `MuHatStep K 𝔞`, and
`Lim.ncMainAt_of_sections_muHat`: the skeleton `ncMainAt_of_sections` with `MuHatStep` in place
of `LimitStep`.  `MuHatStep` is proved in `LimMuhat.lean` (`Lim.muHatStep`, for `𝔞 ≠ 0`).
-/
import ArithmeticRigidity.PartIV.LimMain
import ArithmeticRigidity.PartIV.LimTransfer

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Lim

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P; proved, `Lim.muHatStep` in `LimMuhat.lean`) The hypothesis on `μ̂` in Step 1** (`part4.tex`, lines 2866-2869): for `Q, 𝒦, ε`
there is `η₀ > 0` such that every probability measure `μ` on `M𝔞 ∩ 𝔅(ηR)`, with `η ≤ η₀` and
`M` divisible by all `n ≤ Q`, has `1 - |μ̂(θ)|² ≤ ε` on the major arcs `𝔐_𝔞(Q, 𝒦; R)`.
(For `t` with `N𝔣_𝔞(t) ≤ Q` and `u ∈ M𝔞`: `⟨t, u⟩ = Tr(t u) ∈ ℤ`, since `N𝔣 ∈ 𝔣` and `N𝔣 ∣ M`;
and `|⟨ξ, u⟩| ≤ [K:ℚ] 𝒦 η` for `|ξ_σ| ≤ 𝒦 / R_σ`.) -/
def MuHatStep : Prop :=
  ∀ Q 𝒦 ε : ℝ, 0 < ε → 1 ≤ Q → 1 ≤ 𝒦 → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ (M : ℕ) (η : ℝ), (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Q → n ∣ M) → 0 < η → η ≤ η₀ →
      ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → ∀ μ : K.K →₀ ℝ, (∀ u, 0 ≤ μ u) →
        ((μ.sum fun _ m => m) = 1) →
        (∀ u ∈ μ.support, (∃ u' : K.K, u' ∈ 𝔞 ∧ u = M • u') ∧
          mixedEmbedding K.K u ∈ box K fun σ => η * R σ) →
        ∀ θ ∈ majorArcs K 𝔞 Q 𝒦 R, 1 - ‖muHat K μ θ‖ ^ 2 ≤ ε

variable {K 𝔞}

theorem diagA_zero : diagA K 𝔞 (0 : Geo.Lat K 𝔞) = 0 := by
  have h := diagA_add (K := K) (𝔞 := 𝔞) 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- **Step 1 of Proposition `nc:prop:limit`**, given the hypothesis on `μ̂`. -/
theorem step1 (h𝔞 : 𝔞 ≠ 0) (hμ : MuHatStep K 𝔞) (c : ℝ) : Step1 K 𝔞 c := by
  intro R S F hseq hFm hF01 hFs hlim ε Q 𝒦 hε hQ h𝒦
  obtain ⟨η₀, hη₀, hmu⟩ := hμ Q 𝒦 ε hε hQ h𝒦
  obtain ⟨M, η, ψ, hM, hdiv, hη, hηle, hψ, hclose⟩ :=
    exists_smoothing hFm hF01 hFs hε (lt_min hη₀ (by norm_num : (0 : ℝ) < 1 / 2)) ⌈Q⌉₊
  have hηη₀ : η ≤ η₀ := hηle.trans (min_le_left _ _)
  have hηh : η ≤ 1 / 2 := hηle.trans (min_le_right _ _)
  have hFi := integrable_of_supp hFm hF01 hFs
  have hF0 : ∀ x, 0 ≤ F x := fun x => (hF01 x).1
  have hcont : Continuous (starConv K 𝔞 (conv ψ F)) :=
    FibN.starConv_continuous (conv_continuous hψ hFm hF0 hFi).measurable
      (fun x => ⟨conv_nonneg hψ hF0 x, conv_le_one hψ hFm hF01 hFi x⟩)
      (FibN.mG_pos_lt_top (conv_supp hψ hFs))
  have hrad : ∀ i, IsRadii K.K (R i) := fun i => (hseq.1 i).1
  have hsuppμ : ∀ i, ∀ u ∈ (muOf ψ (R i)).support, ∃ z : Geo.Lat K 𝔞, (z : K.K) = u ∧
      ‖(emb K 𝔞 (R i) z).1‖ ≤ η ∧ diagA K 𝔞 z ∈ Geo.MA K 𝔞 M := by
    intro i u hu
    obtain ⟨z, hzu, hne⟩ := muOf_support ψ (R i) hu
    exact ⟨z, hzu, hψ.supp _ hne⟩
  refine ⟨M, starConv K 𝔞 (conv ψ F), fun i => muOf ψ (R i), hM, hcont,
    starConv_conv_level hψ, starConv_conv_supp hψ hηh hFs, hclose, fun i => ⟨?_, ?_, ?_⟩,
    fun i => ?_, fun ε' hε' => transfer h𝔞 hseq hFm hF01 hFs hlim hψ hηh hε'⟩
  · exact muOf_nonneg h𝔞 hψ (hrad i)
  · exact muOf_total h𝔞 hψ (hrad i)
  · intro u hu
    obtain ⟨z, rfl, hz, -⟩ := hsuppμ i u hu
    refine ⟨z.2, fun w => ?_⟩
    have h1 : divR K (R i) (mixedEmbedding K.K (z : K.K)) ∈ boxC K (1 / 2) :=
      mem_boxC_iff.2 (hz.trans hηh)
    have h2 : normAtPlace w (mixedEmbedding K.K (z : K.K)) ≤ 1 / 2 * R i w.embedding :=
      (divR_mem_boxC (hrad i)).1 h1 w
    show normAtPlace w (mixedEmbedding K.K (z : K.K)) ≤ R i w.embedding / 2
    linarith
  · refine hmu M η (fun n hn1 hnQ => hdiv n hn1 (Nat.cast_le.1 (hnQ.trans (Nat.le_ceil Q))))
      hη hηη₀ (R i) (hrad i) (muOf ψ (R i)) (muOf_nonneg h𝔞 hψ (hrad i))
      (muOf_total h𝔞 hψ (hrad i)) fun u hu => ?_
    obtain ⟨z, rfl, hz, hzM⟩ := hsuppμ i u hu
    refine ⟨?_, (divR_mem_boxC (hrad i)).1 (mem_boxC_iff.2 hz)⟩
    have h1 : diagA K 𝔞 z - diagA K 𝔞 z ∈ Geo.MA K 𝔞 M := by rw [sub_self]; exact MA_zero M
    have h2 : diagA K 𝔞 z - diagA K 𝔞 (0 : Geo.Lat K 𝔞) ∈ Geo.MA K 𝔞 M := by
      rw [diagA_zero, sub_zero]; exact hzM
    obtain ⟨z₁, hz₁⟩ := Geo.exists_nsmul_of_diagA_sub_mem K 𝔞 h1 h2
    refine ⟨((-z₁ : Geo.Lat K 𝔞) : K.K), (-z₁).2, ?_⟩
    have h3 : z = M • (-z₁) := by
      rw [smul_neg, ← hz₁]; abel
    have h4 := congrArg (fun t : Geo.Lat K 𝔞 => (t : K.K)) h3
    exact h4

/-- **`LimitStep` from the hypothesis on `μ̂`.** -/
theorem limitStep_of_muHat (hμ : 𝔞 ≠ 0 → MuHatStep K 𝔞) (c : ℝ) : LimitStep K 𝔞 c := by
  intro hE hF hT hred horb hB hC hbox
  refine propLimit_of_step1 ?_ hE hF hT hred horb hB hC hbox
  intro R S F hseq
  have h𝔞 := ne_zero_of_boxSeq hbox hseq
  exact step1 h𝔞 (hμ h𝔞) c R S F hseq

/-- **Theorem `nc:thm:main` (lower bound) for `K` from the section-level results**: the
skeleton `ncMainAt_of_sections` with the deduction `LimitStep` replaced by its only unproved
part `MuHatStep`. -/
theorem ncMainAt_of_sections_muHat {c : ℝ} (hsig : SignatureAgrees K) (hbal : Balancing K c)
    (hbox : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → BoxCount K 𝔞 c)
    (h0 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → Step0 K 𝔞 c)
    (hE : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremE K 𝔞)
    (hF : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionF K 𝔞)
    (hN : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionN K 𝔞)
    (hT : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LemmaT K 𝔞 c)
    (hred : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ReductionLemma K 𝔞)
    (horb : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → OrbitCount K 𝔞)
    (hB : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsB K 𝔞)
    (hC : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsC K 𝔞)
    (hμ : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → MuHatStep K 𝔞) :
    NcMainAt K :=
  ncMainAt_of_sections K hsig hbal hbox h0 hE hF hN hT hred horb hB hC
    fun 𝔞 h𝔞 => limitStep_of_muHat (fun _ => hμ 𝔞 h𝔞) c

end

end Lim
end PartIV
end ArithmeticRigidity

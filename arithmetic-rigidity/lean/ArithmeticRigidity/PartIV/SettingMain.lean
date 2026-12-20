/-
# Part IV: the last step of the proof of Theorem `nc:thm:main`, and the skeleton

* `kappa_eq`: `κ_K = (β_K / covol 𝔫₀) · (4/π)^e (6/π)^s · covol 𝔞` (`nc:eq:covolratio` and the
  last display of Section `nc:sec:proof`), from `SignatureAgrees`.
* `ncMainBalanced_of_limit`: Theorem `nc:thm:main` for balanced radii from the lattice point
  count (`BoxCount`), the compactness step (`Step0`), the limit theorem `nc:prop:limit`
  (`PropLimit`) and Proposition N. This is the subsection "Proof of Theorem `nc:thm:main`":
  the contradiction argument, `log |S_i| ∼ log x_i`, and the constant. No `sorry`.
* `ncMainAt_of_sections`: `PartIII.NcMainAt K` from the section-level statements of
  `SettingStatements.lean`, mirroring `PartII.MainProof.mainTheoremGauss_of_sections`.
  The one deduction that is not ported is the named `Prop` `LimitStep` (Steps 1 to 3 of the
  proof of `nc:prop:limit`). `ncMainAt_of_sections'` goes one level deeper (`LemmaTStep`,
  `PropNStep`, `NKinfStep`).

Differences from the paper's last step. (1) Only `|M(𝔞, R)| ≤ C (1 + W_R)` is used, to get
`x_i → ∞`; the asymptotic count is not needed here. (2) The case `κ_K = 0` is excluded at the
start (then there is nothing to prove). (3) `δ_∞ ≥ δ` is used in the form `∫ F ≥ δ vol 𝔅_1 > 0`,
and the final inequality is taken with `a = (1 - τ₀/2) β c_∞ ∫F / covol 𝔫₀`.
-/
import ArithmeticRigidity.PartIV.SettingStatements

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

theorem xR_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : 0 < xR K R :=
  Finset.prod_pos fun σ _ => hR.1 σ

theorem covolA_pos (h𝔞 : 𝔞 ≠ 0) : 0 < covolA K 𝔞 := by
  unfold covolA
  have hN : (0 : ℝ) < ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) := by
    have h1 : (0 : ℚ) ≤ FractionalIdeal.absNorm 𝔞 := FractionalIdeal.absNorm_nonneg 𝔞
    have h2 : (FractionalIdeal.absNorm 𝔞 : ℚ) ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.2 h𝔞
    exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h2)
  have hd : 0 < Real.sqrt (absDiscrK K) :=
    Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.K)))
  positivity

theorem volBox_one_pos : 0 < volBox K fun _ => 1 := by
  unfold volBox xR
  have := Real.pi_pos
  simp only [Finset.prod_const_one, mul_one]
  positivity

theorem volBox_eq (R : (K.K →+* ℂ) → ℝ) : volBox K R = volBox K (fun _ => 1) * xR K R := by
  unfold volBox xR
  simp

/-- The constant of the last step: `κ_K = (β_K / covol(𝔫₀)) · c_∞ · covol(𝔞)`
(`nc:eq:covolratio` and the last display of the proof of Theorem `nc:thm:main`). This is where
the factors `2^l 6^s` come from: `c_∞ = (4/π)^e 1^l (6/π)^s`. -/
theorem kappa_eq (hsig : SignatureAgrees K) (h𝔞 : 𝔞 ≠ 0) :
    kappa K = betaK K / covolN K 𝔞 * cInf K * covolA K 𝔞 := by
  obtain ⟨hE, -, hS, -, hC⟩ := hsig
  unfold kappa cInf covolN covolA
  rw [hE, hS, hC]
  have hS' : nrComplexPlaces K.F = sigS K := rfl
  rw [hS']
  have hN : ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.2 h𝔞
  have hdF : 0 < absDiscrF K := abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.F))
  have hsF : Real.sqrt (absDiscrF K) ≠ 0 := (Real.sqrt_pos.2 hdF).ne'
  have hpi := Real.pi_pos
  have h4 : (4 / Real.pi : ℝ) ^ sigE K = (2 / Real.pi) ^ sigE K * 2 ^ sigE K := by
    rw [← mul_pow]; congr 1; ring
  have h6 : (6 / Real.pi : ℝ) ^ sigS K = (3 / Real.pi) ^ sigS K * 2 ^ sigS K := by
    rw [← mul_pow]; congr 1; ring
  have h22 : (2 : ℝ)⁻¹ ^ (sigE K + 2 * sigS K)
      = (2 ^ sigE K)⁻¹ * (2 ^ sigS K)⁻¹ * (2 ^ sigS K)⁻¹ := by
    rw [pow_add, two_mul, pow_add, inv_pow, inv_pow]; ring
  rw [Real.sqrt_div' _ hdF.le, h4, h6, h22, inv_pow]
  have h2e : (2 : ℝ) ^ sigE K ≠ 0 := by positivity
  have h2s : (2 : ℝ) ^ sigS K ≠ 0 := by positivity
  field_simp

/-- A subset of the model set of `Price.lean` is the image of a finite subset of `𝔞`. -/
theorem exists_lift {R : (K.K →+* ℂ) → ℝ} (S : Finset ℂ) (hS : (S : Set ℂ) ⊆ modelSet K.K 𝔞 R) :
    ∃ S' : Finset 𝔞, toPlane K 𝔞 S' = S ∧ S'.card = S.card ∧
      ∀ z ∈ S', mixedEmbedding K.K (z : K.K) ∈ box K R := by
  let f : {z // z ∈ S} → 𝔞 := fun z => ⟨⟨z.1, (hS z.2).1⟩, (hS z.2).2.1⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (fun y : 𝔞 => ((y : K.K) : ℂ)) hab
    exact this
  refine ⟨S.attach.image f, ?_, ?_, ?_⟩
  · ext w
    simp only [toPlane, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact z.2
    · intro hw
      exact ⟨f ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_attach]
  · intro z hz
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    intro w
    rw [normAtPlace_apply, ← norm_embedding_eq]
    exact (hS y.2).2.2 w.embedding

/-- **The proof of Theorem `nc:thm:main`** (last subsection of Section `nc:sec:proof`), for
balanced radii: from the lattice point count, the compactness step, the limit theorem
`nc:prop:limit` and Proposition N. The constant is `kappa_eq`. -/
theorem ncMainBalanced_of_limit {c : ℝ} (hsig : SignatureAgrees K) (h𝔞 : 𝔞 ≠ 0)
    (hbox : BoxCount K 𝔞 c) (h0 : Step0 K 𝔞 c) (hlim : PropLimit K 𝔞 c)
    (hN : PropositionN K 𝔞) : NcMainBalanced K 𝔞 c := by
  intro δ hδ τ₀ hτ0 hτ1
  by_contra hne
  push Not at hne
  choose R S hR hB hS hcard hdens hsmall using hne
  have hcov := covolA_pos K 𝔞 h𝔞
  have hv1 := volBox_one_pos K
  choose S' hS'1 hS'2 hS'3 using fun n => exists_lift K 𝔞 (S n) (hS n)
  have hW : ∀ n, 0 < WR K 𝔞 (R n) := fun n => div_pos (xR_pos K (hR n)) hcov
  -- `κ_K > 0`
  have hκ : 0 < kappa K := by
    rcases (kappa_nonneg K).lt_or_eq with h | h
    · exact h
    · have := hsmall 0
      rw [← h] at this
      simp only [mul_zero, zero_mul, zero_div] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg _))
  -- `x_n → ∞`
  obtain ⟨C, hC⟩ := hbox.1
  have hCn : ∀ n : ℕ, (n : ℝ) ≤ max C 1 * (1 + WR K 𝔞 (R n)) := by
    intro n
    obtain ⟨hfin, hle⟩ := hC (R n) (hR n) (hB n)
    have h1 : ((S' n).card : ℝ) ≤ ((modelSetK K 𝔞 (R n)).ncard : ℝ) := by
      have hsub : (((S' n).image fun z : 𝔞 => (z : K.K) : Finset K.K) : Set K.K)
          ⊆ modelSetK K 𝔞 (R n) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
        exact ⟨z.2, hS'3 n z hz⟩
      have h2 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective] at h2
      exact_mod_cast h2
    have h3 : (n : ℝ) ≤ (S' n).card := by rw [hS'2]; exact_mod_cast hcard n
    have h4 : C * (1 + WR K 𝔞 (R n)) ≤ max C 1 * (1 + WR K 𝔞 (R n)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hW n])
    linarith
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hxtop : Tendsto (fun n => xR K (R n)) atTop atTop := by
    have hlow : ∀ n : ℕ, covolA K 𝔞 * ((n : ℝ) / max C 1 + -1) ≤ xR K (R n) := by
      intro n
      have h1 : (n : ℝ) / max C 1 ≤ 1 + WR K 𝔞 (R n) := by
        rw [div_le_iff₀ hC1, mul_comm]; exact hCn n
      have h2 : xR K (R n) = covolA K 𝔞 * WR K 𝔞 (R n) := by
        unfold WR; field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) hcov.le
    refine tendsto_atTop_mono hlow ?_
    exact Tendsto.const_mul_atTop hcov
      (tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.atTop_div_const hC1))
  have hseq : IsBoxSeq K 𝔞 c R S' := ⟨fun n => ⟨hR n, hB n⟩, hxtop, hS'3⟩
  obtain ⟨φ, F, hφ, hFm, hF01, hFsupp, hFlim⟩ := h0 R S' hseq
  have hseqφ : IsBoxSeq K 𝔞 c (R ∘ φ) (S' ∘ φ) :=
    ⟨fun i => hseq.1 (φ i), hseq.2.1.comp hφ.tendsto_atTop, fun i => hseq.2.2 (φ i)⟩
  obtain ⟨hmass, hliminf⟩ := hlim (R ∘ φ) (S' ∘ φ) F hseqφ hFm hF01 hFsupp hFlim
  set A : ℝ := ∫ x, F x ∂(mG K 𝔞) with hAdef
  -- the density of the limit
  have hA : δ * volBox K (fun _ => 1) ≤ A := by
    refine ge_of_tendsto' hmass fun i => ?_
    simp only [Function.comp_apply]
    rw [le_div_iff₀ (hW (φ i)), hS'2]
    have h1 := hdens (φ i)
    rw [volBox_eq, mul_div_assoc] at h1
    unfold WR
    linarith
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos hδ hv1) hA
  obtain ⟨hN1, hN2⟩ := hN F hFm hF01 ⟨1, hFsupp⟩
  have hcInf : 0 < cInf K := by
    unfold cInf
    have := Real.pi_pos
    positivity
  have hmeas : ENNReal.ofReal (cInf K * A)
      ≤ typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) := by
    rw [ENNReal.ofReal_mul hcInf.le]
    exact (mul_le_mul_right hN2 _).trans hN1
  have hκeq := kappa_eq K 𝔞 hsig h𝔞
  set b : ℝ := betaK K / covolN K 𝔞 with hbdef
  have hbc : 0 < b * cInf K := by
    have h1 : 0 < b * cInf K * covolA K 𝔞 := hκeq ▸ hκ
    exact pos_of_mul_pos_left h1 hcov.le
  have hb : 0 < b := pos_of_mul_pos_left hbc hcInf.le
  set a : ℝ := (1 - τ₀ / 2) * (b * cInf K * A) with hadef
  have hP : 0 < b * cInf K * A := mul_pos hbc hApos
  have ha : ENNReal.ofReal a
      < ENNReal.ofReal b * typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) := by
    have h1 : ENNReal.ofReal a < ENNReal.ofReal (b * (cInf K * A)) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by rw [← mul_assoc]; exact hP)]
      rw [hadef, ← mul_assoc]
      nlinarith
    rw [ENNReal.ofReal_mul hb.le] at h1
    exact lt_of_lt_of_le h1 (mul_le_mul_right hmeas _)
  have hev := hliminf a ha
  -- the sequences
  set x : ℕ → ℝ := fun i => xR K (R (φ i)) with hxdef
  set s : ℕ → ℝ := fun i => ((S (φ i)).card : ℝ) with hsdef
  have hx : Tendsto x atTop atTop := hxtop.comp hφ.tendsto_atTop
  have hxpos : ∀ i, 0 < x i := fun i => xR_pos K (hR (φ i))
  set L : ℝ := A / covolA K 𝔞 with hLdef
  have hL : 0 < L := div_pos hApos hcov
  have hsx : Tendsto (fun i => s i / x i) atTop (𝓝 L) := by
    refine (hmass.div_const (covolA K 𝔞)).congr fun i => ?_
    simp only [Function.comp_apply, hsdef, hxdef]
    rw [hS'2]
    unfold WR
    have := (hxpos i).ne'
    simp only [hxdef] at this
    field_simp
  have hlog : Tendsto (fun i => Real.log (s i / x i)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hsx
  have hlogx : Tendsto (fun i => Real.log (x i)) atTop atTop := Real.tendsto_log_atTop.comp hx
  have hsxpos : ∀ᶠ i in atTop, 0 < s i / x i := hsx.eventually (lt_mem_nhds hL)
  have hlogxpos : ∀ᶠ i in atTop, 0 < Real.log (x i) := hlogx.eventually_gt_atTop 0
  have hratio : Tendsto (fun i => Real.log (s i) / Real.log (x i)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i => 1 + Real.log (s i / x i) / Real.log (x i)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hlog.div_atTop hlogx)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hsxpos, hlogxpos] with i h2 h3
    have hs0 : s i ≠ 0 := fun h => by rw [h, zero_div] at h2; exact lt_irrefl _ h2
    rw [Real.log_div hs0 (hxpos i).ne']
    field_simp
    ring
  have hq : Tendsto (fun i => s i / Real.sqrt (Real.log (s i)) / sa (x i)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun i => s i / x i * (Real.sqrt (Real.log (s i) / Real.log (x i)))⁻¹)
        atTop (𝓝 (L * (Real.sqrt 1)⁻¹)) :=
      hsx.mul (((Real.continuous_sqrt.tendsto 1).comp hratio).inv₀ (by simp))
    rw [Real.sqrt_one, inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hlogxpos] with i h3
    unfold sa
    rw [Real.sqrt_div' _ h3.le, inv_div, div_mul_div_comm, div_div_div_eq, mul_comm (x i)]
  -- the contradiction
  have hsa : ∀ᶠ i in atTop, 0 < sa (x i) := by
    filter_upwards [hlogxpos] with i h3
    exact div_pos (hxpos i) (Real.sqrt_pos.2 h3)
  have hfin : ∀ᶠ i in atTop,
      a ≤ (1 - τ₀) * kappa K * (s i / Real.sqrt (Real.log (s i)) / sa (x i)) := by
    filter_upwards [hev, hsa] with i h1 h2
    have h3 := hsmall (φ i)
    simp only [Function.comp_apply] at h1
    rw [hS'1] at h1
    have h4 : a * sa (x i) < (1 - τ₀) * kappa K * (s i / Real.sqrt (Real.log (s i))) := by
      rw [← mul_div_assoc]
      exact lt_of_le_of_lt h1 h3
    rw [← mul_div_assoc, le_div_iff₀ h2]
    exact h4.le
  have hle : a ≤ (1 - τ₀) * kappa K * L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hq.const_mul _) hfin
  have hfinal : (1 - τ₀) * kappa K * L = (1 - τ₀) * (b * cInf K * A) := by
    rw [hκeq, hLdef]
    field_simp
  rw [hfinal, hadef] at hle
  nlinarith

/-! ## The skeleton

The deductions between section-level statements that are not yet ported are named `Prop`s
(implications); each is the proof of one result of the paper. -/

/-- **Steps 1 to 3 of the proof of Proposition `nc:prop:limit`** (smoothing at level `k`,
Lemma `cm:lem:transfer`, the parameters, "most norms of the right type are distances"): the
limit theorem from Theorem E, Proposition F, Lemma T, the reduction lemma, the orbit count,
Lemma `nc:lem:fibreprops`(b), (c) and the lattice point count. To be ported from
`PartII/MainProof.lean` (`main_liminf`), `MainProofAux.lean`, `MainProofCounting.lean`. -/
def LimitStep (c : ℝ) : Prop :=
  TheoremE K 𝔞 → PropositionF K 𝔞 → LemmaT K 𝔞 c → ReductionLemma K 𝔞 → OrbitCount K 𝔞 →
    FibrePropsB K 𝔞 → FibrePropsC K 𝔞 → BoxCount K 𝔞 c → PropLimit K 𝔞 c

/-- **The proof of Lemma `nc:lem:T`** from Theorem `nc:thm:EQ` (inner approximation of an open
set by products of cells and compact open sets). -/
def LemmaTStep (c : ℝ) : Prop := TheoremEQ K 𝔞 c → LemmaT K 𝔞 c

/-- **The proof of Proposition `nc:prop:N`** from Theorem `nc:thm:NKinf` and
Lemma `nc:lem:fibreprops`(a) (density points, compact exhaustion, fibre averages). To be ported
from `PartII/Assembly.lean` (`propositionN_of_normKneserLevel`). -/
def PropNStep : Prop := NormKneserInf K 𝔞 → FibrePropsA K 𝔞 → PropositionN K 𝔞

/-- **The proof of Theorem `nc:thm:NKinf`**: induction over the infinite places of `F`, one
two-set inequality of Theorem `nc:lem:twoset` at each, starting from Theorem `cm:thm:NK` at the
finite places (and its transport from `𝒪_K` to `𝔞`). To be ported from
`PartII/NormKneser.lean` (`thm_NKinf_level`, `NormFactor.layerCake`) and `Assembly.lean`. -/
def NKinfStep : Prop :=
  TwoSetEuclidean → TwoSetLorentzian → TwoSetComplex → NormKneserLevel K → NormKneserInf K 𝔞

/-- **Theorem `nc:thm:main` (lower bound) for `K`, from the section-level results.** The
analogue of `PartII.MainProof.mainTheoremGauss_of_sections`. Proved here: the reduction to
balanced radii (`ncMainAt_of_balanced`), the contradiction argument and the constant
(`ncMainBalanced_of_limit`, `kappa_eq`). Hypotheses that are deductions still to be ported:
`LimitStep`. Hypotheses that are section-level results of the paper: all the others. -/
theorem ncMainAt_of_sections {c : ℝ} (hsig : SignatureAgrees K) (hbal : Balancing K c)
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
    (hstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LimitStep K 𝔞 c) :
    NcMainAt K :=
  ncMainAt_of_balanced K hbal fun 𝔞 h𝔞 =>
    ncMainBalanced_of_limit K 𝔞 hsig h𝔞 (hbox 𝔞 h𝔞) (h0 𝔞 h𝔞)
      (hstep 𝔞 h𝔞 (hE 𝔞 h𝔞) (hF 𝔞 h𝔞) (hT 𝔞 h𝔞) (hred 𝔞 h𝔞) (horb 𝔞 h𝔞) (hB 𝔞 h𝔞) (hC 𝔞 h𝔞)
        (hbox 𝔞 h𝔞))
      (hN 𝔞 h𝔞)

/-- The same, one level deeper: Lemma T from Theorem `nc:thm:EQ`, Proposition N from the norm
Kneser inequality, and that from the two-set inequalities at the infinite places and the norm
Kneser inequality at the finite places. -/
theorem ncMainAt_of_sections' {c : ℝ} (hsig : SignatureAgrees K) (hbal : Balancing K c)
    (hb : TwoSetLorentzian) (hc : TwoSetComplex) (hNK : NormKneserLevel K)
    (hbox : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → BoxCount K 𝔞 c)
    (h0 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → Step0 K 𝔞 c)
    (hE : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremE K 𝔞)
    (hF : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionF K 𝔞)
    (hEQ : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremEQ K 𝔞 c)
    (hred : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ReductionLemma K 𝔞)
    (horb : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → OrbitCount K 𝔞)
    (hA : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsA K 𝔞)
    (hB : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsB K 𝔞)
    (hC : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsC K 𝔞)
    (hstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LimitStep K 𝔞 c)
    (hTstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LemmaTStep K 𝔞 c)
    (hNstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropNStep K 𝔞)
    (hNKstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → NKinfStep K 𝔞) :
    NcMainAt K :=
  ncMainAt_of_sections K hsig hbal hbox h0 hE hF
    (fun 𝔞 h𝔞 => hNstep 𝔞 h𝔞 (hNKstep 𝔞 h𝔞 twoSetEuclidean hb hc hNK) (hA 𝔞 h𝔞))
    (fun 𝔞 h𝔞 => hTstep 𝔞 h𝔞 (hEQ 𝔞 h𝔞)) hred horb hB hC hstep

/-- Consequently `MS*(K, κ')` for every `κ' < κ_K` (`PartIII.msstar_of_ncMainAt`); with
`1.066 ≤ κ_K` this is the statement `OtherFields` of `Summary.lean` at `K`. -/
theorem msstar_of_sections {c : ℝ} (hsig : SignatureAgrees K) (hbal : Balancing K c)
    (hbox : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → BoxCount K 𝔞 c)
    (h0 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → Step0 K 𝔞 c)
    (hlim : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropLimit K 𝔞 c)
    (hN : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionN K 𝔞)
    {κ' : ℝ} (hκ' : κ' < kappa K) : MSstar K κ' :=
  msstar_of_ncMainAt K (ncMainAt_of_balanced K hbal fun 𝔞 h𝔞 =>
    ncMainBalanced_of_limit K 𝔞 hsig h𝔞 (hbox 𝔞 h𝔞) (h0 𝔞 h𝔞) (hlim 𝔞 h𝔞) (hN 𝔞 h𝔞)) hκ'

end

end PartIV
end ArithmeticRigidity

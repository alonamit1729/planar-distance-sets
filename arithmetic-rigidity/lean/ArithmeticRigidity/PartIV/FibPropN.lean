/-
# Part IV, Proposition `nc:prop:N` (Proposition N) for a general `K : CField`

Paper: `hexagon/part4.tex`, Section 8.4 (`nc:prop:N`), with Section `nc:sub:fibre`.
Port of `PartII/FibresProofs.lean` (`propositionN_of`, `starConvContinuous_proof`,
`densityPoints_proof`, `normKneserCompact_of_level`).

## Main results (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* `starConv_continuous`: `F ⋆ F̃` is continuous for `F : G → [0,1]` measurable with
  `m({F > 0}) < ∞`.
* `densityPoints`: the density-point step (for the group `G = K_ℝ × 𝔞̂`).
* `normKneserCompact_of_inf`: Theorem `nc:thm:NKinf` (`NormKneserInf`, sets of level `M`) gives
  the inequality for all compact subsets of `G` (compact exhaustion, `Z_j = Z + {0} × M_j 𝔞̂`).
* `propositionN_of`: `PropositionN K 𝔞` from `NormKneserInf K 𝔞`, `FibrePropsA K 𝔞` and the two
  facts of Section `nc:sub:fibre` named below.
* `propNStep_of`: the step `PropNStep K 𝔞` of `SettingMain.lean`, from the same two facts.

## Hypotheses (P): statements of the paper used in the proof of `nc:prop:N`, not proved here

* `RegularAE K 𝔞`: `𝗇_p`-almost every `δ ∈ 𝔫_{0,p}` lies in `N(𝔞_p) ∖ {δ : some δ_v = 0}`
  (part4.tex, after `nc:eq:sigmabox`: "the complement of `𝒟_Ψ` in `F_ℝ^• × supp 𝗇` is a null
  set, by Lemma `cm:lem:local`(d)").
* `SigmaBoxFinite K 𝔞`: `σ_{t,δ}(𝔅_c × 𝔞̂) < ∞` on `𝒟_Ψ` (`nc:eq:sigmabox`).
* `EuclidNonneg K`: `𝐍(w)_ρ ≥ 0` at a Euclidean place `ρ` (there `𝐍(w)_ρ = |w_σ|²`); for the
  model this says that the two extensions `σ_ρ, σ_ρ ∘ τ` of a Euclidean `ρ` are conjugate.
  It is proved in `FibAlgebra.lean` (`euclidNonneg`); it is kept as an explicit argument here
  so that this file does not depend on that one.

## ISSUES

1. **`PropNStep` as stated in `SettingMain.lean` omits two inputs.** The paper's proof of
   `nc:prop:N` (part4.tex, "Fibre averages") uses, besides `nc:thm:NKinf` and
   `nc:lem:fibreprops`(a): (i) that `𝐍(Z - Z) ∖ 𝒟_Ψ` is a null set ("this excludes a null
   set"), which is `RegularAE` plus the fact that coordinate hyperplanes of `F_ℝ` are null
   (proved here); (ii) that `Ψ_H` is the integral of an *integrable* function: `σ_{∞,t}` is an
   infinite measure, so `H = F ⋆ F̃` must vanish outside a box of finite `σ`-measure
   (`nc:eq:sigmabox`). In the Lean model `Psi` is a Bochner integral, which is `0` for a
   non-integrable function, so (ii) cannot be dropped. The paper says this implicitly
   (`Ψ_H` is only defined for `H` vanishing outside `𝔅_c × 𝔞̂`); no error in the paper.
2. `NormKneserInf` (ISSUES 9 of `SettingStatements.lean`) is used for the sets
   `Z + ({0} × M_j 𝔞̂)`, `Z` compact; these are compact and of level `M_j`.
3. In the density-point step the paper uses Lebesgue differentiation for the neighbourhoods
   `U_k(x)`; as in Part II we use continuity of `d ↦ m(A ∩ (A + d))`, Tonelli, Markov and
   Borel–Cantelli instead.
-/
import ArithmeticRigidity.PartIV.SettingMain

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace FibN

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## Instances -/

instance instBorelG : BorelSpace (G K 𝔞) := Prod.borelSpace

instance instBorelT : BorelSpace (mixedSpace K.F × NHat K 𝔞) := Prod.borelSpace

instance instHaarA : (haarA K 𝔞).IsAddHaarMeasure := by unfold haarA; infer_instance

instance instMGHaar : (mG K 𝔞).IsAddHaarMeasure := by
  unfold mG; exact Measure.prod.instIsAddHaarMeasure _ _

instance instMGSFinite : SFinite (mG K 𝔞) := by
  unfold mG; exact Measure.prod.instSFinite

instance instMGRegular : (mG K 𝔞).WeaklyRegular :=
  Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite (mG K 𝔞)

instance instMGRight : (mG K 𝔞).IsAddRightInvariant := inferInstance

instance instSnProb : IsProbabilityMeasure (sn K 𝔞) := by unfold sn; infer_instance

instance instTypeFin : IsFiniteMeasureOnCompacts (typeMeasure K 𝔞) := by
  unfold typeMeasure; exact Measure.prod.instIsFiniteMeasureOnCompacts _ _

variable {K 𝔞}

/-! ## `F ⋆ F̃` -/

section Star

variable {F : G K 𝔞 → ℝ}

theorem starConv_integrand_le (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (d u : G K 𝔞) :
    F u * F (u - d) ≤ Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ)) u := by
  by_cases hu : 0 < F u
  · have : F u * F (u - d) ≤ 1 * 1 :=
      mul_le_mul (h01 u).2 (h01 _).2 (h01 _).1 zero_le_one
    simpa [Set.indicator, hu] using this
  · have : F u = 0 := le_antisymm (not_lt.1 hu) (h01 u).1
    simp [Set.indicator, this]

theorem starConv_integrable (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG K 𝔞 {x | 0 < F x} < ⊤) (d : G K 𝔞) :
    Integrable (fun u => F u * F (u - d)) (mG K 𝔞) := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hind : Integrable (Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ))) (mG K 𝔞) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  refine Integrable.mono' hind
    (hF.mul (hF.comp (measurable_sub_const d))).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h01 u).1 (h01 _).1)]
  exact starConv_integrand_le h01 d u

theorem starConv_nonneg (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (d : G K 𝔞) : 0 ≤ starConv K 𝔞 F d :=
  integral_nonneg fun u => mul_nonneg (h01 u).1 (h01 _).1

theorem starConv_le (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG K 𝔞 {x | 0 < F x} < ⊤) (d : G K 𝔞) :
    starConv K 𝔞 F d ≤ (mG K 𝔞).real {x | 0 < F x} := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hind : Integrable (Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ))) (mG K 𝔞) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  have := integral_mono (starConv_integrable hF h01 hfin d) hind
    (fun u => starConv_integrand_le h01 d u)
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at this
  exact this

theorem starConv_pos (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG K 𝔞 {x | 0 < F x} < ⊤) {τ : ℝ} (hτ : 0 < τ) (d : G K 𝔞)
    (h : 0 < mG K 𝔞 ({x | τ ≤ F x} ∩ (fun u : G K 𝔞 => u - d) ⁻¹' {x | τ ≤ F x})) :
    0 < starConv K 𝔞 F d := by
  unfold starConv
  rw [integral_pos_iff_support_of_nonneg (fun u => mul_nonneg (h01 u).1 (h01 _).1)
    (starConv_integrable hF h01 hfin d)]
  refine lt_of_lt_of_le h (measure_mono ?_)
  rintro u ⟨hu1, hu2⟩
  have h1 : τ ≤ F u := hu1
  have h2 : τ ≤ F (u - d) := hu2
  exact (mul_pos (hτ.trans_le h1) (hτ.trans_le h2)).ne'

theorem integrable_of_01 (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG K 𝔞 {x | 0 < F x} < ⊤) : Integrable F (mG K 𝔞) := by
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  have hind : Integrable (Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ))) (mG K 𝔞) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  refine Integrable.mono' hind hF.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 u).1]
  by_cases hu : 0 < F u
  · simpa [Set.indicator, hu] using (h01 u).2
  · have : F u = 0 := le_antisymm (not_lt.1 hu) (h01 u).1
    simp [Set.indicator, this]

/-- `F ⋆ F̃` is continuous, for `F : G → [0,1]` measurable with `m({F > 0}) < ∞`
(part4.tex, "The inequality for measurable functions"). -/
theorem starConv_continuous (hF : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hfin : mG K 𝔞 {x | 0 < F x} < ⊤) : Continuous (starConv K 𝔞 F) := by
  have hFi : Integrable F (mG K 𝔞) := integrable_of_01 hF h01 hfin
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨g, hg, hgi⟩ := hFi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hbound : ∀ d u : G K 𝔞, ‖F u * g (u - d)‖ ≤ ‖F u‖ * ‖g‖ := fun d u => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  have hmeas : ∀ d : G K 𝔞, AEStronglyMeasurable (fun u => F u * g (u - d)) (mG K 𝔞) := fun d =>
    (hF.mul (g.continuous.measurable.comp (measurable_sub_const d))).aestronglyMeasurable
  refine ⟨fun d => ∫ u, F u * g (u - d) ∂(mG K 𝔞), ?_, fun d => hεU ?_⟩
  · refine continuous_of_dominated (bound := fun u => ‖F u‖ * ‖g‖) hmeas
      (fun d => ae_of_all _ (hbound d)) (hFi.norm.mul_const _) (ae_of_all _ fun u => ?_)
    exact continuous_const.mul (g.continuous.comp (continuous_const.sub continuous_id))
  · have hi1 := starConv_integrable hF h01 hfin d
    have hi2 : Integrable (fun u => F u * g (u - d)) (mG K 𝔞) :=
      Integrable.mono' (hFi.norm.mul_const ‖g‖) (hmeas d) (ae_of_all _ (hbound d))
    have hi3 : Integrable (fun u => ‖F (u - d) - g (u - d)‖) (mG K 𝔞) :=
      (hFi.sub hgi).norm.comp_sub_right d
    rw [Real.dist_eq]
    unfold starConv
    rw [← integral_sub hi1 hi2]
    calc |∫ u, (F u * F (u - d) - F u * g (u - d)) ∂(mG K 𝔞)|
        ≤ ∫ u, ‖F (u - d) - g (u - d)‖ ∂(mG K 𝔞) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hi3 (ae_of_all _ fun u => ?_)
          rw [← mul_sub, norm_mul]
          have h1 : ‖F u‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (h01 u).1]; exact (h01 u).2
          calc ‖F u‖ * ‖F (u - d) - g (u - d)‖ ≤ 1 * ‖F (u - d) - g (u - d)‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = ‖F (u - d) - g (u - d)‖ := one_mul _
      _ = ∫ u, ‖F u - g u‖ ∂(mG K 𝔞) :=
        integral_sub_right_eq_self (fun u => ‖F u - g u‖) d
      _ ≤ ε / 2 := hg
      _ < ε := half_lt_self hε

end Star

/-! ## Density points -/

/-- `m(A ∖ (A - v))` is small for `v` close to `0`. -/
theorem exists_nhds_diff_small {A : Set (G K 𝔞)} (hA : MeasurableSet A) (hAfin : mG K 𝔞 A < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (G K 𝔞), IsOpen U ∧ (0 : G K 𝔞) ∈ U ∧ mG K 𝔞 U ≠ ⊤ ∧
      ∀ v ∈ U, mG K 𝔞 (A \ {x | x + v ∈ A}) ≤ ENNReal.ofReal δ := by
  set F : G K 𝔞 → ℝ := A.indicator fun _ => (1 : ℝ) with hFdef
  have hF : Measurable F := measurable_const.indicator hA
  have h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hFdef, hx]
  have hpos : {x | 0 < F x} = A := by
    ext x; by_cases hx : x ∈ A <;> simp [hFdef, Set.indicator, hx]
  have hfin : mG K 𝔞 {x | 0 < F x} < ⊤ := by rw [hpos]; exact hAfin
  have hc : Continuous (starConv K 𝔞 F) := starConv_continuous hF h01 hfin
  have hval : ∀ v : G K 𝔞, starConv K 𝔞 F (-v) = (mG K 𝔞).real (A ∩ {x | x + v ∈ A}) := by
    intro v
    have hT : MeasurableSet {x : G K 𝔞 | x + v ∈ A} := (measurable_add_const v) hA
    unfold starConv
    have : (fun u : G K 𝔞 => F u * F (u - -v))
        = (A ∩ {x | x + v ∈ A}).indicator fun _ => (1 : ℝ) := by
      funext u
      rw [sub_neg_eq_add]
      by_cases h1 : u ∈ A <;> by_cases h2 : u + v ∈ A <;>
        simp [hFdef, Set.indicator, h1, h2]
    rw [this, integral_indicator (hA.inter hT), setIntegral_const, smul_eq_mul, mul_one]
  have hval0 : starConv K 𝔞 F 0 = (mG K 𝔞).real A := by
    have := hval 0
    simpa using this
  have hc0 : ContinuousAt (fun v : G K 𝔞 => starConv K 𝔞 F (-v)) 0 :=
    (hc.comp continuous_neg).continuousAt
  have hev : ∀ᶠ v in 𝓝 (0 : G K 𝔞),
      dist (starConv K 𝔞 F (-v)) (starConv K 𝔞 F (-0)) < δ :=
    Metric.tendsto_nhds.1 hc0 δ hδ
  obtain ⟨K0, hK0, hK0n⟩ := exists_compact_mem_nhds (0 : G K 𝔞)
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 (Filter.inter_mem hev hK0n)
  refine ⟨U, hUo, hU0, (lt_of_le_of_lt (measure_mono fun v hv => (hUsub hv).2)
    hK0.measure_lt_top).ne, fun v hv => ?_⟩
  have hd : dist (starConv K 𝔞 F (-v)) (starConv K 𝔞 F (-0)) < δ := (hUsub hv).1
  rw [neg_zero, hval0, hval, Real.dist_eq] at hd
  have hT : MeasurableSet {x : G K 𝔞 | x + v ∈ A} := (measurable_add_const v) hA
  have hsplit : mG K 𝔞 (A ∩ {x | x + v ∈ A}) + mG K 𝔞 (A \ {x | x + v ∈ A}) = mG K 𝔞 A :=
    measure_inter_add_sdiff A hT
  have hfin1 : mG K 𝔞 (A ∩ {x | x + v ∈ A}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hAfin).ne
  have hfin2 : mG K 𝔞 (A \ {x | x + v ∈ A}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hAfin).ne
  have hreal : (mG K 𝔞).real (A ∩ {x | x + v ∈ A}) + (mG K 𝔞).real (A \ {x | x + v ∈ A})
      = (mG K 𝔞).real A := by
    unfold Measure.real
    rw [← ENNReal.toReal_add hfin1 hfin2, hsplit]
  have hle : (mG K 𝔞).real (A \ {x | x + v ∈ A}) ≤ δ := by
    have := (abs_lt.1 hd).1
    linarith
  calc mG K 𝔞 (A \ {x | x + v ∈ A})
      = ENNReal.ofReal ((mG K 𝔞).real (A \ {x | x + v ∈ A})) :=
        (ENNReal.ofReal_toReal hfin2).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hle

/-- The measure of the set of points of `A` that are bad for `U`. -/
theorem measure_bad_le {A U : Set (G K 𝔞)} (hA : MeasurableSet A) (hU : MeasurableSet U)
    (hU0 : mG K 𝔞 U ≠ 0) (hUtop : mG K 𝔞 U ≠ ⊤) {δ : ℝ≥0∞}
    (hδ : ∀ v ∈ U, mG K 𝔞 (A \ {x | x + v ∈ A}) ≤ δ) :
    MeasurableSet {x : G K 𝔞 | x ∈ A ∧ mG K 𝔞 U / 2 ≤ mG K 𝔞 (U ∩ {v | x + v ∉ A})} ∧
      mG K 𝔞 {x : G K 𝔞 | x ∈ A ∧ mG K 𝔞 U / 2 ≤ mG K 𝔞 (U ∩ {v | x + v ∉ A})} ≤ 2 * δ := by
  let Φ : G K 𝔞 × G K 𝔞 → ℝ≥0∞ := fun z =>
    A.indicator 1 z.1 * (U.indicator 1 z.2 * Aᶜ.indicator 1 (z.1 + z.2))
  have hΦ : Measurable Φ :=
    ((measurable_one.indicator hA).comp measurable_fst).mul
      (((measurable_one.indicator hU).comp measurable_snd).mul
        ((measurable_one.indicator hA.compl).comp (measurable_fst.add measurable_snd)))
  have hg : Measurable fun x : G K 𝔞 => ∫⁻ v, Φ (x, v) ∂(mG K 𝔞) := hΦ.lintegral_prod_right'
  have hin1 : ∀ x : G K 𝔞, ∫⁻ v, Φ (x, v) ∂(mG K 𝔞)
      = A.indicator (fun x => mG K 𝔞 (U ∩ {v | x + v ∉ A})) x := by
    intro x
    have hT : MeasurableSet {v : G K 𝔞 | x + v ∉ A} := (measurable_const_add x) hA.compl
    by_cases hx : x ∈ A
    · have : (fun v : G K 𝔞 => Φ (x, v)) = (U ∩ {v | x + v ∉ A}).indicator 1 := by
        funext v
        by_cases h1 : v ∈ U <;> by_cases h2 : x + v ∈ A <;> simp [Φ, Set.indicator, hx, h1, h2]
      rw [this, lintegral_indicator_one (hU.inter hT)]
      simp [Set.indicator, hx]
    · simp [Φ, Set.indicator, hx]
  have hin2 : ∀ v : G K 𝔞, ∫⁻ x, Φ (x, v) ∂(mG K 𝔞) ≤ U.indicator (fun _ => δ) v := by
    intro v
    have hT : MeasurableSet {x : G K 𝔞 | x + v ∈ A} := (measurable_add_const v) hA
    by_cases hv : v ∈ U
    · have : (fun x : G K 𝔞 => Φ (x, v)) = (A \ {x | x + v ∈ A}).indicator 1 := by
        funext x
        by_cases h1 : x ∈ A <;> by_cases h2 : x + v ∈ A <;> simp [Φ, Set.indicator, hv, h1, h2]
      rw [this, lintegral_indicator_one (hA.diff hT)]
      simpa [Set.indicator, hv] using hδ v hv
    · simp [Φ, Set.indicator, hv]
  have htot : ∫⁻ x, ∫⁻ v, Φ (x, v) ∂(mG K 𝔞) ∂(mG K 𝔞) ≤ δ * mG K 𝔞 U := by
    rw [lintegral_lintegral_swap (f := fun x v => Φ (x, v)) hΦ.aemeasurable]
    calc ∫⁻ v, ∫⁻ x, Φ (x, v) ∂(mG K 𝔞) ∂(mG K 𝔞)
        ≤ ∫⁻ v, U.indicator (fun _ => δ) v ∂(mG K 𝔞) := lintegral_mono hin2
      _ = δ * mG K 𝔞 U := by rw [lintegral_indicator hU, setLIntegral_const]
  have hc0 : mG K 𝔞 U / 2 ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, hU0]
  have hset : {x : G K 𝔞 | x ∈ A ∧ mG K 𝔞 U / 2 ≤ mG K 𝔞 (U ∩ {v | x + v ∉ A})}
      = {x : G K 𝔞 | mG K 𝔞 U / 2 ≤ ∫⁻ v, Φ (x, v) ∂(mG K 𝔞)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hin1]
    by_cases hx : x ∈ A
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hc0]
  rw [hset]
  refine ⟨measurableSet_le measurable_const hg, ?_⟩
  have hmarkov := mul_meas_ge_le_lintegral (μ := mG K 𝔞) hg (mG K 𝔞 U / 2)
  have h1 : mG K 𝔞 U / 2 * mG K 𝔞 {x : G K 𝔞 | mG K 𝔞 U / 2 ≤ ∫⁻ v, Φ (x, v) ∂(mG K 𝔞)}
      ≤ δ * mG K 𝔞 U := hmarkov.trans htot
  have h2 : mG K 𝔞 U * mG K 𝔞 {x : G K 𝔞 | mG K 𝔞 U / 2 ≤ ∫⁻ v, Φ (x, v) ∂(mG K 𝔞)}
      ≤ mG K 𝔞 U * (2 * δ) := by
    calc mG K 𝔞 U * mG K 𝔞 {x : G K 𝔞 | mG K 𝔞 U / 2 ≤ ∫⁻ v, Φ (x, v) ∂(mG K 𝔞)}
        = 2 * (mG K 𝔞 U / 2 *
            mG K 𝔞 {x : G K 𝔞 | mG K 𝔞 U / 2 ≤ ∫⁻ v, Φ (x, v) ∂(mG K 𝔞)}) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * (δ * mG K 𝔞 U) := mul_le_mul_right h1 2
      _ = mG K 𝔞 U * (2 * δ) := by ring
  exact (ENNReal.mul_le_mul_iff_right hU0 hUtop).1 h2

/-- **Density points** (first step of the proof of Proposition `nc:prop:N`): a measurable set
`A` of finite measure contains a measurable `A'` of full measure in `A` with
`m(A ∩ (A + d)) > 0` for all `d ∈ A' - A'`. -/
theorem densityPoints (A : Set (G K 𝔞)) (hA : MeasurableSet A) (hAfin : mG K 𝔞 A < ⊤) :
    ∃ A' : Set (G K 𝔞), A' ⊆ A ∧ MeasurableSet A' ∧ mG K 𝔞 (A \ A') = 0 ∧
      ∀ x ∈ A', ∀ x' ∈ A', 0 < mG K 𝔞 (A ∩ (fun u : G K 𝔞 => u - (x - x')) ⁻¹' A) := by
  have hex : ∀ k : ℕ, ∃ U : Set (G K 𝔞), IsOpen U ∧ (0 : G K 𝔞) ∈ U ∧ mG K 𝔞 U ≠ ⊤ ∧
      ∀ v ∈ U, mG K 𝔞 (A \ {x | x + v ∈ A}) ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := fun k =>
    exists_nhds_diff_small hA hAfin (by positivity)
  choose U hUo hU0 hUtop hUδ using hex
  have hUpos : ∀ k, mG K 𝔞 (U k) ≠ 0 := fun k =>
    ((hUo k).measure_pos (mG K 𝔞) ⟨0, hU0 k⟩).ne'
  let B : ℕ → Set (G K 𝔞) := fun k =>
    {x : G K 𝔞 | x ∈ A ∧ mG K 𝔞 (U k) / 2 ≤ mG K 𝔞 (U k ∩ {v | x + v ∉ A})}
  have hB : ∀ k, MeasurableSet (B k) ∧
      mG K 𝔞 (B k) ≤ 2 * ENNReal.ofReal (((1 : ℝ) / 2) ^ k) :=
    fun k => measure_bad_le hA (hUo k).measurableSet (hUpos k) (hUtop k) (hUδ k)
  have hsum : ∑' k, mG K 𝔞 (B k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => (hB k).2)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      summable_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hnull : mG K 𝔞 (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero hsum
  refine ⟨A \ limsup B atTop, Set.sdiff_subset,
    hA.diff (MeasurableSet.measurableSet_limsup fun k => (hB k).1), ?_, ?_⟩
  · refine measure_mono_null ?_ hnull
    rintro x ⟨hxA, hx⟩
    by_contra hxl
    exact hx ⟨hxA, hxl⟩
  · rintro x ⟨hxA, hx⟩ x' ⟨hx'A, hx'⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hx hx'
    obtain ⟨k, hk, hk'⟩ := (hx.and hx').exists
    have hlt : mG K 𝔞 (U k ∩ {v | x + v ∉ A}) < mG K 𝔞 (U k) / 2 := by
      by_contra h; exact hk ⟨hxA, not_lt.1 h⟩
    have hlt' : mG K 𝔞 (U k ∩ {v | x' + v ∉ A}) < mG K 𝔞 (U k) / 2 := by
      by_contra h; exact hk' ⟨hx'A, not_lt.1 h⟩
    have hgood : 0 < mG K 𝔞 {v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A} := by
      by_contra h0
      have h0' : mG K 𝔞 {v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A} = 0 :=
        le_antisymm (not_lt.1 h0) bot_le
      have hcov : U k ⊆ {v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A}
          ∪ (U k ∩ {v | x + v ∉ A}) ∪ (U k ∩ {v | x' + v ∉ A}) := by
        intro v hv
        by_cases h1 : x + v ∈ A
        · by_cases h2 : x' + v ∈ A
          · exact Or.inl (Or.inl ⟨h1, h2⟩)
          · exact Or.inr ⟨hv, h2⟩
        · exact Or.inl (Or.inr ⟨hv, h1⟩)
      have : mG K 𝔞 (U k) < mG K 𝔞 (U k) :=
        calc mG K 𝔞 (U k) ≤ mG K 𝔞 ({v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A}
              ∪ (U k ∩ {v | x + v ∉ A}) ∪ (U k ∩ {v | x' + v ∉ A})) := measure_mono hcov
          _ ≤ mG K 𝔞 {v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A} + mG K 𝔞 (U k ∩ {v | x + v ∉ A})
              + mG K 𝔞 (U k ∩ {v | x' + v ∉ A}) :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
          _ = mG K 𝔞 (U k ∩ {v | x + v ∉ A}) + mG K 𝔞 (U k ∩ {v | x' + v ∉ A}) := by
            rw [h0', zero_add]
          _ < mG K 𝔞 (U k) / 2 + mG K 𝔞 (U k) / 2 := ENNReal.add_lt_add hlt hlt'
          _ = mG K 𝔞 (U k) := ENNReal.add_halves _
      exact lt_irrefl _ this
    have hsub : {v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A}
        ⊆ (fun v : G K 𝔞 => x + v) ⁻¹' (A ∩ (fun u : G K 𝔞 => u - (x - x')) ⁻¹' A) := by
      rintro v ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show x + v - (x - x') ∈ A
      have : x + v - (x - x') = x' + v := by abel
      rw [this]; exact h2
    calc 0 < mG K 𝔞 {v : G K 𝔞 | x + v ∈ A ∧ x' + v ∈ A} := hgood
      _ ≤ mG K 𝔞 ((fun v : G K 𝔞 => x + v) ⁻¹'
            (A ∩ (fun u : G K 𝔞 => u - (x - x')) ⁻¹' A)) := measure_mono hsub
      _ = mG K 𝔞 (A ∩ (fun u : G K 𝔞 => u - (x - x')) ⁻¹' A) :=
        measure_preimage_add (mG K 𝔞) x _

/-! ## Compact exhaustion: `NormKneserInf` for all compact sets -/

/-- `Z + ({0} × M 𝔞̂)`. -/
def thicken (Z : Set (G K 𝔞)) (M : ℕ) : Set (G K 𝔞) :=
  {x | ∃ a ∈ Z, ∃ y : AHat K 𝔞, x = (a.1, a.2 + M • y)}

theorem isCompact_thicken {Z : Set (G K 𝔞)} (hZ : IsCompact Z) (M : ℕ) :
    IsCompact (thicken Z M) := by
  have : thicken Z M
      = (fun q : G K 𝔞 × AHat K 𝔞 => ((q.1.1, q.1.2 + M • q.2) : G K 𝔞)) ''
          (Z ×ˢ (Set.univ : Set (AHat K 𝔞))) := by
    ext x
    constructor
    · rintro ⟨a, ha, y, rfl⟩; exact ⟨(a, y), ⟨ha, trivial⟩, rfl⟩
    · rintro ⟨⟨a, y⟩, ⟨ha, -⟩, rfl⟩; exact ⟨a, ha, y, rfl⟩
  rw [this]
  refine (hZ.prod isCompact_univ).image ?_
  exact (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).add (continuous_snd.const_smul M))

theorem subset_thicken (Z : Set (G K 𝔞)) (M : ℕ) : Z ⊆ thicken Z M :=
  fun a ha => ⟨a, ha, 0, by simp⟩

theorem levelSetG_thicken (Z : Set (G K 𝔞)) (M : ℕ) : LevelSetG K 𝔞 M (thicken Z M) := by
  intro w x y
  constructor
  · rintro ⟨a, ha, y', h⟩
    refine ⟨a, ha, y' - y, ?_⟩
    have h1 : w = a.1 := (Prod.ext_iff.1 h).1
    have h2 : x + M • y = a.2 + M • y' := (Prod.ext_iff.1 h).2
    refine Prod.ext h1 ?_
    show x = a.2 + M • (y' - y)
    rw [smul_sub, ← add_sub_assoc, ← h2, add_sub_cancel_right]
  · rintro ⟨a, ha, y', h⟩
    refine ⟨a, ha, y' + y, ?_⟩
    have h1 : w = a.1 := (Prod.ext_iff.1 h).1
    have h2 : x = a.2 + M • y' := (Prod.ext_iff.1 h).2
    refine Prod.ext h1 ?_
    show x + M • y = a.2 + M • (y' + y)
    rw [h2, smul_add, add_assoc]

theorem thicken_anti (Z : Set (G K 𝔞)) {M M' : ℕ} (h : M ∣ M') :
    thicken Z M' ⊆ thicken Z M := by
  obtain ⟨q, rfl⟩ := h
  rintro _ ⟨a, ha, y, rfl⟩
  exact ⟨a, ha, q • y, by rw [mul_smul]⟩

/-- `M_j = (j!)^j`. -/
def Mj (j : ℕ) : ℕ := j.factorial ^ j

theorem Mj_pos (j : ℕ) : 1 ≤ Mj j := Nat.one_le_pow _ _ (Nat.factorial_pos j)

theorem Mj_dvd {i j : ℕ} (h : i ≤ j) : Mj i ∣ Mj j :=
  (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial h) i).trans (pow_dvd_pow _ h)

theorem tendsto_norm_Mj (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun j : ℕ => ‖((Mj j : ℕ) : ℤ_[p])‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨max p n, fun j hj => ?_⟩
  have hpj : p ≤ j := le_trans (le_max_left _ _) hj
  have hnj : n ≤ j := le_trans (le_max_right _ _) hj
  have hd : p ^ n ∣ Mj j :=
    (pow_dvd_pow p hnj).trans (pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp.out).2 hpj) j)
  have hd' : (p : ℤ_[p]) ^ n ∣ ((Mj j : ℕ) : ℤ_[p]) := by
    have := Nat.cast_dvd_cast (α := ℤ_[p]) hd
    rwa [Nat.cast_pow] at this
  have hle : ‖((Mj j : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact hd'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt hle ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn

theorem continuous_evalAt (L : Type*) [Field L] [NumberField L] (φ : L →+* ℂ) :
    Continuous fun x : mixedSpace L => evalAt L x φ := by
  unfold evalAt
  split_ifs with h h'
  · exact Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd
  · exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd)

theorem continuous_normInf (K : CField) : Continuous (normInf K) := by
  unfold normInf
  refine Continuous.prodMk (continuous_pi fun ρ => ?_) (continuous_pi fun ρ => ?_)
  · exact Complex.continuous_re.comp ((continuous_evalAt _ _).mul (continuous_evalAt _ _))
  · exact (continuous_evalAt _ _).mul (continuous_evalAt _ _)

theorem continuous_normHatP (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (p : ℕ) [Fact p.Prime] : Continuous (normHatP K 𝔞 p) := by
  unfold normHatP
  split_ifs with h
  · exact h.choose_spec.1
  · exact continuous_const

theorem continuous_normHat (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    Continuous (normHat K 𝔞) := by
  unfold normHat
  exact ((continuous_normInf K).comp continuous_fst).prodMk
    (continuous_pi fun p => (continuous_normHatP K 𝔞 p).comp
      ((continuous_apply p).comp continuous_snd))

/-- **Compact exhaustion** (second step of the proof of Proposition `nc:prop:N`): Theorem
`nc:thm:NKinf` for sets of level `M` gives `(Leb × 𝗇)(𝐍(Z - Z)) ≥ c_∞ m(Z)` for every compact
`Z ⊆ G`. -/
theorem normKneserCompact_of_inf (h : NormKneserInf K 𝔞) (Z : Set (G K 𝔞)) (hZ : IsCompact Z) :
    ENNReal.ofReal (cInf K) * mG K 𝔞 Z ≤ typeMeasure K 𝔞 (normHat K 𝔞 '' (Z - Z)) := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  let E : ℕ → Set (mixedSpace K.F × NHat K 𝔞) := fun j =>
    normHat K 𝔞 '' (thicken Z (Mj j) - thicken Z (Mj j))
  have hall : ∀ j, IsCompact (E j) ∧
      ENNReal.ofReal (cInf K) * mG K 𝔞 (thicken Z (Mj j)) ≤ typeMeasure K 𝔞 (E j) := fun j =>
    h (Mj j) _ (Mj_pos j) (isCompact_thicken hZ _) (hne.mono (subset_thicken Z _))
      (levelSetG_thicken Z _)
  have hbound : ∀ j, ENNReal.ofReal (cInf K) * mG K 𝔞 Z ≤ typeMeasure K 𝔞 (E j) := fun j =>
    (mul_le_mul_right (measure_mono (subset_thicken Z (Mj j))) _).trans (hall j).2
  have hanti : Antitone E := fun i j hij =>
    Set.image_mono (Set.sub_subset_sub (thicken_anti Z (Mj_dvd hij)) (thicken_anti Z (Mj_dvd hij)))
  have hcomp : ∀ j, IsCompact (E j) := fun j => (hall j).1
  have hlim := tendsto_measure_iInter_atTop (μ := typeMeasure K 𝔞)
    (fun n => (hcomp n).isClosed.measurableSet.nullMeasurableSet) hanti
    ⟨0, (hcomp 0).measure_lt_top.ne⟩
  have h1 : ENNReal.ofReal (cInf K) * mG K 𝔞 Z ≤ typeMeasure K 𝔞 (⋂ n, E n) :=
    ge_of_tendsto' hlim hbound
  refine h1.trans (measure_mono fun x hx => ?_)
  rw [Set.mem_iInter] at hx
  have hw : ∀ j, ∃ a ∈ Z, ∃ b ∈ Z, ∃ z : AHat K 𝔞,
      x = normHat K 𝔞 ((a.1 - b.1, a.2 - b.2 + Mj j • z) : G K 𝔞) := by
    intro j
    obtain ⟨_, hd, rfl⟩ := hx j
    obtain ⟨_, ⟨a, ha, y, rfl⟩, _, ⟨b, hb, y', rfl⟩, rfl⟩ := Set.mem_sub.1 hd
    refine ⟨a, ha, b, hb, y - y', ?_⟩
    congr 1
    refine Prod.ext rfl ?_
    show a.2 + Mj j • y - (b.2 + Mj j • y') = a.2 - b.2 + Mj j • (y - y')
    rw [smul_sub]; abel
  choose a ha b hb z hz using hw
  obtain ⟨q, hq, φ, hφ, hlimq⟩ := (hZ.prod hZ).tendsto_subseq
    (x := fun j => (a j, b j)) (fun j => ⟨ha j, hb j⟩)
  refine ⟨q.1 - q.2, Set.sub_mem_sub hq.1 hq.2, ?_⟩
  have hsub : Tendsto (fun j : ℕ => a (φ j) - b (φ j)) atTop (𝓝 (q.1 - q.2)) :=
    ((continuous_fst.sub continuous_snd).tendsto q).comp hlimq
  have hzero : Tendsto (fun j : ℕ => Mj (φ j) • z (φ j)) atTop (𝓝 (0 : AHat K 𝔞)) := by
    rw [tendsto_pi_nhds]
    intro p
    rw [tendsto_pi_nhds]
    intro i
    have hn : Tendsto (fun j : ℕ => ‖((Mj (φ j) : ℕ) : ℤ_[(p : ℕ)])‖) atTop (𝓝 0) :=
      (tendsto_norm_Mj (p : ℕ)).comp hφ.tendsto_atTop
    have aux : Tendsto (fun j : ℕ => ((Mj (φ j) : ℕ) : ℤ_[(p : ℕ)]) * z (φ j) p i) atTop
        (𝓝 0) :=
      squeeze_zero_norm (fun j => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hn
    convert aux using 1
    funext j
    simp
  have hd : Tendsto (fun j : ℕ => (((a (φ j)).1 - (b (φ j)).1,
      (a (φ j)).2 - (b (φ j)).2 + Mj (φ j) • z (φ j)) : G K 𝔞)) atTop (𝓝 (q.1 - q.2)) := by
    have := hsub.add ((tendsto_const_nhds (x := (0 : mixedSpace K.K))).prodMk_nhds hzero)
    rw [show ((0 : mixedSpace K.K), (0 : AHat K 𝔞)) = (0 : G K 𝔞) from rfl, add_zero] at this
    convert this using 1
    funext j
    refine Prod.ext ?_ ?_ <;> simp
  have h3 : Tendsto (fun _ : ℕ => x) atTop (𝓝 (normHat K 𝔞 (q.1 - q.2))) := by
    have := ((continuous_normHat K 𝔞).tendsto _).comp hd
    convert this using 1
    funext j
    exact hz (φ j)
  exact tendsto_nhds_unique h3 tendsto_const_nhds

/-! ## The hypotheses of Section `nc:sub:fibre` -/

variable (K 𝔞)

/-- **(P), part4.tex after `nc:eq:sigmabox`** ("the complement of `𝒟_Ψ` in
`F_ℝ^• × supp 𝗇` is a null set for `Leb × 𝗇`, by Lemma `cm:lem:local`(d)"), the finite part:
`𝗇_p`-almost every `δ` lies in `N(𝔞_p)` and has `δ_v ≠ 0` for all `v ∣ p`. -/
def RegularAE : Prop := ∀ p : Nat.Primes, snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0

/-- **(P), `nc:eq:sigmabox`**: boxes have finite fibre measure,
`σ_{t,δ}(𝔅_c × 𝔞̂) < ∞` for `(t, δ) ∈ 𝒟_Ψ`. -/
def SigmaBoxFinite : Prop :=
  ∀ x ∈ typeDomain K 𝔞, ∀ c : ℝ, sigma K 𝔞 x (boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞))) < ⊤

/-- `𝐍(w)_ρ ≥ 0` at a Euclidean place `ρ` (there `𝐍(w)_ρ = |w_σ|²`). Proved in
`FibAlgebra.lean` (`euclidNonneg`). -/
def EuclidNonneg (K : CField) : Prop :=
  ∀ (w : mixedSpace K.K) (ρ : InfinitePlace K.F) (h : IsEuclidean K ρ),
    0 ≤ (normInf K w).1 ⟨ρ, h.1⟩

variable {K 𝔞}

/-! ## Null sets -/

theorem volume_normAtPlace_zero (ρ : InfinitePlace K.F) :
    volume {t : mixedSpace K.F | normAtPlace ρ t = 0} = 0 := by
  rcases ρ.isReal_or_isComplex with h | h
  · have hsub : {t : mixedSpace K.F | normAtPlace ρ t = 0}
        ⊆ {f : {w : InfinitePlace K.F // IsReal w} → ℝ | f ⟨ρ, h⟩ = 0} ×ˢ Set.univ := by
      intro t ht
      refine ⟨?_, trivial⟩
      have ht' : normAtPlace ρ t = 0 := ht
      rw [normAtPlace_apply_of_isReal h] at ht'
      exact norm_eq_zero.1 ht'
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi, Measure.pi_hyperplane, zero_mul]
  · have hsub : {t : mixedSpace K.F | normAtPlace ρ t = 0}
        ⊆ Set.univ ×ˢ {f : {w : InfinitePlace K.F // IsComplex w} → ℂ | f ⟨ρ, h⟩ = 0} := by
      intro t ht
      refine ⟨trivial, ?_⟩
      have ht' : normAtPlace ρ t = 0 := ht
      rw [normAtPlace_apply_of_isComplex h] at ht'
      exact norm_eq_zero.1 ht'
    refine measure_mono_null hsub ?_
    have h0 : (volume : Measure ({w : InfinitePlace K.F // IsComplex w} → ℂ))
        {f | f ⟨ρ, h⟩ = 0} = 0 := by
      rw [volume_pi, Measure.pi_hyperplane]
    rw [Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]

/-- The points of `F_ℝ × 𝔫̂₀` with `t_ρ = 0` at some place form a null set. -/
theorem typeMeasure_zero_infinite :
    typeMeasure K 𝔞 {x | ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0} = 0 := by
  have hsub : {x : mixedSpace K.F × NHat K 𝔞 | ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0}
      ⊆ ⋃ ρ : InfinitePlace K.F,
        {t : mixedSpace K.F | normAtPlace ρ t = 0} ×ˢ (Set.univ : Set (NHat K 𝔞)) := by
    rintro x ⟨ρ, hρ⟩
    exact Set.mem_iUnion.2 ⟨ρ, hρ, trivial⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ρ => ?_)
  unfold typeMeasure
  rw [Measure.prod_prod, volume_normAtPlace_zero, zero_mul]

/-- Under `RegularAE`, the points with some `δ_p ∉ N(𝔞_p) ∖ {δ_v = 0}` form a null set. -/
theorem typeMeasure_zero_finite (hreg : RegularAE K 𝔞) :
    typeMeasure K 𝔞 {x | ∃ p : Nat.Primes, x.2 p ∉ normSetP K 𝔞 p} = 0 := by
  have hsub : {x : mixedSpace K.F × NHat K 𝔞 | ∃ p : Nat.Primes, x.2 p ∉ normSetP K 𝔞 p}
      ⊆ ⋃ p : Nat.Primes, (Set.univ : Set (mixedSpace K.F)) ×ˢ
          ((fun δ : NHat K 𝔞 => δ p) ⁻¹' (normSetP K 𝔞 p)ᶜ) := by
    rintro x ⟨p, hp⟩
    exact Set.mem_iUnion.2 ⟨p, trivial, hp⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
  unfold typeMeasure
  rw [Measure.prod_prod]
  have : sn K 𝔞 ((fun δ : NHat K 𝔞 => δ p) ⁻¹' (normSetP K 𝔞 p)ᶜ) = 0 := by
    refine le_antisymm ?_ bot_le
    refine (Measure.le_map_apply (measurable_pi_apply p).aemeasurable _).trans ?_
    unfold sn
    rw [Measure.infinitePi_map_eval]
    exact (hreg p).le
  rw [this, mul_zero]

/-! ## Boxes -/

theorem boxC_subset_closedBall (c : ℝ) :
    boxC K c ⊆ Metric.closedBall (0 : mixedSpace K.K) (max c 0) := by
  intro x hx
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg (le_max_right _ _), pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have := hx w.1
    rw [normAtPlace_apply_of_isReal w.2] at this
    exact this.trans (le_max_left _ _)
  · have := hx w.1
    rw [normAtPlace_apply_of_isComplex w.2] at this
    exact this.trans (le_max_left _ _)

theorem volume_boxC_lt_top (c : ℝ) : volume (boxC K c) < ⊤ :=
  lt_of_le_of_lt (measure_mono (boxC_subset_closedBall c)) measure_closedBall_lt_top

theorem mG_pos_lt_top {F : G K 𝔞 → ℝ} {c : ℝ}
    (hc : SuppInBox K 𝔞 c F) : mG K 𝔞 {x | 0 < F x} < ⊤ := by
  have hsub : {x : G K 𝔞 | 0 < F x} ⊆ boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞)) := by
    intro x hx
    refine ⟨?_, trivial⟩
    by_contra hb
    have h0 : F x = 0 := hc x hb
    have hx' : 0 < F x := hx
    rw [h0] at hx'
    exact lt_irrefl _ hx'
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  unfold mG
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (volume_boxC_lt_top c) (measure_lt_top _ _)

/-- If `F` vanishes outside `𝔅_c × 𝔞̂`, then `F ⋆ F̃` vanishes outside `𝔅_{2c} × 𝔞̂`. -/
theorem suppInBox_starConv {F : G K 𝔞 → ℝ} {c : ℝ} (hc : SuppInBox K 𝔞 c F) :
    SuppInBox K 𝔞 (2 * c) (starConv K 𝔞 F) := by
  intro x hx
  unfold starConv
  have : (fun u : G K 𝔞 => F u * F (u - x)) = fun _ => 0 := by
    funext u
    by_contra hne
    have h1 : F u ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have h2 : F (u - x) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hu : u.1 ∈ boxC K c := by
      by_contra hb; exact h1 (hc u hb)
    have hux : (u - x).1 ∈ boxC K c := by
      by_contra hb; exact h2 (hc _ hb)
    apply hx
    intro w
    have e : x.1 = u.1 + -(u - x).1 := by
      show x.1 = u.1 + -(u.1 - x.1)
      abel
    rw [e]
    calc normAtPlace w (u.1 + -(u - x).1)
        ≤ normAtPlace w u.1 + normAtPlace w (-(u - x).1) := normAtPlace_add_le w _ _
      _ = normAtPlace w u.1 + normAtPlace w (u - x).1 := by rw [normAtPlace_neg]
      _ ≤ c + c := add_le_add (hu w) (hux w)
      _ = 2 * c := by ring
  rw [this, integral_zero]

/-! ## Fibre averages -/

/-- If `H ≥ 0` is bounded, continuous, zero outside `𝔅_c × 𝔞̂`, and positive at a point of the
fibre of `x ∈ 𝒟_Ψ`, then `Ψ_H(x) > 0` (third step of the proof of Proposition `nc:prop:N`; by
Lemma `nc:lem:fibreprops`(a) and `nc:eq:sigmabox`). -/
theorem Psi_pos (hA : FibrePropsA K 𝔞) (hfin : SigmaBoxFinite K 𝔞) {H : G K 𝔞 → ℝ}
    (hc : Continuous H) {C : ℝ} (hC : ∀ x, |H x| ≤ C) (h0 : ∀ z, 0 ≤ H z) {c : ℝ}
    (hsupp : SuppInBox K 𝔞 c H) {x : mixedSpace K.F × NHat K 𝔞} (hx : x ∈ typeDomain K 𝔞)
    (d : G K 𝔞) (hd : normHat K 𝔞 d = x) (hpos : 0 < H d) : 0 < Psi K 𝔞 H x := by
  have hsub : Function.support H ⊆ boxC K c ×ˢ (Set.univ : Set (AHat K 𝔞)) := by
    intro y hy
    refine ⟨?_, trivial⟩
    by_contra hb
    exact hy (hsupp y hb)
  have hint : Integrable H (sigma K 𝔞 x) := by
    rw [← integrableOn_iff_integrable_of_support_subset hsub]
    exact Measure.integrableOn_of_bounded (hfin x hx c).ne hc.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using hC z)
  unfold Psi
  rw [integral_pos_iff_support_of_nonneg h0 hint]
  exact (hA x hx).2 d hd _ hc.isOpen_support hpos.ne'

/-! ## Proposition N -/

/-- **Proposition `nc:prop:N`** (Proposition N), from Theorem `nc:thm:NKinf`,
Lemma `nc:lem:fibreprops`(a), and the two facts of Section `nc:sub:fibre` (`RegularAE`,
`SigmaBoxFinite`). -/
theorem propositionN_of (hE : EuclidNonneg K) (hNK : NormKneserInf K 𝔞) (hA : FibrePropsA K 𝔞)
    (hreg : RegularAE K 𝔞) (hbox : SigmaBoxFinite K 𝔞) : PropositionN K 𝔞 := by
  intro F hF h01 ⟨c, hcF⟩
  have hfin : mG K 𝔞 {x | 0 < F x} < ⊤ := mG_pos_lt_top hcF
  have hS : MeasurableSet {x | 0 < F x} := measurableSet_lt measurable_const hF
  refine ⟨?_, ?_⟩
  swap
  · -- the second inequality
    have hle : ∫ x, F x ∂(mG K 𝔞)
        ≤ ∫ x, Set.indicator {x | 0 < F x} (fun _ => (1 : ℝ)) x ∂(mG K 𝔞) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => (h01 x).1)
        ((integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)) (ae_of_all _ fun x => ?_)
      by_cases hx : 0 < F x
      · simpa [Set.indicator, hx] using (h01 x).2
      · have : F x = 0 := le_antisymm (not_lt.1 hx) (h01 x).1
        simp [Set.indicator, this]
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hle
    calc ENNReal.ofReal (∫ x, F x ∂(mG K 𝔞))
        ≤ ENNReal.ofReal ((mG K 𝔞).real {x | 0 < F x}) := ENNReal.ofReal_le_ofReal hle
      _ = mG K 𝔞 {x | 0 < F x} := ENNReal.ofReal_toReal hfin.ne
  have hc : Continuous (starConv K 𝔞 F) := starConv_continuous hF h01 hfin
  have hC : ∀ x, |starConv K 𝔞 F x| ≤ (mG K 𝔞).real {x | 0 < F x} := fun x => by
    rw [abs_of_nonneg (starConv_nonneg h01 x)]; exact starConv_le hF h01 hfin x
  have hsupp : SuppInBox K 𝔞 (2 * c) (starConv K 𝔞 F) := suppInBox_starConv hcF
  set B1 : Set (mixedSpace K.F × NHat K 𝔞) :=
    {x | ∃ ρ : InfinitePlace K.F, normAtPlace ρ x.1 = 0} with hB1
  set B2 : Set (mixedSpace K.F × NHat K 𝔞) :=
    {x | ∃ p : Nat.Primes, x.2 p ∉ normSetP K 𝔞 p} with hB2
  -- the inequality for the sets `{F ≥ τ}`
  have key : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal (cInf K) * mG K 𝔞 {x | τ ≤ F x}
      ≤ typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) := by
    intro τ hτ
    have hAm : MeasurableSet {x | τ ≤ F x} := measurableSet_le measurable_const hF
    have hAfin : mG K 𝔞 {x | τ ≤ F x} < ⊤ :=
      lt_of_le_of_lt (measure_mono fun x (hx : τ ≤ F x) => hτ.trans_le hx) hfin
    obtain ⟨A', hA'sub, hA'meas, hA'null, hA'pos⟩ := densityPoints _ hAm hAfin
    have hAA' : mG K 𝔞 {x | τ ≤ F x} = mG K 𝔞 A' := by
      refine le_antisymm ?_ (measure_mono hA'sub)
      calc mG K 𝔞 {x | τ ≤ F x} ≤ mG K 𝔞 (A' ∪ ({x | τ ≤ F x} \ A')) :=
            measure_mono fun x hx => by
              by_cases hxa : x ∈ A'
              · exact Or.inl hxa
              · exact Or.inr ⟨hx, hxa⟩
        _ ≤ mG K 𝔞 A' + mG K 𝔞 ({x | τ ≤ F x} \ A') := measure_union_le _ _
        _ = mG K 𝔞 A' := by rw [hA'null, add_zero]
    have hA'fin : mG K 𝔞 A' ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA'sub) hAfin).ne
    rw [hAA', hA'meas.measure_eq_iSup_isCompact_of_ne_top hA'fin]
    simp only [ENNReal.mul_iSup]
    refine iSup_le fun Z => iSup_le fun hZA => iSup_le fun hZ => ?_
    refine (normKneserCompact_of_inf hNK Z hZ).trans ?_
    have hsub : normHat K 𝔞 '' (Z - Z) ⊆ PsiPos K 𝔞 (starConv K 𝔞 F) 0 ∪ B1 ∪ B2 := by
      rintro _ ⟨_, hd, rfl⟩
      obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.1 hd
      by_cases h1 : normHat K 𝔞 (x - x') ∈ B1
      · exact Or.inl (Or.inr h1)
      by_cases h2 : normHat K 𝔞 (x - x') ∈ B2
      · exact Or.inr h2
      have hdom : normHat K 𝔞 (x - x') ∈ typeDomain K 𝔞 := by
        refine ⟨⟨fun ρ h => hE _ ρ h, fun ρ _ h0 => h1 ⟨ρ, h0⟩⟩, fun p => ?_⟩
        by_contra hp
        exact h2 ⟨p, hp⟩
      refine Or.inl (Or.inl ⟨hdom, ?_⟩)
      refine Psi_pos hA hbox hc hC (starConv_nonneg h01) hsupp hdom (x - x') rfl ?_
      exact starConv_pos hF h01 hfin hτ _ (hA'pos x (hZA hx) x' (hZA hx'))
    calc typeMeasure K 𝔞 (normHat K 𝔞 '' (Z - Z))
        ≤ typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0 ∪ B1 ∪ B2) := measure_mono hsub
      _ ≤ typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) + typeMeasure K 𝔞 B1
            + typeMeasure K 𝔞 B2 :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = typeMeasure K 𝔞 (PsiPos K 𝔞 (starConv K 𝔞 F) 0) := by
          rw [hB1, typeMeasure_zero_infinite, hB2, typeMeasure_zero_finite hreg, add_zero,
            add_zero]
  -- `{F > 0}` is the increasing union of the sets `{F ≥ 1/(n+1)}`
  have hU : {x | 0 < F x} = ⋃ n : ℕ, {x | (1 : ℝ) / (n + 1) ≤ F x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  have hmono : Monotone fun n : ℕ => {x | (1 : ℝ) / (n + 1) ≤ F x} := by
    intro n m hnm x hx
    refine le_trans ?_ (show (1 : ℝ) / (n + 1) ≤ F x from hx)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => key _ (by positivity)

/-- **The step `PropNStep`** of `SettingMain.lean`, under the two facts of Section
`nc:sub:fibre` that its statement omits (ISSUES 1). -/
theorem propNStep_of (hE : EuclidNonneg K) (hreg : RegularAE K 𝔞) (hbox : SigmaBoxFinite K 𝔞) :
    PropNStep K 𝔞 :=
  fun hNK hA => propositionN_of hE hNK hA hreg hbox

end

end FibN
end PartIV
end ArithmeticRigidity

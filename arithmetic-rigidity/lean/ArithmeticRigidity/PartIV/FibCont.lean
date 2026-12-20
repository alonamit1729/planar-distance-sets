/-
# Part IV, Lemma `nc:lem:fibreprops`(c): continuity of `Ψ_H` in `t`

`PsiContT K 𝔞` (`FibProps.lean`): for `H` continuous with compact support and fixed `δ`,
`t ↦ Ψ_H(t, δ)` is continuous on `F_ℝ^•` (`part4.tex`, proof of `nc:lem:fibreprops`(c), "For
the dependence on `t`").

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `psiContT_of : NormInfSection K → PsiContT K 𝔞`: the dominated convergence argument of the
  paper, from a continuous section of the norm.
* `NormInfSection K`: there is `s : F_ℝ → K_ℝ`, continuous on `F_ℝ^•`, with `𝐍(s(t)) = t` for
  `t ∈ F_ℝ^•`. It is proved in `FibSection.lean` (`FibS.normInfSection`), so `PsiContT` holds
  unconditionally (`FibS.psiContT`).
* `fibrePropsC_of'`: `FibrePropsC` from `NormInfSection` and the two local hypotheses.

The proof does not use the paper's coordinates on the fibre. With `μ = Haar¹ × ∏_v σ_{v,δ_v}`,
`Ψ_H(t, δ) = ∫ H(s(t) γ, a) dμ(γ, a)`; the integrand is continuous in `t`, bounded, and for
`t` near `t₀` it vanishes unless `γ ∈ K¹_ℝ ∩ 𝔅_B` for a fixed `B` (`mem_K1Rbox_of`), a compact
set, of finite measure.
-/
import ArithmeticRigidity.PartIV.FibProps

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace FibC

open PartIII PartII.Fibres FibAlg FibM FibP

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- A section of the norm `𝐍 : K_ℝ → F_ℝ` over `F_ℝ^•`, continuous on `F_ℝ^•`
(`part4.tex`, proof of `nc:lem:fibreprops`(c): `w_t` with coordinates `√t_ρ`, `(t_ρ, 1)`).
Proved in `FibSection.lean`. -/
def NormInfSection : Prop :=
  ∃ s : mixedSpace K.F → mixedSpace K.K, ContinuousOn s (FRbullet K) ∧
    ∀ t ∈ FRbullet K, normInf K (s t) = t

variable {K 𝔞}

theorem boxC_mono {c c' : ℝ} (h : c ≤ c') : boxC K c ⊆ boxC K c' :=
  fun _ hx v => (hx v).trans h

theorem sigmaInf_zero_of (h0 : haarOne K = 0) (t : mixedSpace K.F) : sigmaInf K t = 0 := by
  unfold sigmaInf
  split_ifs
  · rw [h0, Measure.map_zero]
  · rfl

/-- A continuous function with compact support on `G` vanishes outside `𝔅_c × 𝔞̂`. -/
theorem exists_suppInBox {H : G K 𝔞 → ℝ} (hcs : HasCompactSupport H) :
    ∃ c : ℝ, SuppInBox K 𝔞 c H := by
  have hcomp : IsCompact (Prod.fst '' tsupport H) := hcs.image continuous_fst
  choose C hC using fun v : InfinitePlace K.K =>
    hcomp.exists_bound_of_continuousOn (continuous_normAtPlace v).continuousOn
  refine ⟨∑ v, C v, fun x hx => ?_⟩
  by_contra hne
  apply hx
  have hmem : x.1 ∈ Prod.fst '' tsupport H := ⟨x, subset_tsupport H hne, rfl⟩
  intro v
  have h1 : ∀ w, normAtPlace w x.1 ≤ C w := fun w => by
    have := hC w x.1 hmem
    rwa [Real.norm_of_nonneg (normAtPlace_nonneg _ _)] at this
  calc normAtPlace v x.1 ≤ C v := h1 v
    _ ≤ ∑ w, C w := Finset.single_le_sum
        (fun w _ => (normAtPlace_nonneg w x.1).trans (h1 w)) (Finset.mem_univ v)

theorem psiContT_of (hsec : NormInfSection K) : PsiContT K 𝔞 := by
  intro H hc hcs δ t₀ ht₀
  rcases haarOne_spec K with hH | h0
  swap
  · have : (fun t : mixedSpace K.F => Psi K 𝔞 H (t, δ)) = fun _ => 0 := by
      funext t
      unfold Psi sigma
      rw [sigmaInf_zero_of h0, Measure.zero_prod, integral_zero_measure]
    rw [this]
    exact continuousWithinAt_const
  obtain ⟨s, hs, hsN⟩ := hsec
  have hfc : IsFiniteMeasureOnCompacts (haarOne K) := ⟨fun C hC => hH.2.2.1 C hC⟩
  have hsf : SigmaFinite (haarOne K) := inferInstance
  set μ : Measure (G K 𝔞) := (haarOne K).prod (sigmaFin K 𝔞 δ) with hμ
  -- the integral over `μ`
  have hstar : ∀ t ∈ FRbullet K, Psi K 𝔞 H (t, δ) = ∫ q, H (s t * q.1, q.2) ∂μ := by
    intro t ht
    have h3 : sigma K 𝔞 (t, δ) = μ.map (Prod.map (fun γ => s t * γ) id) := by
      unfold sigma
      rw [← Measure.map_prod_map _ _ (measurable_mulLeft K _) measurable_id, Measure.map_id,
        sigmaInf_eq hH ht (hsN t ht)]
    unfold Psi
    rw [h3, integral_map]
    · rfl
    · exact ((measurable_mulLeft K _).prodMap measurable_id).aemeasurable
    · exact hc.measurable.aestronglyMeasurable
  refine ContinuousWithinAt.congr ?_ hstar (hstar t₀ ht₀)
  -- constants
  obtain ⟨c, hsupp⟩ := exists_suppInBox hcs
  obtain ⟨C, hC⟩ := exists_bound_of_suppInBox K 𝔞 hc hsupp
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0 : G K 𝔞))
  set c' : ℝ := 1 + ∑ v : InfinitePlace K.K, normAtPlace v (s t₀) with hc'
  set c'' : ℝ := max c c' with hc''
  set B : ℝ := 1 + ∑ ρ : InfinitePlace K.F, 2 * c'' ^ 2 / normAtPlace ρ t₀ with hB
  have hterm : ∀ ρ : InfinitePlace K.F, 0 ≤ 2 * c'' ^ 2 / normAtPlace ρ t₀ := fun ρ =>
    div_nonneg (by positivity) (normAtPlace_nonneg _ _)
  have hB1 : 1 ≤ B := by
    rw [hB]; linarith [Finset.sum_nonneg fun ρ (_ : ρ ∈ Finset.univ) => hterm ρ]
  set S : Set (mixedSpace K.K) := K1Rbox K B with hS
  have hSfin : haarOne K S < ⊤ := hH.2.2.1 S (isCompact_K1Rbox B)
  have hSmeas : MeasurableSet (S ×ˢ (Set.univ : Set (AHat K 𝔞))) :=
    (isCompact_K1Rbox B).isClosed.measurableSet.prod MeasurableSet.univ
  -- eventually `s t ∈ 𝔅_{c'}`
  have hev1 : ∀ᶠ t in 𝓝[FRbullet K] t₀, s t ∈ boxC K c' := by
    have hopen : IsOpen (⋂ v : InfinitePlace K.K, {x : mixedSpace K.K | normAtPlace v x < c'}) :=
      isOpen_iInter_of_finite fun v => isOpen_lt (continuous_normAtPlace v) continuous_const
    have hmem : s t₀ ∈ ⋂ v : InfinitePlace K.K, {x : mixedSpace K.K | normAtPlace v x < c'} := by
      rw [Set.mem_iInter]
      intro v
      show normAtPlace v (s t₀) < c'
      have : normAtPlace v (s t₀) ≤ ∑ w : InfinitePlace K.K, normAtPlace w (s t₀) :=
        Finset.single_le_sum (f := fun w => normAtPlace w (s t₀))
          (fun w _ => normAtPlace_nonneg w _) (Finset.mem_univ v)
      rw [hc']; linarith
    filter_upwards [(hs t₀ ht₀) (hopen.mem_nhds hmem)] with t ht v
    exact (Set.mem_iInter.1 ht v).le
  -- eventually `|t_ρ| > |t₀_ρ| / 2` at the places that are not Euclidean
  have hev2 : ∀ᶠ t in 𝓝[FRbullet K] t₀, ∀ ρ : InfinitePlace K.F, ¬ IsEuclidean K ρ →
      normAtPlace ρ t₀ / 2 < normAtPlace ρ t := by
    rw [eventually_all]
    intro ρ
    by_cases hρ : IsEuclidean K ρ
    · exact Eventually.of_forall fun t h => absurd hρ h
    · have hpos : 0 < normAtPlace ρ t₀ :=
        lt_of_le_of_ne (normAtPlace_nonneg _ _) (Ne.symm (ht₀.2 ρ hρ))
      have : ∀ᶠ t in 𝓝 t₀, normAtPlace ρ t₀ / 2 < normAtPlace ρ t :=
        (continuous_normAtPlace ρ).continuousAt.eventually (lt_mem_nhds (by linarith))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun t h _ => h
  -- `μ`-almost every point has first coordinate in `K¹_ℝ`
  have hae : ∀ᵐ q ∂μ, q.1 ∈ K1R K := by
    have : {q : G K 𝔞 | ¬ q.1 ∈ K1R K} = (K1R K)ᶜ ×ˢ (Set.univ : Set (AHat K 𝔞)) := by
      ext q; simp
    rw [ae_iff, this, hμ, Measure.prod_prod, hH.1, zero_mul]
  refine continuousWithinAt_of_dominated
    (bound := (S ×ˢ (Set.univ : Set (AHat K 𝔞))).indicator fun _ => C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (hc.measurable.comp
      (((measurable_mulLeft K (s t)).comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  · filter_upwards [hev1, hev2, self_mem_nhdsWithin] with t h1 h2 ht
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs]
    by_cases hbox : s t * q.1 ∈ boxC K c
    · have hqS : q.1 ∈ S := by
        have := mem_K1Rbox_of (w := s t) (γ := q.1) (γ₀ := 1) (c := c'') (B := B)
          (by rw [hsN t ht]; exact ht) hq one_mem_K1R
          (boxC_mono (le_max_left _ _) hbox)
          (by rw [mul_one]; exact boxC_mono (le_max_right _ _) h1) hB1
          (by
            intro ρ hρ
            rw [hsN t ht]
            have hpos : 0 < normAtPlace ρ t₀ :=
              lt_of_le_of_ne (normAtPlace_nonneg _ _) (Ne.symm (ht₀.2 ρ hρ))
            have hBρ : 2 * c'' ^ 2 / normAtPlace ρ t₀ ≤ B := by
              have := Finset.single_le_sum (f := fun ρ => 2 * c'' ^ 2 / normAtPlace ρ t₀)
                (fun ρ _ => hterm ρ) (Finset.mem_univ ρ)
              rw [hB]; linarith
            have h3 : c'' ^ 2 = (2 * c'' ^ 2 / normAtPlace ρ t₀) * (normAtPlace ρ t₀ / 2) := by
              field_simp
            rw [h3]
            exact mul_le_mul hBρ (h2 ρ hρ).le (by positivity) (by linarith))
        simpa using this
      rw [Set.indicator_of_mem (show q ∈ S ×ˢ (Set.univ : Set (AHat K 𝔞)) from ⟨hqS, trivial⟩)]
      exact hC _
    · rw [hsupp (s t * q.1, q.2) hbox, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0) _
  · refine (integrableOn_const (C := C) ?_).integrable_indicator hSmeas
    rw [hμ, Measure.prod_prod, measure_univ, mul_one]
    exact hSfin.ne
  · refine Eventually.of_forall fun q => ?_
    have h1 : ContinuousWithinAt (fun t : mixedSpace K.F => ((s t * q.1, q.2) : G K 𝔞))
        (FRbullet K) t₀ :=
      ((hs t₀ ht₀).mul continuousWithinAt_const).prodMk continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (g := H) hc.continuousAt h1

variable (K 𝔞)

/-- **Lemma `nc:lem:fibreprops`(c)**, from the section of the norm and the two local facts. -/
theorem fibrePropsC_of' (hsec : NormInfSection K) (hopen : NormSetOpen K 𝔞)
    (hloc : SigmaLocMap K 𝔞) : FibrePropsC K 𝔞 :=
  fibrePropsC_of hopen hloc (psiContT_of hsec)

end
end FibC
end PartIV
end ArithmeticRigidity

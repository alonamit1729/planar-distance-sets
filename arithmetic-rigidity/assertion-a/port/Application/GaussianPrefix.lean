module

public import Application.GaussianAverage
public import Application.GaussianTest
public import Reusable.InformationTheory.MixtureEntropyChain
import Reusable.InformationTheory.GaussianPrediction
import Application.GaussianCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional step as a difference of two prefix functionals

For each motion its likelihood on a prefix is the sum of the likelihoods of
its atoms, with the original atom weights. The increment of this functional
is the conditional log score required by the obstruction. A Gaussian
observation of the earlier coordinates gives the predictor loss explicitly.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

universe u v w

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Weighted integral of the log conditional density for one set of
atoms. Use the full set to get the negative differential entropy. -/
noncomputable def prefixScore {Ω α : Type*} [MeasureSpace Ω] (s : Finset α)
    (d : α → ℝ) (k : α → Ω → ℝ) :=
  let F := mixtureDensity s d k
  ∫ x, F x * log (F x / ∑ i ∈ s, d i)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2200000 in
/-- The conditional Gaussian lower bound matched to two consecutive
prefixes of the original mixture. The constants are uniform over all
past dimensions, atom counts, probabilities, and motion data. -/
theorem gaussian_prefix_step {W : ℕ → Finset (Y → ℝ)} (hW : SliceLists W) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ j ≥ N, ∀ D : ℝ, N ≤ D →
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (u : ι → V), (∀ i, ‖u i‖ = 1) →
      ∃ (n : ℕ) (w : Fin n → Y → ℝ) (B : Fin n → Mat),
        (∀ k, w k ∈ W j ∧ (B k).det = 1 ∧
          ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D)) ∧
      ∀ {Ω : Type v} [NormedAddCommGroup Ω] [InnerProductSpace ℝ Ω] [FiniteDimensional ℝ Ω]
        [MeasurableSpace Ω] [BorelSpace Ω] {α : Type w} [Fintype α]
        (z : α → Y) (t : α → ι), Function.Surjective t →
      ∀ (X C : EndPt) (σ M : ℝ), 0 < σ → M - D ≤ -(N : ℝ) →
        (∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) →
        (∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|) →
        (∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) C)|) →
      ∀ (d : α → ℝ) (Z : α → Ω) (v r : Ω → α → ℝ),
        (∀ a, 0 < d a) → (∑ a, d a = 1) → Measurable v → Measurable r →
        (∀ x a, 0 < v x a) → (∀ x, ∑ a, v x a = 1) →
        (∀ x a, 0 < r x a) → (∀ x, ∑ a, r x a = 1) →
      ∃ g : Ω × Y → Fin n, Measurable g ∧
        Measurable (fun a : (Ω × Y) × Y => w (g a.1) (leftColumns (B (g a.1)) a.2)) ∧
        ∀ (ρ τ : ℝ) (c : ι → V) (T : ι → Ω →L[ℝ] V),
          (∀ a, ‖offset (u (t a)) (z a) - (c (t a) + T (t a) (Z a))‖ ≤ ρ) →
          (∀ i, ‖T i‖ ≤ τ) →
          let k := fun a x => gaussianDifference σ (x,Z a)
          let l := fun a y => gaussianColumns σ (z a) y
          let k' := fun a (h : Ω × Y) => k a h.1 * l a h.2
          let μ := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ d k x))
          let p := mixturePosterior univ d k
          let Δ := fun s => prefixScore s d k' - prefixScore s d k
          let f := fun x y => ∑ a, p x a * l a y
          let L := fun x y => ∑ a, v x a * gaussianColumn σ (X (z a)) (X y)
          let R := fun x y => ∑ a, r x a * gaussianColumn σ (C (z a)) (C y)
          let I := fun x => ∫ y, f x y * log (f x y / (L x y * R x y))
          let A := fun x => ∫ y, ∑ i, (∑ a with t a = i, p x a * l a y) *
            log (sliceC (u i) (w (g (x,y)) ∘ leftColumns (B (g (x,y)))))
          let H := (Module.finrank ℝ V : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
          IsProbabilityMeasure μ ∧ Integrable A μ ∧ Integrable I μ ∧
          δ ≤ (∑ i, Δ (univ.filter fun a => t a = i)) + (∫ x, A x ∂μ) + H -
            Δ univ / 2 + (∫ x, I x ∂μ) + ((ρ / σ) ^ 2 + τ ^ 2 * Module.finrank ℝ Ω) := by
  obtain ⟨N,δ,hδ,h⟩ := gaussian_step_average.{u,v,w} hW
  refine ⟨N,δ,hδ,?_⟩
  intro j hj D hD ι _ _ _ u hu
  obtain ⟨n,w,B,hB,hw⟩ := h j hj D hD u hu
  refine ⟨n,w,B,hB,?_⟩
  intro Ω _ _ _ _ _ α _ z t ht X C σ M hσ hM ho hl hr d Z v r hd hd1 hv hr' hv0 hv1 hr0 hr1
  let k := fun a x => gaussianDifference σ (x,Z a)
  let l := fun a y => gaussianColumns σ (z a) y
  let D₀ := mixtureDensity univ d k
  let p := mixturePosterior univ d k
  have hk (a) (x) : 0 < k a x := by unfold k gaussianDifference radialGaussian; positivity
  have hkm (a) : Measurable (k a) :=
    (gaussianDifference_measurable σ).comp (measurable_id.prodMk measurable_const)
  have hk1 (a) : (∫ x, k a x) = 1 := integral_radialGaussian_sub _ hσ
  have hne : (univ : Finset α).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h', sum_empty] at hd1
    exact zero_ne_one hd1
  have hD₀ (x) : 0 < D₀ x := sum_pos (fun a _ => mul_pos (hd a) (hk a x)) hne
  have hm : Measurable D₀ := Finset.measurable_fun_sum _ fun a _ => measurable_const.mul (hkm a)
  have hmass : (∫ x, D₀ x) = 1 := by
    unfold D₀ mixtureDensity
    rw [integral_finsetSum _ fun a _ =>
      (Integrable.of_integral_ne_zero ((hk1 a).trans_ne one_ne_zero)).const_mul (d a)]
    simp only [integral_const_mul,hk1,mul_one,hd1]
  have hp : Measurable p := Measurable.of_eval fun a => (measurable_const.mul (hkm a)).div hm
  have hp0 (x a) : 0 < p x a := div_pos (mul_pos (hd a) (hk a x)) (hD₀ x)
  have hp1 (x) : ∑ a, p x a = 1 := by
    unfold p mixturePosterior
    rw [← sum_div]
    exact div_self (hD₀ x).ne'
  obtain ⟨g,hg,hme,he⟩ := hw z t ht X C σ M hσ hM ho hl hr p v r hp hv hr' hp0 hp1 hv0 hv1 hr0 hr1
  refine ⟨g,hg,hme,?_⟩
  intro ρ τ c T hρ hτ _ _ k' μ _ Δ f L R I A H
  have hi := Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero)
  have hμ : IsProbabilityMeasure μ :=
    hi.isProbabilityMeasure_withDensity_ofReal (ae_of_all _ fun x => (hD₀ x).le) hmass
  let b := fun x i => c i + T i x
  have hLoss := gaussian_posterior_prediction Z (fun a => offset (u (t a)) (z a))
    (fun a x => b x (t a)) (fun a => (hd a).le) hd1 hσ hρ
    (fun a => continuous_const.add (T (t a)).continuous) (B := τ)
    (fun a x => by
      unfold b
      rw [add_sub_add_left_eq_sub, ← map_sub, norm_sub_rev x]
      exact (T (t a)).le_of_opNorm_le (hτ _) _)
  obtain ⟨hJ,hA,hF,hI,hpred⟩ := he μ b
  refine ⟨hμ,hA,hI,?_⟩
  have hgap := (hpred hLoss.1).trans (add_le_add (le_refl _) hLoss.2)
  let S := fun (s : Finset α) x => ∫ y, mixtureDensity s (p x) l y *
    log (mixtureDensity s (p x) l y / ∑ a ∈ s, p x a)
  have hchain (s : Finset α) (hs : s.Nonempty) :
      Integrable (S s) μ ∧ (∫ x, S s x ∂μ) = Δ s := by
    have hL (a y) : 0 < l a y := mul_pos (gaussianColumn_pos hσ _ _) (gaussianColumn_pos hσ _ _)
    obtain ⟨_,_,_,_,hint,heq⟩ := mixture_entropy_chain (μ := volume) (ν := volume)
      hs (subset_univ _) (fun a _ => hd a) (fun a _ => hk a) (fun a _ => hL a)
      (fun a _ => hk1 a) (fun a _ => integral_gaussianColumns hσ (z a))
      (fun a _ => (integral_radialGaussian_mul_log (Z a) hσ).1)
      (fun a _ => integrable_gaussianColumns_log hσ (z a) (z a))
    constructor
    · change Integrable (S s) (volume.withDensity fun x => ((D₀ x).toNNReal : ENNReal))
      rw [integrable_withDensity_iff_integrable_smul hm.real_toNNReal]
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (hD₀ _).le, smul_eq_mul]
      exact hint
    · change (∫ x, S s x ∂(volume.withDensity fun a => ENNReal.ofReal (D₀ a))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hD₀ _).le, smul_eq_mul]
      exact (eq_sub_of_add_eq' heq.symm)
  have hh (i : ι) := hchain (univ.filter fun a => t a = i) (by
    obtain ⟨a,ha⟩ := ht i
    exact ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩)
  have hu' : S univ = fun x => ∫ y, f x y * log (f x y) := by
    funext x
    simp only [S,hp1,div_one]
    rfl
  have hull := (hchain univ hne).2
  rw [hu'] at hull
  rw [← hull]
  have hs : (∑ i, Δ (univ.filter fun a => t a = i)) =
      ∫ x, ∑ i, S (univ.filter fun a => t a = i) x ∂μ := by
    rw [integral_finsetSum _ fun i _ => (hh i).1]
    exact sum_congr rfl fun i _ => (hh i).2.symm
  rw [hs]
  exact hgap

end PriceEntropy

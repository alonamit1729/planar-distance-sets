module

public import Application.GaussianMarginal
public import Application.RoutedBlock
import Reusable.InformationTheory.GaussianMixtureEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The conditional normal estimate in (4.11)

At a fixed past one can keep the complete occupied motion as the label.
There is no requirement that different labels give different directions.
The normal prediction loss depends only on the errors of the noiseless
centers. No uniform lower bound on posterior probabilities enters.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy.BlockLaw

variable {K α ι : Type*} [RCLike K] [Fintype ι]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

private theorem motion_part (P : BlockLaw K ι) (i : ι) {s : Finset α}
    {w : α → ℝ} {z : α → Y} {σ : ℝ} (hs : 0 < σ) (b : V)
    (hm : 0 < ∑ a ∈ s, w a)
    (he : ∀ y, P.f y * P.p y i = ∑ a ∈ s, w a * gaussianColumns σ (z a) y) :
    let q := fun y => P.f y * P.p y i
    let g := graphMarginal P.u P.f P.p i
    let r := fun s t => q (offsetChart (P.u i) (s,t)) / g s
    let m := ∑ a ∈ s, w a
    let H := (Module.finrank ℝ V : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    Integrable (fun y => q y * log (q y / m)) ∧
      -(∫ y, q y * log (q y / m)) ≤
        (∫ s, g s * (∫ t, -(r s t * log (r s t)))) + m * H +
          ∑ a ∈ s, w a * ((‖offset (P.u i) (z a) - b‖ / σ) ^ 2 / 2) := by
  intro q g r m H
  have hu := P.ref.unit i
  have hq : Integrable q := by
    refine P.int.mono' (P.int.aemeasurable.mul
      (P.meas.eval (a := i)).aemeasurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P.pos y).le (P.nonneg y i))]
    exact mul_le_of_le_one_right (P.pos y).le
      ((single_le_sum (fun j _ => P.nonneg y j) (mem_univ i)).trans_eq (P.prob y))
  have hn (y) : 0 ≤ q y := mul_nonneg (P.pos y).le (P.nonneg y i)
  have hg := graphMarginal_gaussian hs i hu he
  have hgm : (∫ y, q y) = m := by
    rw [← (offsetMarginal_mass hu hq).2]
    change (∫ x, graphMarginal P.u P.f P.p i x) = m
    simp_rw [hg]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, integral_gaussianColumn hs, mul_one, m]
    · intro a _
      exact (Integrable.of_integral_ne_zero
        ((integral_gaussianColumn hs _).trans_ne one_ne_zero)).const_mul _
  have hb := gaussian_mixture_entropy_le (z := fun a => offset (P.u i) (z a))
    hs b (fun x => (P.ref.graph_pos i x).le) hm hg (P.graphLog i)
  have hchain := ((tangent_entropy_identity hu hq hn (P.jointLog i) (P.graphLog i)).2.2).trans
    (offsetMarginal_entropy hu hq hn (P.jointLog i) (P.graphLog i)).2
  have heq (y : Y) : q y * log (q y / m) = q y * log (q y) - q y * log m := by
    by_cases h : q y = 0
    · simp [h]
    rw [log_div h hm.ne',mul_sub]
  simp_rw [heq]
  refine ⟨(P.jointLog i).sub (hq.mul_const _), ?_⟩
  have hi : Integrable (fun y => q y * log (q y)) := P.jointLog i
  rw [integral_sub hi (hq.mul_const _),integral_mul_const,hgm]
  dsimp only [r,g,m,H,graphMarginal,q] at hb hchain ⊢
  linarith only [hb,hchain]

/-- The single-step conditional estimate for (4.11) with the full motion
label. The predictor can depend on the fixed observed past and the label.
The rightmost loss charges only deterministic center prediction errors. -/
theorem normal_prediction [Fintype α] [DecidableEq ι]
    (P : BlockLaw K ι) {w : α → ℝ} {z : α → Y} {t : α → ι} {σ : ℝ}
    (hw : ∀ a, 0 < w a) (h1 : ∑ a, w a = 1) (ht : Function.Surjective t)
    (hs : 0 < σ) (b : ι → V)
    (he : ∀ i y, P.f y * P.p y i = ∑ a with t a = i, w a * gaussianColumns σ (z a) y) :
    let q := fun i y => P.f y * P.p y i
    let m := fun i => ∑ a with t a = i, w a
    let H := (Module.finrank ℝ V : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    (∀ i, Integrable (fun y => q i y * log (q i y / m i))) ∧
    -(∑ i, ∫ y, q i y * log (q i y / m i)) ≤ tangentEntropy P.u P.f P.p + H +
      ∑ a, w a * ((‖offset (P.u (t a)) (z a) - b (t a)‖ / σ) ^ 2 / 2) := by
  intro q m H
  have hm (i : ι) : 0 < m i := by
    obtain ⟨a,ha⟩ := ht i
    exact sum_pos (fun j _ => hw j) ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩
  have h := fun i => motion_part P i hs (b i) (hm i) (he i)
  refine ⟨fun i => (h i).1, ?_⟩
  have ha := sum_le_sum (s := univ) fun i _ => (h i).2
  have hm1 : ∑ i, m i = 1 := (sum_fiberwise univ t w).trans h1
  have hres : (∑ i, ∑ a with t a = i, w a * ((‖offset (P.u i) (z a) - b i‖ / σ) ^ 2 / 2)) =
      ∑ a, w a * ((‖offset (P.u (t a)) (z a) - b (t a)‖ / σ) ^ 2 / 2) := by
    refine Eq.trans ?_ (sum_fiberwise univ t _)
    exact sum_congr rfl fun i _ => sum_congr rfl fun a hmem => by
      rw [(mem_filter.mp hmem).2]
  rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, hm1, one_mul, hres] at ha
  exact ha

end PriceEntropy.BlockLaw

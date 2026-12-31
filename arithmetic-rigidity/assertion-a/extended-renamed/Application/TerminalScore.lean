module

public import Application.GaussianPrefix
public import Application.MatchMarginal
import Reusable.Analysis.GaussianCrossEntropy
import Reusable.InformationTheory.MixtureScore

/-!
# Identifying the terminal Gaussian scores in the two affine estimates

The upper estimate first conditions on a motion and groups atoms by
matched pairs. The lower estimate retains the original atoms. Grouping
commutes with taking the first Gaussian density, even for repeated pairs.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A bounded measurable test is absolutely integrable against every
translated Gaussian at positive scale. -/
theorem integrable_gaussianDifference_mul (a : X) {σ : ℝ} {W : X → ℝ} {C : ℝ}
    (hs : 0 < σ) (hw : Measurable W) (hb : ∀ x, |W x| ≤ C) :
    Integrable (fun x => gaussianDifference σ (x,a) * W x) volume := by
  have hg : Integrable (fun x => gaussianDifference σ (x,a)) volume :=
    integrable_of_integral_eq_one (integral_radialGaussian_sub a hs)
  exact hg.mul_bdd hw.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hb x))

variable {α γ A : Type*} [Fintype α] [Fintype γ] [DecidableEq γ] [DecidableEq A]

/-- Match the motion-conditional output scores with the terminal prefix
scores and the componentwise test contribution. The unconditional output
has the full terminal score. The test bounds may depend on the motion.
No injectivity of the map to matched pairs is required. -/
theorem gaussian_terminal_score (d : α → ℝ) (t : α → γ) (z : α → A × A)
    (S : γ → Finset A) (Z : A → X) (W : γ → X → ℝ) {σ : ℝ}
    (ht : Function.Surjective t) (hd : ∀ i, 0 < d i) (hd₁ : ∑ i, d i = 1)
    (hz : ∀ i, z i ∈ S (t i) ×ˢ S (t i)) (hs : 0 < σ)
    (hw : ∀ j, Measurable (W j)) (hb : ∀ j, ∃ C : ℝ, ∀ x, |W j x| ≤ C) :
    let h := fun i (x : X) => gaussianDifference σ (x, Z (z i).1)
    let m := fun j => ∑ i with t i = j, d i
    let law := fun j a => (∑ i with t i = j ∧ z i = a, d i) / m j
    let y := fun j => firstOutput (S j) (law j) σ Z
    let Y₀ := fun x => ∑ i, d i * gaussianDifference σ (x, Z (z i).1)
    (∑ j, m j * ∫ x, y j x * (log (y j x) + W j x)) =
      (∑ j, prefixScore (univ.filter fun i => t i = j) d h) +
        (∑ i, d i * ∫ x, h i x * W (t i) x) ∧
    prefixScore univ d h = ∫ x, Y₀ x * log (Y₀ x) := by
  intro h m law y Y₀
  constructor
  · let s := fun j => univ.filter fun i => t i = j
    have hm (j) : 0 < m j := by
      obtain ⟨i,hi⟩ := ht j
      exact sum_pos (fun i _ => hd i) ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hy (j x) : m j * y j x = mixtureDensity (s j) d h x := by
      have hmap (i) (hi : i ∈ s j) : z i ∈ S j ×ˢ S j := (mem_filter.mp hi).2 ▸ hz i
      unfold y firstOutput mixtureDensity
      rw [mul_sum, ← sum_fiberwise_of_maps_to hmap (fun i => d i * h i x)]
      refine sum_congr rfl fun a _ => ?_
      unfold law
      rw [← mul_assoc, mul_div_cancel₀ _ (hm j).ne', sum_mul]
      unfold s
      rw [filter_filter]
      refine sum_congr rfl fun i hi => ?_
      unfold h
      rw [(mem_filter.mp hi).2.2]
    have hi (i) : Integrable (h i) volume :=
      integrable_of_integral_eq_one (integral_radialGaussian_sub (Z (z i).1) hs)
    have hl (i) : Integrable (fun x => h i x * log (h i x)) volume :=
      (integral_radialGaussian_mul_log_shift (Z (z i).1) (Z (z i).1) hs).1
    rw [← sum_fiberwise univ t (fun i => d i * ∫ x, h i x * W (t i) x),
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨C,hC⟩ := hb j
    have hiW (i) : Integrable (fun x => h i x * W j x) volume :=
      integrable_gaussianDifference_mul (Z (z i).1) hs (hw j) hC
    refine (mixture_integral_log_add (μ := volume) (k := h) (W := W j)
      (fun i _ => (hd i).le) (fun i _ => ae_of_all _ fun x => gaussianDifference_nonneg hs _)
      (fun i _ => hi i) (fun i _ => hl i) (fun i _ => hiW i) (hm j) (hy j)).2.2.trans ?_
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
  · simp only [prefixScore, hd₁, div_one]
    rfl

/-- Apply the score identity to any finite family of block tests.
The resulting sum of unconditional test integrals is in block order,
as in the sum of the prefix inequalities. -/
theorem gaussian_terminal_score_sum {I : Type*} [Fintype I]
    (d : α → ℝ) (t : α → γ) (z : α → A × A)
    (S : γ → Finset A) (Z : A → X) (W : I → γ → X → ℝ) {σ : ℝ}
    (ht : Function.Surjective t) (hd : ∀ i, 0 < d i) (hd₁ : ∑ i, d i = 1)
    (hz : ∀ i, z i ∈ S (t i) ×ˢ S (t i)) (hs : 0 < σ)
    (hw : ∀ n j, Measurable (W n j)) (hb : ∀ n j, ∃ C : ℝ, ∀ x, |W n j x| ≤ C) :
    let h := fun i (x : X) => gaussianDifference σ (x, Z (z i).1)
    let m := fun j => ∑ i with t i = j, d i
    let law := fun j a => (∑ i with t i = j ∧ z i = a, d i) / m j
    let y := fun j => firstOutput (S j) (law j) σ Z
    let Y₀ := fun x => ∑ i, d i * gaussianDifference σ (x, Z (z i).1)
    (∑ j, m j * ∫ x, y j x * (log (y j x) + ∑ n, W n j x)) =
      (∑ j, prefixScore (univ.filter fun i => t i = j) d h) +
        (∑ n, ∑ i, d i * ∫ x, h i x * W n (t i) x) ∧
    prefixScore univ d h = ∫ x, Y₀ x * log (Y₀ x) := by
  intro h m law y Y₀
  let C n j := Classical.choose (hb n j)
  have hC (n j x) : |W n j x| ≤ C n j := Classical.choose_spec (hb n j) x
  obtain ⟨he,hu⟩ := gaussian_terminal_score d t z S Z (fun j x => ∑ n, W n j x)
    ht hd hd₁ hz hs (fun j => measurable_fun_sum _ fun n _ => hw n j)
    (fun j => ⟨∑ n, C n j,fun x => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun n _ => hC n j x)⟩)
  refine ⟨he.trans (congrArg (_ + ·) ?_),hu⟩
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun i _ => ?_
  have hi (n) (_ : n ∈ univ) : Integrable (fun x => h i x * W n (t i) x) volume :=
    integrable_gaussianDifference_mul _ hs (hw n (t i)) (hC n (t i))
  simp_rw [mul_sum]
  rw [integral_finsetSum _ hi, mul_sum]

end PriceEntropy

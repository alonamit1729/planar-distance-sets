module

public import Application.MatchChannel
public import Reusable.MeasureTheory.FiberNormalization
import Mathlib.Tactic.Positivity

/-!
# First marginal of the match channel

The conditional second-coordinate factors integrate out separately for
each match. The first output therefore has a strictly positive Gaussian
mixture density. Any signed first-coordinate score integrable for this
mixture can be evaluated against the joint density.
-/

@[expose] public section

open MeasureTheory Finset Real InformationTheory

namespace PriceEntropy

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Mixture density of the first noisy coordinate. -/
noncomputable def firstOutput (S : Finset Y) (P : Y × Y → ℝ) (σ : ℝ) (Z : Y → X) (x : X) :=
  mixtureDensity (S ×ˢ S) P (fun ab x ↦ gaussianDifference σ (x, Z ab.1)) x

/-- Normalized conditional sections give normalized match kernels. The first
marginal formula holds for arbitrary measurable, integrable signed scores,
without any independence assumption on the input law. -/
theorem match_marginal {σ : ℝ} {S : Finset Y} {P : Y × Y → ℝ} {Z : Y → X}
    {w : X × X → Y → ℝ} {ρ : X × X → ℝ} {c : X → ℝ}
    (hs : 0 < σ) (hw : ∀ u a, 0 ≤ w u a) (hρ : ∀ u, 0 ≤ ρ u) (hc : ∀ x, 0 < c x)
    (hp : ∀ ab ∈ S ×ˢ S, 0 ≤ P ab) (hp₁ : ∑ ab ∈ S ×ˢ S, P ab = 1)
    (hkm : ∀ a ∈ S, Measurable (fun u ↦ w u a * ρ u / c u.1))
    (hkn : ∀ a ∈ S, ∀ x, (∫ y, w (x,y) a * ρ (x,y) / c x) = 1) :
    let Y₀ := firstOutput S P σ Z
    let p := matchOutput S P σ Z w ρ (fun u ↦ c u.1)
    (∀ x, 0 < Y₀ x) ∧ (∫ x, Y₀ x) = 1 ∧
      (∀ ab ∈ S ×ˢ S, (∫ u, matchKernel σ Z w ρ (fun u ↦ c u.1) ab u ∂volume.prod volume) = 1) ∧
      ∀ l : X → ℝ, Measurable l → Integrable (fun x ↦ Y₀ x * l x) volume →
        Integrable (fun u ↦ p u * l u.1) (volume.prod volume) ∧
        (∫ u, p u * l u.1 ∂volume.prod volume) = ∫ x, Y₀ x * l x := by
  intro Y₀ p
  let g (a : Y) (x : X) := gaussianDifference σ (x, Z a)
  let k (a : Y) (x y : X) := w (x,y) a * ρ (x,y) / c x
  let K := matchKernel σ Z w ρ (fun u ↦ c u.1)
  have hg (a : Y) : (∫ x, g a x) = 1 := integral_radialGaussian_sub (Z a) hs
  have hgpos (a : Y) (x : X) : 0 < g a x := by
    unfold g gaussianDifference radialGaussian
    positivity
  have hpos : ∀ x, 0 < Y₀ x := by
    intro x
    have hex : ∃ ab ∈ S ×ˢ S, 0 < P ab := by
      by_contra! h
      exact one_pos.not_ge (hp₁ ▸ sum_nonpos h : (1 : ℝ) ≤ 0)
    obtain ⟨ab, hab, hpos⟩ := hex
    apply sum_pos' (f := fun ab : Y × Y ↦ P ab * g ab.1 x)
    · exact fun i hi ↦ mul_nonneg (hp i hi) (hgpos i.1 x).le
    exact ⟨ab, hab, mul_pos hpos (hgpos ab.1 x)⟩
  have hmass : (∫ x, Y₀ x) = 1 := by
    have hi : ∀ ab ∈ S ×ˢ S, Integrable (fun x ↦ P ab * g ab.1 x) volume :=
      fun ab _ ↦ (integrable_of_integral_eq_one (hg ab.1)).const_mul _
    refine (integral_finsetSum _ hi).trans (Eq.trans ?_ hp₁)
    exact sum_congr rfl fun ab _ ↦ by rw [integral_const_mul, hg, mul_one]
  have hKm (ab : Y × Y) (hab : ab ∈ S ×ˢ S) : Measurable (K ab) :=
    ((gaussianDifference_measurable σ).comp
      (measurable_fst.prodMk (measurable_const (a := Z ab.1)))).mul
      (hkm ab.1 (mem_product.mp hab).1)
  have hKp (ab : Y × Y) (u : X × X) : 0 ≤ K ab u :=
    mul_nonneg (hgpos ab.1 u.1).le
      (div_nonneg (mul_nonneg (hw u ab.1) (hρ u)) (hc u.1).le)
  refine ⟨hpos, hmass, ?_, ?_⟩
  · intro ab hab
    exact integral_prod_mul_of_integral_eq_one (k := k ab.1) (hg ab.1)
      (ae_of_all _ (hkn ab.1 (mem_product.mp hab).1))
      (hKm ab hab).aestronglyMeasurable (ae_of_all _ (hKp ab))
  intro l hl hli
  have hpm : Measurable p := measurable_fun_sum (S ×ˢ S) (f := fun ab u ↦ P ab * K ab u)
    (fun ab hab ↦ (hKm ab hab).const_mul _)
  have hpn (u : X × X) : 0 ≤ p u :=
    sum_nonneg fun ab hab ↦ mul_nonneg (hp ab hab) (hKp ab u)
  have hmarg (x : X) : (∫ y, p (x,y)) = Y₀ x := by
    have hi : ∀ ab ∈ S ×ˢ S, Integrable (fun y ↦ P ab * (g ab.1 x * k ab.1 x y)) volume :=
      fun ab hab ↦ ((integrable_of_integral_eq_one
        (hkn ab.1 (mem_product.mp hab).1 x)).const_mul (g ab.1 x)).const_mul _
    refine (integral_finsetSum _ hi).trans (sum_congr rfl fun ab hab ↦ ?_)
    have hn : (∫ y, k ab.1 x y) = 1 := hkn ab.1 (mem_product.mp hab).1 x
    rw [integral_const_mul, integral_const_mul, hn, mul_one]
  have hi : Integrable (fun u ↦ p u * l u.1) (volume.prod volume) := by
    refine (integrable_prod_iff (hpm.mul (hl.comp measurable_fst)).aestronglyMeasurable).mpr ?_
    constructor
    · exact ae_of_all _ fun x ↦ (Integrable.of_integral_ne_zero
        ((hmarg x).trans_ne (hpos x).ne')).mul_const (l x)
    refine hli.norm.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Real.norm_of_nonneg (hpn _),
      Real.norm_of_nonneg (hpos x).le, integral_mul_const, hmarg]
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [integral_mul_const, hmarg])

end PriceEntropy

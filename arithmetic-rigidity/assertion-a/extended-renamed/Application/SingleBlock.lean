module

public import Application.BlockEntropy
public import Application.RouteTest
public import Application.ObservedEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-block entropy inequality with an explicit remainder

One sufficiently good common test suffices. The upper envelope may be
any integrable majorant of its admissible transforms. The output retains
all three near-equality quantities, including the discrepancy of the
subprobability of paired graph labels against every bounded test.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K] [Fintype ι]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "EndPt" => (V × V) →ₗ[ℝ] V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Weighted directional slack, including the finite padding and test
errors. Subtracting their integrals recovers the last quantity in (3.10). -/
noncomputable def directionLoss (D ε : ℝ) (u : ι → V) (f A : Y → ℝ)
    (p : Y → ι → ℝ) (γ : Y → ι → ι → ℝ) (y : Y) :=
  f y * (pairValue D (p y) (directionKernel u) (γ y) + 2 * A y + (3 * exp (-2*D) + ε))

private theorem loss_integral {D ε : ℝ} {u : ι → V} {f A : Y → ℝ}
    {p : Y → ι → ℝ} {γ : Y → ι → ι → ℝ}
    (hf : Integrable f) (hf1 : (∫ y, f y) = 1) (hA : Integrable fun y => f y * A y)
    (he : Integrable fun y => f y * pairValue D (p y) (directionKernel u) (γ y)) :
    Integrable (directionLoss D ε u f A p γ) ∧
    (∫ y, directionLoss D ε u f A p γ y) =
      (∫ y, f y * pairValue D (p y) (directionKernel u) (γ y)) +
      2 * (∫ y, f y * A y) + (3 * exp (-2*D) + ε) := by
  let e := 3 * exp (-2*D) + ε
  have eq : directionLoss D ε u f A p γ = fun y =>
      f y * pairValue D (p y) (directionKernel u) (γ y) + 2 * (f y * A y) + e * f y := by
    funext y
    unfold directionLoss e
    ring
  rw [eq]
  refine ⟨(he.add (hA.const_mul 2)).add (hf.const_mul e),?_⟩
  erw [integral_add (he.add (hA.const_mul 2)) (hf.const_mul e),
    integral_add he (hA.const_mul 2),integral_const_mul,integral_const_mul,hf1,mul_one]

/-- The entropy estimate for any measurable route. The route can be
fixed before choosing the list of tests or the calibration tolerance. -/
theorem single_block_entropy_of_route [Nonempty ι] {M D ε : ℝ}
    {u : ι → V} {X C : EndPt} {b c : V → ℝ} {f A : Y → ℝ} {p : Y → ι → ℝ}
    (h : BlockReference M u X C (graphMarginal u f p) b c)
    (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1) (hm : Measurable p)
    (hql : ∀ i, Integrable (fun y => (f y * p y i) * log (f y * p y i)))
    (hgl : ∀ i, Integrable (fun s => graphMarginal u f p i s * log (graphMarginal u f p i s)))
    (hfl : Integrable (fun y => f y * log (f y)))
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y)))))
    (hD : 1 ≤ D) {w : Y → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hw₀ : ∀ v : V, ‖v‖ = 1 → 0 < sliceC v w)
    (hε : ∀ v : V, ‖v‖ = 1 → log ((Module.finrank ℝ K : ℝ) + 1) - ε ≤ 2 * log (sliceC v w))
    (hi : Integrable fun y => f y * A y)
    (hA : ∀ y, ∀ B : Mat, B.det = 1 → ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10*D) →
      (∑ i, p y i * log (sliceC (u i) (w ∘ leftColumns B))) ≤ A y)
    {x : Y → ι → ℝ} {B : Y → Mat} (hx : Measurable x)
    (hγ : Measurable fun y => scaledPair (p y) (directionKernel u) (x y))
    (hr : ∀ y, DirectionRoute D u (p y) (x y) (B y)) :
      let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
      let L := directionLoss D ε u f A p γ
      Integrable L ∧ (∀ y, 0 ≤ L y ∧ f y * routingGap D u (p y) (γ y) (B y) ≤ L y) ∧
      Integrable (missingDensity f γ) ∧ (∀ y, 0 ≤ missingDensity f γ y) ∧
      ∀ H : ι → ι → Y → ℝ, (∀ i j, Measurable (H i j)) → (∀ i j z, |H i j z| ≤ 1) →
        2 * tangentEntropy u f p + (∫ y, f y * log (f y)) -
        (∫ y, f y * log (f y / (b (X y) * c (C y)))) + (∫ y, L y) +
        (∫ y, missingDensity f γ y) +
        ((∫ y, pairedTest u f γ H y) - productTestMean (graphMarginal u f p) H)^2 / 2 ≤
        2 * (∫ y, f y * A y) + 2 * exp (M-D) + (3 * exp (-2*D) + ε) := by
  have hq (i : ι) : Integrable (fun y => f y * p y i) := by
    refine hf.mono' (hf.aemeasurable.mul
      (hm.eval (a := i)).aemeasurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf₀ y).le (hp y i))]
    exact mul_le_of_le_one_right (hf₀ y).le
      ((single_le_sum (fun j _ => hp y j) (mem_univ i)).trans_eq (h1 y))
  obtain ⟨hs,hscore⟩ := observed_entropy u X C h.unit hf₀ hp h1 hq hql hgl hfl hI
  let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
  have hg : ∀ y, PartialPair (p y) (directionKernel u) (γ y) := fun y => (hr y).feasible
  have he : Integrable (fun y => f y * pairValue D (p y) (directionKernel u) (γ y)) :=
    (integrable_scalingCost hf hp h1 hm hx hγ (fun y => (hr y).capped) hg).congr
      (ae_of_all _ fun y => congrArg (f y * ·) (hr y).dual.symm)
  obtain ⟨hl,hl'⟩ := loss_integral (ε := ε) hf hf1 hi he
  obtain ⟨hd,hd',_⟩ := partialPair_integrable hf hf₀ h1 hγ hg
  refine ⟨hl,?_,hd,hd',?_⟩
  · intro y
    have ht := mul_le_mul_of_nonneg_left
      ((hr y).test_bound h.unit (hp y) (h1 y) hD hw hc hw₀ hε (hA y)) (hf₀ y).le
    exact ⟨(mul_nonneg (hf₀ y).le (hr y).gap).trans ht,ht⟩
  intro H hH hH'
  have ht := h.entropy_bound hf hf₀ hf1 hp h1 hγ hg hs he hH hH'
  rw [hscore] at ht
  rw [hl']
  linarith only [ht]

/-- Finite quantitative form of (3.1) and (3.10) for the actual conditional
tangent entropy. The last log ratio in the score is mutual information for
the actual two endpoint densities. The same measurable choice works for
all bounded measurable tests of the two graph labels. -/
theorem single_block_entropy [Nonempty ι] {M D ε : ℝ}
    {u : ι → V} {X C : EndPt} {b c : V → ℝ} {f A : Y → ℝ} {p : Y → ι → ℝ}
    (h : BlockReference M u X C (graphMarginal u f p) b c)
    (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1) (hm : Measurable p)
    (hql : ∀ i, Integrable (fun y => (f y * p y i) * log (f y * p y i)))
    (hgl : ∀ i, Integrable (fun s => graphMarginal u f p i s * log (graphMarginal u f p i s)))
    (hfl : Integrable (fun y => f y * log (f y)))
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y)))))
    (hD : 1 ≤ D) {w : Y → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hw₀ : ∀ v : V, ‖v‖ = 1 → 0 < sliceC v w)
    (hε : ∀ v : V, ‖v‖ = 1 → log ((Module.finrank ℝ K : ℝ) + 1) - ε ≤ 2 * log (sliceC v w))
    (hi : Integrable fun y => f y * A y)
    (hA : ∀ y, ∀ B : Mat, B.det = 1 → ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10*D) →
      (∑ i, p y i * log (sliceC (u i) (w ∘ leftColumns B))) ≤ A y) :
    ∃ (x : Y → ι → ℝ) (B : Y → Mat),
      let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
      let L := directionLoss D ε u f A p γ
      Measurable x ∧ (∀ i j, Measurable fun y => B y i j) ∧ Measurable γ ∧
      (∀ y, DirectionRoute D u (p y) (x y) (B y)) ∧
      Integrable L ∧ (∀ y, 0 ≤ L y ∧ f y * routingGap D u (p y) (γ y) (B y) ≤ L y) ∧
      Integrable (missingDensity f γ) ∧ (∀ y, 0 ≤ missingDensity f γ y) ∧
      ∀ H : ι → ι → Y → ℝ, (∀ i j, Measurable (H i j)) → (∀ i j z, |H i j z| ≤ 1) →
        2 * tangentEntropy u f p + (∫ y, f y * log (f y)) -
        (∫ y, f y * log (f y / (b (X y) * c (C y)))) + (∫ y, L y) +
        (∫ y, missingDensity f γ y) +
        ((∫ y, pairedTest u f γ H y) - productTestMean (graphMarginal u f p) H)^2 / 2 ≤
        2 * (∫ y, f y * A y) + 2 * exp (M-D) + (3 * exp (-2*D) + ε) := by
  obtain ⟨x,B,hx,hB,hγ,hr⟩ := measurable_direction_route hD h.unit hm hp h1
  exact ⟨x,B,hx,hB,hγ,hr,single_block_entropy_of_route h hf hf₀ hf1 hp h1 hm hql hgl hfl hI
    hD hw hc hw₀ hε hi hA hx hγ hr⟩

end PriceEntropy

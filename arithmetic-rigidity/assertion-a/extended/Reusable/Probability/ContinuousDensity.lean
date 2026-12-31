module

public import Mathlib.Probability.Density
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous densities of independent pairs

An almost-everywhere product representation of a continuous joint density forces the
rectangle identity at every point. No continuous representatives of the marginal
densities are required.
-/

public section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F}
  [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

/-- A continuous function that is almost everywhere a product of two scalar functions
satisfies the rectangle identity everywhere, for reference measures of full support. -/
theorem rectangle_of_ae_eq_mul [SFinite μ] [SFinite ν] {f : E × F → ℝ} (hf : Continuous f)
    {g : E → ℝ} {h : F → ℝ} (he : f =ᵐ[μ.prod ν] fun z => g z.1 * h z.2)
    (x x' : E) (y y' : F) :
    f (x, y) * f (x', y') = f (x, y') * f (x', y) := by
  have rows : ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, f (u, v) = g u * h v := ae_ae_of_ae_prod he
  have main : (fun z : E × E => f (z.1, y) * f (z.2, y')) =
      (fun z : E × E => f (z.1, y') * f (z.2, y)) := by
    refine Measure.eq_of_ae_eq (μ := μ.prod μ) ?_ (by fun_prop) (by fun_prop)
    filter_upwards [quasiMeasurePreserving_fst.ae rows, quasiMeasurePreserving_snd.ae rows]
      with z hu hv
    have hy : (fun w : F × F => f (z.1, w.1) * f (z.2, w.2)) =
        (fun w : F × F => f (z.1, w.2) * f (z.2, w.1)) := by
      refine Measure.eq_of_ae_eq (μ := ν.prod ν) ?_ (by fun_prop) (by fun_prop)
      filter_upwards [quasiMeasurePreserving_fst.ae hu, quasiMeasurePreserving_snd.ae hu,
        quasiMeasurePreserving_fst.ae hv, quasiMeasurePreserving_snd.ae hv] with w hu₁ hu₂ hv₁ hv₂
      rw [hu₁, hu₂, hv₁, hv₂]
      ac_rfl
    exact congrFun hy (y, y')
  exact congrFun main (x, x')

/-- A continuous nonnegative joint density of independent variables satisfies the
pointwise rectangle identity, including at a prescribed base point of measure zero. -/
theorem IndepFun.density_rectangle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [SigmaFinite μ] [SigmaFinite ν] {X : Ω → E} {Y : Ω → F}
    (hind : IndepFun X Y P) [HasPDF (fun ω => (X ω, Y ω)) P (μ.prod ν)]
    {f : E × F → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (he : pdf (fun ω => (X ω, Y ω)) P (μ.prod ν) =ᵐ[μ.prod ν]
      fun z => ENNReal.ofReal (f z)) (x x' : E) (y y' : F) :
    f (x, y) * f (x', y') = f (x, y') * f (x', y) := by
  have hp := (pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf (μ := μ) (ν := ν)).mp hind
  refine rectangle_of_ae_eq_mul (μ := μ) (ν := ν) hf
    (g := fun u => (pdf X P μ u).toReal) (h := fun v => (pdf Y P ν v).toReal) ?_ x x' y y'
  filter_upwards [he.symm.trans hp] with z hz
  simpa only [ENNReal.toReal_ofReal (hn z), ENNReal.toReal_mul] using congrArg ENNReal.toReal hz

end ProbabilityTheory

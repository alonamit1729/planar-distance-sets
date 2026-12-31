module

public import Reusable.Probability.IndependentLinearImages
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Reusable.MeasureTheory.NoPeriod
import Reusable.Algebra.Group.AxisDichotomy
import Reusable.Analysis.PolynomialSplitting

/-!
# Dependence of complementary images of a reciprocal polynomial density

Suppose the denominator grows subquartically on each affine line
parallel to an axis or to the diagonal. Independent linear images of
complementary dimensions would force a nontrivial additive projection
that fixes or annihilates each vector in these three subspaces.
-/

public section

open Filter MeasureTheory Function Module
open scoped Topology

namespace ProbabilityTheory

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F] [Nontrivial F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] [Nontrivial G]

/-- Surjective real-linear images of complementary positive dimensions
cannot be independent for a finite law on a product whose density is an
inverse power of a positive function polynomial on lines, with subquartic
growth on every translate of each direction of the form (au,bu). -/
theorem not_indepFun_of_split_density
    {μ ν : Measure (E × E)} [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]
    {p : E × E → ℝ} (hc : Continuous p) (hp : ∀ z, 0 < p z)
    (hl : ∀ z w, ∃ q : Polynomial ℝ, ∀ t : ℝ, q.eval t = p (z + t • w))
    (hw : ∀ z : E × E, ∀ u : E, ∀ a b : ℝ,
      Tendsto (fun t : ℝ => p (z + t • (a • u, b • u)) / t ^ 4) atTop (𝓝 0))
    {c : ℝ} (hc' : 0 < c) {m : ℕ} (hm : m ≠ 0)
    (hd : ν = μ.withDensity fun z => ENNReal.ofReal (c * (p z ^ m)⁻¹))
    {X : (E × E) →ₗ[ℝ] F} {Y : (E × E) →ₗ[ℝ] G}
    (hx : Surjective X) (hy : Surjective Y) (hdim : finrank ℝ (E × E) = finrank ℝ (F × G)) :
    ¬IndepFun X Y ν := by
  intro h
  have hcon : Continuous (fun z => c * (p z ^ m)⁻¹) :=
    continuous_const.mul ((hc.pow m).inv₀ fun z => (pow_pos (hp z) m).ne')
  have hpos (z : E × E) := mul_pos hc' (inv_pos.mpr (pow_pos (hp z) m))
  have hn (r : E × E) (hr : r ≠ 0) : ∃ x, p (x + r) ≠ p x := by
    obtain ⟨x,hx'⟩ := exists_ne_add_of_finite_density hcon hpos hd r hr
    exact ⟨x, fun e => hx' (by rw [e])⟩
  obtain ⟨T, h0, h1, ht, hfac⟩ :=
    h.exists_projection_density_mul hcon hpos hd hx hy hdim
  have hf (z : E × E) : p z * p 0 = p (T z) * p (z - T z) := by
    have he := hfac z
    rw [mul_mul_mul_comm, mul_mul_mul_comm c _ c] at he
    have he' := mul_left_cancel₀ (mul_ne_zero hc'.ne' hc'.ne') he
    rw [← mul_inv, ← mul_inv, inv_inj, ← mul_pow, ← mul_pow] at he'
    exact (pow_left_inj₀ (mul_pos (hp z) (hp 0)).le
      (mul_pos (hp _) (hp _)).le hm).mp he'
  have ha (u : E) (a b : ℝ) :=
    eq_zero_or_eq_of_split hp hl hn T ht hf (a • u, b • u) (fun z => hw z u a b)
  apply (T.eq_zero_or_eq_id_of_axes_diagonal ?_ ?_ ?_).elim h0 h1
  · intro u
    simpa only [one_smul, zero_smul] using ha u 1 0
  · intro u
    simpa only [one_smul, zero_smul] using ha u 0 1
  · intro u
    simpa only [one_smul] using ha u 1 1

end ProbabilityTheory

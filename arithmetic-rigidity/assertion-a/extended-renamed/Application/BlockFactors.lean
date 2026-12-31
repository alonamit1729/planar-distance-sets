module

public import Application.GraphFrame
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Factorization at the comparison plane

At a direct sum of blocks the tangent and normal coordinates have separate
volume-preserving product decompositions. The factors below already include
the prescribed linear changes in the block tests.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {X T I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  [Fintype I] {B : I → Type*} [∀ i, MeasureSpace (B i)] [∀ i, SigmaFinite (volume : Measure (B i))]
  {Q J : ℝ} {W : X × X → ℝ}

/-- A section of the weight in direct sum coordinates. The first and
second variables of a factor are its tangent and normal inputs. -/
structure BlockFactors (B : I → Type*) [∀ i, MeasureSpace (B i)]
    (W : X × X → ℝ) (f : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) where
  tangent : T → ∀ i, B i
  normal : T → ∀ i, B i
  tan_vol : MeasurePreserving tangent volume volume
  nor_vol : MeasurePreserving normal volume volume
  tan_emb : MeasurableEmbedding tangent
  nor_emb : MeasurableEmbedding normal
  weight : X → (i : I) → B i → B i → ℝ
  split : ∀ y t s, W (y, f.symm (WithLp.toLp 2 (t,s))) =
    ∏ i, weight y i (tangent t i) (normal s i)

namespace BlockFactors

variable {f : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)}

/-- The block normalizer is the integral of the squared marginal. -/
noncomputable def factor (d : BlockFactors B W f) (y : X) (i : I) : ℝ :=
  ∫ s, (∫ t, d.weight y i t s) ^ 2

/-- Factor the normalizer by two applications of finite product integration.
The positivity of the global normalizer ensures every logarithm is defined. -/
theorem log_product (d : BlockFactors B W f) (h : GraphTest W Q) (y : X) :
    log (graphC W f y) = ∑ i, log (d.factor y i) := by
  let r := fun i s => ∫ t, d.weight y i t s
  have hr (s) : graphRho W f y s = ∏ i, r i (d.normal s i) := by
    unfold graphRho
    simp_rw [d.split]
    exact (d.tan_vol.integral_comp d.tan_emb
      (fun v => ∏ i, d.weight y i (v i) (d.normal s i))).trans
      (integral_fintype_prod_volume_eq_prod (fun i t => d.weight y i t (d.normal s i)))
  have hc : graphC W f y = ∏ i, d.factor y i := by
    unfold graphC
    simp_rw [hr, ← prod_pow]
    exact (d.nor_vol.integral_comp d.nor_emb (fun v => ∏ i, r i (v i) ^ 2)).trans
      (integral_fintype_prod_volume_eq_prod (fun i s => r i s ^ 2))
  have hp := (h.channel f 0).1 y
  rw [hc] at hp ⊢
  exact log_prod (prod_ne_zero_iff.mp hp.ne')

/-- The direct-sum tolerance is smaller than the rounding tolerance. -/
theorem projector_scale (hQ : 4096 ≤ Q) (hJ : Q ^ 12 ≤ J) :
    exp (-3 * J) ≤ exp (Q ^ 8) * exp (-J) / 2 := by
  have hj : 0 ≤ J := (show 0 ≤ Q ^ 12 by positivity).trans hJ
  have hq : 1 ≤ Q ^ 8 := one_le_pow₀ (by linarith only [hQ])
  have hr : 2 ≤ exp (Q ^ 8) := by linarith only [hq, add_one_le_exp (Q ^ 8)]
  refine (exp_le_exp.mpr (show -3 * J ≤ -J by linarith only [hj])).trans ?_
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact mul_le_mul_of_nonneg_right hr (exp_pos _).le

/-- Quantitative (4.5) for product data. Unlike the rounding error in
the grid estimate, the projector displacement here may be exp(−3J). -/
theorem log_product_approx (d : BlockFactors B W f) (h : GraphTest W Q)
    (hQ : 4096 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T))
    (he : ‖e.firstSubspace.starProjection - f.firstSubspace.starProjection‖ ≤
      exp (-3 * J)) (y : X) :
    |log (graphC W e y) - (∑ i, log (d.factor y i))| ≤ exp (-Q) := by
  rw [← d.log_product h y]
  exact (h.projector e f hQ hJ hd (he.trans (projector_scale hQ hJ)) y).1

end BlockFactors
end PriceEntropy

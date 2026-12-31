module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real complex structures on Euclidean planes

Orthogonalize a real complex structure by the intermediate value theorem on a
line segment. In two dimensions, a single axis stretch then makes it the
standard quarter turn. No decomposition of a general matrix is needed.
-/

public section

open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous operator whose square is minus the identity admits a unit vector
orthogonal to its image, with length nondecreasing on this vector. -/
theorem exists_unit_orthogonal_image [Nontrivial E] (J : E →L[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪u, J u⟫ = 0 ∧ 1 ≤ ‖J u‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let v : ℝ → E := fun t => (1 - t) • x + t • J x
  have hv (t : ℝ) : v t ≠ 0 := by
    have hid : (1 - t) • v t - t • J (v t) = ((1 - t)^2 + t^2) • x := by
      simp only [v, map_add, map_smul, hJ, smul_add, smul_smul, smul_neg, add_smul, sq]
      rw [mul_comm t (1 - t)]
      abel
    intro hz
    have hpos : 0 < (1-t)^2 + t^2 := by nlinarith [sq_nonneg (t - 1/2)]
    rw [hz, map_zero, smul_zero, smul_zero, sub_zero] at hid
    exact (smul_ne_zero hpos.ne' hx) hid.symm
  have hc : Continuous v :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let f : ℝ → ℝ := fun t => ⟪v t, J (v t)⟫
  have hf : Continuous f := hc.inner (J.continuous.comp hc)
  have he : f 1 = -f 0 := by
    simp only [f, v, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero, hJ,
      inner_neg_right, real_inner_comm (J x) x]
  have hz : (0 : ℝ) ∈ f '' Set.Icc (0 : ℝ) 1 := by
    rcases le_total (f 0) 0 with h | h
    · exact intermediate_value_Icc zero_le_one hf.continuousOn ⟨h, by linarith⟩
    · exact intermediate_value_Icc' zero_le_one hf.continuousOn ⟨by linarith, h⟩
  obtain ⟨t, _, ht⟩ := hz
  change ⟪v t, J (v t)⟫ = 0 at ht
  obtain ⟨y, hy, ho, hle⟩ : ∃ y : E, y ≠ 0 ∧ ⟪y, J y⟫ = 0 ∧ ‖y‖ ≤ ‖J y‖ := by
    rcases le_total ‖v t‖ ‖J (v t)‖ with h | h
    · exact ⟨v t, hv t, ht, h⟩
    · refine ⟨J (v t), ?_, ?_, ?_⟩
      · intro h0
        have := hJ (v t)
        rw [h0, map_zero, eq_neg_iff_add_eq_zero, zero_add] at this
        exact hv t this
      · rw [hJ, inner_neg_right, real_inner_comm, ht, neg_zero]
      · rwa [hJ, norm_neg]
  refine ⟨‖y‖⁻¹ • y, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero]
  · rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      ← div_eq_inv_mul, one_le_div (norm_pos_iff.mpr hy)]
    exact hle

private theorem quarter_turn_bound (a : ℝ) (ha : 1 ≤ a) {z w : ℂ}
    (hr : w.re = -z.im / a) (hi : w.im = a * z.re) :
    ‖w‖ ≤ a * ‖z‖ := by
  have hpa : 0 < a := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hr, hi]
  have hs : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hle := le_trans (div_le_self (sq_nonneg z.im) hs) (le_mul_of_one_le_left
    (sq_nonneg z.im) hs)
  rw [← sq, div_pow, neg_sq]
  linarith

variable [FiniteDimensional ℝ E]

/-- A real operator squaring to minus the identity on a Euclidean plane admits
orthonormal coordinates in which its columns are `(0, a)` and `(-1/a, 0)`.
Here `a` is its operator norm, always at least one. -/
theorem exists_quarter_turn_coordinates (J : E →L[ℝ] E) (hd : Module.finrank ℝ E = 2)
    (hJ : ∀ x, J (J x) = -x) :
    ∃ (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℝ), 1 ≤ a ∧ ‖J‖ = a ∧
      ∀ x, (e (J x)).re = -(e x).im / a ∧ (e (J x)).im = a * (e x).re := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ E by omega)
  obtain ⟨u, hu, huJ, ha⟩ := J.exists_unit_orthogonal_image hJ
  let a := ‖J u‖
  have hpa : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let v := a⁻¹ • J u
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hpa.le]
    exact inv_mul_cancel₀ hpa.ne'
  have huv : ⟪u, v⟫ = 0 := by
    simp only [v, real_inner_smul_right, huJ, mul_zero]
  let T : ℂ →ₗᵢ[ℝ] E :=
    { toFun := fun z => z.re • u + z.im • v
      map_add' := fun z w => by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
      map_smul' := fun r z => by
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul]
      norm_map' := fun z => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have hz : ⟪z.re • u, z.im • v⟫ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero]
        change ‖z.re • u + z.im • v‖ ^ 2 = ‖z‖ ^ 2
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz,
          norm_smul, norm_smul, hu, hv, mul_one, mul_one, ← sq, ← sq ‖z.im‖,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          Complex.sq_norm, Complex.normSq_apply, sq, sq] }
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := T.toLinearMap) (Complex.finrank_real_complex.trans hd.symm)).mp T.injective
  let e := (LinearIsometryEquiv.ofSurjective T hsurj).symm
  have he (x : E) : (e (J x)).re = -(e x).im / a ∧ (e (J x)).im = a * (e x).re := by
    let z : ℂ := ⟨-(e x).im / a, a * (e x).re⟩
    have hz : e.symm z = J x := by
      calc
        e.symm z = J (e.symm (e x)) := by
          change (-(e x).im / a) • u + (a * (e x).re) • v =
            J ((e x).re • u + (e x).im • v)
          simp only [map_add, map_smul, v, hJ, smul_smul, smul_neg, div_eq_mul_inv,
            neg_mul, neg_smul]
          rw [mul_comm a, mul_assoc, mul_inv_cancel₀ hpa.ne', mul_one, add_comm]
        _ = J x := by rw [e.symm_apply_apply]
    rw [← e.symm_apply_eq.mp hz]
    exact ⟨rfl, rfl⟩
  refine ⟨e, a, ha, le_antisymm (J.opNorm_le_bound hpa.le ?_) ?_, he⟩
  · intro x
    simpa only [e.norm_map] using quarter_turn_bound a ha (he x).1 (he x).2
  · simpa only [hu, mul_one] using J.le_opNorm u

end ContinuousLinearMap

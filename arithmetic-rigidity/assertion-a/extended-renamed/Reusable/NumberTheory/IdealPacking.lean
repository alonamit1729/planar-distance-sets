module

public import Reusable.NumberTheory.FractionalSeparation
import Reusable.Analysis.PowerPacking
import Reusable.LinearAlgebra.RealSpanBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic packing of points with bounded denominators

Use the real span of the rescaled embedding of the rational vector space.
Only an upper bound on its dimension is needed. Conjugate embeddings
may have different coordinate diameters.
-/

public section
open Finset Module
open scoped nonZeroDivisors
namespace FractionalIdeal

set_option maxHeartbeats 1500000 in
/-- Count points with specified coordinate diameters at every embedding.
The denominator can vary across points. For a single denominator one
can instead apply the estimate to the dilated set, with denominator one. -/
theorem card_le_of_embedding_diameters {R K Y : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K] {I : FractionalIdeal R⁰ K}
    {s : Finset Y} (z : Y → K) (r : (K →ₐ[ℚ] ℂ) → ℝ) {B V : ℝ}
    (hI : I ≠ 0) (hz : Set.InjOn z s) (hr : ∀ σ, 0 < r σ)
    (hB : 0 ≤ B) (hV : 1 ≤ V)
    (hvol : (B*B)^finrank ℚ K * ∏ σ, r σ ≤ V * (absNorm I:ℝ))
    (hden : ∀ i ∈ s, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ B ∧ (m:K)*z i ∈ I)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i) - σ (z j)‖ ≤ r σ) :
    (s.card:ℝ) ≤ 3 ^ finrank ℚ K * V := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let f : K →ₗ[ℚ] ((K →ₐ[ℚ] ℂ) → ℂ) :=
    { toFun := fun x σ => σ x / (r σ : ℂ)
      map_add' := by intro x y; ext σ : 1; simp only [map_add,Pi.add_apply,add_div]
      map_smul' := by
        intro q x
        ext σ : 1
        change σ.toLinearMap (q • x) / (r σ:ℂ) = q • (σ.toLinearMap x / (r σ:ℂ))
        rw [map_smul,div_eq_mul_inv,div_eq_mul_inv,smul_mul_assoc] }
  have hp : (0:ℝ) < (absNorm I:ℝ) := by
    exact_mod_cast (absNorm_nonneg I).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp hI))
  have hnorm (i j : Y) (σ : K →ₐ[ℚ] ℂ) :
      ‖(f (z i) - f (z j)) σ‖ = ‖σ (z i) - σ (z j)‖ / r σ := by
    change ‖σ (z i) / (r σ:ℂ) - σ (z j) / (r σ:ℂ)‖ = _
    rw [← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (hr σ).le]
  obtain ⟨S,hS,he,hs⟩ := f.exists_real_span_bound
  let x : Y → S := fun i => ⟨f (z i),hs _⟩
  have hv := zero_lt_one.trans_le hV
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → V⁻¹ ≤ ‖x i - x j‖ ^ finrank ℚ K := by
    intro i hi j hj hij
    let D := ‖f (z i) - f (z j)‖
    have hD : 0 ≤ D := norm_nonneg _
    obtain ⟨m,hm,hm',hi'⟩ := hden i hi
    obtain ⟨n,hn,hn',hj'⟩ := hden j hj
    have hd (σ : K →ₐ[ℚ] ℂ) : ‖σ (z i) - σ (z j)‖ ≤ D * r σ := by
      rw [← div_le_iff₀ (hr σ),← hnorm]
      exact norm_le_pi_norm _ _
    change V⁻¹ ≤ D ^ finrank ℚ K
    rw [inv_le_iff_one_le_mul₀ hv]
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul]
    calc
      _ ≤ ((m:ℝ)*n*D)^finrank ℚ K * ∏ σ, r σ :=
        absNorm_le_of_cleared_sub hm hn hi' hj' (fun h => hij (hz hi hj h)) r hd
      _ ≤ (B*B*D)^finrank ℚ K * ∏ σ, r σ := by
        have hprod := prod_nonneg (s := univ) (fun σ _ => (hr σ).le)
        gcongr
      _ = D ^ finrank ℚ K * ((B*B)^finrank ℚ K * ∏ σ, r σ) := by
        rw [mul_pow]; ring
      _ ≤ D^finrank ℚ K * (V * (absNorm I:ℝ)) :=
        mul_le_mul_of_nonneg_left hvol (pow_nonneg hD _)
      _ = _ := by ring
  rw [← div_le_iff₀ hv,div_eq_mul_inv]
  have hpow : V⁻¹ ≤ (1:ℝ)^finrank ℚ K := by
    rw [one_pow]
    exact inv_le_one_of_one_le₀ hV
  have hdiam' : ∀ i ∈ s, ∀ j ∈ s, ‖x i - x j‖ ≤ 1 := by
    intro i hi j hj
    change ‖f (z i) - f (z j)‖ ≤ 1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun σ => ?_)
    rw [hnorm,div_le_iff₀ (hr σ),one_mul]
    exact hdiam i hi j hj σ
  simpa only [mul_one] using Metric.card_mul_le_of_pow_separation_of_finrank_le
    (finrank ℚ K) finrank_pos he (inv_pos.mpr hv) zero_lt_one hpow hdiam' hsep

end FractionalIdeal

module

public import Application.BoxPacking
public import Reusable.NumberTheory.FractionalSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cell estimate of §29 from ideal membership

Every ordinary conjugate contributes separately to the volume. The chart
need only dominate the normalized distances in each embedding. No
discriminant estimate or common denominator is needed for this step.
-/

public section
open Real Finset Module
open scoped nonZeroDivisors
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3000000

variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra ℚ L] [Module.Finite ℚ L]

/-- Maximum mass for the uniform law on the original sample. The coordinates
in the grid may be given by any orthonormal basis, with any shift. -/
theorem box_cell_mass_of_fractional_ideal {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] (v : Y → E)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) (a : Fin (finrank ℝ E) → ℝ)
    {q M : ℝ} (hM : 5 ≤ M) (hq : 4 ≤ q) (hn : 1 ≤ (Fintype.card Y:ℝ))
    (hV : q ^ 41 ≤ log (2 * (Fintype.card Y:ℝ)) ^ (2/25:ℝ))
    (z : Y → L) (I : FractionalIdeal R⁰ L) (ρ : (L →ₐ[ℚ] ℂ) → ℝ)
    (hd : finrank ℝ E = finrank ℚ L) (hdq : (finrank ℚ L:ℝ) ≤ q)
    (hz : Function.Injective z) (hI : I ≠ 0)
    (hvol : ∏ σ, ρ σ ≤ (Fintype.card Y:ℝ) * exp q * (I.absNorm:ℝ))
    (hden : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp q ∧ (m:L)*z i ∈ I)
    (hdom : ∀ i j, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (z i) - σ (z j)‖ ≤ ‖v i - v j‖ * ρ σ) :
    let cell y := gridIndex a (exp (-(q^40))) (e (v y))
    ∀ u, ((univ.filter fun y => cell y = u).card : ℝ) / Fintype.card Y ≤
      exp (-(finrank ℝ E : ℝ) * q ^ 40 + M * q ^ 2) := by
  have hp : (0:ℝ) < (I.absNorm : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg I).lt_of_ne
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp hI))
  refine box_cell_mass_of_separation v e a hM hq hn hV (by rw [hd]; exact finrank_pos)
    (by rw [hd]; exact hdq) ?_
  intro i j hij
  obtain ⟨m,hm,hm',hi⟩ := hden i
  obtain ⟨n,hn₀,hn',hj⟩ := hden j
  let d := finrank ℚ L
  let N := (Fintype.card Y:ℝ)
  let D := ‖v i - v j‖
  have hD : 0 ≤ D := norm_nonneg _
  have h₀ : 0 < N := zero_lt_one.trans_le hn
  have hle : (I.absNorm:ℝ) ≤ exp ((2*(d:ℝ)+1)*q) * (N * D^d) * (I.absNorm:ℝ) := by
    calc
      _ ≤ ((m:ℝ)*n*D)^d * ∏ σ, ρ σ :=
        FractionalIdeal.absNorm_le_of_cleared_sub hm hn₀ hi hj (hz.ne hij) ρ (hdom i j)
      _ ≤ ((m:ℝ)*n*D)^d * (N * exp q * (I.absNorm:ℝ)) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      _ ≤ (exp q * exp q * D)^d * (N * exp q * (I.absNorm:ℝ)) := by gcongr
      _ = _ := by
        rw [mul_pow,← exp_add,← exp_nat_mul,
          show (2*(d:ℝ)+1)*q = (d:ℝ)*(q+q) + q by ring,exp_add]
        ring
  rw [mul_comm (exp _) (N * D^d)] at hle
  rw [hd,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hle) hp

end PriceEntropy

module

public import Reusable.NumberTheory.IdealPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The small cells excluded at the beginning of §29

An arbitrary disk in one embedding is allowed. There is no dependence
on a chart or choice of ordinary conjugacy representatives.
-/

public section
open Real Finset Module
open scoped nonZeroDivisors
namespace PriceEntropy
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

/-- Bound for the mass in one small disk using the original denominators.
For a neighborhood of fixed multiple radius one can cover by a bounded
number of these disks. -/
theorem card_thin_box_cell {R L Y : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra ℚ L] [Module.Finite ℚ L] [Fintype Y]
    (z : Y → L) (I : FractionalIdeal R⁰ L) (ρ : (L →ₐ[ℚ] ℂ) → ℝ)
    {q : ℝ} (hq : 4 ≤ q) (hdq : (finrank ℚ L:ℝ) ≤ q)
    (hn : exp (q^3) ≤ (Fintype.card Y:ℝ))
    (hz : Function.Injective z) (hI : I ≠ 0) (hρ : ∀ σ, 0 < ρ σ)
    (hvol : ∏ σ, ρ σ ≤ (Fintype.card Y:ℝ) * exp q * (I.absNorm:ℝ))
    (hden : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp q ∧ (m:L)*z i ∈ I)
    (hpt : ∀ i, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (σ₀ : L →ₐ[ℚ] ℂ) (w : ℂ) (s : Finset Y)
    (hs : ∀ i ∈ s, ‖σ₀ (z i) - w‖ ≤ exp (-(q^3)) * ρ σ₀) :
    (s.card:ℝ) ≤ (Fintype.card Y:ℝ) * exp (-(q^3) + 5*q^2) := by
  classical
  let d := finrank ℚ L
  let n := (Fintype.card Y:ℝ)
  let V := n * exp (-(q^3) + (3*(d:ℝ)+1)*q)
  let g := fun σ : L →ₐ[ℚ] ℂ => if σ = σ₀ then exp (-(q^3)) else 1
  let r := fun σ => 2 * g σ * ρ σ
  have hg (σ) : 0 < g σ := by unfold g; split <;> positivity
  have hr (σ) : 0 < r σ := mul_pos (mul_pos (by norm_num) (hg σ)) (hρ σ)
  have hq₀ : 0 < q := by linarith
  have hv : 1 ≤ V := by
    calc
      _ ≤ exp (q^3) * exp (-(q^3) + (3*(d:ℝ)+1)*q) := by
        rw [← exp_add,one_le_exp_iff]
        linarith only [show 0 ≤ (3*(d:ℝ)+1)*q by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (exp_pos _).le
  have h₂ : 2 ≤ exp q := by linarith only [hq,Real.add_one_le_exp q]
  have hprod : ∏ σ, g σ = exp (-(q^3)) := by simp [g]
  have hb : (exp q * exp q)^d * ∏ σ, r σ ≤ V * (I.absNorm:ℝ) := by
    have hρ' : 0 ≤ ∏ σ, ρ σ := prod_nonneg (fun σ _ => (hρ σ).le)
    unfold r
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,AlgHom.card,hprod]
    calc
      _ ≤ (exp q * exp q)^d *
          (exp q ^ d * exp (-(q^3)) * (n * exp q * (I.absNorm:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) h₂ d) (exp_pos _).le) hvol hρ' (by positivity)
      _ = _ := by
        unfold V
        rw [← exp_add,← exp_nat_mul,← exp_nat_mul,
          show -(q^3)+(3*(d:ℝ)+1)*q = (d:ℝ)*(q+q) + (d:ℝ)*q + -(q^3) + q by ring]
        simp only [exp_add]
        ring
  have ht : ∀ i ∈ s, ∀ j ∈ s, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (z i) - σ (z j)‖ ≤ r σ := by
    intro i hi j hj σ
    by_cases he : σ = σ₀
    · subst σ
      simp only [r,g,ite_true]
      rw [← sub_sub_sub_cancel_right (σ₀ (z i)) (σ₀ (z j)) w]
      exact (norm_sub_le _ _).trans (by linarith only [hs i hi,hs j hj])
    · simp [r,g,he]
      exact (norm_sub_le _ _).trans (by linarith only [hpt i σ,hpt j σ])
  have ha := FractionalIdeal.card_le_of_embedding_diameters z r hI hz.injOn hr
    (exp_pos _).le hv hb (fun i _ => hden i) ht
  refine ha.trans ?_
  have h₃ : 3 ≤ exp q := by linarith only [hq,Real.add_one_le_exp q]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₃ d)
    (zero_le_one.trans hv)).trans ?_
  unfold V
  rw [← exp_nat_mul,mul_left_comm,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  have hdd : (d:ℝ) ≤ q := hdq
  nlinarith only [mul_le_mul_of_nonneg_right hdd hq₀.le,hq]

end PriceEntropy

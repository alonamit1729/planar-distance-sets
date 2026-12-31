module

public import Application.DegreeFromBoxCount
import Reusable.Analysis.UnitGenerated
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The degree bound in the original box and comparison coordinates

The §28 input here concerns equal-length pairs of ordered nonzero segments,
before the direct similarity putting the sample inside the given subfield.
The scale, exponents, quantifier order and final power bound follow §29.
-/

public section
open Real Finset Module Filter InformationTheory
open scoped nonZeroDivisors ComplexConjugate
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 4500000

/-- The conclusion of §29 from the whole-square case of §28. The two spatial
incidence constants are fixed before the uniform box threshold. A box's
discriminant bound and the distance cutoff are not needed after §28. -/
theorem box_degree_of_whole_square {C D : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C) (two : SpatialTwoRichBound D) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {R Y : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype Y] [DecidableEq Y]
    (K : Subfield ℂ) [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
    (x : Y → ℂ) (a b : ℂ) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let S := T^(100000000:ℕ)
    (∀ v ∈ K, conj v ∈ K) → 2 ≤ n → S ≤ L^(1/1000:ℝ) →
    (finrank ℚ K:ℝ) ≤ (log T)^3 →
    Function.Injective x → a ≠ 0 → (∀ i, (z i:ℂ) = a*x i+b) →
    I ≠ 0 → (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp T * (I.absNorm:ℝ) →
    (∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z i ∈ I) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    n^3*L*S^(-3/5:ℝ) <
      ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card:ℝ) →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  classical
  obtain ⟨H,hH,hq⟩ := degree_of_box_count hC spatial two
  refine ⟨H,hH,?_⟩
  have h₁ := isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)
  filter_upwards [hq, eventually_gt_atTop (1:ℝ), h₁.bound one_pos,
    tendsto_log_atTop.eventually (eventually_ge_atTop (H^2))] with T hT hT₁ hd hlog
  intro R Y _ _ _ _ _ _ K _ _ _ x a b z I ρ n L S hconj hn hS hdeg hx ha he hI hρ
    hvol hden hpt hcount
  have hT₀ := zero_lt_one.trans hT₁
  have hl := log_pos hT₁
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,rpow_natCast,rpow_one,
    abs_of_pos hT₀,abs_of_pos (pow_pos hl 3)] at hd
  have hzt : Function.Injective z := by
    intro i j hij
    apply hx
    have h := congrArg (fun u : K => (u:ℂ)) hij
    change (z i:ℂ) = (z j:ℂ) at h
    rw [he,he] at h
    exact mul_left_cancel₀ ha (add_right_cancel h)
  let ι : K →ₐ[ℚ] ℂ := K.subtype.toRatAlgHom
  obtain ⟨τ,_,hτ,_⟩ := Complex.exists_conj_equiv_of_stable K hconj
  let y := fun i => ι (z i)
  have hs (p : Y × Y) : segmentLength y p = ‖a‖ * segmentLength x p := by
    change ‖(z p.2:ℂ) - (z p.1:ℂ)‖ = ‖a‖ * ‖x p.2 - x p.1‖
    rw [he,he,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
  have heq : sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength y) =
      sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x) := by
    ext p
    simp only [sameFiberPairs,mem_filter,hs,mul_right_inj' (norm_ne_zero_iff.mpr ha)]
  have hcard : (allComparisons y).card =
      (sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card := by
    unfold allComparisons
    rw [card_image_of_injective _ (Equiv.prodProdProdComm Y Y Y Y).injective,heq]
  have hpow : S^(-3/5:ℝ) = (exp (60000000*log T))⁻¹ := by
    rw [Real.rpow_def_of_pos (show 0 < S from pow_pos hT₀ _),← exp_neg]
    unfold S
    rw [log_pow,Nat.cast_ofNat]
    congr 1
    ring
  rw [hpow,← div_eq_mul_inv,← hcard] at hcount
  have h := hT ι τ.toRatAlgEquiv z I ρ hτ hn hS (hdeg.trans hd) hzt hI hρ hvol hden hpt hcount.le
  refine ⟨h,h.trans ?_⟩
  rw [show (3/2:ℝ) = 1/2 + 1 by norm_num,rpow_add hl,rpow_one,← sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hlog) hl.le

end PriceEntropy

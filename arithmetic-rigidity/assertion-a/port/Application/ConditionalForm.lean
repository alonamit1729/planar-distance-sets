module

public import Reusable.Probability.RandomForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Elimination of conditional randomness

Price v1 §3.5 (3.12) to (3.13), at a fixed base point. The input is an
identity of nonnegative integrals over a probability law. No values of the
pair identity are assumed on the diagonal. The density change of variables
yielding the identity is a separate step.
-/

public section

open MeasureTheory ProbabilityTheory Matrix RCLike Module
open scoped ComplexOrder ENNReal

namespace PriceEntropy

private theorem factor_unique {U : Type*} [MeasurableSpace U] {μ : Measure U} [NeZero μ]
    {f g : U → ℝ} (hf : ∀ᵐ u ∂μ, 0 < f u) (hg : ∀ u, 0 < g u)
    (h : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, f u * f v = g u * g v) : f =ᵐ[μ] g := by
  filter_upwards [hf, h] with u hu hrow
  obtain ⟨v, hv, hv'⟩ := (hrow.and h).exists
  obtain ⟨w, hw, hvw⟩ := (hrow.and hv').exists
  apply (pow_left_inj₀ hu.le (hg u).le (by decide : 2 ≠ 0)).mp
  apply mul_right_cancel₀ (mul_pos (hg v) (hg w)).ne'
  calc
    f u ^ 2 * (g v * g w) = (f u * f v) * (f u * f w) := by rw [← hvw]; ring
    _ = _ := by rw [hv, hw]; ring

variable {K U Ω : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U]
  [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace Ω] {μ : Measure U} [μ.IsOpenPosMeasure] [NeZero μ] [SFinite μ]
  {P : Measure Ω} [IsProbabilityMeasure P]

local notation "M" => Matrix (Fin 2) (Fin 2) K

/-- Under the conditional moment identity (3.12) the law of the determinant-one
matrix is a point mass. The rescaled matrix recovers the single-direction factor
and the base density with the exact powers and constant of (3.13).
The representative map `d` need not be continuous. Its scalar evaluations must be. -/
theorem conditional_form_of_pair_density
    {H : Ω → M} (hm : Measurable H)
    (hh : ∀ᵐ ω ∂P, (H ω).PosDef ∧ (H ω).det = 1)
    {d : U → Fin 2 → K}
    (hd : ∀ A : Matrix (Fin 2) (Fin 2) K, Continuous fun u => re (star (d u) ⬝ᵥ (A *ᵥ d u)))
    (hne : ∀ u, d u ≠ 0)
    (hspan : ∀ x : Fin 2 → K, x ≠ 0 → ∃ u t, x = (t : K) • d u)
    {p : U → ℝ} (hp : Measurable p) (hp' : ∀ᵐ u ∂μ, 0 < p u)
    {F : ℝ} (hF : 0 < F)
    (he : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∫⁻ ω, ENNReal.ofReal
      ((re (star (d u) ⬝ᵥ (H ω *ᵥ d u)) ^ (2 * finrank ℝ K))⁻¹ *
       (re (star (d v) ⬝ᵥ (H ω *ᵥ d v)) ^ (2 * finrank ℝ K))⁻¹) ∂P =
        ENNReal.ofReal ((((finrank ℝ K : ℝ) + 1) * F)⁻¹) * ENNReal.ofReal (p u * p v)) :
    ∃ A R : M, A.PosDef ∧ A.det = 1 ∧ P.map H = Measure.dirac A ∧ R.PosDef ∧
      R = (↑((((finrank ℝ K : ℝ) + 1) * F) ^
        (-((4 * finrank ℝ K : ℕ) : ℝ)⁻¹)) : K) • A ∧
      (∀ᵐ u ∂μ, re (star (d u) ⬝ᵥ (R *ᵥ d u)) = p u ^ (-((2 * finrank ℝ K : ℕ) : ℝ)⁻¹)) ∧
      F = ((finrank ℝ K : ℝ) + 1)⁻¹ * (re R.det ^ (2 * finrank ℝ K))⁻¹ := by
  let k := 2 * finrank ℝ K
  let D := (finrank ℝ K : ℝ) + 1
  let C := D * F
  have hk : k ≠ 0 := (Nat.mul_pos (by decide : 0 < 2) (show 0 < finrank ℝ K from finrank_pos)).ne'
  have hD : 0 < D := by unfold D; positivity
  have hC := mul_pos hD hF
  let s := C ^ (-((2 * k : ℕ) : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hC _
  have hs2 : s ^ (2 * k) = C⁻¹ := by
    unfold s
    rw [Real.rpow_neg hC.le, inv_pow, Real.rpow_inv_natCast_pow hC.le (mul_ne_zero (by decide) hk)]
  obtain ⟨A, ha, hdet, hae⟩ := ae_constant_matrix_of_rank_one_moment hm one_ne_zero hh hd hne
    hspan hk hp hp' ENNReal.ofReal_ne_top he
  let R := (s : K) • A
  have hR : R.PosDef := ha.smul (RCLike.ofReal_pos.mpr hs)
  refine ⟨A, R, ha, hdet, ?_, hR, ?_, ?_, ?_⟩
  · rw [Measure.map_congr (g := fun _ => A) hae, Measure.map_const, measure_univ, one_smul]
  · rw [show 4 * finrank ℝ K = 2 * k by unfold k; ring]
  · let q (u) := re (star (d u) ⬝ᵥ (A *ᵥ d u))
    let b (u) := re (star (d u) ⬝ᵥ (R *ᵥ d u))
    have hb (u) : 0 < b u := hR.re_dotProduct_pos (hne u)
    have hq (u) : 0 < q u := ha.re_dotProduct_pos (hne u)
    have hscale (u) : b u = s * q u := by
      unfold b R q
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hprod : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, p u * p v = (b u ^ k)⁻¹ * (b v ^ k)⁻¹ := by
      filter_upwards [he, hp'] with u hu hpu
      filter_upwards [hu, hp'] with v huv hpv
      have hi : ENNReal.ofReal ((q u ^ k)⁻¹ * (q v ^ k)⁻¹) =
          ENNReal.ofReal (C⁻¹) * ENNReal.ofReal (p u * p v) := by
        refine Eq.trans ?_ huv
        rw [← mul_one (ENNReal.ofReal _), ← measure_univ (μ := P), ← lintegral_const]
        apply lintegral_congr_ae
        filter_upwards [hae] with ω hw
        rw [hw]
      have hpos := inv_pos.mpr hC
      rw [← ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg (inv_nonneg.mpr (pow_pos (hq u) k).le) (inv_nonneg.mpr (pow_pos (hq v) k).le))
        (mul_pos hpos (mul_pos hpu hpv)).le] at hi
      rw [hscale u, hscale v, mul_pow, mul_pow]
      calc
        _ = C * ((q u ^ k)⁻¹ * (q v ^ k)⁻¹) := by rw [hi, mul_inv_cancel_left₀ hC.ne']
        _ = _ := by
          rw [show C = (s ^ k * s ^ k)⁻¹ by rw [← sq, ← pow_mul, Nat.mul_comm k 2, hs2, inv_inv]]
          simp only [mul_inv]
          ring
    have heq := factor_unique (g := fun u => (b u ^ k)⁻¹) hp'
      (fun u => inv_pos.mpr (pow_pos (hb u) k)) hprod
    filter_upwards [heq] with u hu
    change b u = p u ^ (-((k : ℝ)⁻¹))
    rw [hu, Real.rpow_neg (inv_pos.mpr (pow_pos (hb u) k)).le, Real.inv_rpow
      (pow_pos (hb u) k).le, inv_inv, Real.pow_rpow_inv_natCast (hb u).le hk]
  · have hrd : re R.det = s ^ 2 := by
      unfold R
      rw [det_smul, hdet, mul_one, Fintype.card_fin, ← ofReal_pow, ofReal_re]
    change F = D⁻¹ * (re R.det ^ k)⁻¹
    rw [hrd, ← pow_mul, hs2, inv_inv]
    exact (inv_mul_cancel_left₀ hD.ne' F).symm

end PriceEntropy

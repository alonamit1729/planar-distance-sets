module

public import Application.GraphFrame
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Product tests at the graph scale

Control the product in the second variable by Mathlib's multilinear norm
estimate. Dependence on the first observation needs only the measurability
of the product. Blocks may have different dimensions.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy
namespace GraphTest

private theorem product_parameters {n : ℕ} {Q : ℝ}
    (hQ : 4096 ≤ Q) (hn : (n : ℝ) ≤ 10 * Q^2) :
    let B := exp (12 * Q^6)
    B ^ n ≤ exp (240 * Q^10) ∧
    n * B ≤ exp (Q^8) ∧
    n * B ^ (n - 1) * B ≤ exp (240 * Q^10) := by
  intro B
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq₆ := one_le_pow₀ hq (n := 6)
  have hq₂ := pow_le_pow_right₀ hq (by decide : (2:ℕ) ≤ 6)
  have hq₈ : 22 * Q ^ 6 ≤ Q ^ 8 := by
    rw [show (8:ℕ) = 2 + 6 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hQ, le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0)]) (by positivity)
  have hq₁₀ := pow_le_pow_right₀ hq (by decide : (8:ℕ) ≤ 10)
  have hB : 1 ≤ B := one_le_exp_iff.mpr (by positivity)
  have h₁ : B ^ n ≤ exp (120 * Q ^ 8) := by
    unfold B
    rw [← exp_nat_mul, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ Q ^ 6 by positivity)]
  have h₂ : (n:ℝ) * B ≤ exp (Q^8) := by
    refine (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ exp (10 * Q^6) by
      linarith only [hn, hq₂, add_one_le_exp (10 * Q^6)]) (zero_le_one.trans hB)).trans ?_
    unfold B
    rw [← exp_add, exp_le_exp]
    linarith only [hq₈]
  refine ⟨h₁.trans (exp_le_exp.mpr (by linarith only [hq₈,hq₁₀,hq₆])), h₂, ?_⟩
  rw [mul_right_comm]
  refine (mul_le_mul h₂ ((pow_le_pow_right₀ hB (Nat.sub_le n 1)).trans h₁)
    (pow_nonneg (zero_le_one.trans hB) _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [hq₈,hq₁₀,hq₆]

/-- Blockwise height, Lipschitz, support and normalization estimates imply
the full graph test hypotheses. The coordinate map has contractive components
and bounds the ambient norm by the sum of component norms. The bound permits
the empty product and requires no regularity of the individual choices in
the first observation. -/
theorem of_product {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype I]
    {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)]
    [∀ i, FiniteDimensional ℝ (Z i)] [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {Q : ℝ} (hQ : 4096 ≤ Q) (hn : (Fintype.card I : ℝ) ≤ 10 * Q^2)
    (β : X → ∀ i, Z i) (hβ : MeasurePreserving β volume volume)
    (hemb : MeasurableEmbedding β)
    (hcontr : ∀ x x' i, ‖β x i - β x' i‖ ≤ ‖x - x'‖)
    (hnorm : ∀ x, ‖x‖ ≤ ∑ i, ‖β x i‖)
    (w : ∀ i, X → Z i → ℝ) {W : X × X → ℝ} (hm : Measurable W)
    (hprod : ∀ y x, W (y,x) = ∏ i, w i y (β x i))
    (hw : ∀ i y v, 0 ≤ w i y v)
    (hu : ∀ i y v, w i y v ≤ exp (12 * Q ^ 6))
    (hs : ∀ i y v, w i y v ≠ 0 → ‖v‖ ≤ exp (12 * Q ^ 6))
    (hl : ∀ i y v v', |w i y v - w i y v'| ≤ exp (12 * Q ^ 6) * ‖v-v'‖)
    (h₁ : ∀ i y, (∫ v, w i y v ^ (4 / 3 : ℝ)) = 1) :
    GraphTest W Q := by
  let B := exp (12 * Q ^ 6)
  obtain ⟨hb, hr, hL⟩ := product_parameters hQ hn
  have hB : 0 ≤ B := (exp_pos _).le
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y,x⟩
    rw [hprod]
    exact prod_nonneg (fun i _ => hw i y _)
  · rintro ⟨y,x⟩
    rw [hprod]
    refine (prod_le_prod₀ (g := fun _ => B) (fun i _ => hw i y _)
      (fun i _ => hu i y _)).trans ?_
    rw [prod_const, card_univ]
    exact hb
  · rintro ⟨y,x⟩ hx
    rw [hprod, prod_ne_zero_iff] at hx
    refine (hnorm x).trans ((sum_le_sum (g := fun _ => B) (fun i hi =>
      hs i y _ (hx i hi))).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact hr
  · intro y x z
    let f := fun v i => w i y (β v i)
    have hf (v : X) : ‖f v‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr (fun i => by
      rw [Real.norm_of_nonneg (hw i y _)]
      exact hu i y _)
    have hd : ‖f x - f z‖ ≤ B * ‖x - z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (hl i y _ _).trans (mul_le_mul_of_nonneg_left (hcontr x z i) hB)
    have h := (ContinuousMultilinearMap.mkPiAlgebra ℝ I ℝ).norm_image_sub_le (f x) (f z)
    rw [ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
      ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul, Real.norm_eq_abs] at h
    rw [hprod, hprod]
    refine h.trans ?_
    have hmax : max ‖f x‖ ‖f z‖ ≤ B := max_le (hf x) (hf z)
    refine le_trans (b := (Fintype.card I : ℝ) * B ^ (Fintype.card I - 1) * (B * ‖x-z‖))
      (by gcongr) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  · intro y
    let F := fun (i : I) (v : Z i) => w i y v ^ (4 / 3 : ℝ)
    calc
      _ = ∫ v, ∏ i, F i (β v i) := by
        refine integral_congr_ae (ae_of_all _ (fun v => ?_))
        dsimp only
        rw [hprod]
        exact (finsetProd_rpow univ (fun i => w i y (β v i)) (fun i _ => hw _ _ _) _).symm
      _ = ∫ z : ∀ i, Z i, ∏ i, F i (z i) :=
        hβ.integral_comp hemb (fun z => ∏ i, F i (z i))
      _ = _ := by
        rw [integral_fintype_prod_volume_eq_prod F]
        simp [F, h₁]

/-- A version in terms of the original tests, before the blockwise
volume-preserving changes of variables. The elementary matrix facts
needed in the application are stated as real determinant and two
operator norm hypotheses. The maps may vary with the observation. -/
theorem of_transformed_product {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype I]
    {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)]
    [∀ i, FiniteDimensional ℝ (Z i)] [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {Q : ℝ} (hQ : 4096 ≤ Q) (hn : (Fintype.card I : ℝ) ≤ 10 * Q^2)
    (β : X → ∀ i, Z i) (hβ : MeasurePreserving β volume volume)
    (hemb : MeasurableEmbedding β)
    (hcontr : ∀ x x' i, ‖β x i - β x' i‖ ≤ ‖x - x'‖)
    (hnorm : ∀ x, ‖x‖ ≤ ∑ i, ‖β x i‖)
    (w : ∀ i, X → Z i → ℝ) (B : ∀ i, X → Z i ≃L[ℝ] Z i)
    (hdet : ∀ i y, |LinearMap.det (B i y).toLinearEquiv.toLinearMap| = 1)
    (hfor : ∀ i y, ‖(B i y).toContinuousLinearMap‖ ≤ exp (11 * Q^6))
    (hinv : ∀ i y, ‖(B i y).symm.toContinuousLinearMap‖ ≤ exp (11 * Q^6))
    {W : X × X → ℝ} (hm : Measurable W)
    (hprod : ∀ y x, W (y,x) = ∏ i, w i y (B i y (β x i)))
    (hw : ∀ i y v, 0 ≤ w i y v)
    (hu : ∀ i y v, w i y v ≤ exp Q)
    (hs : ∀ i y v, w i y v ≠ 0 → ‖v‖ ≤ exp Q)
    (hl : ∀ i y v v', |w i y v - w i y v'| ≤ exp Q * ‖v-v'‖)
    (h₁ : ∀ i y, (∫ v, w i y v ^ (4 / 3 : ℝ)) = 1) :
    GraphTest W Q := by
  have hq := le_self_pow₀ (by linarith only [hQ] : 1 ≤ Q) (by decide : (6:ℕ) ≠ 0)
  have hscale : exp Q * exp (11 * Q^6) ≤ exp (12 * Q^6) := by
    rw [← exp_add, exp_le_exp]
    linarith only [hq]
  refine of_product hQ hn β hβ hemb hcontr hnorm (fun i y z => w i y (B i y z))
    hm hprod (fun i y v => hw i y _) ?_ ?_ ?_ ?_
  · exact fun i y v => (hu i y _).trans (exp_le_exp.mpr (by linarith only [hq,hQ]))
  · intro i y v hv
    refine le_trans (b := ‖(B i y).symm (B i y v)‖) (by rw [ContinuousLinearEquiv.symm_apply_apply]) ?_
    refine ((B i y).symm.toContinuousLinearMap.le_opNorm (B i y v)).trans ?_
    exact (mul_le_mul (hinv i y) (hs i y _ hv) (norm_nonneg _) (exp_pos _).le).trans
      ((mul_comm _ _).le.trans hscale)
  · intro i y v v'
    refine (hl i y (B i y v) (B i y v')).trans ?_
    rw [← map_sub]
    refine (mul_le_mul_of_nonneg_left (((B i y).toContinuousLinearMap.le_opNorm (v-v')).trans
      (mul_le_mul_of_nonneg_right (hfor i y) (norm_nonneg _))) (exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
  · intro i y
    have hvol : MeasurePreserving (B i y) volume volume := by
      refine ⟨(B i y).continuous.measurable, ?_⟩
      have hne : LinearMap.det (B i y).toLinearEquiv.toLinearMap ≠ 0 :=
        abs_pos.mp (by rw [hdet]; exact one_pos)
      exact (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne).trans
        (by rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul])
    exact (hvol.integral_comp (B i y).toHomeomorph.measurableEmbedding
      (fun z => w i y z ^ (4/3 : ℝ))).trans (h₁ i y)

end GraphTest
end PriceEntropy

module

public import Reusable.InformationTheory.PosteriorExpectation
public import Reusable.Analysis.GaussianEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss of a Lipschitz predictor after Gaussian observation

The input has finite support and the output is a noisy vector. The
predictor can vary by state. Its slope and error on the support control
the posterior average error without a diameter bound.
-/

public section

open MeasureTheory Real Finset

namespace InformationTheory

variable {α X V : Type*} [Fintype α] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] {σ ρ B : ℝ}

/-- The half squared error in noise units, averaged using posterior
weights for a Gaussian observation, is at most the squared clean error
in noise units plus the dimension times the squared slope. -/
theorem gaussian_posterior_prediction {w : α → ℝ} (z : α → X) (v : α → V)
    (b : α → X → V) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : 0 < σ) (he : ∀ i, ‖v i - b i (z i)‖ ≤ ρ)
    (hc : ∀ i, Continuous (b i))
    (hb : ∀ i x, ‖b i (z i) - b i x‖ ≤ B * ‖x - z i‖) :
    let d := Module.finrank ℝ X
    let k := fun i x => radialGaussian d ((2 * π) ^ (-(d : ℝ) / 2)) σ ‖x - z i‖
    let μ := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ w k x))
    let p := mixturePosterior univ w k
    let E := fun x => ∑ i, p x i * ((‖v i - b i x‖ / σ) ^ 2 / 2)
    Integrable E μ ∧ (∫ x, E x ∂μ) ≤ (ρ / σ) ^ 2 + B ^ 2 * d := by
  intro d k μ p E
  let L := fun i x => (‖v i - b i x‖ / σ) ^ 2 / 2
  have hk (i : α) (x) : 0 ≤ k i x := by unfold k radialGaussian; positivity
  have hm (i : α) : Continuous (k i) := by unfold k radialGaussian; fun_prop
  have hi (i : α) : Integrable (fun x => k i x * L i x) volume ∧
      (∫ x, k i x * L i x) ≤ (ρ / σ) ^ 2 + B ^ 2 * d := by
    have h1 : (∫ x, k i x) = 1 := integral_radialGaussian_sub (z i) hs
    have h0 := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
    let T := fun x => (‖x - z i‖ / σ) ^ 2
    obtain ⟨hT,ht⟩ : Integrable (fun x => k i x * T x) volume ∧
        (∫ x, k i x * T x) = (d : ℝ) := integral_radialGaussian_sq_div (z i) hs
    have hbound (x : X) :
        k i x * L i x ≤ k i x * (ρ / σ) ^ 2 + k i x * T x * B ^ 2 := by
      rw [mul_assoc (k i x) (T x), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hk i x)
      have htri := dist_triangle (v i) (b i (z i)) (b i x)
      simp only [dist_eq_norm] at htri
      have h := htri.trans (add_le_add (he i) (hb i x))
      have hd := div_le_div_of_nonneg_right h hs.le
      rw [add_div,mul_div_assoc] at hd
      have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hs.le) hd 2
      unfold L T
      linarith only [hsq,sq_nonneg (ρ / σ - B * (‖x - z i‖ / σ))]
    have hU := (h0.mul_const ((ρ / σ) ^ 2)).add (hT.mul_const (B ^ 2))
    have hl : Continuous (L i) := by unfold L; fun_prop
    have hu := hU.mono_nonneg ((hm i).mul hl).aestronglyMeasurable
      (ae_of_all _ fun x => mul_nonneg (hk i x) (by unfold L; positivity))
      (ae_of_all _ hbound)
    refine ⟨hu,(integral_mono hu hU hbound).trans ?_⟩
    rw [integral_add' (h0.mul_const _) (hT.mul_const _), integral_mul_const,
      integral_mul_const, ht, h1, one_mul, mul_comm (d : ℝ)]
  obtain ⟨hi',heq⟩ := integral_mixturePosterior (s := univ) (L := L)
    (fun i _ => hw i) (fun i _ => hk i) (fun i _ => (hm i).measurable) (fun i _ => (hi i).1)
  refine ⟨hi',heq.trans_le ?_⟩
  exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hi i).2 (hw i)).trans_eq
    (by rw [← sum_mul,hw1,one_mul])

end InformationTheory

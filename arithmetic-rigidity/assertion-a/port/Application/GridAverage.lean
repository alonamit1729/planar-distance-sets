module

public import Application.GridData
public import Application.GridScale
public import Application.GraphBounds
import Reusable.Analysis.GaussianEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the softened grid reference

Integrate the entire log comparison against a single adaptive kernel.
The quadratic terms need only an upper moment bound by Gaussian dilation.
The main term is the ordinary Gaussian entropy, kept in integral form.
-/

@[expose] public section

open Real MeasureTheory Finset

namespace PriceEntropy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Combined exponent after using exponential tails of length exp(J/2)
outside the coarse intervals. -/
noncomputable def gridScore (Q J : ℝ) (u : X × X) : ℝ :=
  gridExponent (exp (J/8)) (exp (Q^8)) (exp (-Q)) u +
    (Module.finrank ℝ X : ℝ) * (log (1 + 2 * exp (J/2) / exp J) +
      (exp (Q^8) + ‖u.1-u.2‖) / exp (J/2))

private theorem score_arithmetic {A B x y R σ : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (hs : 0 < σ) (hd : |x-y| ≤ R) (hA : A ≤ R/σ) (hB : B ≤ R/σ^2) :
    |-(x^2)/(2*σ^2) + R*x/σ^2 + A + B*(R+x) - -(y^2)/(2*σ^2)| ≤
      (6*(R/σ+(R/σ)^2)) * (1+(y/σ)^2) := by
  have ht : x ≤ y+R := by linarith only [(abs_le.mp hd).2]
  have hl : |x^2-y^2| ≤ R*(2*y+R) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy),mul_comm]
    exact mul_le_mul hd (by linarith only [ht]) (add_nonneg hx hy) hr
  have hi : |-(x^2)/(2*σ^2) + R*x/σ^2 + A + B*(R+x) - -(y^2)/(2*σ^2)| ≤
      R/σ + (3*R*y + 5*R^2)/σ^2 := by
    have h₁ := mul_le_mul_of_nonneg_left ht hr
    have h₂ := mul_le_mul_of_nonneg_right hB (add_nonneg hr hx)
    have h₃ := mul_nonneg hb (add_nonneg hr hx)
    rw [abs_le] at hl
    field_simp at hA h₂
    rw [abs_le]
    constructor <;> field_simp <;>
      linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hA hs.le, hl.1, hl.2, mul_nonneg hr hy, mul_nonneg hr hs.le,
        mul_nonneg hr hx, sq_nonneg R, mul_nonneg ha (sq_nonneg σ), mul_nonneg h₃ (sq_nonneg σ)]
  refine hi.trans ?_
  rw [show (3*R*y+5*R^2)/σ^2 = 3*(R/σ)*(y/σ)+5*(R/σ)^2 by field_simp]
  have h : y / σ ≤ 1 + (y / σ) ^ 2 := by linarith only [sq_nonneg (y/σ-1/2)]
  have hR : 0 ≤ R / σ := div_nonneg hr hs.le
  linarith only [mul_le_mul_of_nonneg_left h hR, hR, sq_nonneg (R / σ),
    mul_nonneg (sq_nonneg (R / σ)) (sq_nonneg (y / σ)), mul_nonneg hR (sq_nonneg (y / σ))]

private theorem gridScore_bound {Q J : ℝ} (hQ : 32 ≤ Q) (hJ : Q^12 ≤ J)
    (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q^2) (u : X × X) (z : X)
    (hz : ‖u.2 - z‖ ≤ exp (Q^8)) :
    let σ := exp (J/8)
    let R := exp (Q^8)
    |gridScore Q J u - (log (gaussianDifference σ (u.1,z)) + exp (-Q))| ≤
      (6*(R/σ+(R/σ)^2)) * (1+(‖u.1-z‖/σ)^2) := by
  intro σ R
  have ht := abs_norm_sub_norm_le (u.1-u.2) (u.1-z)
  rw [sub_sub_sub_cancel_left,norm_sub_rev z u.2] at ht
  obtain ⟨ha,hb⟩ := grid_soft_coefficients hQ hJ hd
  have ha' : 0 ≤ log (1 + 2 * exp (J/2) / exp J) := log_nonneg (le_add_of_nonneg_right
    (by positivity : 0 ≤ 2 * exp (J/2) / exp J))
  refine le_trans (le_of_eq ?_) (score_arithmetic (mul_nonneg (Nat.cast_nonneg _) ha')
    (by positivity) (norm_nonneg _) (norm_nonneg _) (exp_pos _).le (exp_pos _) (ht.trans hz) ha hb)
  congr 1
  unfold gridScore gridExponent gaussianDifference radialGaussian
  rw [log_mul (by positivity) (by positivity), log_mul (by unfold σ; positivity)
    (by positivity), log_exp, log_exp]
  unfold σ R
  ring

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Q J H : ℝ}

/-- At one atom the score is close in mean to the unshifted Gaussian
log density. This estimate is uniform over all allowed adaptive displacements. -/
theorem gridScore_atom (hQ : 32 ≤ Q) (hJ : Q^12 ≤ J)
    (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q^2) (z : X) {k : X × X → ℝ}
    (hk : Measurable k) (hn : ∀ u, 0 ≤ k u) (hk₁ : ∀ x, (∫ y, k (x,y)) = 1)
    (hsupp : ∀ u, k u ≠ 0 → ‖u.2 - z‖ ≤ exp (Q^8)) :
    let σ := exp (J/8)
    let φ := fun x => gaussianDifference σ (x,z)
    let F := fun u : X × X => φ u.1 * k u * gridScore Q J u
    Integrable (fun x => φ x * log (φ x)) volume →
    (∫ x, φ x * log (φ x)) = -H →
    Integrable F (volume.prod volume) ∧ (∫ u, F u ∂volume.prod volume) ≤
      -H + 2 * exp (-Q) := by
  intro σ φ F ha hval
  have hs : 0 < σ := exp_pos _
  let R := exp (Q^8)
  let c := 6 * (R / σ + (R / σ)^2)
  have hc : 0 ≤ c := by unfold c R; positivity
  let B := fun x => φ x * (1 + (‖x-z‖/σ)^2)
  let a := fun x => φ x * (log (φ x) + exp (-Q))
  let f := fun u : X × X => φ u.1 * gridScore Q J u
  have h₁ : (∫ x, φ x) = 1 := integral_radialGaussian_sub z hs
  have hi := (integrable_of_integral_eq_one h₁).mul_const (exp (-Q))
  have he : a = (fun x => φ x * log (φ x)) + (fun x => φ x * exp (-Q)) :=
    funext fun x => mul_add _ _ _
  have hi' : Integrable a volume := he.symm ▸ ha.add hi
  have hI : (∫ x, a x) = -H + exp (-Q) := by
    rw [he, integral_add' ha hi, hval, integral_mul_const, h₁, one_mul]
  obtain ⟨hB,hBI⟩ := integral_radialGaussian_quadratic z hs
  have hf : Measurable f := by
    have hg : Measurable φ := (gaussianDifference_measurable σ).comp
      (measurable_id.prodMk measurable_const)
    apply (hg.comp measurable_fst).mul
    have ht : Measurable (gaussianDifference (exp (J/8)) : X × X → ℝ) :=
      gaussianDifference_measurable _
    unfold gridScore gridExponent
    fun_prop
  have hpt (u) (hu : k u ≠ 0) : |f u - a u.1| ≤ c * B u.1 := by
    unfold f a B
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ φ u.1 from gaussianDifference_nonneg hs _),
      mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (gridScore_bound hQ hJ hd u z (hsupp u hu))
      (gaussianDifference_nonneg hs _)
  have heq : F = fun u => f u * k u := funext fun _ => mul_right_comm _ _ _
  obtain ⟨hFi,hF⟩ := integral_prod_mul_sub_bound hi' (hB.const_mul c) hk hn hk₁ hf hpt
  rw [heq]
  refine ⟨hFi, ?_⟩
  rw [hI,integral_const_mul] at hF
  have he' := hF.trans ((mul_le_mul_of_nonneg_left hBI hc).trans
    (tangentError_le (by linarith only [hQ] : 4 ≤ Q) hJ hd))
  linarith only [(abs_le.mp he').2]

/-- Mixing finitely many centers and kernels preserves the same bound. -/
theorem gridScore_mixture {A : Type*} {s : Finset A} {p : A → ℝ} {Z : A → X}
    {k : A → X × X → ℝ} (hQ : 32 ≤ Q) (hJ : Q^12 ≤ J)
    (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q^2)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hk : ∀ i ∈ s, Measurable (k i)) (hn : ∀ i ∈ s, ∀ u, 0 ≤ k i u)
    (hk₁ : ∀ i ∈ s, ∀ x, (∫ y, k i (x,y)) = 1)
    (hsupp : ∀ i ∈ s, ∀ u, k i u ≠ 0 → ‖u.2 - Z i‖ ≤ exp (Q^8)) :
    let σ := exp (J/8)
    let L := fun u : X × X => ∑ i ∈ s, p i * (gaussianDifference σ (u.1, Z i) * k i u)
    let F := fun u => L u * gridScore Q J u
    let H := (Module.finrank ℝ X : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    Integrable F (volume.prod volume) ∧ (∫ u, F u ∂volume.prod volume) ≤
      -H + 2 * exp (-Q) := by
  intro σ L F H
  let E := -H + 2 * exp (-Q)
  let v (i : A) (u : X × X) := gaussianDifference σ (u.1,Z i) * k i u * gridScore Q J u
  have h (i) (hi : i ∈ s) : Integrable (v i) (volume.prod volume) ∧
      (∫ u, v i u ∂volume.prod volume) ≤ E := by
    obtain ⟨ha,he⟩ := integral_radialGaussian_mul_log (Z i) (exp_pos (J/8))
    exact gridScore_atom (H := H) hQ hJ hd _ (hk i hi) (hn i hi) (hk₁ i hi) (hsupp i hi) ha he
  have heq : F = (fun u => ∑ i ∈ s, p i * v i u) := by
    ext u
    simp only [F,L,v,sum_mul,mul_assoc]
  have hi (i) (h' : i ∈ s) := (h i h').1.const_mul (p i)
  rw [heq]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ i ∈ s, p i * E := by
      refine sum_le_sum fun i hi => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h i hi).2 (hp i hi)
    _ = E := by rw [← sum_mul, hp₁, one_mul]

end PriceEntropy

module

public import Application.ProjectiveKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Capped routing on the real and complex projective lines

For every measurable family of finite posteriors on unit representatives
we construct both the optimizing coupling and a bounded determinant-one
matrix. The conclusion includes the quantitative stability estimate for
the kernel on the transformed directions.
-/

@[expose] public section

open Real EuclideanGeometry Matrix Finset InformationTheory MeasureTheory

namespace PriceEntropy

variable {K ι α : Type*} [RCLike K] [Fintype ι] {D : ℝ}
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

private theorem spin_bound (hD : 1 ≤ D) {z : E}
    (hz : √(1 + ‖z‖ ^ 2) ≤ exp (4 * D) + 1) :
    √(√(1 + ‖z‖ ^ 2) + ‖z‖) ≤ exp (3 * D) := by
  have hn : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hh : 1 ≤ exp (4 * D) := one_le_exp_iff.mpr (by linarith only [hD])
  have hc : 2 ≤ exp D := by linarith only [hD,add_one_le_exp D]
  have h₄ : 4 ≤ exp (D+D) := by rw [exp_add]; nlinarith only [hc]
  rw [sqrt_le_iff,sq (exp (3 * D)),← exp_add,show 3 * D + 3 * D = 4 * D + (D+D) by ring,exp_add (4 * D)]
  exact ⟨(exp_pos _).le, by linarith only [mul_le_mul_of_nonneg_left h₄ (exp_pos (4 * D)).le,
    hh,hn,hz]⟩

/-- The finite slack before using the list of tests. The additive error
bounds the energy cost of the two auxiliary antipodes. -/
noncomputable def routingGap (D : ℝ) (u : ι → V) (p : ι → ℝ)
    (γ : ι → ι → ℝ) (B : Mat) : ℝ :=
  let β := (Module.finrank ℝ K : ℝ)
  pairValue D p (directionKernel u) γ + log (β+1) -
    4 * β * (∑ i, p i * log ‖B.toEuclideanLin (u i)‖) + 3 * exp (-2 * D)

/-- Output for a single posterior. The normalizers, kernel and entropy
are evaluated on the same direction labels and same matrix. -/
structure DirectionRoute (D : ℝ) (u : ι → V) (p x : ι → ℝ) (B : Mat) : Prop where
  capped : CappedScaling D p (directionKernel u) x
  feasible : PartialPair p (directionKernel u) (scaledPair p (directionKernel u) x)
  dual : pairValue D p (directionKernel u) (scaledPair p (directionKernel u) x) =
    scalingCost p (directionKernel u) x
  determinant : B.det = 1
  norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (3 * D)
  inverse : ‖(B⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (3 * D)
  positive : ∀ i, 0 < ‖B.toEuclideanLin (u i)‖
  gap : 0 ≤ routingGap D u p (scaledPair p (directionKernel u) x) B
  stability : let γ := scaledPair p (directionKernel u) x
              let c := (Module.finrank ℝ K : ℝ) + 1
              let k' := directionKernel (directionImage B ∘ u)
              (∑ i, ∑ j, |γ i j - c * k' i j * p i * p j|) ≤
                4 * c * √(routingGap D u p γ B)

omit [Fintype ι] in
private theorem kernel_bounds {u : ι → V} (hu : ∀ i, ‖u i‖ = 1) (i j : ι) :
    0 ≤ directionKernel u i j ∧ directionKernel u i j ≤ 1 ∧
      directionKernel u i j = directionKernel u j i := by
  rw [directionKernel_eq hu]
  exact chordKernel_bounds _ (fun i => by simp [norm_hopfCoords,hu]) i j

private theorem route_of_balance {u : ι → V} {p x : ι → ℝ} (z : E)
    (hD : 1 ≤ D) (hu : ∀ i, ‖u i‖ = 1) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : CappedScaling D p (directionKernel u) x)
    (hz : √(1 + ‖z‖ ^ 2) ≤ exp (4 * D) + 1)
    (hb : (∑ i, p i * (exp (x i) * sphereFactor z (hopfCoords (u i)) ^ Module.finrank ℝ K))^2 /
      ((Module.finrank ℝ K:ℝ)+1) ≤
      (∑ i, ∑ j, scaledPair p (directionKernel u) x i j) + 3 * exp (-2 * D)) :
    DirectionRoute D u p x (spinFactor z) := by
  let β := Module.finrank ℝ K
  let B := spinFactor z
  let v i := ‖B.toEuclideanLin (u i)‖ ^ (2 * β)
  have hn (i) : 0 < ‖B.toEuclideanLin (u i)‖ := by
    have h : 0 < ‖B.toEuclideanLin (u i)‖ ^ 2 := by
      rw [norm_spinFactor_sq_of_unit z (hu i)]
      exact sphereFactor_pos z (by rw [norm_hopfCoords,hu,one_pow])
    exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he,zero_pow (by decide)] at h; exact lt_irrefl _ h)
  have hv (i) : 0 < v i := pow_pos (hn i) _
  have hk i j := (kernel_bounds hu i j).1
  have hs i j := (kernel_bounds hu i j).2.2
  have hw : ∀ i, ‖(directionImage B ∘ u) i‖ = 1 := fun i => directionImage_unit (hn i)
  have he : 3 * exp (-2 * D) ≤ 3 := mul_le_of_le_one_right (by norm_num)
    (exp_le_one_iff.mpr (by linarith only [hD]))
  have hbal : (∑ i, p i * (exp (x i) * v i))^2 / ((β:ℝ)+1) ≤
      (∑ i, ∑ j, scaledPair p (directionKernel u) x i j) + 3 * exp (-2 * D) := by
    have heq i : v i = sphereFactor z (hopfCoords (u i)) ^ β := by
      unfold v B
      rw [pow_mul,norm_spinFactor_sq_of_unit z (hu i)]
    simp_rw [heq]
    exact hb
  have h := pair_deficit hx hp h1 hk hs hv (fun i j => (kernel_bounds hw i j).1)
    (fun i j => (kernel_bounds hw i j).2.1) (directionKernel_image (det_spinFactor z) hn)
    (show 0 < (β:ℝ)+1 by positivity) he hbal
  let γ := scaledPair p (directionKernel u) x
  have hr : pairValue D p (directionKernel u) γ + log ((β:ℝ)+1) -
      2 * (∑ i, p i * log (v i)) + 3 * exp (-2 * D) = routingGap D u p γ B := by
    have hsum : (∑ i, p i * log (v i)) = (2 * (β:ℝ)) * ∑ i, p i * log ‖B.toEuclideanLin (u i)‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold v
      rw [log_pow,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [hsum]
    unfold routingGap
    dsimp only [β]
    ring
  refine ⟨hx,hx.partialPair hp hk hs,hx.value_eq_cost hp h1 hk hs,det_spinFactor z,
    (opNorm_spinFactor_le z).trans (spin_bound hD hz),
    (opNorm_inv_spinFactor_le z).trans (spin_bound hD hz),hn,?_,?_⟩
  · rw [← hr]
    exact h.2.2.2.1
  · dsimp only
    rw [← hr]
    exact h.2.2.2.2

/-- Finite direction routing for both projective lines in §3.2. The matrix
and the unique optimizing coupling are measurable in the observation.
All bounds are simultaneous and independent of the number of labels. -/
theorem measurable_direction_route [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace α] [Nonempty ι] (hD : 1 ≤ D)
    {u : ι → V} (hu : ∀ i, ‖u i‖ = 1) {p : α → ι → ℝ}
    (hpm : Measurable p) (hp : ∀ a i, 0 ≤ p a i) (h1 : ∀ a, ∑ i, p a i = 1) :
    ∃ (x : α → ι → ℝ) (B : α → Mat), Measurable x ∧
      (∀ i j, Measurable fun a => B a i j) ∧
      Measurable (fun a => scaledPair (p a) (directionKernel u) (x a)) ∧
      ∀ a, DirectionRoute D u (p a) (x a) (B a) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hβ : 1 ≤ Module.finrank ℝ K := Module.finrank_pos
  have hU : ∀ i, ‖(hopfCoords ∘ u) i‖ = 1 := fun i => by simp [norm_hopfCoords,hu]
  have h := sphere_route (zero_le_one.trans hD) hβ (RCLike.finrank_le_two K)
    (finrank_hopf K) hU hpm hp h1
  rw [← directionKernel_eq hu] at h
  obtain ⟨x,z,hx,hz,hγ,hr⟩ := h
  exact ⟨x,spinFactor ∘ z,hx,fun i j => (continuous_spin_entry i j).measurable.comp hz,
    hγ,fun a => route_of_balance (z a) hD hu (hp a) (h1 a)
      (hr a).1 (hr a).2.1 (hr a).2.2⟩

end PriceEntropy

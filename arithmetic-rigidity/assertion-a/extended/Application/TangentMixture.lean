module

public import Application.TangentAverage
public import Application.SmoothingEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging the error of the tangent comparison

The estimate is uniform in the positions and weights of the matches.
The common joint entropy enters only after summation over motions.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {X Y T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- The same Gaussian error bound holds for an arbitrary dependent
distribution of the two matches. -/
theorem match_tangent_average {S : Finset Y} {P : Y × Y → ℝ} {Z : Y → X}
    {w : X × X → Y → ℝ} {ρ : X × X → ℝ} {c : X → ℝ} {σ R : ℝ}
    (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (hs : 0 < σ) (hr : 0 ≤ R)
    (hp : ∀ i ∈ S ×ˢ S, 0 ≤ P i) (hp₁ : ∑ i ∈ S ×ˢ S, P i = 1)
    (hm : ∀ a ∈ S, Measurable (fun u => w u a * ρ u / c u.1))
    (hn : ∀ a ∈ S, ∀ u, 0 ≤ w u a * ρ u / c u.1)
    (hk : ∀ a ∈ S, ∀ x, (∫ y, w (x,y) a * ρ (x,y) / c x) = 1)
    (hu : ∀ u, ∀ a ∈ S, w u a ≠ 0 → ‖u.2 - Z a‖ ≤ R) :
    let p := matchOutput S P σ Z w ρ (fun u => c u.1)
    let F := fun u => p u * tangentTerm e σ R u
    Integrable F (volume.prod volume) ∧
      |∫ u, F u ∂volume.prod volume| ≤ tangentError (Module.finrank ℝ X) σ R := by
  intro p F
  let k := matchKernel σ Z w ρ (fun u => c u.1)
  let v := fun i u => k i u * tangentTerm e σ R u
  let ν := (volume : Measure X).prod (volume : Measure X)
  let E := tangentError (Module.finrank ℝ X) σ R
  have hb (i : Y × Y) (hi : i ∈ S ×ˢ S) :
      Integrable (v i) ν ∧ |∫ u, v i u ∂ν| ≤ E := by
    have ha := (mem_product.mp hi).1
    exact tangent_average e hs hr (Z i.1) (hm _ ha) (hn _ ha) (hk _ ha)
      fun u h => hu u _ ha fun h' => h (by rw [h', zero_mul, zero_div])
  have he : F = fun u => ∑ i ∈ S ×ˢ S, P i * v i u := by
    ext u
    simp only [F, p, matchOutput, mixtureDensity, v, k, sum_mul, mul_assoc]
  have hI (i) (hi : i ∈ S ×ˢ S) := (hb i hi).1.const_mul (P i)
  rw [he]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hI]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S ×ˢ S, P i * E := by
      refine sum_le_sum fun i hi => ?_
      rw [integral_const_mul, abs_mul, abs_of_nonneg (hp i hi)]
      exact mul_le_mul_of_nonneg_left (hb i hi).2 (hp i hi)
    _ = E := by rw [← sum_mul, hp₁, one_mul]

/-- Separate the marginal and entropy terms from the comparison. Only
positive-mass labels need integrable conditional scores. -/
theorem remove_tangent_term {G Ω : Type*} [Fintype G] [MeasurableSpace Ω] {μ : Measure Ω}
    {m h : G → ℝ} {p a t f : G → Ω → ℝ} {B E : ℝ}
    (hm : ∀ g, 0 ≤ m g) (hm₁ : ∑ g, m g = 1)
    (hi : ∀ g, 0 < m g →
      Integrable (fun u => p g u * a g u) μ ∧ (∫ u, p g u * a g u ∂μ) = h g ∧
      Integrable (fun u => p g u * t g u) μ ∧ |∫ u, p g u * t g u ∂μ| ≤ E) :
    let L := fun u => ∑ g, m g * p g u
    Integrable (fun u => L u * log (L u)) μ →
    (∀ g u, f g u = a g u + t g u - log (L u) / 2) →
    (Integrable (fun u => ∑ g, m g * (p g u * f g u)) μ →
      (∫ u, ∑ g, m g * (p g u * f g u) ∂μ) ≤ B) →
    (∑ g, m g * h g) - (∫ u, L u * log (L u) ∂μ) / 2 ≤ B + E := by
  intro L hL hf hb
  let v := fun g u => m g * (p g u * a g u + p g u * t g u)
  have hv (g) : Integrable (v g) μ ∧ m g * h g - m g * E ≤ ∫ u, v g u ∂μ := by
    rcases (hm g).eq_or_lt with h | h
    · simp [v, ← h]
    obtain ⟨ha,hh,ht,he⟩ := hi g h
    refine ⟨(ha.add ht).const_mul _, ?_⟩
    unfold v
    rw [integral_const_mul, integral_add ha ht, hh]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp he).1 h.le]
  have he : (fun u => ∑ g, m g * (p g u * f g u)) =
      fun u => (∑ g, v g u) - L u * log (L u) / 2 := by
    ext u
    rw [show L u * log (L u) / 2 = ∑ g, m g * p g u * log (L u) / 2 by
      rw [← sum_div, ← sum_mul], ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [hf]
    unfold v
    ring
  rw [he] at hb
  have hiV (g) (_ : g ∈ univ) := (hv g).1
  have hV := integrable_finsetSum _ hiV
  have hh := hb (hV.sub (hL.div_const 2))
  rw [integral_sub hV (hL.div_const 2), integral_finsetSum _ hiV, integral_div] at hh
  have hsum := sum_le_sum (s := univ) fun g _ => (hv g).2
  rw [sum_sub_distrib, ← sum_mul, hm₁, one_mul] at hsum
  linarith only [hh, hsum]

end PriceEntropy

module

public import Application.BlockReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quantitative paired graph comparison

A single test against the graph label product yields a bound uniform in
all measurable tests with absolute value at most one. Choosing the coefficient
after integration gives a simultaneous estimate for the missing mass and
the square of the test discrepancy.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {ι : Type*} [Fintype ι]
variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Direct replacement for the paired and unpaired entropy estimates of
§3.3. The left side tests the actual subprobability, including the case of
zero total paired mass. No absolute continuity between distinct directions
is assumed. The integral of the energy is separate from the score. -/
theorem BlockReference.entropy_bound {M D : ℝ} {u : ι → V} {X C : EndPt}
    {a : ι → V → ℝ} {b c : V → ℝ} (h : BlockReference M u X C a b c)
    {f : Y → ℝ} {p : Y → ι → ℝ} {γ : Y → ι → ι → ℝ}
    (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1)
    (hm : Measurable γ) (hg : ∀ y, PartialPair (p y) (directionKernel u) (γ y))
    (hs : Integrable (observedScore u X C f p a b c))
    (he : Integrable fun y => f y * pairValue D (p y) (directionKernel u) (γ y))
    {H : ι → ι → Y → ℝ} (hH : ∀ i j, Measurable (H i j))
    (hh : ∀ i j z, |H i j z| ≤ 1) :
    (∫ y, observedScore u X C f p a b c y) +
      (∫ y, f y * pairValue D (p y) (directionKernel u) (γ y)) +
      (∫ y, missingDensity f γ y) +
      ((∫ y, pairedTest u f γ H y) - productTestMean a H)^2 / 2 ≤ 2 * exp (M-D) := by
  obtain ⟨hd,_,hi⟩ := partialPair_integrable hf hf₀ h1 hm hg
  have ht : Integrable (pairedTest u f γ H) := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hi i j (fun y => H i j (offset (u i) y,offset (u j) y)) ?_ (fun y => hh i j _)
    exact (hH i j).comp ((continuous_offset (u i)).measurable.prodMk
      (continuous_offset (u j)).measurable)
  let t := (∫ y, pairedTest u f γ H y) - productTestMean a H
  have hR := h.budget hf hf1 hH hh D t
  have hL := ((hs.add he).add hd).add (ht.const_mul t)
  have hbound := (integral_mono hL hR.1 (fun y =>
    block_score_bound (p := p y) (g := fun i => a i (offset (u i) y))
      (H := fun i j => H i j (offset (u i) y,offset (u j) y))
      (hp y) (h1 y) (fun i => h.graph_pos i _) (h.first_pos (X y)) (h.second_pos (C y))
      (hf₀ y) (fun i j => pow_nonneg (norm_nonneg _) _) (hg y) (fun i j => hh i j _) D t)).trans hR.2
  simp only [Pi.add_apply] at hbound
  erw [integral_add ((hs.add he).add hd) (ht.const_mul t),integral_add (hs.add he) hd,
    integral_add hs he,integral_const_mul] at hbound
  unfold t at hbound
  linarith only [hbound]

end PriceEntropy

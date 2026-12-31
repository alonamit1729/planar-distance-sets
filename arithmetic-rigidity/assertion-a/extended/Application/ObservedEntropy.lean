module

public import Application.BlockReference
public import Application.OffsetMarginal
import Mathlib.Tactic.Ring

/-!
# Graph marginals and the observed score

The posterior determines the graph law, including its normalization in
each direction. We identify the observed log score with twice the actual
conditional tangent entropy minus observation entropy and the divergence
from a product endpoint reference.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

/-- The density of the graph label, with counting measure on the
directions and volume on the normal coordinates. -/
noncomputable def graphMarginal (u : ι → V) (f : Y → ℝ) (p : Y → ι → ℝ) (i : ι) :=
  offsetMarginal (u i) (fun y => f y * p y i)

variable [Fintype ι]

/-- Entropy of the tangent coordinate conditional on the graph label.
The inner integral uses the normalized density on that tangent fibre. -/
noncomputable def tangentEntropy (u : ι → V) (f : Y → ℝ) (p : Y → ι → ℝ) : ℝ :=
  let r := fun i s t =>
    let y := offsetChart (u i) (s,t)
    f y * p y i / graphMarginal u f p i s
  ∑ i, ∫ s, graphMarginal u f p i s * (∫ t, -(r i s t * log (r i s t)))

/-- Score identity for the true conditional tangent entropy. The final
integral equals mutual information when the endpoint references are the
actual marginal densities in orthogonal endpoint coordinates. -/
theorem observed_entropy (u : ι → V) (X C : Y →ₗ[ℝ] V)
    {f : Y → ℝ} {p : Y → ι → ℝ} {b c : V → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hf : ∀ y, 0 < f y)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1)
    (hq : ∀ i, Integrable (fun y => f y * p y i))
    (hql : ∀ i, Integrable (fun y => (f y * p y i) * log (f y * p y i)))
    (hgl : ∀ i, Integrable (fun s => graphMarginal u f p i s * log (graphMarginal u f p i s)))
    (hfl : Integrable (fun y => f y * log (f y)))
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y))))) :
    Integrable (observedScore u X C f p (graphMarginal u f p) b c) ∧
      (∫ y, observedScore u X C f p (graphMarginal u f p) b c y) =
        2 * tangentEntropy u f p + (∫ y, f y * log (f y)) -
          (∫ y, f y * log (f y / (b (X y) * c (C y)))) := by
  let q := fun i y => f y * p y i
  let L := fun i y => q i y *
    (log (graphMarginal u f p i (offset (u i) y)) - log (q i y))
  have hn (i) (y) : 0 ≤ q i y := mul_nonneg (hf y).le (hp y i)
  have hi (i) : Integrable (L i) :=
    (offsetMarginal_entropy (hu i) (hq i) (hn i) (hql i) (hgl i)).1
  have hi' : Integrable (fun y => ∑ i, L i y) := integrable_finsetSum _ (fun i _ => hi i)
  have ht : (∫ y, ∑ i, L i y) = tangentEntropy u f p := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact sum_congr rfl fun i _ =>
      (tangent_entropy_identity (hu i) (hq i) (hn i) (hql i) (hgl i)).2.2.symm
  have he : observedScore u X C f p (graphMarginal u f p) b c =
      fun y => 2 * (∑ i, L i y) + f y * log (f y) - f y * log (f y / (b (X y) * c (C y))) := by
    funext y
    unfold observedScore blockScore
    dsimp only [L, q]
    have hs : ∑ i, f y * p y i * log (f y) = f y * log (f y) := by
      rw [← sum_mul, ← mul_sum, h1, mul_one]
    rw [← hs, mul_sum, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  refine ⟨((hi'.const_mul 2).add hfl).sub hI, ?_⟩
  dsimp only
  erw [integral_sub ((hi'.const_mul 2).add hfl) hI, integral_add (hi'.const_mul 2) hfl,
    integral_const_mul,ht]

end PriceEntropy

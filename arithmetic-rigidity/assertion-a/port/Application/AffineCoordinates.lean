module

public import Application.PastDimension
public import Application.SelectedFrame
public import Application.AffineProduct

/-!
# Data for the finite affine graph comparison

All observations are first matches of ordered comparisons. The field at
each block is fixed across motions. The family is indexed by natural numbers
to use the existing history API. After L indices one may repeat a block.
Only the first L enter the grid, tangents and prediction inequalities.
-/

@[expose] public section
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

/-- Tangent-coordinate space of the product of the comparison planes. -/
abbrev TangentSum (K : ℕ → Type) (L : ℕ) :=
  PiLp 2 (fun i : Fin L => BlockCol (K i.val))

/-- A tangent and its orthogonal complement in the Euclidean history. -/
abbrev AffineFrame (K : ℕ → Type) [∀ n, RCLike (K n)] (L : ℕ) :=
  Past K L ≃ₗᵢ[ℝ] WithLp 2 (TangentSum K L × TangentSum K L)

variable {α γ Y κ Λ : Type} [Fintype α] [Fintype γ] [DecidableEq γ]
  [Fintype Y] [DecidableEq Y] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]

/-- Auxiliary coordinates of §4.1. There are no information inequalities
or extremal assumptions in the data. The comparison law, the full matches M
and the restricted set S are inputs. δ is reserved for the strict gap. -/
structure AffineCoordinates (K : ℕ → Type) [∀ n, RCLike (K n)]
    (L : ℕ) (Q J V C₀ : ℝ) (d : α → ℝ) (t : α → γ)
    (z : α → (Y × Y) × (Y × Y)) (M : γ → Finset (Y × Y)) (S : Finset (Y × Y))
    (cells : Finset κ) (group : κ → Λ) (fine : α → κ) where
  Z : Y × Y → Past K L
  loc : ∀ n, α → BlockPair (K n)
  center : ∀ i, Z (z i).1 = packBlocks K L (fun r => loc r.val i)
  bounded : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V
  u : ∀ n, γ → BlockCol (K n)
  unit : ∀ n j, ‖u n j‖ = 1
  X : ∀ n, BlockPair (K n) →ₗ[ℝ] BlockCol (K n)
  C : ∀ n, BlockPair (K n) →ₗ[ℝ] BlockCol (K n)
  ξ : ∀ n, Y → BlockCol (K n)
  χ : ∀ n, Y → BlockCol (K n)
  left : ∀ n i, X n (loc n i) = ξ n (z i).1.1
  right : ∀ n i, C n (loc n i) = χ n (z i).1.2
  orthogonal : ∀ n y, ‖X n y‖ ^ 2 + ‖C n y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2
  left_det : ∀ n i, exp (-(Q^4)) ≤ |LinearMap.det (endpointAlong (u n i) (X n))|
  right_det : ∀ n i, exp (-(Q^4)) ≤ |LinearMap.det (endpointAlong (u n i) (C n))|
  intercept : ∀ n, γ → BlockCol (K n)
  slope : ∀ n, γ → Past K n →L[ℝ] BlockCol (K n)
  residual : ∀ n < L, ∀ i, ‖offset (u n (t i)) (loc n i) - (intercept n (t i) +
      slope n (t i) (packBlocks K n (fun r => loc r.val i)))‖ ≤ C₀ * exp (-2 * J)
  small : ∀ n < L, ∀ j, ‖slope n j‖ ≤ exp (-2 * J)
  e : γ → AffineFrame K L
  b : γ → TangentSum K L
  on_plane : ∀ j, ∀ a ∈ M j ∩ S, (e j (Z a)).snd = b j
  comparison : ∀ j, ‖(e j).firstSubspace.starProjection -
      ((LinearIsometryEquiv.refl ℝ (Past K L)).trans
        (LinearIsometryEquiv.sumSplittings (B := fun i : Fin L => BlockCol (K i.val))
          (C := fun i : Fin L => BlockCol (K i.val))
          (Z := fun i : Fin L => WithLp 2 (BlockPair (K i.val)))
          (fun i : Fin L => sliceSplit (unit i.val j)))).firstSubspace.starProjection‖ ≤
        exp (-3 * J)
  grid : NestedGrid (Past K L) cells group Q J
  used : ∀ i, fine i ∈ cells
  contains : ∀ i, Z (z i).1 ∈ grid.region (fine i)
  occupied : ∀ j, 0 < ∑ a ∈ cells with group a = j, ∑ i with fine i = a, d i
  rep : Λ → AffineFrame K L
  rounding : ∀ i, ‖(e (t i)).firstSubspace.starProjection -
      (rep (group (fine i))).firstSubspace.starProjection‖ ≤ exp (Q ^ 8) * exp (-J) / 2

end PriceEntropy

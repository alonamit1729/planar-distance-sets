module

public import Application.MixtureBlock
public import Reusable.InformationTheory.SequentialProduct

/-!
# The cumulative predictive endpoint penalty for independent Gaussian blocks

The field and orthogonal endpoint maps may vary with the block.
A label specifies the corresponding noiseless endpoint centers.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {K : ℕ → Type*} [∀ n, RCLike (K n)]
local notation "V" n:max => EuclideanSpace (K n) (Fin 2)
local notation "Y" n:max => (V n) × (V n)

/-- The cumulative endpoint penalty for a sequence of independent Gaussian
blocks is bounded by the discrete mutual information of the two labels.
The labels may repeat. The three posterior updates are explicit. -/
theorem gaussian_predictive_endpoint_budget
    {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (w : α → ℝ) (a : α → ι × κ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (z : ∀ n, α → (Y n)) (X C : ∀ n, (Y n) →ₗ[ℝ] V n)
    (ξ : ∀ n, ι → V n) (χ : ∀ n, κ → V n)
    (hx : ∀ n i, X n (z n i) = ξ n (a i).1) (hc : ∀ n i, C n (z n i) = χ n (a i).2)
    (ho : ∀ n y, ‖X n y‖ ^ 2 + ‖C n y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    {σ : ℝ} (hs : 0 < σ) :
    let ρ n := Measure.pi fun i : Fin n => (volume : Measure (Y i.val))
    let f n i (y : Y n) := gaussianColumn σ (X n (z n i)) (X n y)
    let g n i (y : Y n) := gaussianColumn σ (C n (z n i)) (C n y)
    let k n i (x : ∀ t : Fin n, (Y t.val)) := ∏ t : Fin n, f t.val i (x t)
    let l n i (x : ∀ t : Fin n, (Y t.val)) := ∏ t : Fin n, g t.val i (x t)
    let p n x := mixturePosterior univ w (fun i z => k n i z * l n i z) x
    let v n x := mixturePosterior univ w (k n) x
    let r n x := mixturePosterior univ w (l n) x
    let d n x := mixtureDensity univ w (fun i z => k n i z * l n i z) x
    let P n x (y : Y n) := ∑ i, p n x i * gaussianColumns σ (z n i) y
    let L n x y := ∑ i, v n x i * f n i y
    let R n x y := ∑ i, r n x i * g n i y
    let cost n x := d n x * ∫ y, P n x y * log (P n x y / (L n x y * R n x y))
    (∀ n < N, Integrable (cost n) (ρ n)) ∧
      (∑ n ∈ range N, ∫ x, cost n x ∂ρ n) ≤
        finsetMutualInfo univ (fun b => ∑ i with a i = b, w i) := by
  let F (n : ℕ) (i : ι) (y : Y n) := gaussianColumn σ (ξ n i) (X n y)
  let G (n : ℕ) (j : κ) (y : Y n) := gaussianColumn σ (χ n j) (C n y)
  have hpos n (_ : n < N) i j y : 0 ≤ F n i y * G n j y :=
    (mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _)).le
  have hmass n (_ : n < N) i j : (∫ y, F n i y * G n j y) = 1 := by
    obtain ⟨b,hb⟩ := (orthogonal_endpoints_bijective (ho n)).2 (ξ n i, χ n j)
    have h1 : X n b = ξ n i := congrArg Prod.fst hb
    have h2 : C n b = χ n j := congrArg Prod.snd hb
    simpa only [gaussianColumns_endpoints (ho n), h1, h2] using integral_gaussianColumns hs b
  let : ∀ n, SigmaFinite (volume : Measure (Y n)) := fun n => by infer_instance
  have H := sum_product_predictive_kl_le_finsetMutualInfo
    (fun n => (volume : Measure (Y n))) w a hw hw₁ F G hpos hmass
  simp only [gaussianColumns_endpoints (ho _), hx, hc]
  exact H

end PriceEntropy

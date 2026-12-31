module

public import Application.AffineOffsets
public import Application.BlockReference

/-!
# The paired graph comparison after a common affine change

Use pushforwards of both measures. Their test integrals can be written
on the original incidence and offset spaces, with the new offsets in the
integrands. No Jacobian is required and no new coupling is constructed.
-/

@[expose] public section

open MeasureTheory Finset

namespace PriceEntropy

variable {K ι : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Pull a bounded graph test back by bijective changes of offset
coordinates, one for each original direction label. -/
noncomputable def graphPullback (e : ι → V ≃ₜ V) (H : ι → ι → Y → ℝ)
    (i j : ι) (z : Y) : ℝ := H i j (e i z.1, e j z.2)

variable [Fintype ι]

/-- Evaluate the transformed paired subprobability at the new offsets,
using the original incidence density and the original routing weights. -/
theorem pairedTest_affineColumns {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T : Y) {u : ι → V} (hu : ∀ i, ‖u i‖ = 1) (f : Y → ℝ) (γ : Y → ι → ι → ℝ)
    (H : ι → ι → Y → ℝ) (y : Y) :
    let e := fun i => offsetHomeomorph hA hR T (hu i)
    let v := directionImage A ∘ u
    let z := affineColumns A R T y
    pairedTest u f γ (graphPullback e H) y =
      ∑ i, ∑ j, (f y * γ y i j) * H i j (offset (v i) z, offset (v j) z) := by
  simp only [pairedTest, graphPullback, offsetHomeomorph_offset, Function.comp_apply]

/-- A uniform comparison over measurable graph tests bounded by one is
equivalent before and after the change of matrix variable. The property
`P` of the signed discrepancy may be the quadratic bound of (3.10) or a
total variation tolerance. The product test on the right uses independent
transformed offsets. -/
theorem graph_discrepancy_affine_iff {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T : Y) {u : ι → V} (hu : ∀ i, ‖u i‖ = 1) (f : Y → ℝ)
    (γ : Y → ι → ι → ℝ) (a : ι → V → ℝ) (P : ℝ → Prop) :
    let e := fun i => offsetHomeomorph hA hR T (hu i)
    let v := directionImage A ∘ u
    let z := affineColumns A R T
    (∀ H : ι → ι → Y → ℝ, (∀ i j, Measurable (H i j)) → (∀ i j t, |H i j t| ≤ 1) →
      P ((∫ y, pairedTest u f γ H y) - productTestMean a H)) ↔
    (∀ H : ι → ι → Y → ℝ, (∀ i j, Measurable (H i j)) → (∀ i j t, |H i j t| ≤ 1) →
      P ((∫ y, ∑ i, ∑ j, (f y * γ y i j) * H i j (offset (v i) (z y), offset (v j) (z y))) -
        productTestMean a (graphPullback e H))) := by
  intro e v z
  have hpair (H : ι → ι → Y → ℝ) :
      (fun y => ∑ i, ∑ j, (f y * γ y i j) * H i j (offset (v i) (z y), offset (v j) (z y))) =
      pairedTest u f γ (graphPullback e H) :=
    funext fun y => (pairedTest_affineColumns hA hR T hu f γ H y).symm
  have hm (d : ι → V ≃ₜ V) {H : ι → ι → Y → ℝ} (h : ∀ i j, Measurable (H i j))
      (i j : ι) : Measurable (graphPullback d H i j) :=
    (h i j).comp ((d i).prodCongr (d j)).measurable
  constructor
  · intro h H hH hb
    rw [hpair H]
    exact h _ (hm e hH) (fun i j _ => hb i j _)
  · intro h H hH hb
    let d := fun i => (e i).symm
    have he : graphPullback e (graphPullback d H) = H := by
      funext i j t
      simp only [graphPullback, d, Homeomorph.symm_apply_apply, Prod.mk.eta]
    have ht := h _ (hm d hH) (fun i j _ => hb i j _)
    rw [hpair _, he] at ht
    exact ht

end PriceEntropy

module

public import Application.SingleBlockList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Marginal projective atoms in §3.4

Test the paired graph law against coincidence of Hopf points. This includes
different labels for the same projective line. The paired test vanishes,
whereas the product test gives the sum of the squared masses after merging
all repetitions. The resulting fourth-power bound uses the actual marginal
of the posterior and is uniform in the size of the label set.
-/

@[expose] public section

open MeasureTheory Real Filter InformationTheory EuclideanGeometry Finset
open scoped Classical

namespace PriceEntropy

variable {K ι : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "E" => WithLp 2 (ℝ × K)
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- A graph-label test ignoring both offset coordinates. -/
noncomputable def coincidentDirections (u : ι → V) (i j : ι) (_ : Y) : ℝ :=
  if hopfCoords (u j) = hopfCoords (u i) then 1 else 0

/-- For unit representatives the determinant kernel vanishes on each
projective fibre, including when different phases are used. -/
theorem directionKernel_zero_of_hopfCoords_eq {u : ι → V} (hu : ∀ i, ‖u i‖ = 1)
    {i j : ι} (h : hopfCoords (u j) = hopfCoords (u i)) :
    directionKernel u i j = 0 := by
  rw [directionKernel_eq hu]
  simp only [chordKernel, Function.comp_apply, h, real_inner_self_eq_norm_sq,
    norm_hopfCoords, hu, one_pow, sub_self, zero_div,
    zero_pow (Module.finrank_pos (R := ℝ) (M := K)).ne']

variable [Fintype ι]

/-- Mass of one projective point, summed over its entire label fibre. -/
noncomputable def directionAtom (u : ι → V) (w : ι → ℝ) (z : E) :=
  ∑ i ∈ univ.filter (fun i => hopfCoords (u i) = z), w i

/-- Coincidence probability for independent directions with weights `w`. -/
noncomputable def directionCollision (u : ι → V) (w : ι → ℝ) :=
  ∑ z ∈ univ.image (hopfCoords ∘ u), directionAtom u w z ^ 2

/-- The scaled pair law assigns zero mass to coincident directions at
every point of the incidence space. -/
theorem pairedTest_coincidentDirections {u : ι → V} (hu : ∀ i, ‖u i‖ = 1)
    (f : Y → ℝ) (p x : Y → ι → ℝ) (y : Y) :
    pairedTest u f (fun t => scaledPair (p t) (directionKernel u) (x t))
      (coincidentDirections u) y = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : hopfCoords (u j) = hopfCoords (u i)
  · simp only [scaledPair, directionKernel_zero_of_hopfCoords_eq hu h, zero_mul, mul_zero]
  · simp only [coincidentDirections, ite_eq_right h, mul_zero]

/-- Under the full product law, coincidence counts whole projective
atoms, with all ordered cross terms between labels on a common line. -/
theorem productTestMean_coincidentDirections [MeasurableSpace K] [BorelSpace K]
    (u : ι → V) (a : ι → V → ℝ) :
    productTestMean a (coincidentDirections u) =
      directionCollision u (fun i => ∫ s, a i s) := by
  let w := fun i => ∫ s, a i s
  let d := hopfCoords ∘ u
  have hmap : ∀ i ∈ univ, d i ∈ univ.image d := fun i hi => mem_image_of_mem d hi
  calc
    _ = ∑ i, w i * directionAtom u w (d i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [directionAtom, mul_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : hopfCoords (u j) = hopfCoords (u i)
      · simp only [coincidentDirections, d, Function.comp_apply, ite_eq_left h, mul_one]
        exact integral_prod_mul (a i) (a j)
      · simp only [coincidentDirections, d, Function.comp_apply, ite_eq_right h, mul_zero, integral_zero]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hmap (fun i => w i * directionAtom u w (d i))]
      refine sum_congr rfl fun z _ => ?_
      rw [sq, directionAtom, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      exact congrArg (fun t => w i * directionAtom u w t) (show d i = z from (mem_filter.mp hi).2)

/-- A bound on the collision probability controls every atom, including
points outside the finite image. -/
theorem directionAtom_sq_le_collision (u : ι → V) (w : ι → ℝ) (z : E) :
    directionAtom u w z ^ 2 ≤ directionCollision u w := by
  by_cases h : z ∈ univ.image (hopfCoords ∘ u)
  · exact single_le_sum (fun t _ => sq_nonneg (directionAtom u w t)) h
  have he : univ.filter (fun i => hopfCoords (u i) = z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h (mem_image.mpr ⟨i,mem_univ i,(mem_filter.mp hi).2⟩)
  rw [directionAtom, he, sum_empty, zero_pow (by decide : 2 ≠ 0)]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The error allowance in the finite-list estimate minus the observed
entropy score. This includes the endpoint comparison cost and all finite
truncation errors. -/
noncomputable def listBlockSlack (M D ε : ℝ) (W : Finset (Y → ℝ)) (u : ι → V)
    (X C : EndPt) (b c : V → ℝ) (f : Y → ℝ) (p : Y → ι → ℝ) :=
  2 * (∫ y, f y * sliceEnvelope D u W (p y)) + 2 * exp (M-D) + (3 * exp (-2*D) + ε) -
    (2 * tangentEntropy u f p + (∫ y, f y * log (f y)) -
      ∫ y, f y * log (f y / (b (X y) * c (C y))))

/-- For the marginal law of the original directions, the square of the
sum of squared atom masses is at most twice the available slack. In
particular, slack below `1 / 32` precludes atoms of mass `1 / 2` or more.
All thresholds precede the choice of label set and input data. -/
theorem single_block_atoms {W : ℕ → Finset (Y → ℝ)}
    (hw : ∀ j, ∀ w ∈ W j, IsSliceTest w)
    (hex : ∀ n, ∀ᶠ j in atTop, normalizeSliceTest (cutGram n) ∈ W j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
    {M D : ℝ} {u : ι → V} {X C : EndPt} {b c : V → ℝ} {f : Y → ℝ} {p : Y → ι → ℝ}
    (h : BlockReference M u X C (graphMarginal u f p) b c)
    (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1) (hm : Measurable p)
    (hql : ∀ i, Integrable (fun y => (f y * p y i) * log (f y * p y i)))
    (hgl : ∀ i, Integrable (fun s => graphMarginal u f p i s * log (graphMarginal u f p i s)))
    (hfl : Integrable (fun y => f y * log (f y)))
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y)))))
    (hD : 1 ≤ D),
    let w := fun i => ∫ y, f y * p y i
    let S := listBlockSlack M D ε (W j) u X C b c f p
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      directionCollision u w ^ 2 / 2 ≤ S ∧
      (∀ z, directionAtom u w z ^ 4 / 2 ≤ S) ∧
      (S < 1 / 32 → ∀ z, directionAtom u w z < 1 / 2) := by
  filter_upwards [single_block_list hw hex hε] with j hj
  intro ι _ _ M D u X C b c f p h hf hf₀ hf1 hp h1 hm hql hgl hfl hI hD w S
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have hq (i : ι) : Integrable (fun y => f y * p y i) := by
    refine hf.mono' (hf.aemeasurable.mul
      (hm.eval (a := i)).aemeasurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf₀ y).le (hp y i))]
    exact mul_le_of_le_one_right (hf₀ y).le
      ((single_le_sum (fun k _ => hp y k) (mem_univ i)).trans_eq (h1 y))
  have hw' : (fun i => ∫ s, graphMarginal u f p i s) = w :=
    funext fun i => (offsetMarginal_mass (h.unit i) (hq i)).2
  obtain ⟨x, B, _, _, _, _, _, hL, _, hd, ht⟩ :=
    hj h hf hf₀ hf1 hp h1 hm hql hgl hfl hI hD
  have ht' := ht (coincidentDirections u) (fun _ _ => measurable_const)
    (fun i k z => by unfold coincidentDirections; split <;> simp)
  simp only [pairedTest_coincidentDirections h.unit, integral_zero,
    productTestMean_coincidentDirections, hw', zero_sub, neg_sq] at ht'
  let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
  have hL' : 0 ≤ ∫ y, directionLoss D ε u f (fun y => sliceEnvelope D u (W j) (p y)) p γ y :=
    integral_nonneg (fun y => (hL y).1)
  have hd' : 0 ≤ ∫ y, missingDensity f γ y := integral_nonneg hd
  have hc : directionCollision u w ^ 2 / 2 ≤ S := by
    unfold S listBlockSlack
    linarith only [ht',hL',hd']
  have ha (z : E) : directionAtom u w z ^ 4 / 2 ≤ S := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
      (directionAtom_sq_le_collision u w z) 2) (by positivity)).trans hc
  refine ⟨fun i => integral_nonneg (fun y => mul_nonneg (hf₀ y).le (hp y i)),
    hw' ▸ h.graph_mass, hc, ha, ?_⟩
  intro hs z
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  linarith only [ha z, hs]

end PriceEntropy

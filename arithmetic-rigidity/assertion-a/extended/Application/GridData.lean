module

public import Application.ReferenceRatio
public import Reusable.InformationTheory.MixtureKL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite data for the comparison of fine cells in Price §4

An atom can encode the full discrete comparison, even when the kernel only
uses its first match. Include filler atoms for empty fine cells. The actual
probability of a fine cell will be a separate input and may vanish.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {A ι G X I : Type*} [DecidableEq ι] [DecidableEq G]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A common conditional law on each fine cell. Coarse and direction labels
are combined into a single label in G. A fine label in ι includes this label.
The second-coordinate kernel is in output coordinates, already translated. -/
structure CellSampling (A ι G X : Type*) [DecidableEq ι] where
  atoms : Finset A
  cells : Finset ι
  fine : A → ι
  group : ι → G
  center : A → X
  weight : A → ℝ
  noise : A → X × X → ℝ
  maps : ∀ a ∈ atoms, fine a ∈ cells
  nonneg : ∀ a ∈ atoms, 0 ≤ weight a
  norm : ∀ i ∈ cells, ∑ a ∈ atoms with fine a = i, weight a = 1

/-- Logarithm of the Gaussian envelope in (4.7), excluding the inverse
coarse volume. Here ε is the log budget for the uniform-cell error. -/
noncomputable def gridExponent (σ R ε : ℝ) (u : X × X) : ℝ :=
  log (gaussianDifference σ u) + R * ‖u.1 - u.2‖ / σ ^ 2 + ε

private theorem gaussian_grid_le {σ R : ℝ} (hs : 0 < σ) {u : X × X} {z : X}
    (h : ‖u.2 - z‖ ≤ R) :
    gaussianDifference σ (u.1,z) ≤ exp (gridExponent σ R 0 u) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub u.1 z u.2
  rw [norm_sub_rev z u.2] at ht
  have hd : ‖u.1 - u.2‖ - ‖u.1 - z‖ ≤ R := by linarith only [ht, h]
  have hp : 0 < gaussianDifference σ u := by unfold gaussianDifference radialGaussian; positivity
  rw [gridExponent, add_zero, exp_add, exp_log hp]
  simp only [gaussianDifference, radialGaussian]
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  field_simp
  linarith only [sq_nonneg (‖u.1 - u.2‖ - ‖u.1 - z‖),
    mul_le_mul_of_nonneg_left hd (norm_nonneg (u.1 - u.2))]

namespace CellSampling

variable (d : CellSampling A ι G X) {σ R : ℝ}

/-- The actual and uniform experiments use precisely the same kernels. -/
noncomputable def kernel (σ : ℝ) (i : ι) (u : X × X) : ℝ :=
  ∑ a ∈ d.atoms with d.fine a = i, d.weight a *
    (gaussianDifference σ (u.1, d.center a) * d.noise a u)

omit [InnerProductSpace ℝ X] [NormedAddCommGroup X] [DecidableEq G] in
/-- Recover the original mixture without conditioning on a cell of zero mass. -/
theorem flatten (p : ι → ℝ) (F : A → ℝ) :
    (∑ i ∈ d.cells, p i * ∑ a ∈ d.atoms with d.fine a = i, d.weight a * F a) =
      ∑ a ∈ d.atoms, p (d.fine a) * d.weight a * F a := by
  rw [← sum_fiberwise_of_maps_to d.maps (fun a => p (d.fine a) * d.weight a * F a)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2, mul_assoc]

omit [DecidableEq G] in
/-- A bound on the active displacements of one cell controls its entire mixture. -/
theorem kernel_le (hs : 0 < σ)
    (hn : ∀ a ∈ d.atoms, ∀ u, 0 ≤ d.noise a u)
    (hsupp : ∀ a ∈ d.atoms, ∀ u, d.noise a u ≠ 0 → ‖u.2 - d.center a‖ ≤ R)
    {i : ι} (hi : i ∈ d.cells) (u : X × X) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ a ∈ d.atoms, d.fine a = i → d.noise a u ≠ 0 → d.noise a u ≤ B) :
    d.kernel σ i u ≤ exp (gridExponent σ R 0 u) * B := by
  conv_rhs => rw [← one_mul (exp _ * B), ← d.norm i hi, sum_mul]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  apply mul_le_mul_of_nonneg_left _ (d.nonneg a ha)
  by_cases h0 : d.noise a u = 0
  · rw [h0,mul_zero]
    exact mul_nonneg (exp_pos _).le hb
  exact mul_le_mul (gaussian_grid_le hs (hsupp a ha u h0)) (h a ha he h0) (hn a ha u)
    (exp_pos _).le

/-- On positive reference output one atom witnesses the overshoot.
This uses no lower bound on the actual mass in the fine cell. -/
theorem overshoot {coords : X → I → ℝ} {b : G → I → ℝ} {l : ℝ}
    (hcoord : ∀ x z i, |coords x i - coords z i| ≤ ‖x - z‖)
    (hbox : ∀ a ∈ d.atoms, ∀ i, b (d.group (d.fine a)) i ≤ coords (d.center a) i ∧
      coords (d.center a) i ≤ b (d.group (d.fine a)) i + l)
    (hsupp : ∀ a ∈ d.atoms, ∀ u, d.noise a u ≠ 0 → ‖u.2 - d.center a‖ ≤ R)
    {q : ι → ℝ} (j : G) (u : X × X)
    (h : 0 < ∑ i ∈ d.cells with d.group i = j, q i * d.kernel σ i u) :
    ∀ i, b j i - (R + ‖u.1 - u.2‖) ≤ coords u.1 i ∧
      coords u.1 i ≤ b j i + l + (R + ‖u.1 - u.2‖) := by
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  have hk := right_ne_zero_of_mul hne
  unfold kernel at hk
  obtain ⟨a,ha,hne⟩ := exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have hz := hsupp a ha u (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
  have ht := (norm_sub_le_norm_sub_add_norm_sub u.1 u.2 (d.center a)).trans
    (add_le_add_right hz _)
  intro r
  have hb := hbox a ha r
  rw [he,(mem_filter.mp hi).2] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((hcoord u.1 (d.center a) r).trans ht)
  constructor <;> linarith only [hb.1,hb.2,h₁,h₂]

end CellSampling
end PriceEntropy

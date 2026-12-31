module

public import Reusable.InformationTheory.MixtureKL
public import Application.GaussianTest

/-!
# Processing a pair of matches through a common channel

For the comparison in §4, the channel reads only the first match of the pair.
The product of uniform laws therefore gives the single uniform mixture at the
output. The data-processing estimate applies for arbitrary dependence in the
input pair. Normalization of each conditional output density is an input.
-/

@[expose] public section

open MeasureTheory Finset Real InformationTheory

namespace PriceEntropy

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Conditional output density given a match pair, using only the first match. -/
noncomputable def matchKernel (σ : ℝ) (Z : Y → X) (w : X × X → Y → ℝ)
    (ρ c : X × X → ℝ) (ab : Y × Y) (u : X × X) : ℝ :=
  gaussianDifference σ (u.1, Z ab.1) * (w u ab.1 * ρ u / c u)

/-- Output density for a possibly dependent input pair of matches. -/
noncomputable def matchOutput (S : Finset Y) (P : Y × Y → ℝ) (σ : ℝ) (Z : Y → X)
    (w : X × X → Y → ℝ) (ρ c : X × X → ℝ) :=
  mixtureDensity (S ×ˢ S) P (matchKernel σ Z w ρ c)

/-- Output density for one uniform match. -/
noncomputable def uniformOutput (S : Finset Y) (σ : ℝ) (Z : Y → X)
    (w : X × X → Y → ℝ) (ρ c : X × X → ℝ) (u : X × X) : ℝ :=
  ∑ a ∈ S, (S.card : ℝ)⁻¹ * (gaussianDifference σ (u.1, Z a) * (w u a * ρ u / c u))

/-- Relative entropy of the match output with respect to the uniform mixture
is bounded by that of the input pair with respect to two independent uniform
matches. This also gives integrability and pointwise support inclusion. -/
theorem match_channel [MeasurableSpace X] {μ : Measure (X × X)} {S : Finset Y}
    {P : Y × Y → ℝ} {σ : ℝ} {Z : Y → X} {w : X × X → Y → ℝ} {ρ c : X × X → ℝ}
    (hs : 0 < σ) (hw : ∀ u a, 0 ≤ w u a) (hρ : ∀ u, 0 ≤ ρ u) (hc : ∀ u, 0 < c u)
    (hk : ∀ ab ∈ S ×ˢ S, (∫ u, matchKernel σ Z w ρ c ab u ∂μ) = 1)
    (hp : ∀ ab ∈ S ×ˢ S, 0 ≤ P ab) (hp₁ : ∑ ab ∈ S ×ˢ S, P ab = 1) :
    let F := matchOutput S P σ Z w ρ c
    let G := uniformOutput S σ Z w ρ c
    Integrable F μ ∧ (∫ u, F u ∂μ) = 1 ∧ (∀ u, 0 ≤ F u) ∧
      (∀ u, 0 < F u → 0 < G u) ∧ Integrable (fun u ↦ F u * log (F u / G u)) μ ∧
      (∫ u, F u * log (F u / G u) ∂μ) ≤
        ∑ ab ∈ S ×ˢ S, P ab * log (P ab / ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹)) := by
  have hn : 0 < (S.card : ℝ) := by
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    apply nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hp₁
  let R (_ : Y × Y) := (S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹
  have hR : ∀ ab ∈ S ×ˢ S, 0 < R ab := fun _ _ ↦ mul_pos (inv_pos.mpr hn) (inv_pos.mpr hn)
  have hK : ∀ ab ∈ S ×ˢ S, ∀ u, 0 ≤ matchKernel σ Z w ρ c ab u := fun ab _ u ↦
    mul_nonneg (gaussianDifference_nonneg hs _) (div_nonneg (mul_nonneg (hw u ab.1) (hρ u)) (hc u).le)
  have heq : mixtureDensity (S ×ˢ S) R (matchKernel σ Z w ρ c) = uniformOutput S σ Z w ρ c := by
    funext u
    unfold mixtureDensity uniformOutput
    rw [sum_product]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [R, matchKernel, sum_const, nsmul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hn.ne']
  have h := mixture_kl hp hR hK hk
  dsimp only at h
  rw [heq, hp₁] at h
  exact h

end PriceEntropy

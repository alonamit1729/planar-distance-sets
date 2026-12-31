module

public import Application.EndpointProduct
public import Application.OffsetEndpoint
public import Application.OffsetTilt
public import Application.PartialEntropy
public import Reusable.InformationTheory.PairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral comparisons on the graph reference space

All tests act on ordered graph labels. The paired and independent
integrals below are on different spaces.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [Fintype ι]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Evaluated score using reference densities on labels and endpoints. -/
noncomputable def observedScore (u : ι → V) (X C : EndPt) (f : Y → ℝ)
    (p : Y → ι → ℝ) (a : ι → V → ℝ) (b c : V → ℝ) (y : Y) :=
  blockScore (f y) (b (X y)) (c (C y)) (p y) (fun i => a i (offset (u i) y))

/-- Pull back a test on ordered graph labels to the original incidence. -/
noncomputable def pairedTest (u : ι → V) (f : Y → ℝ) (γ : Y → ι → ι → ℝ)
    (H : ι → ι → Y → ℝ) (y : Y) :=
  ∑ i, ∑ j, (f y * γ y i j) * H i j (offset (u i) y, offset (u j) y)

variable [MeasurableSpace K] [BorelSpace K]

/-- The same test averaged under the product of the graph references.
All pairs are included, even parallel and coincident directions. -/
noncomputable def productTestMean (a : ι → V → ℝ) (H : ι → ι → Y → ℝ) :=
  ∑ i, ∑ j, ∫ z : Y, (a i z.1 * a j z.2) * H i j z

/-- Geometric assumptions and comparison densities. No entropy bounds
or claims of independence are required. -/
structure BlockReference (M : ℝ) (u : ι → V) (X C : EndPt)
    (a : ι → V → ℝ) (b c : V → ℝ) : Prop where
  unit : ∀ i, ‖u i‖ = 1
  orthogonal : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2
  left : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|
  right : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) C)|
  graph_pos : ∀ i s, 0 < a i s
  first_pos : ∀ s, 0 < b s
  second_pos : ∀ s, 0 < c s
  graph_int : ∀ i, Integrable (a i)
  first_int : Integrable b
  second_int : Integrable c
  graph_mass : (∑ i, ∫ s, a i s) = 1
  first_mass : (∫ s, b s) = 1
  second_mass : (∫ s, c s) = 1

variable {u : ι → EuclideanSpace K (Fin 2)} {X C : (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) →ₗ[ℝ] EuclideanSpace K (Fin 2)} {a : ι → EuclideanSpace K (Fin 2) → ℝ} {b c : EuclideanSpace K (Fin 2) → ℝ} {M : ℝ}
  {H : ι → ι → (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) → ℝ} {f : (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) → ℝ}

private theorem endpoint_budget (hu : ∀ i, ‖u i‖ = 1)
    (hd : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|)
    (ha : ∀ i, Integrable (a i)) (hap : ∀ i s, 0 < a i s)
    (ha1 : (∑ i, ∫ s, a i s) = 1) (hb : Integrable b) (hbp : ∀ t, 0 < b t)
    (hb1 : (∫ t, b t) = 1) (D : ℝ) :
    let L := fun y : Y => ∑ i, exp (-D) * (a i (offset (u i) y) * b (X y))
    Integrable L ∧ (∫ y, L y) ≤ exp (M-D) := by
  let G i := fun y : Y => exp (-M) * (a i (offset (u i) y) * b (X y))
  have h i := offset_endpoint_bound (hu i) (hd i) (ha i) hb
    (fun s => (hap i s).le) (fun t => (hbp t).le)
  have hi : Integrable (fun y => ∑ i, G i y) := integrable_finsetSum _ (fun i _ => (h i).1)
  have hm : (∫ y, ∑ i, G i y) ≤ 1 := by
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    have he := sum_le_sum (s := univ) fun i _ => (h i).2
    rw [hb1] at he
    simpa only [mul_one, ha1] using he
  intro L
  have he : L = fun y => exp (M-D) * ∑ i, G i y := by
    funext y
    simp only [L,G,mul_sum,← mul_assoc,← exp_add,show M-D + -M = -D by ring]
  rw [he,integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_of_le_one_right (exp_pos _).le hm⟩

/-- Integrability and normalization of the full tilted reference bound. -/
theorem BlockReference.budget (h : BlockReference M u X C a b c)
    (hf : Integrable f) (hf1 : (∫ y, f y) = 1)
    (hm : ∀ i j, Measurable (H i j)) (hh : ∀ i j z, |H i j z| ≤ 1) (D t : ℝ) :
    let R := fun y : Y =>
      (∑ i, ∑ j, directionKernel u i j * (a i (offset (u i) y) * a j (offset (u j) y)) *
        (1 + t ^ 2 / 3 + t * H i j (offset (u i) y,offset (u j) y))) +
      b (X y) * c (C y) +
      ((∑ i, exp (-D) * (a i (offset (u i) y) * b (X y))) +
        (∑ i, exp (-D) * (a i (offset (u i) y) * c (C y)))) + (t ^ 2 / 6 - 2) * f y
    Integrable R ∧ (∫ y, R y) ≤ 2 * exp (M-D) + t ^ 2 / 2 + t * productTestMean a H := by
  obtain ⟨i₁,h₁⟩ := offset_tilt_sum u h.graph_int (fun i s => (h.graph_pos i s).le)
    h.graph_mass hm hh t
  obtain ⟨i₂,h₂⟩ := endpoint_product_mass h.orthogonal h.first_int h.second_int
  obtain ⟨i₃,h₃⟩ := endpoint_budget h.unit h.left h.graph_int h.graph_pos h.graph_mass
    h.first_int h.first_pos h.first_mass D
  obtain ⟨i₄,h₄⟩ := endpoint_budget h.unit h.right h.graph_int h.graph_pos h.graph_mass
    h.second_int h.second_pos h.second_mass D
  have i₅ := hf.const_mul (t ^ 2 / 6 - 2)
  refine ⟨((i₁.add i₂).add (i₃.add i₄)).add i₅, ?_⟩
  dsimp only
  erw [integral_add ((i₁.add i₂).add (i₃.add i₄)) i₅,
    integral_add (i₁.add i₂) (i₃.add i₄),integral_add i₁ i₂,integral_add i₃ i₄,
    integral_const_mul,hf1,h₂,h.first_mass,h.second_mass]
  unfold productTestMean
  linarith only [h₁,h₃,h₄]

end PriceEntropy

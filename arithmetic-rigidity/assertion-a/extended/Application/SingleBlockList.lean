module

public import Application.SingleBlock
public import Application.GramUniform
public import Application.SliceEnvelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Single-block comparison for the finite-list envelope

The list index is chosen before any of the input laws, labels, projections
or truncation parameters. It suffices to exhaust the unperturbed tests.
-/

@[expose] public section

open MeasureTheory Real Filter InformationTheory

namespace PriceEntropy

variable (K : Type*) [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- Actual compact test of unit power and the sharp common score up to
arbitrary tolerance, simultaneously for every direction. -/
theorem calibrated_cutGram {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, let w := normalizeSliceTest (cutGram (K := K) n)
      IsSliceTest w ∧ ∀ u : V, ‖u‖ = 1 →
        0 < sliceC u w ∧ |2 * log (sliceC u w) - log (β + 1)| < ε := by
  filter_upwards [gram_log_uniform K (show 0 < ε / 2 by positivity)] with n hn
  have hh := hn 0 measurable_const (fun y => by
    rw [Pi.zero_apply, abs_zero]; exact half_pos (gramTest_pos y) |>.le)
  simp only [add_zero] at hh
  obtain ⟨hz,h⟩ := hh
  have hc : HasCompactSupport (cutGram (K := K) n) := (compact_gramCutoff K n).mul_right
  let c := slicePower (cutGram (K := K) n) ^ (-(3 / 4) : ℝ)
  refine ⟨⟨continuous_const.mul (continuous_cutGram K n),
    hc.mul_left (f := fun _ => c), fun y =>
    mul_nonneg (rpow_nonneg hz.le _) (cutGram_bounds n y).1,
    normalizeSliceTest_power (fun y => (cutGram_bounds n y).1) hz⟩, fun u hu => ?_⟩
  obtain ⟨hp,hl⟩ := h u hu
  refine ⟨hp, ?_⟩
  rw [← gramTest_calibration hu, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  linarith only [hl]

variable {K}
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Uniform finite-list comparison in (3.1) with the three near-equality
quantities. The envelope is the supremum over the entire admissible family.
No integrable majorant, existence of maximizers, or slice lower bound is
assumed. The density and logarithm hypotheses remain explicit. -/
theorem single_block_list {W : ℕ → Finset (Y → ℝ)}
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
    let A := fun y => sliceEnvelope D u (W j) (p y)
    ∃ (x : Y → ι → ℝ) (B : Y → Mat),
      let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
      let L := directionLoss D ε u f A p γ
      Measurable x ∧ (∀ i j, Measurable fun y => B y i j) ∧ Measurable γ ∧
      (∀ y, DirectionRoute D u (p y) (x y) (B y)) ∧
      Integrable L ∧ (∀ y, 0 ≤ L y ∧ f y * routingGap D u (p y) (γ y) (B y) ≤ L y) ∧
      Integrable (missingDensity f γ) ∧ (∀ y, 0 ≤ missingDensity f γ y) ∧
      ∀ H : ι → ι → Y → ℝ, (∀ i j, Measurable (H i j)) → (∀ i j z, |H i j z| ≤ 1) →
        2 * tangentEntropy u f p + (∫ y, f y * log (f y)) -
        (∫ y, f y * log (f y / (b (X y) * c (C y)))) + (∫ y, L y) +
        (∫ y, missingDensity f γ y) +
        ((∫ y, pairedTest u f γ H y) - productTestMean (graphMarginal u f p) H)^2 / 2 ≤
        2 * (∫ y, f y * A y) + 2 * exp (M-D) + (3 * exp (-2*D) + ε) := by
  obtain ⟨n, hn, ht⟩ := (calibrated_cutGram K hε).exists
  filter_upwards [hex n] with j hj
  intro ι _ _ M D u X C b c f p h hf hf₀ hf1 hp h1 hm hql hgl hfl hI hD
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨hi,hA⟩ := sliceEnvelope_spec hD h.unit ⟨_, hj⟩ (hw j) hf hp h1 hm
  exact single_block_entropy (ε := ε) (A := fun y => sliceEnvelope D u (W j) (p y))
    h hf hf₀ hf1 hp h1 hm hql hgl hfl hI hD hn.cont hn.compact
    (fun v hv => (ht v hv).1) (fun v hv => by linarith only [(abs_lt.mp (ht v hv).2).1])
    hi (hA _ hj)

end PriceEntropy

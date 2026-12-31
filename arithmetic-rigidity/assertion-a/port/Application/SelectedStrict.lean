module

public import Application.SliceSelection
public import Application.UniformStrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform gap for actual measurable choices of tests

The posterior can be indexed by a space that includes an auxiliary past.
The chosen tests depend only on that posterior. On each section corresponding
to a block law, the integral of the selected score retains a uniform gap.
-/

public section

open MeasureTheory Real

namespace PriceEntropy.BlockLaw

universe u v

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

private theorem strict_of_approx {ι : Type*} [Fintype ι] (P : BlockLaw K ι)
    {S : Finset (Y → ℝ)} (hne : S.Nonempty) (hw : ∀ w ∈ S, IsSliceTest w)
    {δ : ℝ} (hg : δ ≤ P.deficit S + P.endpointCost) {A : Y → ℝ} (hm : Measurable A)
    (ha : ∀ y, sliceEnvelope P.D P.u S (P.p y) - δ / 4 < A y ∧
      A y ≤ sliceEnvelope P.D P.u S (P.p y)) :
    Integrable (fun y => P.f y * A y) ∧
    δ / 2 ≤ 2 * (∫ y, P.f y * A y) -
      (2 * tangentEntropy P.u P.f P.p + (∫ y, P.f y * log (P.f y))) + 2 * P.endpointCost := by
  let E := fun y => P.f y * sliceEnvelope P.D P.u S (P.p y)
  have he : Integrable E := (sliceEnvelope_spec P.cap P.ref.unit hne hw
    P.int P.nonneg P.prob P.meas).1
  have hl (y) : E y - P.f y * (δ / 4) ≤ P.f y * A y := by
    unfold E
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (ha y).1.le (P.pos y).le
  have hu (y) : P.f y * A y ≤ E y :=
    mul_le_mul_of_nonneg_left (ha y).2 (P.pos y).le
  have hi : Integrable (fun y => P.f y * A y) :=
    integrable_of_le_of_le (P.int.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (ae_of_all _ hl) (ae_of_all _ hu) (he.sub (P.int.mul_const _)) he
  have hb := integral_mono (he.sub (P.int.mul_const (δ / 4))) hi hl
  simp only [Pi.sub_apply, integral_sub he (P.int.mul_const _), integral_mul_const, P.mass,
    one_mul] at hb
  change δ ≤ 2 * (∫ y, E y) -
    (2 * tangentEntropy P.u P.f P.p + (∫ y, P.f y * log (P.f y)) - P.endpointCost) +
      P.endpointCost at hg
  exact ⟨hi, by linarith only [hg, hb]⟩

/-- For each late index and large truncation, fix a finite family of admissible
pairs. Any measurable posterior process admits one measurable selection among
these pairs. Its test is jointly measurable in the observation and displacement.
The selected score has the strict integral bound simultaneously on every
measurable section `e` carrying the posterior of an admissible block law.
For a past `a`, take `e y = (a,y)`. No bound on the number of pasts is needed. -/
theorem uniform_strict_selection {W : ℕ → Finset (Y → ℝ)} (hw : SliceLists W) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ j ≥ N, ∀ D : ℝ, N ≤ D →
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] (u : ι → V), (∀ i, ‖u i‖ = 1) →
      ∃ (n : ℕ) (w : Fin n → Y → ℝ) (B : Fin n → Mat),
        (∀ k, w k ∈ W j ∧ (B k).det = 1 ∧
          ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D)) ∧
        ∀ {Ω : Type v} [MeasurableSpace Ω] (p : Ω → ι → ℝ),
          Measurable p → (∀ z i, 0 ≤ p z i) → (∀ z, ∑ i, p z i = 1) →
          ∃ g : Ω → Fin n, Measurable g ∧
          Measurable (fun z : Ω × Y => w (g z.1) (leftColumns (B (g z.1)) z.2)) ∧
          let A := fun z => ∑ i, p z i * log (sliceC (u i) (w (g z) ∘ leftColumns (B (g z))))
          Measurable A ∧
          ∀ (P : BlockLaw K ι) (e : Y → Ω), Measurable e → P.D = D → P.u = u →
            P.M - P.D ≤ -(N : ℝ) → (∀ y, p (e y) = P.p y) →
            Integrable (fun y => P.f y * A (e y)) ∧
            δ ≤ 2 * (∫ y, P.f y * A (e y)) -
              (2 * tangentEntropy P.u P.f P.p + (∫ y, P.f y * log (P.f y))) +
                2 * P.endpointCost := by
  obtain ⟨N, δ, hδ, hgap⟩ := uniform_strict_gap.{u} hw
  refine ⟨N + 1, δ / 2, half_pos hδ, ?_⟩
  intro j hj D hD ι _ _ u hu
  have hNt : (N : ℝ) ≤ ↑(N + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ N)
  have hD1 : 1 ≤ D := by
    rw [Nat.cast_add, Nat.cast_one] at hD
    exact (le_add_of_nonneg_left (Nat.cast_nonneg N)).trans hD
  have hv : ∀ w ∈ W j, IsSliceTest w := fun w h => (hw.valid j w h).toIsSliceTest
  obtain ⟨n, w, B, hb, hs⟩ := exists_measurable_sliceSelection hD1 hu (hw.nonempty j) hv
    (show 0 < δ / 4 by positivity)
  refine ⟨n, w, B, hb, ?_⟩
  intro Ω _ p hp hn h1
  obtain ⟨g, hm, ha⟩ := hs p hp hn h1
  have ht : Measurable (fun z : Fin n × Y => w z.1 (leftColumns (B z.1) z.2)) := by
    apply measurable_from_prod_countable_right
    intro k
    have h := (B k).toEuclideanLin.continuous_of_finiteDimensional
    exact (hv _ (hb k).1).cont.measurable.comp
      ((h.comp continuous_fst).prodMk (h.comp continuous_snd)).measurable
  refine ⟨g, hm, ht.comp ((hm.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro A
  have hmA : Measurable A := by
    refine Finset.measurable_fun_sum _ fun i _ => hp.eval.mul ?_
    exact (measurable_of_countable
      (fun k => log (sliceC (u i) (w k ∘ leftColumns (B k))))).comp hm
  refine ⟨hmA, ?_⟩
  intro P e he hd hu' hsep hpost
  have hg := hgap j ((Nat.le_succ N).trans hj) P
    ((hNt.trans hD).trans_eq hd.symm) (hsep.trans (neg_le_neg hNt))
  refine strict_of_approx P (hw.nonempty j) hv hg (hmA.comp he) fun y => ?_
  rw [hd, hu', ← hpost y]
  exact ha (e y)

end PriceEntropy.BlockLaw


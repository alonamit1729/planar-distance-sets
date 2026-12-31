module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform control of the squared integral of a marginal

An upper bound, a finite rectangular support and a normalized power
integral suffice. The lower estimate comes from a constant test on the
support of the marginal.
-/

public section

open Real

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [SFinite μ]
  {S : Set T} {f : T × T → ℝ} {M q : ℝ}

omit [SFinite μ] in
private theorem localized_integral {g : T → ℝ} {K : ℝ}
    (hs : MeasurableSet S) (hf : μ S ≠ ⊤) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hb : ∀ x, g x ≤ K) (ho : ∀ x ∉ S, g x = 0) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ μ.real S * K := by
  have hi : Integrable (S.indicator (fun _ => K)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hf)
  have he (x) : g x ≤ S.indicator (fun _ => K) x := by
    by_cases hx : x ∈ S
    · simpa only [Set.indicator_of_mem hx] using hb x
    · rw [ho x hx, Set.indicator_of_notMem hx]
  have h := hi.mono_nonneg hg.aestronglyMeasurable (ae_of_all _ hn) (ae_of_all _ he)
  exact ⟨h, (integral_mono h hi he).trans_eq (integral_indicator_const K hs)⟩

/-- The marginal of a normalized bounded nonnegative function on a set of
finite square support has squared mass bounded above and away from zero.
The exponent is `1 + q` with `q ≥ 0`. The constant one in the denominator
allows for an empty reference set without a case split. -/
theorem squared_marginal_bounds (hs : MeasurableSet S) (hS : μ S ≠ ⊤)
    (hM : 0 < M) (hq : 0 ≤ q) (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hb : ∀ z, f z ≤ M) (ho : ∀ z, f z ≠ 0 → z.1 ∈ S ∧ z.2 ∈ S)
    (h₁ : (∫ z, f z ^ (1 + q) ∂μ.prod μ) = 1) :
    let r := fun s => ∫ t, f (t,s) ∂μ
    let V := μ.real S
    (∀ s, r s ≤ V * M) ∧
      1 / ((M ^ q) ^ 2 * (V + 1)) ≤ (∫ s, r s ^ 2 ∂μ) ∧
      (∫ s, r s ^ 2 ∂μ) ≤ V * (V * M) ^ 2 := by
  intro r V
  have hV : 0 ≤ V := measureReal_nonneg
  have hi (s) : Integrable (fun t => f (t,s)) μ ∧ r s ≤ V * M :=
    localized_integral hs hS (hf.comp (measurable_id.prodMk measurable_const))
      (fun t => hn (t,s)) (fun t => hb (t,s))
      (fun t ht => by_contra fun h => ht (ho (t,s) h).1)
  have hm : Measurable r := hf.comp measurable_swap |>.stronglyMeasurable.integral_prod_right'.measurable
  have hr (s) : 0 ≤ r s := integral_nonneg fun t => hn (t,s)
  have hz (s) (h : s ∉ S) : r s = 0 := by
    unfold r
    have h' (t) : f (t,s) = 0 := by_contra fun he => h (ho (t,s) he).2
    simp [h']
  have hir := (localized_integral hs hS hm hr (fun s => (hi s).2) hz).1
  obtain ⟨his,hb'⟩ := localized_integral hs hS (hm.pow_const (2 : ℕ)) (fun s => sq_nonneg _)
    (fun s => pow_le_pow_left₀ (hr s) (hi s).2 2) (fun s h => by simp [hz s h])
  refine ⟨fun s => (hi s).2, ?_, hb'⟩
  have hif : Integrable f (μ.prod μ) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun s => (hi s).1, hir.congr (ae_of_all _ fun s => ?_)⟩
    exact integral_congr_ae (ae_of_all _ fun t => (Real.norm_of_nonneg (hn (t,s))).symm)
  let B := M ^ q
  have hB : 0 < B := Real.rpow_pos_of_pos hM _
  have hlow : 1 ≤ B * ∫ s, r s ∂μ := by
    rw [← h₁, show (∫ s, r s ∂μ) = ∫ z, f z ∂μ.prod μ from (integral_prod_symm _ hif).symm,
      ← integral_const_mul]
    apply integral_mono (integrable_of_integral_eq_one h₁) (hif.const_mul B)
    intro z
    change f z ^ (1 + q) ≤ B * f z
    rw [rpow_add_of_nonneg (hn z) zero_le_one hq, rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hn z) (hb z) hq) (hn z)
  let A := B ^ 2 * (V + 1)
  have hA : 0 < A := by unfold A; positivity
  have hI : Integrable (S.indicator (fun _ => B ^ 2)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hS)
  have hmaj (s) : 2 * A * B * r s ≤ A ^ 2 * r s ^ 2 + S.indicator (fun _ => B ^ 2) s := by
    by_cases h : s ∈ S
    · rw [Set.indicator_of_mem h]
      linarith only [sq_nonneg (A * r s - B)]
    · simp [hz s h, h]
  have h := integral_mono (hir.const_mul (2 * A * B)) ((his.const_mul (A ^ 2)).add hI) hmaj
  rw [integral_const_mul, integral_add' (his.const_mul (A ^ 2)) hI, integral_const_mul,
    integral_indicator_const _ hs, smul_eq_mul] at h
  change 1 / A ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hA)
  rw [show A ^ 2 * (1 / A) = A by field_simp]
  have hh : μ.real S * B ^ 2 ≤ A := by unfold A V; linarith only [sq_nonneg B]
  linarith only [h, hh, mul_le_mul_of_nonneg_left hlow hA.le]

end MeasureTheory

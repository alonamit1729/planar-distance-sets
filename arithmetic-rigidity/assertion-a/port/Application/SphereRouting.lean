module

public import Application.PairDeficit
public import Application.SpherePadding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A measurable choice of the finite coupling and a controlled sphere boost

Two fixed antipodal atoms suffice for regularization. The closed relation
selected below asks only for the energy and norm bounds. There is no need
for a unique balancing transformation.
-/

@[expose] public section

open Real Finset EuclideanGeometry InformationTheory MeasureTheory
open scoped RealInnerProductSpace

namespace PriceEntropy

variable {E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ι → E} {β : ℕ} {D : ℝ}

/-- The power of the squared half-chord on the unit sphere. -/
noncomputable def chordKernel (β : ℕ) (u : ι → E) (i j : ι) :=
  ((1 - ⟪u i,u j⟫) / 2) ^ β

theorem chordKernel_bounds (β : ℕ) (hu : ∀ i, ‖u i‖ = 1) (i j : ι) :
    0 ≤ chordKernel β u i j ∧ chordKernel β u i j ≤ 1 ∧
    chordKernel β u i j = chordKernel β u j i := by
  have h := abs_real_inner_le_norm (u i) (u j)
  rw [hu i,hu j,one_mul] at h
  have hl : 0 ≤ (1 - ⟪u i,u j⟫) / 2 := by linarith only [le_of_abs_le h]
  exact ⟨pow_nonneg hl _,pow_le_one₀ hl (by linarith only [neg_le_of_abs_le h]),
    by unfold chordKernel; rw [real_inner_comm]⟩

theorem chordKernel_boost (β : ℕ) (hu : ∀ i, ‖u i‖ = 1) (z : E) (i j : ι) :
    chordKernel β (sphereBoost z ∘ u) i j *
      sphereFactor z (u i) ^ β * sphereFactor z (u j) ^ β = chordKernel β u i j := by
  unfold chordKernel
  simp only [Function.comp_apply, ← mul_pow]
  congr 1
  linarith only [sphereBoost_identity z (hu i) (hu j)]

variable [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α]

/-- A uniform bound and a measurable boost, for any measurable family of
nonnegative weights with total mass at most exp D. -/
theorem measurable_sphere_balance (hD : 0 ≤ D) (hβ : 1 ≤ β) (hβ' : β ≤ 2)
    (hd : Module.finrank ℝ E = β + 1) (hu : ∀ i, ‖u i‖ = 1)
    {e : E} (he : ‖e‖ = 1)
    {w : α → ι → ℝ} (hw : ∀ a i, 0 ≤ w a i) (hm : Measurable w)
    (ht : ∀ a, ∑ i, w a i ≤ exp D) :
    ∃ z : α → E, Measurable z ∧ ∀ a, √(1 + ‖z a‖ ^ 2) ≤ exp (4 * D) + 1 ∧
     (∑ i, w a i * sphereFactor (z a) (u i) ^ β)^2 / ((β:ℝ)+1) ≤
      (∑ i, ∑ j, chordKernel β u i j * w a i * w a j) + 3 * exp (-2 * D) := by
  let K := Metric.closedBall (0:E) (exp (4 * D) + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S : Set ((ι → ℝ) × ↥K) := {q | √(1 + ‖q.2.val‖ ^ 2) ≤ exp (4 * D) + 1 ∧
    (∑ i, q.1 i * sphereFactor q.2.val (u i) ^ β)^2 / ((β:ℝ)+1) ≤
      (∑ i, ∑ j, chordKernel β u i j * q.1 i * q.1 j) + 3 * exp (-2 * D)}
  have hc : IsClosed S := by
    have hv : Continuous (fun q : (ι → ℝ) × ↥K => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine IsClosed.and (isClosed_le ?_ continuous_const) (isClosed_le ?_ ?_)
    · fun_prop
    · unfold sphereFactor
      fun_prop
    · fun_prop
  have h (a) : ∃ z, (w a,z) ∈ S := by
    obtain ⟨x,hx,hb⟩ := exists_sphere_padding (exp_pos (-3 * D)) hβ hβ' hd (hw a) hu he
    have hr : √(1 + ‖x‖^2) ≤ exp (4 * D) + 1 := by
      refine hx.trans ?_
      rw [div_le_iff₀ (exp_pos _),add_mul,one_mul,← exp_add,
        show 4 * D + -3 * D = D by ring]
      exact add_le_add (ht a) le_rfl
    have hxK : x ∈ K := by
      unfold K
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)).trans hr
    refine ⟨⟨x,hxK⟩,hr,hb.trans ?_⟩
    change _ ≤ (∑ i, ∑ j, ((1 - ⟪u i,u j⟫) / 2)^β * w a i * w a j) + _
    have hmix := mul_le_mul_of_nonneg_left (ht a) (exp_pos (-3 * D)).le
    rw [← exp_add,show -3 * D + D = -2 * D by ring] at hmix
    have he' : exp (-3 * D) ^ 2 ≤ exp (-2 * D) := by
      rw [sq,← exp_add,exp_le_exp]
      linarith only [hD]
    linarith only [hmix, he']
  let b := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨z,hz,hz'⟩ := exists_measurable_selection_of_isClosed hc hm h
    (fun i (x : ↥K) => b x.val i)
    (fun i => (PiLp.continuous_apply 2 _ i).comp (b.continuous.comp continuous_subtype_val))
    (fun _ _ hh => Subtype.ext (b.injective (PiLp.ext fun i => congrFun hh i)))
  exact ⟨fun a => (z a).val,hz.subtype_val,hz'⟩

/-- A choice in the two sphere dimensions with a uniform, explicit loss.
The sphere coordinates are fixed and the posterior law may vary measurably.
The second conclusion is the geometric estimate used to prove (3.5). -/
theorem sphere_route (hD : 0 ≤ D) (hβ : 1 ≤ β) (hβ' : β ≤ 2)
    (hd : Module.finrank ℝ E = β + 1) (hu : ∀ i, ‖u i‖ = 1)
    {p : α → ι → ℝ} (hpm : Measurable p) (hp : ∀ a i, 0 ≤ p a i)
    (h1 : ∀ a, ∑ i, p a i = 1) [Nonempty ι] :
    let k := chordKernel β u
    ∃ (x : α → ι → ℝ) (z : α → E), Measurable x ∧ Measurable z ∧
      Measurable (fun a => scaledPair (p a) k (x a)) ∧
      ∀ a, CappedScaling D (p a) k (x a) ∧ √(1 + ‖z a‖ ^ 2) ≤ exp (4 * D) + 1 ∧
       (∑ i, p a i * (exp (x a i) * sphereFactor (z a) (u i) ^ β))^2 / ((β:ℝ)+1) ≤
        (∑ i, ∑ j, scaledPair (p a) k (x a) i j) + 3 * exp (-2 * D) := by
  intro k
  obtain ⟨x,hx,hγ,ho⟩ := exists_measurable_optimal_pair hD hpm
    (measurable_const (a := k)) hp h1 (fun _ i j => (chordKernel_bounds β hu i j).1)
    (fun _ i j => (chordKernel_bounds β hu i j).2.1)
    (fun _ i j => (chordKernel_bounds β hu i j).2.2)
  let w := fun a i => p a i * exp (x a i)
  have hw (a i) : 0 ≤ w a i := mul_nonneg (hp a i) (exp_pos _).le
  have hm : Measurable w := by
    have hc : Continuous (fun q : (ι → ℝ) × (ι → ℝ) => fun i => q.1 i * exp (q.2 i)) := by
      refine continuous_pi fun i => ?_
      fun_prop
    exact hc.measurable.comp (hpm.prodMk hx)
  have ht (a) : ∑ i, w a i ≤ exp D := by
    calc
      _ ≤ ∑ i, p a i * exp D := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((ho a).1.upper i)) (hp a i)
      _ = _ := by rw [← sum_mul,h1,one_mul]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨z,hz,hb⟩ := measurable_sphere_balance hD hβ hβ' hd hu (hu i₀) hw hm ht
  refine ⟨x,z,hx,hz,hγ,fun a => ⟨(ho a).1,(hb a).1,?_⟩⟩
  have hr (i j) : k i j * w a i * w a j = scaledPair (p a) k (x a) i j := by
    unfold w scaledPair
    rw [exp_add]
    ring
  have h' := (hb a).2
  change _ ≤ (∑ i, ∑ j, k i j * w a i * w a j) + _ at h'
  simp_rw [hr] at h'
  simpa only [w,mul_assoc] using h'

end PriceEntropy

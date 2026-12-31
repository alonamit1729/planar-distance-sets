module

public import Reusable.Analysis.CappedScaling
public import Reusable.InformationTheory.ScalingDual
public import Reusable.MeasureTheory.CompactSelection

/-!
# Measurable symmetric scaling and exact entropy duality

The support can change with the parameter. Select from a closed set of
solutions to the complementary slackness conditions on a fixed box.
-/

public section

open Finset MeasureTheory Real Set

namespace InformationTheory

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {D : ℝ}
  {p : α → ι → ℝ} {k : α → ι → ι → ℝ}

/-- For varying laws and symmetric kernels in the unit interval,
choose a measurable logarithmic scaling on the common box. -/
theorem exists_measurable_capped_scaling
    (hD : 0 ≤ D) (hpm : Measurable p) (hkm : Measurable k)
    (hp : ∀ a i, 0 ≤ p a i) (h1 : ∀ a, ∑ i, p a i = 1)
    (hk : ∀ a i j, 0 ≤ k a i j) (hk1 : ∀ a i j, k a i j ≤ 1)
    (hs : ∀ a i j, k a i j = k a j i) :
    ∃ x : α → ι → ℝ, Measurable x ∧ ∀ a, CappedScaling D (p a) (k a) (x a) := by
  let K : Set (ι → ℝ) := Set.Icc (fun _ => -D) (fun _ => D)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let r (z : ((ι → ℝ) × (ι → ι → ℝ)) × ↥K) (i : ι) :=
    ∑ j, scaledPair z.1.1 z.1.2 z.2.val i j
  let S : Set (((ι → ℝ) × (ι → ι → ℝ)) × ↥K) := ⋂ i, {z | r z i ≤ z.1.1 i} ∩
    ({z | D ≤ z.2.val i} ∪ {z | r z i = z.1.1 i})
  have hc : IsClosed S := by
    refine isClosed_iInter fun i => ?_
    have hx (i : ι) : Continuous (fun z : ((ι → ℝ) × (ι → ι → ℝ)) × ↥K => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hr : Continuous (fun z => r z i) := by
      refine continuous_finsetSum _ fun j _ =>
        (Real.continuous_exp.comp ((hx i).add (hx j))).mul ?_
      fun_prop
    have ht : Continuous (fun z : ((ι → ℝ) × (ι → ι → ℝ)) × ↥K => z.1.1 i) := by fun_prop
    exact (isClosed_le hr ht).inter ((isClosed_le continuous_const
      (hx i)).union
        (isClosed_eq hr ht))
  have he (a) : ∃ x, ((p a, k a), x) ∈ S := by
    obtain ⟨x,hx⟩ := exists_capped_scaling hD (hp a) (h1 a) (hk a) (hk1 a) (hs a)
    refine ⟨⟨x,hx.lower,hx.upper⟩, mem_iInter.mpr fun i => ⟨hx.row i, ?_⟩⟩
    exact (le_or_gt D (x i)).imp_right (hx.tight i)
  obtain ⟨x,hm,hx⟩ := exists_measurable_selection_of_isClosed hc (hpm.prodMk hkm) he
    (fun i (x : ↥K) => x.val i) (fun i => (continuous_apply i).comp continuous_subtype_val)
    (fun _ _ h => Subtype.ext (funext fun i => congrFun h i))
  refine ⟨fun a => (x a).val, hm.subtype_val, fun a => ⟨(x a).property.1,
    (x a).property.2, fun i => (mem_iInter.mp (hx a) i).1, fun i hi => ?_⟩⟩
  exact Or.resolve_left (mem_iInter.mp (hx a) i).2 (not_le.mpr hi)

/-- Exact duality with measurable choices, including uniqueness of the
partial coupling attaining the maximum. The dual comparison ranges over
all log weights bounded above by the cap, with no lower bound. -/
theorem exists_measurable_optimal_pair
    (hD : 0 ≤ D) (hpm : Measurable p) (hkm : Measurable k)
    (hp : ∀ a i, 0 ≤ p a i) (h1 : ∀ a, ∑ i, p a i = 1)
    (hk : ∀ a i j, 0 ≤ k a i j) (hk1 : ∀ a i j, k a i j ≤ 1)
    (hs : ∀ a i j, k a i j = k a j i) :
    ∃ x : α → ι → ℝ, Measurable x ∧
      Measurable (fun a => scaledPair (p a) (k a) (x a)) ∧
      ∀ a, let γ := scaledPair (p a) (k a) (x a)
           CappedScaling D (p a) (k a) (x a) ∧ PartialPair (p a) (k a) γ ∧
           pairValue D (p a) (k a) γ = scalingCost (p a) (k a) (x a) ∧
           (∀ γ', PartialPair (p a) (k a) γ' →
             pairValue D (p a) (k a) γ ≤ pairValue D (p a) (k a) γ' → γ' = γ) ∧
           (∀ y, (∀ i, y i ≤ D) → scalingCost (p a) (k a) (x a) ≤ scalingCost (p a) (k a) y) := by
  obtain ⟨x,hm,hx⟩ := exists_measurable_capped_scaling hD hpm hkm hp h1 hk hk1 hs
  have hc : Continuous (fun z : ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ) =>
      scaledPair z.1.1 z.1.2 z.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold scaledPair
    fun_prop
  refine ⟨x,hm,hc.measurable.comp ((hpm.prodMk hkm).prodMk hm),fun a => ?_⟩
  have hf := (hx a).partialPair (hp a) (hk a) (hs a)
  have he := (hx a).value_eq_cost (hp a) (h1 a) (hk a) (hs a)
  refine ⟨hx a,hf,he,fun γ' hγ hle => ?_,fun y hy => ?_⟩
  · exact hγ.eq_scaledPair_of_value_eq_cost (hp a) (h1 a) (hk a) (hx a).upper
      (le_antisymm (hγ.value_le_cost (hp a) (h1 a) (hk a) (hx a).upper) (he.symm.le.trans hle))
  · exact he.symm.le.trans (hf.value_le_cost (hp a) (h1 a) (hk a) hy)

end InformationTheory

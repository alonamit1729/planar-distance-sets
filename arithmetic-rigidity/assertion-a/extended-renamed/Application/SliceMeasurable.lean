module

public import Application.GramChart
import Mathlib.Tactic.FinCases

/-!
# Regularity of the directional slice score

The normal and tangential coordinates of a compactly supported test
have a common compact support bound for every unit direction. Integrate
first along the tangential coordinate and then along the normal one.
-/

public section

open MeasureTheory Metric Real

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)

private theorem continuous_joint_chart (K : Type*) [RCLike K] :
    Continuous (fun z : (V × V) × V => offsetChart z.1.1 (z.1.2, z.2)) := by
  have h (i : Fin 2) : Continuous (fun u : V => u i) := PiLp.continuous_apply 2 _ i
  have he (i : Fin 2) : Continuous (fun z : (V × V) × V =>
      (directionFrame z.1.1).toEuclideanLin !₂[z.2 i, z.1.2 i]) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
    intro j
    fin_cases j <;> simp [directionFrame]
    · exact ((h i).comp continuous_snd |>.mul ((h 0).comp continuous_fst.fst)).add
        (((h i).comp continuous_fst.snd |>.mul
          (RCLike.continuous_conj.comp ((h 1).comp continuous_fst.fst))).neg)
    · exact ((h i).comp continuous_snd |>.mul ((h 1).comp continuous_fst.fst)).add
        ((h i).comp continuous_fst.snd |>.mul
          (RCLike.continuous_conj.comp ((h 0).comp continuous_fst.fst)))
  exact (he 0).prodMk (he 1)

/-- The slice score of any measurable test is measurable in the direction. -/
theorem measurable_sliceC {w : V × V → ℝ} (hw : Measurable w) :
    Measurable (fun u : V => sliceC u w) := by
  have hm : Measurable (fun z : V × V => ∫ t : V, w (offsetChart z.1 (z.2, t))) :=
    (hw.comp (continuous_joint_chart K).measurable).stronglyMeasurable.integral_prod_right'.measurable
  exact (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

/-- For a continuous compactly supported test the score is continuous
on the sphere of unit directions, including where the score vanishes. -/
theorem continuousOn_sliceC {w : V × V → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    ContinuousOn (fun u : V => sliceC u w) (sphere 0 1) := by
  have hf : Continuous (frobSq (K := K)) :=
    (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
  obtain ⟨R, hR⟩ := (IsCompact.image (s := tsupport w) hc hf).bddAbove
  let B := closedBall (0 : V) (√R)
  have hB : IsCompact B := isCompact_closedBall _ _
  let g := fun z : V × V => fun t : V => w (offsetChart z.1 (z.2, t))
  have hs (u s t : V) (hu : u ∈ sphere (0 : V) 1) (hz : g (u, s) t ≠ 0) :
      s ∈ B ∧ t ∈ B := by
    have hr : frobSq (offsetChart u (s, t)) ≤ R :=
      hR ⟨_, subset_tsupport w hz, rfl⟩
    rw [frobSq_chart (mem_sphere_zero_iff_norm.mp hu)] at hr
    simp only [B, mem_closedBall, dist_zero_right]
    exact ⟨le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hr),
      le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hr)⟩
  have hi : ContinuousOn (fun z : V × V => ∫ t : V, g z t) (sphere 0 1 ×ˢ Set.univ) := by
    refine continuousOn_integral_of_compact_support (f := g) hB
      (hw.comp (continuous_joint_chart K)).continuousOn ?_
    intro z t hz ht
    exact by_contra fun h => ht (hs z.1 z.2 t hz.1 h).2
  refine continuousOn_integral_of_compact_support
    (f := fun u s => (∫ t : V, g (u, s) t) ^ 2) hB (hi.fun_pow 2) ?_
  intro u s hu hsb
  have hz (t : V) : g (u, s) t = 0 := by_contra fun h => hsb (hs u s t hu h).1
  simp only [hz, integral_zero, zero_pow (by decide : 2 ≠ 0)]

end PriceEntropy

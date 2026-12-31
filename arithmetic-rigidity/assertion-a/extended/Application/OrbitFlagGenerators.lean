module

public import Application.PointInvolution
import Mathlib.Tactic.Positivity

/-! # Generation inside the actual point field at the chart threshold -/

public section
open Finset Real Filter
namespace PriceEntropy
universe u

/-- The multiplier coordinates retained by the §7 chart as the *initial* middle family
generate the whole point field internally. No assertion is made here about the smaller
family obtained after the negligible exceptional sets are removed. -/
theorem eventually_chart_generators {B D₀ C : ℝ}
    (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ n : ℝ in atTop, ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      let L := log (2*n)
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      let F := Subfield.closure (Set.range z)
      n = Fintype.card Y → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      ∀ a : ↥J → F, (∀ j, (a j:ℂ) = j.val.1) → Subfield.closure (Set.range a) = ⊤ := by
  have ht : Tendsto (fun n : ℝ => log (2*n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_point_involution hb hss htwo hc hst, ht.eventually (eventually_ge_atTop 1)]
    with n h hn
  intro Y _ _ z L J F hcard hz h₀ h₁ hd a ha
  have hcut : exp (L^(3/20:ℝ)) ≤ exp (L^(1/5:ℝ)) :=
    exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hinc : middleMotions z (exp (L^(1/5:ℝ))) ⊆ J := by
    intro j hj
    obtain ⟨hmem,hl,hu⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hmem,hcut.trans hl,hu.trans
      (div_le_div_of_nonneg_left (by positivity) (exp_pos _) hcut)⟩
  have hgen := (h z hcard hz h₀ h₁ hd).1 J hinc (filter_subset _ _)
  let A := Subfield.closure (Set.range a)
  have hs : F ≤ A.map F.subtype := by
    refine hgen.ge.trans (Subfield.closure_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact Subfield.mem_map.mpr ⟨a j,Subfield.subset_closure (Set.mem_range_self j),ha j⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := Subfield.mem_map.mp (hs x.property)
  exact (Subtype.ext he : y = x) ▸ hy

end PriceEntropy

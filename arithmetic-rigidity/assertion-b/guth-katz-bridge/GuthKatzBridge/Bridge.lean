import Application.CountMiddle
import Application.PointPartition
import Application.JetCover
import Application.EqualCapIncidence
import Application.SpatialSummation
import Application.TwoRichQuadricBound
import Application.RichMotionEnergy
import Reusable.Combinatorics.ComplexIncidence
import GuthKatzBridge.Statement

/-!
# ChatGPT's Lean project PriceEntropy24 proves the bound of Guth and Katz as our project states it

Written by Claude, 30 December 2026. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

`rich_motions` composes declarations of PriceEntropy24, as `replay_rich_motions` does in
`requests-for-astra/2026-12-30/1-missing-file/checks/GuthKatz.lean`. `guthKatz_richMotions` then
changes vocabulary: PriceEntropy24 indexes the points by a finite type and counts pairs of
indices, our statement takes a finite set of complex numbers and counts points.
-/

open PriceEntropy Finset

namespace GuthKatzBridge

/-- The tail of Guth and Katz for direct motions of the plane, in the vocabulary of
PriceEntropy24, with an absolute constant and no incidence hypothesis. -/
theorem rich_motions :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Function.Injective z → RichMotionBound z C := by
  obtain ⟨K, hk, two⟩ := Wall.equal_cap_two_rich
  have hb : (1:ℝ) ≤ 32 := by norm_num
  have g : ComplexGraphIncidence 32 := Complex.graph_incidence_le
  obtain ⟨hd, mid⟩ := point_richCellCover.middle (by decide) hb g (by norm_num)
  have hss := mid.spatial hd g hb
  have htwo := two.spatial hk
  refine ⟨_, ?_, fun z hz => htwo.richMotionBound hz (by nlinarith only [hb, hd]) hss⟩
  positivity

/-- **The bound of Guth and Katz for rich motions, as our project states it**: one constant
`C` serves every finite set of complex numbers. -/
theorem guthKatz_richMotions :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Finset ℂ, ArithmeticRigidity.AssertionB.RichMotionTail Q C := by
  obtain ⟨C, hC, h⟩ := rich_motions
  refine ⟨C, hC, fun Q S r hr hS => ?_⟩
  have hz : Function.Injective (fun x : ↥Q => (x : ℂ)) := Subtype.val_injective
  have hb := h (fun x : ↥Q => (x : ℂ)) hz (univ : Finset ↥Q) S r hr (by
    intro m hm
    refine ⟨(hS m hm).1, (hS m hm).2.trans ?_⟩
    have hsub : ArithmeticRigidity.AssertionB.matchSet Q m.1 m.2 ⊆
        (directMatches (fun x : ↥Q => (x : ℂ)) m.1 m.2 ∩ (univ ×ˢ univ)).image
          (fun p => (p.1 : ℂ)) := by
      intro w hw
      simp only [ArithmeticRigidity.AssertionB.matchSet, mem_filter] at hw
      refine mem_image.2 ⟨(⟨w, hw.1⟩, ⟨m.1 * w + m.2, hw.2⟩), ?_, rfl⟩
      rw [mem_inter]
      exact ⟨mem_directMatches.2 rfl, by simp⟩
    exact_mod_cast (card_le_card hsub).trans card_image_le)
  simpa using hb

end GuthKatzBridge

#check @GuthKatzBridge.guthKatz_richMotions
#print axioms GuthKatzBridge.rich_motions
#print axioms GuthKatzBridge.guthKatz_richMotions
#print axioms PriceEntropy.Wall.equal_cap_two_rich
#print axioms Complex.graph_incidence_le

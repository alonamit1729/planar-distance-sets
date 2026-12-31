module

public import Application.RotationBlockSelection
public import Application.RotationBlockRounding
public import Application.RotationBlockContraction
import Mathlib.Tactic.Positivity

/-!
# A contracting motion difference from comparison counts in §8.5

Specify the actual chart on each block and its positions in the original
multiplier list. The scalar error accounts for the nearly real case.
The comparison objects need not be in bijection with the motions.
-/

public section
open Real Finset
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

variable {ι Y γ : Type} {W G H R : ℝ}

/-- Charts read from the original list of complex multiplier values.
For reciprocal blocks take the identity embedding for complex scalars
and the usual inclusion for real scalars. For the two successive
nearly real blocks use the same indices twice. -/
inductive MultiplierChart (m : ι → γ → ℂ) (W R : ℝ) :
    ∀ {k : Type} [RCLike k], PointBlock k Y γ W → Prop
  | compact (i : ι) (x : Y → BlockCol ℝ) (hW : 1 ≤ W)
      (h : ∀ j, |‖m i j‖ - 1| ≤ exp (-R / 2)) :
      MultiplierChart m W R (PointBlock.compact x (m i) hW)
  | reciprocal {k : Type} [RCLike k] (i r : ι) (f : k → ℂ) (hf : Isometry f)
      (x : Y → BlockCol k) (a : γ → k) (ha : ∀ j, a j ≠ 0)
      (hb : ∀ j, ‖a j‖ + ‖(a j)⁻¹‖ ≤ exp (W ^ 4 / 2))
      (h₁ : ∀ j, ‖m i j - f (a j)‖ ≤ exp (-R / 2))
      (h₂ : ∀ j, ‖m r j - f ((a j)⁻¹)‖ ≤ exp (-R / 2)) :
      MultiplierChart m W R (Reciprocal.block x a ha hb)

/-- Uniform estimates over all represented real and complex charts. -/
theorem MultiplierChart.gap {k : Type} [RCLike k] {p : PointBlock k Y γ W}
    {m : ι → γ → ℂ} (hp : MultiplierChart m W R p) (j l : γ)
    (hG : 2 * H ≤ G) (hR : 2 * (G + 3) ≤ R)
    (h : ∀ i, exp (-G) ≤ ‖m i j - m i l‖ ∧ ‖m i j - m i l‖ ≤ 2 * exp (-(2 * H)))
    (v : BlockCol k) :
    exp (-G) / 2 * ‖v‖ ≤ ‖p.comparisonMap j v - p.comparisonMap l v‖ ∧
    ‖p.comparisonMap j v - p.comparisonMap l v‖ ≤ 3 * exp (-(2 * H)) * ‖v‖ := by
  cases hp with
  | compact i x hW h' =>
    exact PointBlock.norm_comparisonMap_compact_rounded x (m i) hW j l hG hR
      (h' j) (h' l) (h i).1 (h i).2 v
  | reciprocal i r f hf x a ha hb h₁ h₂ =>
    have hi := rounded_gap hG hR (h₁ j) (h₁ l) (h i).1 (h i).2
    have hr := rounded_gap hG hR (h₂ j) (h₂ l) (h r).1 (h r).2
    simp only [← dist_eq_norm, hf.dist_eq] at hi hr
    simp only [dist_eq_norm] at hi hr
    exact Reciprocal.norm_comparisonMap_block_sub x a ha hb j l (by positivity)
      hi.1 hr.1 hi.2 hr.2 v

/-- Select a pair of retained comparisons giving (8.5). The inputs are
the prescribed-slope count, the mesh estimates, the list of charts
with its scalar rounding bounds, the scale inequalities and (8.2).
No hypothesis concerns gaps for an already selected pair. -/
theorem exists_separated_contraction {K : ℕ → Type} [∀ n, RCLike (K n)] {L : ℕ}
    {ρ κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq κ]
    (S : Finset ρ) (motion : ρ → γ) (m : ι → γ → ℂ) (key : ρ → κ)
    (p : ∀ n, PointBlock (K n) Y γ W)
    (M N E : γ → TangentSum K L →L[ℝ] TangentSum K L)
    {A T : ℝ} {B : ℕ}
    (hsize : (S.image key).card * (Fintype.card ι * B) < S.card)
    (hcell : ∀ a ∈ S, ∀ b ∈ S, key a = key b →
      ∀ i, ‖m i (motion a) - m i (motion b)‖ ≤ 2 * exp (-(2 * H)))
    (hcount : ∀ a ∈ S, ∀ i,
      (S.filter fun b => ‖m i (motion a) - m i (motion b)‖ < exp (-G)).card ≤ B)
    (hp : ∀ i : Fin L, MultiplierChart m W R (p i))
    (hH : 3 ≤ H) (hG : 2 * H ≤ G) (hR : 2 * (G + 3) ≤ R) (hW : G + 2 ≤ W ^ 2010)
    (hA : G + 4 ≤ A / 2) (hT : G + 4 ≤ 10 * T)
    (hM : ∀ t, M t = comparisonSlope p L t + N t + E t)
    (hN : ∀ t, ‖N t‖ ≤ exp (-(A / 2))) (hE : ∀ t, ‖E t‖ ≤ exp (-(10 * T))) :
    ∃ a ∈ S, ∃ b ∈ S, motion a ≠ motion b ∧ key a = key b ∧
      ∃ e : TangentSum K L ≃L[ℝ] TangentSum K L,
        e.toContinuousLinearMap = M (motion a) - M (motion b) ∧
        ‖M (motion a) - M (motion b)‖ ≤ exp (-H) ∧
        ‖e.symm.toContinuousLinearMap‖ ≤ exp (W ^ 2010) := by
  obtain ⟨a, ha, b, hb, hne, he, hgap⟩ :=
    exists_separated_motions S motion m key hsize hcell hcount
  refine ⟨a, ha, b, hb, hne, he, ?_⟩
  exact exists_contracting_difference p (motion a) (motion b) M N E
    hH hG hW hA hT hM hN hE (fun i => (hp i).gap _ _ hG hR hgap)

end PriceEntropy

module

public import Application.TwoRichQuadric
public import Application.TwoRichTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the spatial two-rich point theorem to the planar small threshold

The external statement counts distinct points incident with at least two
lines. It includes both the plane hypothesis and a cap on all proper
quadratic zero sets. The reduction here proves those two caps, the chart
bijections needed for the counting estimate, and the translation loss.
-/

public section

open Finset

namespace PriceEntropy

/-- Spatial two-rich incidence input at square cardinalities. For `n²`
nonhorizontal lines require at most `n` in each plane and `4n` on each
proper real quadratic zero set. The latter includes every regulus.
Only distinct points are counted, with no multiplicity weights. -/
@[expose] def SpatialTwoRichBound (D : ℝ) : Prop :=
  ∀ (n : ℕ) (L : Finset (ℂ × ℂ)) (B : Finset (ℂ × ℝ)), L.card = n^2 →
    PlaneCap L n → RealQuadricCap L (4 * n) →
    (∀ p ∈ B, 2 ≤ through L p) → (B.card : ℝ) ≤ D * n^3

variable {X : Type*} [Fintype X] [DecidableEq X] {z : X → ℂ} {C D : ℝ}

omit [DecidableEq X] in
private theorem translation_count (z : X → ℂ) (T : Finset (ℂ × ℂ))
    (h : ∀ m ∈ T, m.1 = 1 ∧ 2 ≤ (directMatches z m.1 m.2).card) :
    T.card ≤ (Fintype.card X)^3 := by
  classical
  let M := fun m : ℂ × ℂ => directMatches z m.1 m.2
  have hd : (T : Set (ℂ × ℂ)).PairwiseDisjoint M := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun p hp hq => hne ?_
    have heu := (h a ha).1.trans (h b hb).1.symm
    have he := (mem_directMatches.mp hp).trans (mem_directMatches.mp hq).symm
    rw [heu] at he
    exact Prod.ext heu (add_left_cancel he)
  calc
    _ = ∑ _m ∈ T, 1 := by simp
    _ ≤ ∑ m ∈ T, (M m).card := sum_le_sum fun m hm => Nat.le_trans (by decide) (h m hm).2
    _ ≤ Fintype.card (X × X) := by rw [← card_biUnion hd]; exact card_le_univ _
    _ ≤ _ := by
      rw [Fintype.card_prod, ← sq]
      rcases Nat.eq_zero_or_pos (Fintype.card X) with he | hn
      · simp [he]
      exact Nat.pow_le_pow_right hn (by decide)

/-- A direct application of the spatial two-rich bound to a planar list
with at least two matches per motion. The additional unit in the coefficient
pays for translations, including the identity. -/
theorem SpatialTwoRichBound.card_directMotions_le (h : SpatialTwoRichBound D)
    (hz : Function.Injective z) (S : Finset (ℂ × ℂ))
    (hs : ∀ m ∈ S, ‖m.1‖ = 1 ∧ 2 ≤ (directMatches z m.1 m.2).card) :
    (S.card : ℝ) ≤ (D + 1) * (Fintype.card X : ℝ)^3 := by
  let T := S.filter fun m => m.1 = 1
  let R := S.filter fun m => m.1 ≠ 1
  have ht : T.card ≤ (Fintype.card X)^3 :=
    translation_count z T (fun m hm => ⟨(mem_filter.mp hm).2,(hs m (mem_filter.mp hm).1).2⟩)
  let p := fun m : ℂ × ℂ => motionPoint m.1 m.2
  have hu (m) (hm : m ∈ R) := (hs m (mem_filter.mp hm).1).1
  have hp : Set.InjOn p R := by
    intro a ha b hb he
    exact motionPoint_inj (hu a ha) (hu b hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  let L := univ.image fun a : X × X => matchLine (z a.1) (z a.2)
  have hL : L.card = (Fintype.card X)^2 := by
    unfold L
    rw [card_image_of_injective _ (match_injective hz),
      card_univ, Fintype.card_prod, sq]
  have hr : ((R.image p).card : ℝ) ≤ D * (Fintype.card X : ℝ)^3 := by
    refine h _ L _ hL (plane_cap_of_matches hz univ) (quadricCap_matchLines hz univ).toReal ?_
    intro v hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    unfold L p
    rw [through_matchLine hz univ (hu m hm) (mem_filter.mp hm).2, inter_univ]
    exact (hs _ (mem_filter.mp hm).1).2
  rw [card_image_of_injOn hp] at hr
  have hc : T.card + R.card = S.card := card_filter_add_card_filter_not (s := S) (fun m => m.1 = 1)
  rw [← hc, Nat.cast_add, add_mul, one_mul, add_comm]
  exact add_le_add hr (by exact_mod_cast ht)

/-- The spatial two-rich input supplies the planar two-match estimate on
every subset with the size of that subset as the normalization. -/
theorem SpatialTwoRichBound.twoRichMotionBound (h : SpatialTwoRichBound D)
    (hz : Function.Injective z) : TwoRichMotionBound z (D + 1) := by
  intro A S hs
  let x := fun a : ↥A => z a
  have hx : Function.Injective x := hz.comp Subtype.val_injective
  rw [← Fintype.card_coe A]
  refine h.card_directMotions_le hx S ?_
  intro m hm
  unfold x
  rw [card_directMatches_restrict]
  exact hs m hm

/-- Together the two spatial incidence hypotheses imply the entire
Guth–Katz tail for planar motions, down to two matches on every subset. -/
theorem SpatialTwoRichBound.richMotionBound (h : SpatialTwoRichBound D)
    (hz : Function.Injective z) (hC : 1 ≤ C) (hSS : SpatialBound C) :
    RichMotionBound z (max (D + 1) 1 * (8 * C)^2) :=
  (h.twoRichMotionBound hz).richMotionBound hz hC hSS

end PriceEntropy

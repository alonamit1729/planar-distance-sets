module

public import Application.SpatialInput
import Application.RichTail
public import Application.MatchLine
public import Application.MotionChart

/-!
# Planar matches as point-line incidences

We use only a finite, injective list of motions. This permits restriction to
those actually occurring in a comparison law. Translations are counted
separately using disjointness of their match sets.
-/

public section

open Finset Function

namespace PriceEntropy

variable {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
  {z : X → ℂ} {u t : G → ℂ} {K C : ℝ}

omit [Fintype X] [DecidableEq X] in
/-- The match-line parametrization is injective on ordered pairs of indices. -/
theorem match_injective (hz : Injective z) :
    Injective (fun a : X × X => matchLine (z a.1) (z a.2)) := by
  intro a b h
  have hh := matchLine_inj h
  exact Prod.ext (hz (congrArg Prod.fst hh)) (hz (congrArg Prod.snd hh))

/-- Every affine plane contains at most one line for each source point. -/
theorem plane_cap_of_matches (hz : Injective z) (E : Finset (X × X)) :
    PlaneCap (E.image fun a => matchLine (z a.1) (z a.2)) (Fintype.card X) := by
  intro φ hφ c J hJ hj
  let l (a : X × X) := matchLine (z a.1) (z a.2)
  let B := E.filter fun a => l a ∈ J
  have hsub : J ⊆ B.image l := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hJ hp)
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hp⟩, rfl⟩
  have hi : Set.InjOn Prod.fst (B : Set (X × X)) := by
    rintro ⟨x, y⟩ hy ⟨x', w⟩ hw (hx : x = x')
    subst x'
    have hy' : matchLine (z x) (z y) ∈ J := (mem_filter.mp hy).2
    have hw' : matchLine (z x) (z w) ∈ J := (mem_filter.mp hw).2
    exact Prod.ext rfl (hz (matchLine_plane hφ (hj _ hy') (hj _ hw')))
  have hB : B.card ≤ Fintype.card X := by
    rw [← card_image_of_injOn hi]
    exact card_le_univ _
  exact Nat.cast_le.mpr ((card_le_card hsub).trans (card_image_le.trans hB))

/-- Incidence degree of a nontranslation chart point on any subfamily
of match lines, expressed as the exact restricted planar match count. -/
theorem through_matchLine (hz : Injective z) (E : Finset (X × X))
    {v w : ℂ} (hv : ‖v‖ = 1) (hne : v ≠ 1) :
    through (E.image fun a => matchLine (z a.1) (z a.2)) (motionPoint v w) =
      (directMatches z v w ∩ E).card := by
  rw [through, filter_image, card_image_of_injective _ (match_injective hz)]
  apply congrArg Finset.card
  ext a
  simp only [mem_filter, mem_inter, mem_directMatches, matchLine, motionPoint_incidence hv hne]
  exact and_comm

/-- The geometric incidence inputs for an arbitrary finite family of
distinct direct motions, with no restrictions on their match counts.
Translations have disjoint match sets and the other motions satisfy the
spatial point-line estimate for every subset of potential matches. -/
theorem planar_incidence
    (hz : Injective z) (hn : (1 : ℝ) ≤ Fintype.card X)
    (hu : ∀ g, ‖u g‖ = 1) (hi : Injective fun g => (u g, t g))
    (hSS : SpatialBound C) :
    let M := fun g => directMatches z (u g) (t g)
    let T := univ.filter fun g => u g = 1
    let n := (Fintype.card X : ℝ)
    (T : Set G).PairwiseDisjoint M ∧
    ∀ (S : Finset G) (E : Finset (X × X)),
      (∑ g ∈ S, if g ∈ T then (0 : ℝ) else ((M g ∩ E).card : ℝ)) ≤ C *
        ((S.card : ℝ) ^ (1 / 2 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
          (S.card : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) +
          S.card + E.card) := by
  intro M T n
  constructor
  · intro g hg j hj hnj
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have he : u g = u j := (mem_filter.mp hg).2.trans (mem_filter.mp hj).2.symm
    have he' := (mem_directMatches.mp ha).trans (mem_directMatches.mp hb).symm
    rw [he] at he'
    exact hnj (hi (Prod.ext he (add_left_cancel he')))
  · intro S E
    let L := E.image fun a => matchLine (z a.1) (z a.2)
    let B := S.filter fun g => g ∉ T
    let p (g : G) := motionPoint (u g) (t g)
    have hb (g) (hg : g ∈ B) : u g ≠ 1 :=
      fun he => (mem_filter.mp hg).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
    have hp : Set.InjOn p B := by
      intro g hg j hj he
      exact hi (motionPoint_inj (hu g) (hu j) (hb g hg) (hb j hj) he)
    have hc : ((B.image p).card : ℝ) ≤ S.card :=
      Nat.cast_le.mpr (card_image_le.trans (card_filter_le _ _))
    have hL : L.card = E.card := card_image_of_injective _ (match_injective hz)
    have hx := hSS (B.image p) L _ _ hc hn (plane_cap_of_matches hz E)
    rw [hL, sum_image hp] at hx
    refine le_trans (le_of_eq ?_) hx
    have he : ∑ g ∈ B, (through L (p g) : ℝ) =
        ∑ g ∈ B, ((directMatches z (u g) (t g) ∩ E).card : ℝ) := by
      exact sum_congr rfl fun g hg => congrArg Nat.cast (through_matchLine hz E (hu g) (hb g hg))
    rw [he]
    unfold B M
    rw [sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases hg : g ∈ T <;> simp only [T] at hg <;> simp [T, hg]

/-- The spatial incidence theorem alone implies every
hypothesis of the direct mixed-moment estimate for actual planar matches. -/
theorem middleGeometry_of_planar
    (hz : Injective z) (hn : (2 : ℝ) ≤ Fintype.card X)
    (hu : ∀ g, ‖u g‖ = 1) (hi : Injective fun g => (u g, t g))
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hlo : ∀ g, K ≤ ((directMatches z (u g) (t g)).card : ℝ))
    (hhi : ∀ g, ((directMatches z (u g) (t g)).card : ℝ) ≤ Fintype.card X / K)
    (hSS : SpatialBound C) :
    MiddleGeometry (fun g => directMatches z (u g) (t g)) (univ.filter fun g => u g = 1)
      (Fintype.card X) K ((8 * C) ^ 2) := by
  obtain ⟨ht,hs⟩ := planar_incidence hz (one_le_two.trans hn) hu hi hSS
  refine middleGeometry_of_incidence hn hK hC ?_ hlo hhi ht hs
  rw [Fintype.card_prod, Nat.cast_mul, sq]

end PriceEntropy

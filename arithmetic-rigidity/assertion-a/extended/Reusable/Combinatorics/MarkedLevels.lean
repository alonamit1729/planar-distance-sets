module

public import Reusable.Combinatorics.FrequentLevels
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

/-!
# Comparing pairs with rare labels

A relation on a pair can be witnessed from either endpoint alphabet.
For each pair of witnesses only the first entry of each comparison is
marked. The second entry may be arbitrary in the same fiber.
-/
public section
namespace Finset

variable {Y θ γ G K : Type*} [DecidableEq Y] [Fintype Y] [Nonempty Y] [Fintype γ]
  [AddGroup G] [DecidableEq G] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : K)

/-- If each pair of landmarks sees only a bounded number of differences
on each fiber, a partition estimate bounds all comparisons of pairs
with nonfrequent levels. -/
theorem exists_levels_of_marked_estimate
    (A : Finset θ) (f : θ → Y → G) (W : θ → Y × Y → Prop)
    (M : γ → Finset (Y × Y)) (Q : Finset Pairs)
    {R B : K} {b : ℕ} (hr : 0 < R)
    (hQ : ∀ q ∈ Q, ∃ g, q.1 ∈ M g ∧ q.2 ∈ M g)
    (hmark : ∀ a ∈ A, ∀ d ∈ A, ∀ g, ∀ S ⊆ M g,
      (∀ p ∈ S, ∃ q ∈ M g, W a (p.1,q.1) ∧ W d (p.2,q.2)) →
      (S.image fun p => f d p.2 - f a p.1).card ≤ b)
    (hest : ∀ (E : Finset (Y × Y)) (N : γ → Finset (Y × Y)) (k : Y × Y → G),
      (∀ i, ((E.filter fun p => k p = i).card : K) ≤ n^2/R) →
      (∀ g, N g ⊆ M g ∩ E) → (∀ g, ((N g).image k).card ≤ b) →
      ∑ g, ((N g).card : K) * (M g).card ≤ B) :
    ∃ (H : Finset G) (P : Finset (Y × Y)), (H.card : K) ≤ A.card * R ∧
      (∀ p, p ∈ P ↔ ∃ a ∈ A, W a p ∧ f a p.1 ∉ H) ∧
      ((Q.filter fun q => (q.1.1,q.2.1) ∈ P ∧ (q.1.2,q.2.2) ∈ P).card : K) ≤
        (A.card : K)^2 * B := by
  classical
  obtain ⟨H,hH,hs⟩ := exists_frequent_levels A f hr
  let P := univ.filter fun p : Y × Y => ∃ a ∈ A, W a p ∧ f a p.1 ∉ H
  have hP (p) : p ∈ P ↔ ∃ a ∈ A, W a p ∧ f a p.1 ∉ H := by simp [P]
  refine ⟨H,P,hH,hP,?_⟩
  let E a := univ.filter fun p : Y × Y => f a p.1 ∉ H
  let N (u : θ × θ) (g : γ) := (M g ∩ E u.1).filter fun p =>
    ∃ q ∈ M g, W u.1 (p.1,q.1) ∧ W u.2 (p.2,q.2)
  let D (u : θ × θ) := univ.biUnion fun g => N u g ×ˢ M g
  have hD (u) (hu : u ∈ A ×ˢ A) : ((D u).card : K) ≤ B := by
    obtain ⟨ha,hd⟩ := mem_product.mp hu
    have hn (g) : N u g ⊆ M g ∩ E u.1 := filter_subset _ _
    have he := hest (E u.1) (N u) (fun p => f u.2 p.2 - f u.1 p.1)
      (hs u.1 ha (f u.2)) hn (fun g => hmark u.1 ha u.2 hd g _
        ((hn g).trans inter_subset_left) (fun _ hp => (mem_filter.mp hp).2))
    refine (Nat.cast_le.mpr (card_biUnion_le (s := univ)
      (t := fun g => N u g ×ˢ M g))).trans ?_
    simpa only [Nat.cast_sum,card_product,Nat.cast_mul] using he
  have hsub : (Q.filter fun q => (q.1.1,q.2.1) ∈ P ∧ (q.1.2,q.2.2) ∈ P) ⊆
      (A ×ˢ A).biUnion D := by
    intro q hq
    obtain ⟨hq',h₁,h₂⟩ := mem_filter.mp hq
    obtain ⟨g,hg,hr'⟩ := hQ q hq'
    obtain ⟨a,ha,hw,hh⟩ := (hP _).mp h₁
    obtain ⟨d,hd,hw',_⟩ := (hP _).mp h₂
    exact mem_biUnion.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,
      mem_biUnion.mpr ⟨g,mem_univ _,mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_inter.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,hh⟩⟩,q.2,hr',hw,hw'⟩,hr'⟩⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ B hD).trans_eq ?_
  rw [card_product,nsmul_eq_mul,Nat.cast_mul,sq]

end Finset

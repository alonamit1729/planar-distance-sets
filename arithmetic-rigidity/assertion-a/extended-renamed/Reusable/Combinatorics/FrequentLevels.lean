module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Few frequent levels and sparse differences

Outside a single list of frequent labels for a family of maps, fixing the
second endpoint and the label difference leaves few first endpoints. The
map on the second endpoint is arbitrary.
-/
public section
namespace Finset

variable {Y θ G K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype Y] [Nonempty Y] [AddGroup G] [DecidableEq G]

local notation "n" => (Fintype.card Y : K)

/-- For each map keep labels of frequency greater than `1/R`. Their
union is small. On its complement every difference fiber is sparse,
even for a different second map. -/
theorem exists_frequent_levels (A : Finset θ) (f : θ → Y → G) {R : K} (hr : 0 < R) :
    ∃ H : Finset G, (H.card : K) ≤ A.card * R ∧
      ∀ a ∈ A, ∀ g : Y → G, ∀ i,
        let E := univ.filter fun p : Y × Y => f a p.1 ∉ H
        ((E.filter fun p => g p.2 - f a p.1 = i).card : K) ≤ n^2/R := by
  classical
  have hn : 0 < n := by positivity
  let T (a : θ) := (univ.image (f a)).filter fun i =>
    n/R < ((univ.filter fun x => f a x = i).card : K)
  let H := A.biUnion T
  have ht (a) : ((T a).card : K) ≤ R := by
    have h₁ (i) (hi : i ∈ T a) := (mem_filter.mp hi).2.le
    have h : ∑ i ∈ T a, n/R ≤ n := by
      refine (sum_le_sum (fun i hi => h₁ i hi)).trans ?_
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (card_le_univ _)
    rw [sum_const,nsmul_eq_mul] at h
    field_simp at h
    exact h
  refine ⟨H, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (card_biUnion_le (s := A) (t := T))).trans
      (by
        rw [Nat.cast_sum]
        simpa using sum_le_card_nsmul A (fun a => ((T a).card : K)) R (fun a _ => ht a))
  intro a ha g i E
  let F := E.filter fun p => g p.2 - f a p.1 = i
  have hrow (y : Y) : ((F.filter fun p => p.2 = y).card : K) ≤ n/R := by
    let S := F.filter fun p => p.2 = y
    rcases S.eq_empty_or_nonempty with he | ⟨q,hq⟩
    · change (S.card : K) ≤ _
      rw [he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
    obtain ⟨hq₃,hq₄⟩ := mem_filter.mp hq₁
    refine (Nat.cast_le.mpr (show S.card ≤ (univ.filter fun x => f a x = f a q.1).card
      from ?_)).trans ?_
    · refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
        have h := (mem_filter.mp hp₁).2.trans hq₄.symm
        rw [hp₂,hq₂] at h
        exact mem_filter.mpr ⟨mem_univ _,sub_right_inj.mp h⟩
      intro p hp r hr he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
    · exact le_of_not_gt fun h => (mem_filter.mp hq₃).2 (mem_biUnion.mpr
        ⟨a,ha,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩⟩)
  change (F.card : K) ≤ _
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _),
    Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun y _ => hrow y).trans_eq ?_
  rw [card_univ,nsmul_eq_mul,sq,mul_div_assoc]

end Finset

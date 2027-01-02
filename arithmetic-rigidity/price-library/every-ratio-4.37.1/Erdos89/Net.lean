module

public import Erdos89.PoorPairs

@[expose] public section

/-!
# A finite net at a prescribed population

Each point gets its own radius. A greedy packing, starting with the
smallest radius, controls the complexity even for extremely uneven
spacing of the points.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}


def ball (P : Finset ℂ) (z : ℂ → ℂ) (x : ℂ) (r : ℝ) :=
  P.filter fun y => dist (z x) (z y) ≤ r

theorem quantile {α : Type*} (A : Finset α) (f : α → ℝ)
    {u : ℝ} (hp : 0 < u) (ha : u ≤ A.card) :
    ∃ x ∈ A, u ≤ ((A.filter fun y => f y ≤ f x).card:ℝ) ∧
      ((A.filter fun y => f y < f x).card:ℝ) < u := by
  have hn := card_pos.mp (Nat.cast_pos.mp (hp.trans_le ha))
  let B := A.filter fun x => u ≤ ((A.filter fun y => f y ≤ f x).card:ℝ)
  have hb : B.Nonempty := by
    obtain ⟨x,hx,hm⟩ := exists_max_image A f hn
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    rwa [filter_true_of_mem hm]
  obtain ⟨x,hx,hm⟩ := exists_min_image B f hb
  obtain ⟨hx',hu⟩ := mem_filter.mp hx
  refine ⟨x,hx',hu,?_⟩
  by_contra! hs
  obtain ⟨y,hy,ht⟩ := exists_max_image _ f (card_pos.mp (Nat.cast_pos.mp (hp.trans_le hs)))
  obtain ⟨hy',hxy⟩ := mem_filter.mp hy
  refine hxy.not_ge (hm _ (mem_filter.mpr ⟨hy',hs.trans (Nat.cast_le.mpr (card_le_card ?_))⟩))
  exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,ht a ha⟩

structure Radii (P : Finset ℂ) (z : ℂ → ℂ) (ρ : ℝ) (r : ℂ → ℝ) : Prop where
  pos : ∀ x ∈ P, 0 ≤ r x
  large : ∀ x ∈ P, ρ * P.card ≤ ((ball P z x (r x)).card:ℝ)
  small : ∀ x ∈ P, ((P.filter fun y => dist (z x) (z y) < r x).card:ℝ) ≤ ρ * P.card

theorem get_radii (z : ℂ → ℂ) (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ r, Radii P z ρ r := by
  have h (x) := quantile P (fun y => dist (z x) (z y)) (show 0 < ρ * P.card by positivity)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hr')
  choose f hf using h
  exact ⟨fun x => dist (z x) (z (f x)),fun _ _ => dist_nonneg,
    fun x _ => (hf x).2.1,fun x _ => (hf x).2.2.le⟩

variable {r : ℂ → ℝ}

theorem Radii.pack (h : Radii P z ρ r) (S : Finset ℂ) (hs : S ⊆ P)
    (R : Finset ℂ) (hb : ∀ x ∈ S, ball P z x (r x) ⊆ R) :
    ∃ A ⊆ S, (A.card:ℝ) * (ρ * P.card) ≤ R.card ∧
      ∀ y ∈ S, ∃ x ∈ A, dist (z x) (z y) ≤ 2 * r y := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with h₀|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [h₀]⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image S r hn
    let D := ball P z x (r x)
    let T := S.filter fun y => 2 * r y < dist (z x) (z y)
    have ht : T ⊆ S := filter_subset _ _
    have hx' : x ∉ T := by
      intro he
      have hh := (mem_filter.mp he).2
      rw [dist_self] at hh
      linarith [h.pos x (hs hx)]
    have ht' : T ⊂ S := ⟨ht,fun he => hx' (he hx)⟩
    have hs' : ∀ y ∈ T, ball P z y (r y) ⊆ R \ D := by
      intro y hy t ht'
      refine mem_sdiff.mpr ⟨hb y (ht hy) ht',?_⟩
      intro he
      have hh := (mem_filter.mp hy).2
      linarith [dist_triangle_right (z x) (z y) (z t),(mem_filter.mp he).2,
        (mem_filter.mp ht').2,hm y (ht hy)]
    obtain ⟨A,ha,hc,hh⟩ := ih T ht' (ht.trans hs) _ hs'
    refine ⟨insert x A,insert_subset hx (ha.trans ht),?_,?_⟩
    · rw [card_insert_of_notMem (fun hx => hx' (ha hx)),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply (add_le_add hc (h.large _ (hs hx))).trans_eq
      rw [← Nat.cast_add,card_sdiff_add_card_eq_card (hb x hx)]
    intro y hy
    by_cases he : y ∈ T
    · obtain ⟨a,ha,hb⟩ := hh y he
      exact ⟨a,mem_insert_of_mem ha,hb⟩
    exact ⟨x,mem_insert_self _ _,le_of_not_gt (fun hu => he (mem_filter.mpr ⟨hy,hu⟩))⟩

theorem Radii.net (h : Radii P z ρ r) (hp : 0 < P.card) :
    ∃ A ⊆ P, (A.card:ℝ)*ρ ≤ 1 ∧ ∀ y ∈ P, ∃ x ∈ A, dist (z x) (z y) ≤ 2*r y := by
  obtain ⟨A,ha,hc,hh⟩ := h.pack P Subset.rfl P (fun x _ => filter_subset _ _)
  refine ⟨A,ha,?_,hh⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  rw [mul_assoc,one_mul]
  exact hc

end Erdos89.Scale

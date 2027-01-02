module

public import Erdos89.Lift

@[expose] public section

/-!
# A complex rich-line estimate for a graph

If no line contains more than m of n points of a graph in ℂ², the
number of ordered pairs on lines containing at least 8t points is at
most 192 n²/t + tmn. Only the first coordinate needs to be injective.

We use the radial normalization and the Welch bound away from an
exceptional curve. At each point at most t lines through the point can
contain more than 2t points of that curve.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Beck

def sectionOf (P : Finset ℂ) (f : ℂ → ℂ) (g : Motion) :=
  P.filter fun x => g.act x = f x

variable {P G : Finset ℂ} {f : ℂ → ℂ} {g : Motion} {x : ℂ} {t m : ℕ}

@[simp] theorem mem_section {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ g.act x = f x := mem_filter

theorem many_good (A : Space t →ₗ[ℂ] Space t)
    (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
    (hsize : 8*t ≤ (sectionOf P f g).card)
    (hb : (sectionOf (P \ G) f g).card ≤ 2*t) :
    ((sectionOf P f g).card:ℝ)^2 ≤ 16*t * ∑ a ∈ (sectionOf G f g).offDiag,
      correlation (fun x => direction (A (lift t x (f x)))) a := by
  have hh : sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_section.mp hx
    by_cases hg : x ∈ G
    · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
    exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
  have hc := (card_le_card hh).trans (card_union_le ..)
  have hs : ((sectionOf P f g).card:ℝ) ≤ 2*(sectionOf G f g).card := by
    exact_mod_cast (show (sectionOf P f g).card ≤ 2*(sectionOf G f g).card by omega)
  obtain ⟨W,hw,hmem⟩ := line_space A g
  let u (x : ℂ) := direction (A (lift t x (f x)))
  have he (x) (hx : x ∈ sectionOf G f g) : u x ∈ W := by
    unfold u
    rw [← (mem_section.mp hx).2]
    exact hmem x
  have hp := welch_pairs (sectionOf G f g) u (fun x hx => h _ (mem_section.mp hx).1)
    W he hw (by omega)
  push_cast at hp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
  unfold u at hp
  linarith only [hp]

theorem line_sums (U : Finset Motion) (G : Finset ℂ) (f : ℂ → ℂ)
    (w : Segment → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ g ∈ U, ∑ a ∈ (sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a := by
  have hd : (U : Set Motion).PairwiseDisjoint (fun g => (sectionOf G f g).offDiag) := by
    intro g _ h _ hne
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨hx,hy,hne'⟩ := mem_offDiag.mp ha
    obtain ⟨hx',hy',-⟩ := mem_offDiag.mp ha'
    exact hne (Motion.eq_of_agree hne'
      ((mem_section.mp hx).2.trans (mem_section.mp hx').2.symm)
      ((mem_section.mp hy).2.trans (mem_section.mp hy').2.symm))
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a)
  apply biUnion_subset.mpr
  intro g _ a ha
  obtain ⟨hx,hy,-⟩ := mem_offDiag.mp ha
  exact mem_product.mpr ⟨(mem_section.mp hx).1,(mem_section.mp hy).1⟩

theorem bad_sums (U : Finset Motion) (ht : 0 < t)
    (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0) (hz : ∀ x ∈ P \ G, a (lift t x (f x)) = 0)
    (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t) := by
  have hzero (g) (hg : g ∈ U) (z) : a (lift t z (g.act z)) = 0 := by
    apply identically_zero a g (hu g hg) ht _ z
    intro y hy
    obtain ⟨hy,he⟩ := mem_section.mp hy
    rw [he]
    exact hz y hy
  have hn : ∑ g ∈ U, (sectionOf P f g).card ≤ P.card*t := by
    unfold sectionOf
    simp_rw [card_filter]
    rw [sum_comm]
    apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
    intro x _
    rw [← card_filter]
    exact few_lines_through a ha _ (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hzero _ (mem_filter.mp h).1)
  apply le_trans _ (Nat.mul_le_mul_left m hn)
  rw [mul_sum]
  exact sum_le_sum fun g hg => by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)

theorem rich_lines (hp : P.Nonempty) (ht : 0 < t) (U : Finset Motion)
    (hu : ∀ g ∈ U, 8*t ≤ (sectionOf P f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, ((sectionOf P f g).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  obtain ⟨A,G,hG,hbad,h₁,h₂⟩ := radial P (fun x => lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g : Motion) := (sectionOf (P \ G) f g).card ≤ 2*t
  let I := U.filter d
  let J := U.filter (fun g => ¬d g)
  let u (x) := direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2 ≤ 192 * P.card^2 / t := by
    have hw := correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle : (G.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a ∈ (sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h => many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _ ≤ 16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _ => sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ 12*P.card/(t:ℝ)^2)) (by positivity : 0 ≤ 16*(t:ℝ))).trans_eq
        field_simp
        ring
  obtain ⟨a,ha,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
  have hj : ∑ g ∈ J, ((sectionOf P f g).card:ℝ)^2 ≤ m * ((P.card:ℝ)*t) := by
    have hj' : ∑ g ∈ J, (sectionOf P f g).card^2 ≤ m * (P.card*t) :=
      bad_sums (G:=G) J ht a ha (fun x hx => hker (Submodule.subset_span ⟨x,hx,rfl⟩))
        (fun g h => lt_of_not_ge (mem_filter.mp h).2) (fun g h => hm g (mem_filter.mp h).1)
    exact_mod_cast hj'
  rw [← sum_filter_add_sum_filter_not U d]
  exact add_le_add hi hj

def join (f : ℂ → ℂ) (p : Segment) := Motion.ofPair (p,(f p.1,f p.2))

theorem join_hits {p : Segment} (h : p ∈ P.offDiag) (f : ℂ → ℂ) :
    p ∈ (sectionOf P f (join f p)).offDiag := by
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
  exact mem_offDiag.mpr ⟨mem_section.mpr ⟨hx,Motion.first (p,(f p.1,f p.2))⟩,
    mem_section.mpr ⟨hy,Motion.second (z:=(p,(f p.1,f p.2))) (vec_ne_zero h)⟩,hxy⟩

theorem rich_pairs (hp : P.Nonempty) (ht : 0 < t)
    (hm : ∀ g, (sectionOf P f g).card ≤ m) :
    (((P.offDiag.filter fun p => 8*t ≤ (sectionOf P f (join f p)).card).card):ℝ) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  let S := P.offDiag.filter fun p => 8*t ≤ (sectionOf P f (join f p)).card
  let U := S.image (join f)
  have hu (g) (hg : g ∈ U) : 8*t ≤ (sectionOf P f g).card := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hp).2
  apply le_trans _ (rich_lines hp ht U hu (fun g _ => hm g))
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=U) (f:=join f)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
  apply sum_le_sum
  intro g _
  have he : S.filter (fun p => join f p = g) ⊆ (sectionOf P f g).offDiag := by
    intro p h
    obtain ⟨hp,rfl⟩ := mem_filter.mp h
    exact join_hits (mem_filter.mp hp).1 f
  have hc := card_le_card he
  rw [offDiag_card] at hc
  exact_mod_cast hc.trans (show _ ≤ (sectionOf P f g).card^2 by rw [sq]; omega)

end Erdos89.Beck

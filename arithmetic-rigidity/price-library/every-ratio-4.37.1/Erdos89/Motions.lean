module

public import Erdos89.Comparisons

@[expose] public section

/-!
# Comparisons as direct motions

These identities apply to arbitrary finite selections of comparisons. In
particular, selecting by a congruence condition on the source segment is
allowed. No distributional assumptions are made here.
-/

noncomputable section

open Finset
open scoped Classical ComplexConjugate

namespace Erdos89

abbrev Segment := ℂ × ℂ
abbrev Comparison := Segment × Segment

/-- The displacement of an ordered segment. -/
def vec (p : Segment) : ℂ := p.2 - p.1

@[simp] theorem norm_vec (p : Segment) : ‖vec p‖ = lengthOf p :=
  (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)

theorem vec_ne_zero {P : Finset ℂ} {p : Segment} (hp : p ∈ P.offDiag) : vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm

/-- Affine motions. The condition of being an isometry is imposed separately. -/
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq

namespace Motion

def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v

def domain (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun z => g.act z ∈ P

def k (P : Finset ℂ) (g : Motion) : ℕ := (domain P g).card

theorem mem_domain {P : Finset ℂ} {g : Motion} {z : ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P := mem_filter

theorem k_le (P : Finset ℂ) (g : Motion) : k P g ≤ P.card :=
  card_le_card (filter_subset ..)

theorem isometry {g : Motion} (hu : ‖g.u‖ = 1) : Isometry g.act := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (g.u*x + g.v) (g.u*y + g.v) = dist x y
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]

theorem eq_of_agree {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g.act x = h.act x) (hy : g.act y = h.act y) : g = h := by
  have du : g.u = h.u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv : g.v = h.v := by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩

/-- The unique complex affine map carrying the first nondegenerate segment to
the second. The function is total, but uniqueness is only used off-diagonal. -/
def ofPair (z : Comparison) : Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩

theorem first (z : Comparison) : (ofPair z).act z.1.1 = z.2.1 := by
  unfold act ofPair
  simp

theorem second {z : Comparison} (h : vec z.1 ≠ 0) : (ofPair z).act z.1.2 = z.2.2 := by
  have he := div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he

theorem unit {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1 := by
  obtain ⟨h₁,h₂,e⟩ := mem_comparisons.mp h
  have hp : lengthOf z.1 ≠ 0 := by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]

theorem source_matches {P : Finset ℂ} {z : Comparison}
    (h : z ∈ comparisons P.offDiag lengthOf) :
    z.1 ∈ (domain P (ofPair z)).offDiag := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
  rw [mem_offDiag,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩

theorem k_ge_two {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    2 ≤ k P (ofPair z) := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (source_matches h)
  exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩

theorem swap_target {z : Comparison} :
    (ofPair (z.1,z.2.swap)).u = -(ofPair z).u := by
  change (z.2.1-z.2.2) / vec z.1 = -((z.2.2-z.2.1) / vec z.1)
  rw [← neg_div,neg_sub]

/-- On every fiber of the motion map the first segment recovers the comparison. -/
theorem source_injective {P : Finset ℂ} {E : Finset Comparison}
    (he : E ⊆ comparisons P.offDiag lengthOf) (g : Motion) :
    Set.InjOn Prod.fst (↑(E.filter fun z => ofPair z = g) : Set Comparison) := by
  rintro z hz w hw hzw
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  have hz' := vec_ne_zero (mem_comparisons.mp (he hz)).1
  have hw' := vec_ne_zero (mem_comparisons.mp (he hw)).1
  exact Prod.ext hzw (Prod.ext (by rw [← first z, ← first w,ez,ew,hzw])
    (by rw [← second hz', ← second hw',ez,ew,hzw]))

/-- A fiber of selected comparisons is bounded by the number of selected
source segments in the motion domain. -/
theorem fiber_le {P : Finset ℂ} {E : Finset Comparison}
    (he : E ⊆ comparisons P.offDiag lengthOf) (g : Motion) (S : Finset Segment)
    (hs : ∀ z ∈ E, z.1 ∈ S) :
    (E.filter fun z => ofPair z = g).card ≤ (S ∩ (domain P g).offDiag).card := by
  apply card_le_card_of_injOn Prod.fst _ (source_injective he g)
  intro z hz
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  exact mem_inter.mpr ⟨hs z hz, e ▸ source_matches (he hz)⟩

/-- Each multiplier contributes at most n² matches, since a matched pair
determines the translation once the multiplier is fixed. -/
theorem first_moment (P : Finset ℂ) (G : Finset Motion) (u : ℂ)
    (hu : ∀ g ∈ G, g.u = u) : ∑ g ∈ G, k P g ≤ P.card ^ 2 := by
  unfold k
  rw [← card_sigma, sq, ← card_product]
  apply card_le_card_of_injOn (fun x : Σ _g : Motion, ℂ => (x.2,x.1.act x.2))
  · intro x hx
    exact mem_product.mpr (mem_domain.mp (mem_sigma.mp hx).2)
  · rintro ⟨g,x⟩ hx ⟨h,y⟩ hy e
    change (x,g.act x) = (y,h.act y) at e
    obtain ⟨rfl,ev⟩ := Prod.mk.inj e
    have eu := (hu g (mem_sigma.mp hx).1).trans (hu h (mem_sigma.mp hy).1).symm
    unfold act at ev
    rw [eu] at ev
    have egh : g = h := by
      cases g
      cases h
      exact (Motion.mk.injEq _ _ _ _).mpr ⟨eu,add_left_cancel ev⟩
    subst h
    rfl

theorem first_moment_list (P : Finset ℂ) (G : Finset Motion) (U : Finset ℂ)
    (hu : ∀ g ∈ G, g.u ∈ U) :
    ∑ g ∈ G, k P g ≤ U.card * P.card ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (g := Motion.u) (t := U) hu]
  calc
    _ ≤ ∑ _u ∈ U, P.card ^ 2 :=
      sum_le_sum fun u _ => first_moment P _ u fun _ hg => (mem_filter.mp hg).2
    _ = _ := by rw [sum_const,smul_eq_mul]

end Motion

end Erdos89

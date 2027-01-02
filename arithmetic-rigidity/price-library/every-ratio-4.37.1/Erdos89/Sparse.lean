module

public import Erdos89.Incidence

@[expose] public section

/-!
# Rich motions for sparse sets of matches

The effective size N only needs to dominate the richness threshold,
the square root of the selected match count and n divided by the
richness threshold. This gives the three terms of the sparse estimate.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

def matchesOf (E : Finset Segment) (g : Motion) := E.filter fun a => g.act a.1 = a.2

def pop (E : Finset Segment) (g : Motion) : ℝ := (matchesOf E g).card

def mass (P : Finset ℂ) (g : Motion) : ℝ := k P g

@[simp] theorem mem_matchesOf {E : Finset Segment} {g : Motion} {a : Segment} :
    a ∈ matchesOf E g ↔ a ∈ E ∧ g.act a.1 = a.2 := mem_filter

theorem pop_nonneg (E : Finset Segment) (g : Motion) : 0 ≤ pop E g := Nat.cast_nonneg _

theorem mass_nonneg (P : Finset ℂ) (g : Motion) : 0 ≤ mass P g := Nat.cast_nonneg _

theorem mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)

theorem pop_mono {E F : Finset Segment} (h : E ⊆ F) (g : Motion) :
    pop E g ≤ pop F g := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem pop_full (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = mass P g := by
  have he : matchesOf (P ×ˢ P) g = (domain P g).image (fun x => (x,g.act x)) := by
    ext a
    simp only [mem_matchesOf,mem_product,mem_image,mem_domain]
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨hx,hy⟩,rfl⟩
  unfold pop
  rw [he,card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  rfl

theorem pop_le_mass {P : Finset ℂ} {E : Finset Segment} (h : E ⊆ P ×ˢ P) (g : Motion) :
    pop E g ≤ mass P g := (pop_mono h g).trans_eq (pop_full P g)

theorem pop_first_moment (E : Finset Segment) (G : Finset Motion) (u : ℂ)
    (hu : ∀ g ∈ G, g.u = u) : ∑ g ∈ G, pop E g ≤ (E.card:ℝ) := by
  unfold pop
  rw [← Nat.cast_sum, ← card_sigma]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun a : Σ _g : Motion, Segment => a.2)
  · exact fun a h => (mem_matchesOf.mp (mem_sigma.mp h).2).1
  · rintro ⟨g,a⟩ hg ⟨h,b⟩ hh he
    change a = b at he
    subst b
    obtain ⟨hg,ha⟩ := mem_sigma.mp hg
    obtain ⟨hh,hb⟩ := mem_sigma.mp hh
    have he := (mem_matchesOf.mp ha).2.trans (mem_matchesOf.mp hb).2.symm
    have hue : g.u = h.u := (hu g hg).trans (hu h hh).symm
    unfold act at he
    rw [hue] at he
    have : g = h := by
      cases g
      cases h
      exact (Motion.mk.injEq _ _ _ _).mpr ⟨hue,add_left_cancel he⟩
    subst h
    rfl

def lines (E : Finset Segment) := E.image fun a => (coords a.1,coords a.2)

@[simp] theorem card_lines (E : Finset Segment) : (lines E).card = E.card :=
  card_image_of_injective _ fun _ _ e => Prod.ext
    (coords.injective (congrArg Prod.fst e)) (coords.injective (congrArg Prod.snd e))

theorem lines_rich {g : Motion} (hu : ‖g.u‖ = 1) (hne : g.u ≠ 1) (E : Finset Segment) :
    (matchesOf E g).card ≤ ((lines E).filter fun a =>
      (OMA.esLine a.1 a.2).Contains g.motionPoint).card := by
  rw [← card_lines]
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,he⟩ := mem_matchesOf.mp hx
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  exact he ▸ motionPoint_incident hu hne x.1

def SparseCount (C : ℝ) : Prop :=
  ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G : Finset Motion) (t N : ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card

theorem sparse_count : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C := by
  obtain ⟨c,hc,h⟩ := OMA.sparse_points
  refine ⟨2*c+1,by linarith,?_⟩
  intro P E hp G t N ht htn hpt he hu hg
  have ht' : 0 < t := by linarith
  have hn := ht'.trans_le htn
  let H := G.filter fun g => g.u ≠ 1
  let T := G.filter fun g => g.u = 1
  have hh (g) (h : g ∈ H) := And.intro (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
  have hf : lines E ⊆ P.image coords ×ˢ P.image coords := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp (hp hx)).1,
      mem_image_of_mem _ (mem_product.mp (hp hx)).2⟩
  have h₁ : (P.image coords).card ≤ ⌈N⌉₊ * ⌈t⌉₊ := by
    rw [card_image_of_injective _ coords.injective]
    exact_mod_cast hpt.trans (mul_le_mul (Nat.le_ceil N) (Nat.le_ceil t) ht'.le (Nat.cast_nonneg _))
  have h₂ : (lines E).card ≤ ⌈N⌉₊ ^ 2 := by
    rw [card_lines]
    exact_mod_cast he.trans (pow_le_pow_left₀ hn.le (Nat.le_ceil _) _)
  have hr := h _ _ hf ⌈t⌉₊ ⌈N⌉₊ (by exact_mod_cast ht.trans (Nat.le_ceil t))
    (Nat.ceil_mono htn) h₁ h₂ (H.image motionPoint) (by
      intro p hp
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hp
      exact (Nat.ceil_le.mpr (hg _ (mem_filter.mp hg').1)).trans
        (lines_rich (hh _ hg').1 (hh _ hg').2 E))
  rw [card_image_iff.mpr (motionPoint_inj hh),card_lines] at hr
  have hr' : (H.card:ℝ)*t^2 ≤ c*(2*N)*E.card := by
    have hn' : (⌈N⌉₊:ℝ) ≤ 2*N := by linarith [Nat.ceil_lt_add_one hn.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le (Nat.le_ceil _) _)
      (Nat.cast_nonneg _)).trans (hr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn' hc.le) (Nat.cast_nonneg _)))
  have hT : (T.card:ℝ)*t^2 ≤ (E.card:ℝ)*N := by
    have ha := (sum_le_sum (s:=T) (fun g h => hg g (mem_filter.mp h).1)).trans
      (pop_first_moment E T 1 (fun _ h => (mem_filter.mp h).2))
    rw [sum_const,nsmul_eq_mul] at ha
    rw [sq,← mul_assoc]
    exact mul_le_mul ha htn ht'.le (Nat.cast_nonneg _)
  have htcard : T.card + H.card = G.card := card_filter_add_card_filter_not ..
  rw [← htcard,Nat.cast_add]
  linarith only [hT,hr']

end Erdos89.Motion

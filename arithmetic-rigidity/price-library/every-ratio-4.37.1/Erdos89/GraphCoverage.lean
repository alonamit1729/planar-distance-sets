module

public import Erdos89.ExceptionalCount

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

variable {S₁ S₂ : Finset Segment}

def hits (D E : Finset Segment) : ℝ := (D ∩ E).card

def Upper (P : Finset ℂ) (D : Finset Segment) (ω C ε : ℝ) :=
  ∀ A ⊆ P, ∀ B ⊆ P,
    hits D (A ×ˢ B) ≤ ω * (C*A.card*B.card + ε*P.card*(A.card+B.card))

def Lower (P : Finset ℂ) (D : Finset Segment) (ω c ε : ℝ) :=
  ∀ A ⊆ P, ∀ B ⊆ P,
    ω * (c*A.card*B.card) ≤ hits D (A ×ˢ B) + ω*(ε*P.card*(A.card+B.card))

theorem hits_nonneg (D E : Finset Segment) : 0 ≤ hits D E := Nat.cast_nonneg _

theorem hits_le (D E : Finset Segment) : hits D E ≤ E.card :=
  Nat.cast_le.mpr (card_le_card (inter_subset_right ..))

theorem hits_mono (D : Finset Segment) (h : S₁ ⊆ S₂) : hits D S₁ ≤ hits D S₂ :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) h))

theorem hits_full (h : D ⊆ E) : hits D E = D.card := by rw [hits,inter_eq_left.mpr h]

def block (A : Finset ℂ) (f : ℂ → α) (i : α) := A.filter fun x => f x = i

def target (B : Finset ℂ) (R₀ : α → ℂ → Prop) (i : α) := B.filter (R₀ i)

def graph (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :=
  (A ×ˢ B).filter fun s => R₀ (f s.1) s.2

theorem graph_mem : s ∈ graph A B f R₀ ↔ (s.1 ∈ A ∧ s.2 ∈ B) ∧ R₀ (f s.1) s.2 :=
  mem_filter.trans (and_congr_left' mem_product)

theorem block_sub (A : Finset ℂ) (f : ℂ → α) (i : α) : block A f i ⊆ A := filter_subset .. 
theorem target_sub (B : Finset ℂ) (R₀ : α → ℂ → Prop) (i : α) : target B R₀ i ⊆ B := filter_subset .. 

theorem graph_filter (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) (i : α) :
    (graph A B f R₀).filter (fun s => f s.1 = i) = block A f i ×ˢ target B R₀ i := by
  ext s
  simp only [mem_filter, graph_mem,mem_product,block,target]
  grind

theorem sum_blocks (h : ∀ x ∈ A, f x ∈ I₀) :
    ∑ i ∈ I₀, ((block A f i).card:ℝ) = A.card := by
  unfold block
  exact_mod_cast (card_eq_sum_card_fiberwise (f := f) (t := I₀)
    (show Set.MapsTo f ↑A ↑I₀ from fun _ hx => h _ hx)).symm

theorem graph_size (h : ∀ x ∈ A, f x ∈ I₀) (B : Finset ℂ) (R₀ : α → ℂ → Prop) :
    ((graph A B f R₀).card:ℝ) =
      ∑ i ∈ I₀, ((block A f i).card:ℝ)*(target B R₀ i).card := by
  have he : Set.MapsTo (fun s : Segment => f s.1) ↑(graph A B f R₀) ↑I₀ :=
    fun _ hs => h _ (graph_mem.mp hs).1.1
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [graph_filter,card_product,Nat.cast_mul]

theorem graph_hits (h : ∀ x ∈ A, f x ∈ I₀) (D : Finset Segment) (B : Finset ℂ)
    (R₀ : α → ℂ → Prop) :
    hits D (graph A B f R₀) =
      ∑ i ∈ I₀, hits D (block A f i ×ˢ target B R₀ i) := by
  have he : Set.MapsTo (fun s : Segment => f s.1) ↑(D ∩ graph A B f R₀) ↑I₀ :=
    fun _ hs => h _ (graph_mem.mp (mem_inter.mp hs).2).1.1
  rw [hits,card_eq_sum_card_fiberwise he,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hits,← graph_filter]
  congr 2
  ext s; simp; tauto


end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

def rows (B : Finset ℂ) (I₀ : Finset α) (R₀ : α → ℂ → Prop) :=
  ∑ i ∈ I₀, ((target B R₀ i).card:ℝ)

theorem rows_le (h : ∀ y ∈ B, ((I₀.filter (fun i => R₀ i y)).card:ℝ) ≤ X) :
    rows B I₀ R₀ ≤ X*B.card := by
  have he : rows B I₀ R₀ = ∑ y ∈ B, ((I₀.filter (fun i => R₀ i y)).card:ℝ) := by
    simp only [rows,target,← sum_boole]
    rw [sum_comm]
  rw [he]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem rows_trivial (B : Finset ℂ) (I₀ : Finset α) (R₀ : α → ℂ → Prop) :
    rows B I₀ R₀ ≤ I₀.card*(B.card:ℝ) :=
  rows_le fun _ _ => Nat.cast_le.mpr (card_filter_le ..)

theorem Upper.graph_le (hu : Upper P D ω C ε)
    (ha : A ⊆ P) (hb : B ⊆ P) (h : ∀ x ∈ A, f x ∈ I₀) (R₀ : α → ℂ → Prop) :
    hits D (graph A B f R₀) ≤ ω * (C*(graph A B f R₀).card +
      ε*P.card*(A.card+rows B I₀ R₀)) := by
  rw [graph_hits h]
  refine (sum_le_sum (fun i _ => hu _ ((block_sub A f i).trans ha)
    _ ((target_sub B R₀ i).trans hb))).trans ?_
  simp only [← mul_sum, sum_add_distrib,mul_assoc C]
  rw [sum_blocks h, graph_size h]
  exact le_rfl

theorem Lower.graph_le (hu : Lower P D ω C ε)
    (ha : A ⊆ P) (hb : B ⊆ P) (h : ∀ x ∈ A, f x ∈ I₀) (R₀ : α → ℂ → Prop) :
    ω * (C*(graph A B f R₀).card) ≤ hits D (graph A B f R₀) +
      ω*(ε*P.card*(A.card+rows B I₀ R₀)) := by
  have he := sum_le_sum (s := I₀) (fun i _ => hu _ ((block_sub A f i).trans ha)
    _ ((target_sub B R₀ i).trans hb))
  simp only [← mul_sum, sum_add_distrib,mul_assoc C] at he
  rw [sum_blocks h] at he
  rw [graph_size h, graph_hits h]
  exact he


end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

variable {i₀ : α}

def light (P : Finset ℂ) (f : ℂ → α) (δ : ℝ) :=
  P.filter fun x => ((block P f (f x)).card:ℝ) ≤ δ*P.card

theorem light_sub (P : Finset ℂ) (f : ℂ → α) (δ : ℝ) : light P f δ ⊆ P := filter_subset ..

theorem light_size (hδ : 0 ≤ δ) (P : Finset ℂ) (f : ℂ → α) (i : α) :
    ((block (light P f δ) f i).card:ℝ) ≤ δ*P.card := by
  rcases (block (light P f δ) f i).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (light_sub ..)))).trans
    (mem_filter.mp hx').2

theorem light_area (hδ : 0 ≤ δ) (P : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph (light P f δ) P f R₀).card:ℝ) ≤ δ*P.card*rows P (P.image f) R₀ := by
  rw [graph_size (I₀ := P.image f) (fun x h => mem_image_of_mem _ (light_sub _ _ _ h)),rows,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (light_size hδ ..) (Nat.cast_nonneg _)

theorem heavy_block (hi : i₀ ∈ (P \ light P f δ).image f) :
    δ*P.card ≤ ((block (P \ light P f δ) f i₀).card:ℝ) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hh : ¬ ((block P f (f x)).card:ℝ) ≤ δ*P.card := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
  refine (le_of_not_ge hh).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,?_⟩,he⟩
  intro h
  exact hh (by simpa [he] using (mem_filter.mp h).2)

theorem heavy_rows (hδ : 0 ≤ δ) (P : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    δ * (((P \ light P f δ).card:ℝ) + rows P ((P \ light P f δ).image f) R₀) ≤
      (δ+1)*P.card := by
  let A := P \ light P f δ
  have he : (((A.image f).card:ℝ)) * (δ*P.card) ≤ A.card := by
    have hf := sum_blocks (A := A) (f := f) (I₀ := A.image f)
      (fun x hx => mem_image_of_mem _ hx)
    have hg := sum_le_sum (s := A.image f) (fun i hi => heavy_block hi)
    rwa [sum_const, nsmul_eq_mul,hf] at hg
  have ha : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hr := mul_le_mul_of_nonneg_left (rows_trivial P (A.image f) R₀) hδ
  change δ * ((A.card:ℝ)+_) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left ha hδ]


end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

def complement (R₀ : α → ℂ → Prop) (i : α) (y : ℂ) := ¬R₀ i y

theorem graph_sub (ha : A ⊆ P) (hb : B ⊆ Q) :
    graph A B f R₀ ⊆ graph P Q f R₀ := by
  intro s hs
  obtain ⟨⟨hx,hy⟩,he⟩ := graph_mem.mp hs
  exact graph_mem.mpr ⟨⟨ha hx,hb hy⟩,he⟩

theorem graph_neg (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    graph A B f (complement R₀) = (A ×ˢ B) \ graph A B f R₀ := by
  ext s
  simp only [Finset.mem_sdiff,mem_product,graph_mem,complement]; tauto

theorem graph_add (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph A B f R₀).card:ℝ) + (graph A B f (complement R₀)).card = A.card*(B.card:ℝ) := by
  have hh : graph A B f R₀ ⊆ A ×ˢ B := filter_subset ..
  rw [graph_neg, ← Nat.cast_add, Nat.add_comm,card_sdiff_add_card_eq_card hh,card_product,Nat.cast_mul]

theorem hits_split (D : Finset Segment) (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    hits D (A ×ˢ B) = hits D (graph A B f R₀) + hits D (graph A B f (complement R₀)) := by
  have hh : D ∩ graph A B f R₀ ⊆ D ∩ (A ×ˢ B) :=
    inter_subset_inter (Subset.refl _) (filter_subset ..)
  have he : D ∩ graph A B f (complement R₀) = (D ∩ (A ×ˢ B)) \ (D ∩ graph A B f R₀) := by
    ext s; rw [graph_neg]; simp only [Finset.mem_sdiff,mem_inter]; tauto
  unfold hits
  rw [he, ← Nat.cast_add, Nat.add_comm,card_sdiff_add_card_eq_card hh]

theorem graph_split (ha : A ⊆ P) (B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph P B f R₀).card:ℝ) = (graph A B f R₀).card + ((graph (P \ A) B f R₀).card:ℝ) := by
  have he : graph (P \ A) B f R₀ = graph P B f R₀ \ graph A B f R₀ := by
    ext s; simp only [graph_mem,Finset.mem_sdiff]; tauto
  rw [he,← Nat.cast_add,Nat.add_comm, card_sdiff_add_card_eq_card
    (graph_sub ha (Subset.refl _))]

theorem graph_card_le (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph A B f R₀).card:ℝ) ≤ A.card*(B.card:ℝ) := by
  rw [← Nat.cast_mul,← card_product]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))


end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

theorem Upper.subgraph (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε)
    (ha : A ⊆ P) (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    hits D (graph A P f R₀) ≤ ω * (C*(graph A P f R₀).card + ε*(1+X)*(P.card:ℝ)^2) := by
  refine (hu.graph_le ha (Subset.refl P) (fun x hx => mem_image_of_mem f (ha hx)) R₀).trans ?_
  have he := add_le_add (Nat.cast_le.mpr (card_le_card ha) : (A.card:ℝ) ≤ P.card) hr
  apply mul_le_mul_of_nonneg_left _ hω
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))

theorem Upper.light (hu : Upper P D ω C (δ*δ)) (hω : 0 ≤ ω)
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hx : 0 ≤ X)
    (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    hits D (graph (light P f δ) P f R₀) ≤ ω*(δ*(C*X+(1+X))*(P.card:ℝ)^2) := by
  have he := (light_area hδ P f R₀).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  refine (hu.subgraph hω (by positivity) (light_sub ..) hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ hω
  refine (add_le_add (mul_le_mul_of_nonneg_left he hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hδ hd) (by positivity : 0 ≤ 1+X))
        (sq_nonneg (P.card:ℝ)))).trans ?_
  exact le_of_eq (by ring)

theorem light_loss (hu : Upper P D ω C (δ*δ)) (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    ω*(c₀*(graph (light P f δ) P f (complement R₀)).card) ≤
      hits D (graph P P f (complement R₀)) + ω*(δ*(C*X+(1+X)+2)*(P.card:ℝ)^2) := by
  have ha := light_sub P f δ
  have hp := hl _ ha P (Subset.refl _)
  rw [hits_split _ _ _ f R₀] at hp
  have h1 := hu.light hω hc hδ hd hx hr
  have h2 := hits_mono D (graph_sub (f := f) (R₀ := complement R₀) ha (Subset.refl P))
  have h3 : ω * (δ*δ*P.card*((light P f δ).card+(P.card:ℝ))) ≤
      ω*(δ*P.card*((P.card:ℝ)+P.card)) := by
    have hδ' := mul_le_of_le_one_right hδ hd
    have ha' : ((light P f δ).card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card ha)
    gcongr
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (graph_card_le (light P f δ) P f (complement R₀)) hc₀) hω
  linarith only [hp,h1,h2,h3,h4]


end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

theorem Lower.heavy (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ω*(c₀*(graph (P \ light P f δ) P f R₀).card) ≤
      hits D (graph P P f R₀) + ω*(δ*2*(P.card:ℝ)^2) := by
  let A := P \ light P f δ
  have ha : A ⊆ P := sdiff_subset
  have he := hl.graph_le ha (Subset.refl _) (I₀ := A.image f)
    (fun x hx => mem_image_of_mem _ hx) R₀
  refine he.trans (add_le_add (hits_mono _ (graph_sub ha (Subset.refl _))) ?_)
  apply mul_le_mul_of_nonneg_left _ hω
  have hh : (δ+1)*(P.card:ℝ) ≤ 2*P.card := by gcongr; linarith
  have h := mul_le_mul_of_nonneg_left ((heavy_rows hδ P f R₀).trans hh)
    (by positivity : 0 ≤ δ*P.card)
  unfold A
  linarith only [h]

theorem graph_coverage (hu : Upper P D ω C (δ*δ)) (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    ω*(c₀*(graph P P f (complement R₀)).card) ≤
      2*hits D (graph P P f (complement R₀)) + ω*(δ*(C*X+X+5)*(P.card:ℝ)^2) := by
  have h1 := light_loss hu hl hω hc hc₀ hδ hd hx hr
  have h2 := hl.heavy hω hδ hd f (complement R₀)
  rw [graph_split (light_sub P f δ)]
  linarith only [h1,h2]

theorem Upper.fine (hu : Upper P D ω C ε)
    (hω : 0 ≤ ω) (hε : 0 ≤ ε) (ha : A ⊆ P) (R₀ : α → ℂ → Prop)
    (hf : ((P.image f).card:ℝ) ≤ X) :
    hits D (graph A A f R₀) ≤ ω * (C*(graph A A f R₀).card +
      ε*(1+X)*P.card*A.card) := by
  refine (hu.graph_le ha ha (fun x hx => mem_image_of_mem f (ha hx)) R₀).trans ?_
  apply mul_le_mul_of_nonneg_left _ hω
  apply add_le_add le_rfl
  have he := (rows_trivial A (P.image f) R₀).trans
    (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)).trans ?_
  exact le_of_eq (by ring)


end Passing
end Erdos89.Rotation

end

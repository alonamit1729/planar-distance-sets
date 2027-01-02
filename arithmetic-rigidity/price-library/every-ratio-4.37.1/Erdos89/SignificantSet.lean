module

public import Erdos89.GraphCoverage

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

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

def connect (i : ℂ × (ι → F.K)) (y : ℂ) := q.accepts (q.label y-i)
def links := graph P P q.label q.connect
def holes := graph P P q.label (complement q.connect)
def missing (A : Finset ℂ) := graph A A q.label (complement q.connect)

theorem mem_links : s ∈ q.links ↔ (s.1 ∈ P ∧ s.2 ∈ P) ∧ q.paired s.2 s.1 := graph_mem

theorem mem_missing : s ∈ q.missing A ↔ (s.1 ∈ A ∧ s.2 ∈ A) ∧ ¬q.paired s.2 s.1 := graph_mem

theorem mem_holes : s ∈ q.holes ↔ (s.1 ∈ P ∧ s.2 ∈ P) ∧ ¬q.paired s.2 s.1 := graph_mem

theorem links_add : (q.links.card:ℝ)+q.holes.card = (P.card:ℝ)^2 := by
  rw [sq]; exact graph_add .. 

theorem hits_add (h : D ⊆ P ×ˢ P) : hits D q.links + hits D q.holes = D.card :=
  (hits_split D P P q.label q.connect).symm.trans (hits_full h)

theorem accepts_unique {i j : ℂ × (ι → F.K)} (hi : q.accepts i) (hj : q.accepts j)
    (he : i.1 = j.1) : i = j := by
  rcases i with ⟨u,v⟩; rcases j with ⟨w,x⟩
  change u=w at he; subst w
  obtain ⟨_,hi,he⟩ := hi
  obtain ⟨_,hj,he'⟩ := hj
  have hh : v = x := add_left_cancel (he.trans he'.symm)
  exact Prod.ext rfl hh

theorem rows_bound : rows P (P.image q.label) q.connect ≤ exp K * P.card := by
  refine rows_le fun y _ => le_trans (Nat.cast_le.mpr ?_) q.offsets
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact q.chart.mem _ hx
  intro i hi j hj he
  have h : q.label y-i = q.label y-j := q.accepts_unique
    (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by simp [he])
  exact sub_right_inj.mp h

theorem count_links (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) :
    hits D q.links ≤ ω * (C*q.links.card+ε*(1+exp K)*(P.card:ℝ)^2) :=
  hu.subgraph hω hε (Subset.refl _) q.rows_bound

theorem count_holes (hu : Upper P D ω C (δ*δ)) (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    ω*(c₀*q.holes.card) ≤ 2*hits D q.holes + ω*(δ*(C*exp K+exp K+5)*(P.card:ℝ)^2) :=
  graph_coverage hu hl hω hc hc₀ hδ hd (exp_pos _).le q.rows_bound


end Setup

end Project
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

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

def labelPrice (K Z : ℝ) := K + K*(Z+7)

def codes (ι : Type) [Fintype ι] [DecidableEq ι] (Z : ℝ) :=
  Fintype.piFinset (fun _ : ι => interval ⌈2*exp Z⌉₊)

theorem short_code (hx : x ∈ P) :
    q.pivot.tag (q.chart.coeff x) ∈ (codes ι Z).image q.pivot.tag := by
  let y := mask ℤ (short q.chart.M Z) (q.chart.coeff x)
  have he : ints F y = mask F.K (short q.chart.M Z) (ints F (q.chart.coeff x)) := by
    ext i
    by_cases hi : i ∈ short q.chart.M Z <;> simp [y,mask,ints,hi]
  refine mem_image.mpr ⟨y,?_,by rw [Pivot.tag, he, Pivot.project_mask]; rfl⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply interval_of_abs
  by_cases hi : i ∈ short q.chart.M Z
  · simpa [y,mask,hi] using (q.chart.bound _ hx i).trans
      (mul_le_mul_of_nonneg_left (mem_short.mp hi).le (by norm_num : (0:ℝ) ≤ 2))
  simp [y,mask,hi]; positivity

theorem label_bound : ((P.image q.label).card:ℝ) ≤ exp (labelPrice K Z) := by
  have h : P.image q.label ⊆ q.chart.A ×ˢ (codes ι Z).image q.pivot.tag := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨q.chart.mem _ hx,q.short_code hx⟩
  refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
  rw [card_product,Nat.cast_mul,labelPrice,exp_add]
  apply mul_le_mul q.offsets _ (Nat.cast_nonneg _) (exp_pos _).le
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [codes,Fintype.card_piFinset, prod_const, card_univ,interval_count,Nat.cast_pow]
  push_cast
  have hz := q.Z_nonneg
  have hi : 2*(⌈2*exp Z⌉₊:ℝ)+1 ≤ exp (Z+7) := by
    rw [exp_add]
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*exp Z)
    nlinarith [one_le_exp hz,add_one_le_exp 7]
  refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
  rw [← exp_nat_mul]
  gcongr
  exact q.rank

theorem count_missing (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (ha : A ⊆ P) :
    hits D (q.missing A) ≤ ω * (C*(q.missing A).card +
      ε*(1+exp (labelPrice K Z))*P.card*A.card) :=
  hu.fine hω hε ha (complement q.connect) q.label_bound


end Setup

end Project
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

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

theorem many_links (hρ : 0 < ρ) (hl : ρ*(P.card:ℝ)^2 ≤ q.links.card) :
    q.line ∧ ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧ ∃ t, ∀ z ∈ Q, q.pivot.Good (z-t) := by
  have hn : (0:ℝ) < P.card := by exact_mod_cast q.small.nonempty.card_pos
  have he : ∀ s ∈ q.links, s.1 ∈ P := fun _ hs => (q.mem_links.mp hs).1.1
  obtain ⟨E,hE,hc,hf⟩ := Spatial.popular_fiber (f := Prod.fst) he hn le_rfl
    (mul_pos hρ hn).le (by rw [mul_assoc, ← sq]; exact hl)
  have h0 : (0:ℝ) < E.card := lt_of_lt_of_le (mul_pos hρ hn) hc
  obtain ⟨s,hs⟩ := card_pos.mp (by exact_mod_cast h0 : 0 < E.card)
  have hi : Set.InjOn Prod.snd (E : Set Segment) :=
    fun _ h _ h' h'' => Prod.ext (hf _ h _ h') h''
  refine ⟨(q.mem_links.mp (hE hs)).2.1,E.image Prod.snd,?_,?_,s.1,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (q.mem_links.mp (hE hx)).1.2
  · rwa [card_image_of_injOn hi]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,hp⟩ := q.mem_links.mp (hE hx)
  rw [hf s hs x hx]
  exact q.paired_good (mem_product.mpr hm) hp

theorem box (hρ : 0 < ρ) (hl : ρ*(P.card:ℝ)^2 ≤ q.links.card)
    (hs : Source P U F H X) (hx : 0 ≤ X)
    (ht : (Fintype.card ι:ℝ)*F.degree+1 ≤ exp (reducedPrice (Fintype.card ι) a Z))
    (hd : frameCost F (F.degree*H) ≤ T) (hT : a ≤ T)
    (hq : exp (rayPrice F (Fintype.card ι) q.k H X a Z) ≤ ρ * exp T) :
    ∃ Q ⊆ P, ρ*P.card ≤ Q.card ∧ Nonempty (BoxData Q F T) := by
  obtain ⟨hr,Q,hQ,hc,t,hw⟩ := q.many_links hρ hl
  refine ⟨Q,hQ,hc,ray_box q.chart q.pivot hr q.long hs q.small q.H_nonneg hx q.a_nonneg
    q.Z_nonneg ht hd hT ?_ hw⟩
  exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc (exp_pos _).le)


end Setup

end Project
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

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

abbrev Record := (_ : Motion) × Segment
def feature (x : Record) := (x.1.u,vec x.2)
def matched (x : Record) := (x.2.1,x.1.act x.2.1)

theorem identify (x y : Record) (he : feature x = feature y) (hm : matched x = matched y) :
    x = y := by
  rcases x with ⟨⟨u,v⟩,x,y₁⟩
  rcases y with ⟨⟨w,t⟩,z,a⟩
  simp only [feature,matched,act,vec,Prod.mk.injEq] at he hm
  obtain ⟨rfl,he⟩ := he
  obtain ⟨rfl,hm⟩ := hm
  rw [add_right_inj] at hm
  rw [sub_left_inj] at he
  subst a; subst t; rfl

theorem domain_count (hs : ∀ g ∈ Γ, ∀ s ∈ V₀ g, s.1 ∈ domain P g)
    (hh : (((Γ.sigma V₀).image feature).card:ℝ) ≤ N) :
    ∑ g ∈ Γ, ((V₀ g).card:ℝ) ≤ N*(P.card:ℝ)^2 := by
  let T := Γ.sigma V₀
  have he : T.card ≤ ((T.image feature) ×ˢ (P ×ˢ P)).card := by
    refine card_le_card_of_injOn (fun x => (feature x,matched x)) ?_ ?_
    · intro x hx
      obtain ⟨hg,hs'⟩ := mem_sigma.mp hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_product.mpr
        (mem_domain.mp (hs x.1 hg x.2 hs'))⟩
    intro x _ y _ h
    exact identify x y (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [card_product,card_product,← sq] at he
  rw [← Nat.cast_sum, ← card_sigma]
  exact (Nat.cast_le.mpr he).trans (by
    rw [Nat.cast_mul,Nat.cast_pow]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))

theorem linear_count (P : Finset ℂ) (hh : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, mass P g ≤ (U.card:ℝ)*(P.card:ℝ)^2 := by
  have he : ∑ g ∈ Γ, Motion.k P g ≤ U.card*P.card^2 := by
    rw [← sum_fiberwise_of_maps_to (g := Motion.u) hh]
    refine (sum_le_sum (g := fun _ => P.card^2) ?_).trans ?_
    · intro u _
      exact first_moment _ _ u fun g h => (mem_filter.mp h).2
    rw [sum_const,smul_eq_mul]
  unfold mass
  exact_mod_cast he

theorem mass_pos (P : Finset ℂ) (g : Motion) : 0 ≤ mass P g := Nat.cast_nonneg _

theorem domain_sub (P : Finset ℂ) (g : Motion) : domain P g ⊆ P := filter_subset ..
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

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

theorem act_first (h : c ∈ Motion.all P) : c.1.1 ∈ domain P (ofPair c) ∧
    (ofPair c).act c.1.1 = c.2.1 := by
  obtain ⟨he,hh⟩ := mem_matchesOf.mp (left_mem h)
  obtain ⟨hl,hr⟩ := mem_product.mp he
  exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩

theorem act_second (h : c ∈ Motion.all P) : c.1.2 ∈ domain P (ofPair c) ∧
    (ofPair c).act c.1.2 = c.2.2 := by
  obtain ⟨he,hh⟩ := mem_matchesOf.mp (right_mem h)
  obtain ⟨hl,hr⟩ := mem_product.mp he
  exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩

theorem mass_lower (h : c ∈ Motion.all P) : 2 ≤ mass P (ofPair c) := by
  have hn := (mem_offDiag.mp (mem_comparisons.mp h).1).2.2
  have hh : {c.1.1,c.1.2} ⊆ domain P (ofPair c) :=
    insert_subset (act_first h).1 (singleton_subset_iff.mpr (act_second h).1)
  have he := card_le_card hh
  rw [card_pair hn] at he
  unfold mass Motion.k
  exact_mod_cast he

theorem same_motion {d : Comparison} (h : c ∈ Motion.all P) (h' : d ∈ Motion.all P)
    (he : ofPair c = ofPair d) (hs : c.1 = d.1) : c = d := by
  refine Prod.ext hs (Prod.ext ?_ ?_)
  · rw [← (act_first h).2, he, hs,(act_first h').2]
  · rw [← (act_second h).2, he, hs,(act_second h').2]

theorem comparison_sum (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hh : ∀ c ∈ S, c.1 ∈ V₀ (ofPair c)) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, hits D (V₀ g) := by
  have he : Set.MapsTo ofPair ↑S ↑(S.image ofPair) :=
    fun _ h => mem_image_of_mem _ h
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro c h
    obtain ⟨hc,rfl⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨hd c hc,hh c hc⟩
  intro c hc d h' he'
  obtain ⟨hc,hec⟩ := mem_filter.mp hc
  obtain ⟨hd,hed⟩ := mem_filter.mp h'
  exact same_motion (hs hc) (hs hd) (hec.trans hed.symm) he'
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

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

open Passing
variable {ω ε C₀ c₀ ξ : ℝ}

theorem cost_raw {Γ : Finset Motion}
    (hg : ∀ g ∈ Γ, g.u ∈ U ∧ ¬Limited F g.u b) :
    ∑ g ∈ Γ, ((q.missing (domain P g)).card:ℝ) ≤ exp (204*K-b/32)*(P.card:ℝ)^3 := by
  let V₀ := fun g => q.missing (domain P g)
  have hs : ∀ g ∈ Γ, ∀ s ∈ V₀ g, s.1 ∈ domain P g :=
    fun _ _ _ h => (q.mem_missing.mp h).1.1
  have he : ∀ x ∈ (Γ.sigma V₀).image feature, q.counted x.1 x.2 := by
    intro x hx
    obtain ⟨⟨g,s⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hg',h⟩ := mem_sigma.mp hy
    obtain ⟨⟨hp,ht⟩,hn⟩ := q.mem_missing.mp h
    obtain ⟨hp,hp'⟩ := mem_domain.mp hp
    obtain ⟨ht,ht'⟩ := mem_domain.mp ht
    have ha : (g.act s.1, g.act s.2) ∈ P ×ˢ P := mem_product.mpr ⟨hp',ht'⟩
    exact q.register (s := s) (mem_product.mpr ⟨hp,ht⟩) ha (hg g hg').1 (hg g hg').2
      (by simp [feature,vec,act,mul_sub]) hn
  refine (domain_count hs (q.exceptional_count he)).trans ?_
  exact le_of_eq (by ring)

theorem middle_cost (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hh : ∀ c ∈ S, (ofPair c).u ∈ U ∧ ¬Limited F (ofPair c).u b ∧ ¬q.paired c.1.2 c.1.1) :
    (S.card:ℝ) ≤ ω * (C*exp (204*K-b/32) + ε*(1+exp (labelPrice K Z))*U.card) * (P.card:ℝ)^3 := by
  let Γ := S.image ofPair
  have hg : ∀ g ∈ Γ, g.u ∈ U ∧ ¬Limited F g.u b := by
    intro g h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact ⟨(hh _ hc).1,(hh _ hc).2.1⟩
  have h1 := q.cost_raw hg
  have h2 := linear_count P (Γ := Γ) (U := U) fun g h => (hg g h).1
  have he := comparison_sum (V₀ := fun g => q.missing (domain P g)) hs hd fun c h =>
    q.mem_missing.mpr ⟨⟨(act_first (hs h)).1,(act_second (hs h)).1⟩,(hh c h).2.2⟩
  have h3 := sum_le_sum (s := Γ) (fun g _ => q.count_missing hu hω hε (domain_sub P g))
  simp only [← mul_sum,sum_add_distrib] at h3
  refine (he.trans h3).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ ε*(1+exp (labelPrice K Z))*P.card)
  unfold mass Motion.k at h4
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hc) h4) hω).trans ?_
  exact le_of_eq (by ring)


end Setup

end Project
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

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

theorem domain_pairs (hu : Upper P D ω C ε) (hs : S ⊆ Motion.all P)
    (hd : ∀ c ∈ S, c.1 ∈ D) :
    (S.card:ℝ) ≤ ω*(C*(∑ g ∈ S.image ofPair, mass P g ^ 2) +
      2*ε*P.card*(∑ g ∈ S.image ofPair, mass P g)) := by
  have he := comparison_sum (V₀ := fun g => domain P g ×ˢ domain P g)
    hs hd (fun c h => mem_product.mpr ⟨(act_first (hs h)).1,(act_second (hs h)).1⟩)
  have hf (g : Motion) : hits D (domain P g ×ˢ domain P g) ≤
      ω*(C*mass P g ^ 2 + 2*ε*P.card*mass P g) := by
    refine (hu _ (domain_sub P g) _ (domain_sub P g)).trans ?_
    unfold mass Motion.k
    exact le_of_eq (by ring)
  refine he.trans ((sum_le_sum fun g _ => hf g).trans ?_)
  simp only [← mul_sum,sum_add_distrib]; exact le_rfl

theorem height_count (hh : ∀ g ∈ Γ, Limited F g.u H) (hH : 0 ≤ H) :
    ((Γ.image Motion.u).card:ℝ) ≤ exp ((F.degree+1)*(H+101)) := by
  apply count_estimate _ hH
  intro u hu
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
  exact hh _ hg

theorem few_matches (hm : ∀ g ∈ Γ, mass P g ≤ exp (-X)*P.card)
    (hr : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, mass P g ^ 2 ≤ exp (-X)*U.card*(P.card:ℝ)^3 := by
  have hh := linear_count P hr
  calc
    _ ≤ ∑ g ∈ Γ, exp (-X)*P.card*mass P g := sum_le_sum fun g hg => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hm g hg) (mass_pos ..)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))

theorem many_matches (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hu : ∀ g ∈ Γ, ‖g.u‖ = 1)
    (hm : ∀ g ∈ Γ, 2 ≤ mass P g ∧ exp (-X)*P.card ≤ mass P g) :
    ∑ g ∈ Γ, mass P g ^ 2 ≤ 8*C*(1+X)*(P.card:ℝ)^3 := by
  let v := max 2 (exp (-X)*P.card)
  have hn' : (2:ℝ) ≤ P.card := by exact_mod_cast hn
  have hv : v ≤ P.card := max_le hn'
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith)))
  have he := (hC.full_band hc hu (le_max_left ..) hv (fun g h => ⟨max_le (hm g h).1
    (hm g h).2, mass_le _ _⟩)).1
  have hpos : (0:ℝ) < P.card := by linarith
  have ht := log_le_log (by positivity : 0 < exp (-X)*P.card) (le_max_right 2 _)
  rw [log_mul (exp_pos _).ne' hpos.ne',log_exp] at ht
  have hl : 1+log P.card-log v ≤ 1+X := by unfold v; linarith
  exact he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq (by ring)))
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

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

theorem moment_cost (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hr : ∀ g ∈ S.image ofPair, g.u ∈ U)
    (hh : ∑ g ∈ S.image ofPair, mass P g ^ 2 ≤ d*(P.card:ℝ)^3) :
    (S.card:ℝ) ≤ ω*(C*d+2*ε*U.card)*(P.card:ℝ)^3 := by
  have he := mul_le_mul_of_nonneg_left (linear_count P hr) (by positivity : 0 ≤ 2*ε*P.card)
  exact (domain_pairs hu hs hd).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh hc) he) hω).trans (le_of_eq (by ring)))

def tailCost (C ε X H : ℝ) := (C*exp (-X)+2*ε)*exp H

theorem comparisons_few (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hr : ∀ c ∈ S, (ofPair c).u ∈ U)
    (hm : ∀ c ∈ S, mass P (ofPair c) ≤ exp (-X)*P.card)
    (hh : (U.card:ℝ) ≤ exp H) :
    (S.card:ℝ) ≤ ω*tailCost C ε X H*(P.card:ℝ)^3 := by
  have hr' : ∀ g ∈ S.image ofPair, g.u ∈ U := by
    rintro g h; obtain ⟨c,hc,rfl⟩ := mem_image.mp h; exact hr c hc
  refine (moment_cost hu hω hε hc hs hd hr' (few_matches (X := X) ?_ hr')).trans ?_
  · rintro g h; obtain ⟨c,hc,rfl⟩ := mem_image.mp h; exact hm c hc
  rw [← mul_assoc C,← add_mul]
  unfold tailCost
  gcongr

theorem comparisons_small (hC : SparseCount C₀) (hc₀ : 0 ≤ C₀) (hn : 2 ≤ P.card)
    (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hx : 0 ≤ X) (hb : 0 ≤ b) (hr : ∀ c ∈ S, Limited F (ofPair c).u b) :
    (S.card:ℝ) ≤ ω*(8*C*C₀*(1+X)+tailCost C ε X ((F.degree+1)*(b+101)))*(P.card:ℝ)^3 := by
  let Γ := S.image ofPair
  let U := Γ.image Motion.u
  have ht : ∀ g ∈ Γ, ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ Limited F g.u b := by
    intro g h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact ⟨Motion.unit (hs hc),mass_lower (hs hc),hr c hc⟩
  have hh := height_count (Γ := Γ) (fun g h => (ht g h).2.2) hb
  let small := fun g => mass P g ≤ exp (-X)*P.card
  have he : ∀ g ∈ Γ, g.u ∈ U := fun g hg => mem_image_of_mem _ hg
  have h1 := few_matches (Γ := Γ.filter small)
    (P := P) (X := X) (fun g h => (mem_filter.mp h).2) (fun g h => he g (mem_filter.mp h).1)
  have h2 := many_matches (Γ := Γ.filter (fun g => ¬small g)) hC hc₀ hn hx
    (fun g h => (ht g (mem_filter.mp h).1).1)
    (fun g h => ⟨(ht g (mem_filter.mp h).1).2.1,le_of_not_ge (mem_filter.mp h).2⟩)
  have h3 := add_le_add h1 h2
  rw [sum_filter_add_sum_filter_not, ← add_mul] at h3
  refine (moment_cost hu hω hε hc hs hd he h3).trans ?_
  have h4 : (U.card:ℝ) ≤ exp ((F.degree+1)*(b+101)) := hh
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C*exp (-X)+2*ε)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity)
  unfold tailCost
  linarith only [h5]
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

open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}

def rotation (c : Comparison) := (ofPair c).u

def used (P : Finset ℂ) (S : Finset Comparison) (X : ℝ) :=
  insert 1 ((S.filter fun c => exp (-X)*P.card ≤ mass P (ofPair c)).image rotation)

theorem used_of_mem (h : c ∈ S) (hx : rotation c ∉ used P S X) :
    mass P (ofPair c) ≤ exp (-X)*P.card := by
  by_contra! ht
  exact hx (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨h,ht.le⟩)))

theorem used_mem (h : u ∈ used P S X) :
    u = 1 ∨ ∃ c ∈ S, exp (-X)*P.card ≤ mass P (ofPair c) ∧ rotation c = u := by
  rw [used,mem_insert,mem_image] at h
  exact h.imp_right fun ⟨c,hc,he⟩ => ⟨c,(mem_filter.mp hc).1,(mem_filter.mp hc).2,he⟩

theorem used_limited (hh : ∀ c ∈ S, Limited G (rotation c) H) (hH : 0 ≤ H)
    (h : u ∈ used P S X) : Limited G u H := by
  rcases used_mem h with rfl|⟨c,hc,_,rfl⟩
  · exact Limited.one.mono hH
  exact hh _ hc

theorem used_unit (hs : S ⊆ Motion.all P) (h : u ∈ used P S X) : ‖u‖ = 1 := by
  rcases used_mem h with rfl|⟨c,hc,_,rfl⟩
  · simp
  exact Motion.unit (hs hc)

theorem used_early (P : Finset ℂ) (S : Finset Comparison) (G : StableField) (J X : ℝ) :
    (((used P S X).image (early G J)).card:ℝ) ≤
      ((S.image (early G J ∘ rotation)).card:ℝ)+1 := by
  have he : (used P S X).image (early G J) ⊆ insert (early G J 1)
      (S.image (early G J ∘ rotation)) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rcases used_mem hu with rfl|⟨c,hc,_,rfl⟩
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_image_of_mem (early G J ∘ rotation) hc)
  exact_mod_cast (card_le_card he).trans (card_insert_le ..)

theorem used_hit (hs : S ⊆ Motion.all P) (hx : 0 ≤ X)
    (h : u ∈ used P S X) : Hit P u X := by
  have hu := nz_of_unit (used_unit hs h)
  rcases used_mem h with rfl|⟨c,hc,hh,rfl⟩
  · exact Hit.unit _ hx
  let g := ofPair c
  have he : Function.Injective g.act := affine_inj hu _
  refine ⟨g.v, (domain P g).image g.act,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
    exact (mem_domain.mp hx').2
  · exact image_subset_image (f := g.act) (domain_sub P g)
  rw [card_image_of_injective _ he]
  have hm := mul_le_mul_of_nonneg_left hh (exp_pos X).le
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hm
  exact hm

theorem used_field (hs : S ⊆ Motion.all P) (hx : 0 ≤ X)
    (hh : ∀ c ∈ S, Limited G (rotation c) H) (hH : 0 ≤ H) :
    ∃ F, F.K ≤ G.K ∧ F.degree ≤ G.degree ∧ Source P (used P S X) F H X := by
  have hl : ∀ u ∈ used P S X, Limited G u H := fun _ h => used_limited hh hH h
  obtain ⟨F,hf,hd,hg⟩ := generate (fun u h => (hl u h).mem) (fun _ h => used_unit hs h)
  exact ⟨F,hf,hd,hg,mem_insert_self ..,fun _ h => nz_of_unit (used_unit hs h),
    fun u h => limited_down hf (hg.1 u h) (hl u h),fun _ h => used_hit hs hx h⟩
end Erdos89.Rotation

end

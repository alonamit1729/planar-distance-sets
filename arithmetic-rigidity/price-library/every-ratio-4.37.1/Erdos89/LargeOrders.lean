module

public import Erdos89.ShortSubsets

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {T : Finset Comparison} {j : Piece} {a : Comparison} {n : ℕ} {Y X D₀ : ℝ}

def InGroup (j : Piece) (s : Segment) := s.1 ∈ j.sideA ∧ s.2 ∈ j.rest

def FirstIn (j : Piece) (T : Finset Comparison) :=
  ∀ a ∈ T, InGroup j a.1 ∧ InGroup j a.2

lemma compare_energy (ht : T ⊆ all U) (hu : U ⊆ P) (hs : SparseCount C)
    (hc : 1 ≤ C) (o : Bool) :
    ∑ g ∈ T.image (move o), num o U U g ^ 2 ≤ 32 * Local.scale P C := by
  have hp : 0 ≤ C := zero_le_one.trans hc
  have hh : (↑(#(All U)):ℝ) ≤ ↑(energy P) :=
    Nat.cast_le.mpr (card_le_card (comparisons_mono (offDiag_mono hu) _))
  have hh' := hh.trans (hs.energy_le hp P)
  simp only [num_self]
  refine (Spatial.spin_sum o ht).trans ?_
  exact (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold Local.scale; ring)

lemma group_sum (ht : T ⊆ all U) (he : j.rest ⊆ U) (hf : FirstIn j T) (o : Bool) :
    (T.card:ℝ) ≤ ∑ g ∈ T.image (move o), num o j.sideA j.sideA g * num o U U g := by
  have hi (g) : Set.InjOn (fun x : Comparison => x.1) (↑(fiber o T g) : Set Comparison) := by
    intro a ha b hb h
    obtain ⟨ha,ea⟩ := mem_fiber.mp ha
    obtain ⟨hb,eb⟩ := mem_fiber.mp hb
    exact move_ext o (ht ha) (ht hb) (ea.trans eb.symm) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hh (g) : (fiber o T g).image Prod.fst ⊆ hit o j.sideA j.sideA g ×ˢ hit o U U g := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨ha',rfl⟩ := mem_fiber.mp ha
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hf _ ha'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,by rw [send_fst]; exact h₃⟩,
      mem_filter.mpr ⟨he h₂,by rw [send_snd o (ht ha')]; exact he h₄⟩⟩
  rw [card_eq_sum_card_fiberwise (f:=move o) (t:=T.image (move o))
    (fun _ ha => mem_image_of_mem _ ha),Nat.cast_sum]
  refine sum_le_sum fun g _ => ?_
  have hv := card_le_card (hh g)
  rw [card_image_of_injOn (hi g),card_product] at hv
  unfold num
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr hv

structure Traffic (P U : Finset ℂ) (C H M Z : ℝ) : Prop where
  sparse : SparseCount C
  base : 1 ≤ C
  sub : U ⊆ P
  z : 1024 ≤ Z
  positive : 0 < M
  big : 2 ≤ H
  full : P.card*Z^501 ≤ H*M

namespace Traffic
variable (tr : Traffic P U C H M Z)
include tr

lemma zp : 0 < Z := by linarith [tr.z]
lemma z1 : 1 ≤ Z := by linarith [tr.z]
lemma scale_nn : 0 ≤ Local.scale P C := by
  unfold Local.scale
  have := tr.base
  have := log_scale_nonneg P.card
  positivity

lemma large_enough (h : H ≤ num o U U g) (h₁ : M ≤ j.mark^100 ∨
      (Z^1024 ≤ j.mark ∧ P.card/j.mark^40 ≤ num o U U g)) :
    P.card*Z^501 ≤ num o U U g * min (j.mark^100) M := by
  rw [mul_min_of_nonneg _ _ (num_nn ..)]
  have hh := tr.full.trans (mul_le_mul_of_nonneg_right h tr.positive.le)
  refine le_min ?_ hh
  rcases h₁ with h₁|⟨hw,hg⟩
  · exact hh.trans (mul_le_mul_of_nonneg_left h₁ (num_nn ..))
  have hw' := (one_le_pow₀ tr.z1).trans hw
  have hn := (div_le_iff₀ (by positivity : 0 < j.mark^40)).mp hg
  have hz := tr.zp
  have hf : Z^501 ≤ j.mark^60 := (pow_le_pow_right₀ tr.z1 (by decide)).trans
    (hw.trans (le_self_pow₀ hw' (by decide)))
  exact (mul_le_mul hn hf (by positivity) (mul_nonneg (num_nn ..) (by positivity))).trans_eq
    (by rw [mul_assoc,← pow_add])

end Traffic
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {T : Finset Comparison} {j : Piece} {a : Comparison} {n : ℕ} {Y X D₀ : ℝ}

namespace Traffic
variable (tr : Traffic P U C H M Z)
include tr

lemma tiny (hm : Movable o U g) (h : ¬ Selected P U j M Z o g)
    (hs : j.sideA ⊆ j.rest) (he : j.rest ⊆ U)
    (h₀ : P.card*Z^501 ≤ num o U U g * min (j.mark^100) M) :
    num o j.sideA j.sideA g ^ 2 ≤ num o U U g ^ 2 / Z := by
  have hz := tr.zp
  have hn := tr.positive
  have hl := num_mono hs hs o g
  have hu := hl.trans (num_mono he he o g)
  have hh : num o j.rest j.rest g * min (j.mark^100) M ≤ P.card*Z^500 :=
    le_of_not_gt fun ht => h ⟨hm,ht⟩
  have hp : 0 < min (j.mark^100) M := by
    by_contra! h₁
    have h₂ := h₀.trans (mul_nonpos_of_nonneg_of_nonpos (num_nn ..) h₁)
    have h₃ : 0 < (P.card:ℝ) :=
      lt_of_lt_of_le ((by norm_num : (0:ℝ) < 2).trans_le hm.2)
        ((num_mono tr.sub tr.sub o g).trans (Spatial.mass_ub o P g))
    exact (by positivity : 0 < P.card*Z^501).not_ge h₂
  have hm' : num o j.sideA j.sideA g * Z ≤ num o U U g := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hl hp.le).trans hh) hz.le).trans ?_
    rwa [mul_assoc,← pow_succ]
  rw [le_div_iff₀ hz,sq,sq,mul_assoc]
  exact mul_le_mul hu hm' (mul_nonneg (num_nn ..) hz.le) (num_nn ..)

lemma contribution
    (hs : j.sideA ⊆ j.rest) (he : j.rest ⊆ U)
    (hl : j.mark^100 < M →  Z^1024 ≤ j.mark ∧ j.mark^80 ≤ P.card ∧ j.mark^40 ≤ H ∧
      ∀ {o G}, Board P U C Z j.mark H o G →
        ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z)
    (hg : ∀ g ∈ G, Movable o U g ∧ H ≤ num o U U g ∧ ¬ Selected P U j M Z o g)
    (hen : ∑ g ∈ G, num o U U g ^ 2 ≤ 32 * Local.scale P C) :
    ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 36*Local.scale P C/Z := by
  let q := fun g => j.mark^100 < M ∧ num o U U g ≤ P.card/j.mark^40
  have hz := tr.zp; have hsc := tr.scale_nn
  have hq : ∑ g ∈ G.filter q, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z := by
    rcases (G.filter q).eq_empty_or_nonempty with h0|⟨g,h⟩
    · rw [h0,sum_empty]; positivity
    obtain ⟨hw,hn,hh,hq⟩ := hl (mem_filter.mp h).2.1
    exact hq ⟨tr.sparse,tr.base,tr.z,hw,hn,hh,tr.sub,
      fun _ hg' => (hg _ (mem_filter.mp hg').1).1.1,
      fun _ hg' => (hg _ (mem_filter.mp hg').1).2.1,
      fun _ hg' => (mem_filter.mp hg').2.2⟩
  have hh' : ∑ g ∈ G.filter (fun g => ¬ q g), num o j.sideA j.sideA g ^ 2 ≤
      32*Local.scale P C/Z := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hen hz.le)
    rw [sum_div]
    have hd (g) (h : g ∈ G.filter (fun g => ¬ q g)) :
        num o j.sideA j.sideA g ^ 2 ≤ num o U U g ^ 2/Z := by
      obtain ⟨hh,hq'⟩ := mem_filter.mp h
      obtain ⟨hm,hg',hb⟩ := hg g hh
      apply tr.tiny hm hb hs he (tr.large_enough hg' ?_)
      rcases le_or_gt M (j.mark^100) with h1|h1
      · exact .inl h1
      · exact .inr ⟨(hl h1).1,le_of_not_ge fun h2 => hq' ⟨h1,h2⟩⟩
    exact (sum_le_sum hd).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun _ _ _ => by positivity)
  rw [← sum_filter_add_sum_filter_not G q]
  exact (add_le_add hq hh').trans_eq (by ring)


end Traffic
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

variable {live : Finset ℝ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}

lemma SectionOK.expense (h : SectionOK U axes ps I m l M Z H j)
    (tr : Traffic P U C H M Z) (ht : A₀ ⊆ all U) (hf : FirstIn j A₀)
    (o : Bool) (h₀ : ∀ x ∈ A₀, H ≤ num o U U (move o x) ∧
      ¬ Selected P U j M Z o (move o x)) :
    (A₀.card:ℝ) ≤ 40 * Local.scale P C / √Z := by
  have h1 := compare_energy ht tr.sub tr.sparse tr.base o
  have h2 : ∑ g ∈ A₀.image (move o), num o j.sideA j.sideA g ^ 2 ≤ 36 * Local.scale P C/Z := by
    refine tr.contribution h.side h.sub ?_ ?_ h1
    · intro hw
      obtain ⟨W,hl⟩ := h.loss hw
      exact ⟨W.far,W.room,(pow_le_pow_right₀ W.w1 (by decide)).trans W.start,fun v => hl v⟩
    · intro g hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      exact ⟨⟨unit_move o (ht hx),Spatial.mass_ge o (ht hx)⟩,h₀ x hx⟩
  have hs := tr.scale_nn; have hz := tr.zp
  refine (group_sum ht h.sub hf o).trans (le_of_sq_le_sq
    ((Board.weight_cs h2 h1).trans ?_) (by positivity))
  rw [div_pow,sq_sqrt hz.le]
  field_simp
  nlinarith [sq_nonneg (Local.scale P C)]

def Chosen (P U : Finset ℂ) (j : Piece) (M Z : ℝ) (x : Comparison) :=
  ∃ o, Selected P U j M Z o (move o x)

def comparisonCost (P : Finset ℂ) (C C₀ Z F₀ : ℝ) (cap : ℕ) :=
  C₀*(cap+1)*(1+log F₀)*(P.card:ℝ)^3 + 2*(40 * Local.scale P C / √Z)

theorem SectionOK.skipped (h : SectionOK U axes ps I m l M Z H j)
    (tr : Traffic P U C H M Z) (ht : A₀ ⊆ all U) (hf : FirstIn j A₀)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀)
    (hl : ∀ x ∈ A₀, LineCap U cap x.1) (hc : ∀ x ∈ A₀, ¬ Chosen P U j M Z x) :
    (A₀.card:ℝ) ≤ comparisonCost P C C₀ Z F₀ cap := by
  let low := fun x => ∀ o, num o U U (move o x) ≤ H
  let high := fun x o => H ≤ num o U U (move o x)
  have split' (x) (_ : x ∈ A₀) : low x ∨ ∃ o ∈ univ, high x o := by
    by_cases hh : low x
    · exact .inl hh
    unfold low at hh
    push Not at hh
    obtain ⟨o,hh⟩ := hh
    exact .inr ⟨o,mem_univ _,hh.le⟩
  unfold comparisonCost
  apply card_or low _ split'
  · intro B hb h'
    exact hL _ (Subset.refl _) B cap (hb.trans ht) (fun _ hx => hl _ (hb hx))
      fun x hx o => (h' x hx o).trans hw
  · intro B hb h'
    rw [show (2:ℝ) = ((univ : Finset Bool).card:ℝ) by simp]
    refine by_options high h' ?_
    intro o _ A ha hh
    exact h.expense tr (ha.trans (hb.trans ht)) (fun _ hx => hf _ (hb (ha hx))) o
      fun x hx => ⟨hh _ hx,fun he => hc x (hb (ha hx)) ⟨o,he⟩⟩
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def misses (D : Finset α) (f : α → β) (p : α × α → Prop) (x : α) :=
  D.filter fun y => f y = f x ∧ ¬ p (x,y)

lemma mem_misses {D : Finset α} {f : α → β} {p : α × α → Prop} {x y : α} :
    y ∈ misses D f p x ↔ y ∈ D ∧ f y = f x ∧ ¬p (x,y) := mem_filter

def failures (D : Finset α) (f : α → β) (p : α × α → Prop) :=
  (comparisons D f).filter fun z => ¬ p z

lemma missed_sum (D : Finset α) (f : α → β) (p : α × α → Prop) :
    (failures D f p).card = ∑ x ∈ D, (misses D f p x).card := by
  rw [card_eq_sum_card_fiberwise (s:=failures D f p) (f:=Prod.fst) (t:=D)
    (fun z hz => (mem_comparisons.mp (mem_filter.mp hz).1).1)]
  refine sum_congr rfl fun x hx => ?_
  have he : ((failures D f p).filter fun z => z.1 = x) =
      (misses D f p x).image (Prod.mk x) := by
    ext ⟨a,b⟩
    simp only [failures,misses,mem_filter,mem_comparisons,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_,hb,he⟩,hp⟩,rfl⟩
      exact ⟨b,⟨hb,he.symm,hp⟩,rfl,rfl⟩
    · rintro ⟨b,⟨hb,he,hp⟩,rfl,rfl⟩
      exact ⟨⟨⟨hx,hb,he.symm⟩,hp⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)]

lemma reference_choice [Nonempty α] (D : Finset α) (f : α → β) (p : α × α → Prop) :
    ∃ r : β → α, ∀ x ∈ D, r (f x) ∈ D ∧ f (r (f x)) = f x ∧
      (misses D f p (r (f x))).card ≤ (misses D f p x).card := by
  have hh (y : β) : ∃ r : α, ∀ x ∈ D, f x = y → r ∈ D ∧ f r = y ∧
      (misses D f p r).card ≤ (misses D f p x).card := by
    rcases (D.filter fun x => f x = y).eq_empty_or_nonempty with he|he
    · obtain ⟨a⟩ := ‹Nonempty α›
      refine ⟨a,fun x hx hx' => ?_⟩
      have : x ∈ D.filter (fun x => f x = y) := mem_filter.mpr ⟨hx,hx'⟩
      rw [he] at this
      contradiction
    obtain ⟨r,hr,hm⟩ := exists_min_image _ (fun x => (misses D f p x).card) he
    exact ⟨r,fun _ hx hx' => ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,
      hm _ (mem_filter.mpr ⟨hx,hx'⟩)⟩⟩
  choose r hr using hh
  exact ⟨r,fun x hx => hr _ _ hx rfl⟩

theorem references [Nonempty α] (D : Finset α) (f : α → β)
    (p : α × α → Prop) (I : Finset β) (hi : ∀ x ∈ D, f x ∈ I) :
    ∃ (r : β → α) (B : Finset α), B ⊆ D ∧
      (B.card:ℝ)^2 ≤ I.card * ((failures D f p).card:ℝ) ∧
      ∀ x ∈ D, x ∉ B → (r (f x),x) ∈ comparisons D f ∧ p (r (f x),x) := by
  obtain ⟨r,hr⟩ := reference_choice D f p
  let B := D.filter fun x => ¬ p (r (f x),x)
  have hb : B ⊆ D := filter_subset ..
  refine ⟨r,B,hb,?_,?_⟩
  · have hh : (comparisons B f).card ≤ (failures D f p).card := by
      have he : comparisons B f = failures B f (fun _ => False) := by simp [failures]
      rw [he,missed_sum,missed_sum]
      refine le_trans ?_ (sum_le_sum_of_subset hb)
      refine sum_le_sum fun x hx => le_trans (card_le_card ?_) (hr x (hb hx)).2.2
      intro y hy
      obtain ⟨hy,he,_⟩ := mem_misses.mp hy
      have h' := (mem_filter.mp hy).2
      rw [he] at h'
      exact mem_filter.mpr ⟨hb hy,he.trans (hr x (hb hx)).2.1.symm,h'⟩
    exact_mod_cast (comparisons_cs (fun x hx => hi x (hb hx))).trans (Nat.mul_le_mul_left _ hh)
  · exact fun x hx hx' => ⟨mem_comparisons.mpr ⟨(hr x hx).1,hx,(hr x hx).2.1⟩,
      Classical.byContradiction fun hn => hx' (mem_filter.mpr ⟨hx,hn⟩)⟩
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

variable {live : Finset ℝ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}

variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}

def PerLength (D : Finset Segment) (f : Segment → ρ) (X : ℝ) :=
  ∀ S ⊆ D, ∀ x : ℝ, (∀ s ∈ S, lengthOf s = x) → ((S.image f).card:ℝ) ≤ X

lemma PerLength.sub (h : PerLength D f X) (hs : S ⊆ D) : PerLength S f X :=
  fun _ ht => h _ (ht.trans hs)

lemma PerLength.weaken (h : PerLength D f X) (hx : X ≤ R) : PerLength D f R :=
  fun _ ht x hh => (h _ ht x hh).trans hx

lemma PerLength.family {α : Type*} {A : Finset α} {G : α → Finset Segment}
    (hh : ∀ i ∈ A, PerLength (G i) f X) (hs : ∀ s ∈ D, ∃ i ∈ A, s ∈ G i) :
    PerLength D f (A.card*X) := by
  intro S ht x hx
  let K := fun i => (S ∩ G i).image f
  have h1 : S.image f ⊆ A.biUnion K := by
    intro y hy
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,hg⟩ := hs s (ht hs')
    exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_inter.mpr ⟨hs',hg⟩)⟩
  refine (Nat.cast_le.mpr ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => hh i hi _ inter_subset_right x
    (fun s hs => hx s (mem_inter.mp hs).1)

def fromGroup (j : Piece) (U : Finset ℂ) (cap : ℕ) (axes : ι → Pair P F)
    (ps : ι → Place F.K) (I : Finset ι) (k : ℕ) (M Z t : ℝ) :=
  j.rest.offDiag.filter fun s =>
    InGroup j s ∧ LineCap U cap s ∧ Quiet axes ps I k M Z t j.used s

def missCost (P : Finset ℂ) (C C₀ Z F₀ : ℝ) (cap : ℕ) :=
  √(distinctDistances P * comparisonCost P C C₀ Z F₀ cap)

theorem Frame.refer (a : Frame U axes ps I k l M Z H t d j) (tr : Traffic P U C H M Z)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (cap : ℕ) :
    let D := fromGroup j U cap axes ps I k M Z t
    ∃ B ⊆ D, (B.card:ℝ) ≤ missCost P C C₀ Z F₀ cap ∧
      PerLength (D \ B) (allocation axes ps I) (listBound t Z) := by
  intro D
  have hd : D ⊆ j.rest.offDiag := filter_subset ..
  have hu := hd.trans (offDiag_mono a.piece.sub)
  have hp := hu.trans (offDiag_mono a.sub)
  let p := Chosen P U j M Z
  have hskip : ((failures D lengthOf p).card:ℝ) ≤ comparisonCost P C C₀ Z F₀ cap := by
    have ht : failures D lengthOf p ⊆ comparisons D lengthOf := filter_subset ..
    refine a.piece.skipped tr (ht.trans (comparisons_mono hu _)) ?_ hw hL ?_
      (fun _ hz => (mem_filter.mp hz).2)
    · intro z hz
      obtain ⟨h1,h2,_⟩ := mem_comparisons.mp (ht hz)
      exact ⟨(mem_filter.mp h1).2.1,(mem_filter.mp h2).2.1⟩
    · exact fun _ hz => (mem_filter.mp (mem_comparisons.mp (ht hz)).1).2.2.1
  obtain ⟨r,B,hB,hc,hr⟩ := references D lengthOf p (distanceSet P)
    (fun s hs => mem_image_of_mem _ (hp hs))
  refine ⟨B,hB,le_sqrt_of_sq_le (hc.trans
    (mul_le_mul_of_nonneg_left hskip (Nat.cast_nonneg _))),?_⟩
  intro S hs x hx
  rcases S.eq_empty_or_nonempty with he|⟨s,he⟩
  · simpa [he] using listBound_nn a.quotas.zp.le t
  have hr' : r x ∈ D := by
    rw [← hx s he]
    exact (mem_comparisons.mp (hr s (mem_sdiff.mp (hs he)).1 (mem_sdiff.mp (hs he)).2).1).1
  have hq := (mem_filter.mp hr').2.2.2
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.list_count hq)
  refine image_subset_iff.mpr fun z hz => ?_
  obtain ⟨hz',hn⟩ := mem_sdiff.mp (hs hz)
  obtain ⟨hh,ho⟩ := hr z hz' hn
  rw [hx z hz] at hh ho
  obtain ⟨o,ho⟩ := ho
  exact a.in_list ho (comparisons_mono hd _ hh) hq (mem_filter.mp hz').2.2.2
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

variable {live : Finset ℝ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}

variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}

def lineCost (P : Finset ℂ) (cap : ℕ) :=
  (P.card:ℝ) + (192*(P.card:ℝ)^2/cap +
    (2*(distinctDistances P:ℝ)+2)*(P.card*(cap:ℝ)))

def lineBad (U : Finset ℂ) (cap : ℕ) :=
  U.diag ∪ U.offDiag.filter fun s => ¬ LineCap U (8*cap) s

lemma lineBad_size (hu : U ⊆ P) (hn : 0 < cap) :
    ((lineBad U cap).card:ℝ) ≤ lineCost P cap := by
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [diag_card,Nat.cast_add]
  have hh : distinctDistances U ≤ distinctDistances P :=
    card_le_card (image_subset_image (offDiag_mono hu))
  have hc := card_le_card hu
  unfold lineCost
  refine add_le_add (Nat.cast_le.mpr hc) ((Spatial.line_saving U hn).trans ?_)
  gcongr

def sectionCost (P : Finset ℂ) (C C₀ Z F₀ t : ℝ) (cap : ℕ) :=
  lineCost P cap + t*(6*(P.card:ℝ)^2/Z) + missCost P C C₀ Z F₀ (8*cap)

lemma Frame.bad_pairs (a : Frame U axes ps I k l M Z H t d j)
    (hc : 0 < cap) (hD : D ⊆ j.sideA ×ˢ j.rest)
    (h' : ∀ s ∈ D, s ∉ fromGroup j U (8*cap) axes ps I k M Z t) :
    (D.card:ℝ) ≤ lineCost P cap + t*(6*(P.card:ℝ)^2/Z) := by
  have he : D ⊆ j.rest ×ˢ j.rest := hD.trans (product_subset_product a.piece.side (Subset.refl _))
  refine card_or (fun s => s ∈ lineBad U cap) (fun s => ¬ Quiet axes ps I k M Z t j.used s)
    ?_ ?_ ?_
  · intro s hs
    by_cases h : s ∈ lineBad U cap
    · exact .inl h
    right; intro hq
    have hr : s ∈ j.rest.offDiag := by
      rw [← product_sdiff_diag]
      refine mem_sdiff.mpr ⟨he hs,fun hx => h (mem_union_left _ ?_)⟩
      exact mem_diag.mpr ⟨a.piece.sub (mem_diag.mp hx).1,(mem_diag.mp hx).2⟩
    have hl : LineCap U (8*cap) s := Classical.byContradiction fun hn =>
      h (mem_union_right _ (mem_filter.mpr ⟨offDiag_mono a.piece.sub hr,hn⟩))
    exact h' _ hs (mem_filter.mpr ⟨hr,mem_product.mp (hD hs),hl,hq⟩)
  · exact fun _ _ h => (Nat.cast_le.mpr (card_le_card (fun _ hs => h _ hs))).trans
      (lineBad_size a.sub hc)
  · intro A ha hh
    have := a.quotas.zp
    exact (a.quotas.exclude (a.piece.sub.trans a.sub) a.places a.piece.done.active
      (ha.trans he) hh).trans (mul_le_mul_of_nonneg_right a.used (by positivity))

theorem Frame.patterns (a : Frame U axes ps I k l M Z H t d j) (tr : Traffic P U C H M Z)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (hc : 0 < cap) :
    ∃ G ⊆ U.offDiag, (((j.sideA ×ˢ j.rest) \ G).card:ℝ) ≤ sectionCost P C C₀ Z F₀ t cap ∧
      PerLength G (allocation axes ps I) (listBound t Z) := by
  obtain ⟨B,_,hb,hg⟩ := a.refer tr hw hL (8*cap)
  refine ⟨_,sdiff_subset.trans ((filter_subset ..).trans (offDiag_mono a.piece.sub)),?_,hg⟩
  let D := fromGroup j U (8*cap) axes ps I k M Z t
  have hsub : (j.sideA ×ˢ j.rest) \ (D \ B) ⊆ ((j.sideA ×ˢ j.rest) \ D) ∪ B := by
    intro s hs
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    by_cases h : s ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hs,fun h' => hn (mem_sdiff.mpr ⟨h',h⟩)⟩)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (a.bad_pairs hc sdiff_subset (fun _ h => (mem_sdiff.mp h).2)) hb
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

variable {live : Finset ℝ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}

variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}

def invert (o : Bool) (s : Segment) := if o then s.swap else s

lemma invert_twice (o : Bool) (s : Segment) : invert o (invert o s) = s := by
  cases o <;> rfl

lemma invert_off (o : Bool) (hs : s ∈ E.offDiag) : invert o s ∈ E.offDiag := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hs
  cases o
  · exact hs
  · exact mem_offDiag.mpr ⟨h₂,h₁,Ne.symm h₃⟩

lemma invert_length (o : Bool) (s : Segment) : lengthOf (invert o s) = lengthOf s := by
  cases o
  · rfl
  · exact dist_comm .. 

lemma invert_order (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (o : Bool) (s : Segment) :
    allocation axes ps I (invert o s) = allocation axes ps I s := by
  cases o
  · rfl
  · funext i b
    change val (ps i) ((axes i b).atPt s.1 - (axes i b).atPt s.2) =
      val (ps i) ((axes i b).atPt s.2 - (axes i b).atPt s.1)
    rw [← neg_sub,Valuation.map_neg]

lemma PerLength.flip (h : PerLength D f X) (o : Bool) (hf : ∀ s, f (invert o s) = f s) :
    PerLength (D.image (invert o)) f X := by
  intro S hs x hx
  have hh : S.image (invert o) ⊆ D := by
    refine image_subset_iff.mpr fun s h => ?_
    obtain ⟨s,h,rfl⟩ := mem_image.mp (hs h)
    rwa [invert_twice]
  have h' : ∀ y ∈ S.image (invert o), lengthOf y = x := by
    intro y hy
    obtain ⟨s,h,rfl⟩ := mem_image.mp hy
    rw [invert_length,hx _ h]
  have hv := h _ hh x h'
  rwa [image_image,show (f ∘ invert o) = f from funext hf] at hv

lemma join_pieces {L : Finset Piece} {X B : ℝ}
    (h : Sections U E axes ps I m l M Z H L)
    (hf : ∀ o s, f (invert o s) = f s)
    (hh : ∀ j ∈ L, ∃ G ⊆ U.offDiag, (((j.sideA ×ˢ j.rest) \ G).card:ℝ) ≤ B ∧
      PerLength G f X) :
    ∃ D ⊆ U.offDiag, (((E ×ˢ E) \ D).card:ℝ) ≤ (L.card*2)*B ∧
      PerLength D f ((L.card*2)*X) := by
  choose! G hg hb hf' using hh
  let K := L ×ˢ (univ : Finset Bool)
  let D := K.biUnion fun a => (G a.1).image (invert a.2)
  have hc : (K.card:ℝ) = L.card*2 := by simp [K]
  refine ⟨D,?_,?_,?_⟩
  · intro s hs
    obtain ⟨⟨j,o⟩,hj,hh⟩ := mem_biUnion.mp hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    exact invert_off o (hg j (mem_product.mp hj).1 hz)
  · let q := fun s (a : Piece × Bool) =>
      s ∈ ((a.1.sideA ×ˢ a.1.rest) \ G a.1).image (invert a.2)
    rw [← hc]
    refine by_options q ?_ ?_
    · intro s hs
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
      obtain ⟨j,hj,he⟩ := h.cover _ (mem_product.mp hm).1 _ (mem_product.mp hm).2
      have h' : ∃ o, invert o s ∈ j.sideA ×ˢ j.rest := by
        rcases he with he|he
        · exact ⟨false,mem_product.mpr he⟩
        · exact ⟨true,mem_product.mpr he⟩
      obtain ⟨o,ho⟩ := h'
      have hm' : (j,o) ∈ K := mem_product.mpr ⟨hj,mem_univ _⟩
      exact ⟨(j,o),hm',mem_image.mpr ⟨_,mem_sdiff.mpr ⟨ho,fun h' =>
        hn (mem_biUnion.mpr ⟨_,hm',mem_image.mpr ⟨_,h',invert_twice o s⟩⟩)⟩,invert_twice o s⟩⟩
    · exact fun a ha _ _ h' =>
        (Nat.cast_le.mpr ((card_le_card (fun _ h => h' _ h)).trans card_image_le)).trans
          (hb a.1 (mem_product.mp ha).1)
  · rw [← hc]
    exact PerLength.family (G:=fun a => (G a.1).image (invert a.2))
      (fun a ha => (hf' a.1 (mem_product.mp ha).1).flip _ (hf _)) (fun _ hs => mem_biUnion.mp hs)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

variable {live : Finset ℝ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}

variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}

lemma sectionCost_nn (tr : Traffic P U C H M Z) (ht : 0 ≤ t) (C₀ F₀ : ℝ) (cap : ℕ) :
    0 ≤ sectionCost P C C₀ Z F₀ t cap := by
  have hz := tr.zp
  unfold sectionCost lineCost missCost
  positivity

theorem Sections.patterns {L : Finset Piece} (h : Sections U U axes ps I (2*k) l M Z H L)
    (hnum : L.card ≤ l+1) (hi : Integral U axes ps I)
    (a : Quotas k t d Z) (hd : Multiplicity I (fun i => prime (ps i)) d)
    (hl : (l:ℝ) ≤ t) (tr : Traffic P U C H M Z)
    (hw : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (hc : 0 < cap) :
    ∃ D ⊆ U.offDiag, (((U ×ˢ U) \ D).card:ℝ) ≤ 4*t*sectionCost P C C₀ Z F₀ t cap ∧
      PerLength D (allocation axes ps I) (4*t*listBound t Z) := by
  have hh (j) (hj : j ∈ L) : Frame U axes ps I k l M Z H t d j :=
    ⟨a,hd,tr.sub,hi,h.valid j hj,hl⟩
  obtain ⟨D,hD,hb,hf⟩ := join_pieces h (invert_order axes ps I)
    (fun j hj => (hh j hj).patterns tr hw hL hc)
  have hh : (L.card:ℝ)*2 ≤ 4*t := by
    have hv : (L.card:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hnum
    linarith [a.t1]
  exact ⟨D,hD,hb.trans (mul_le_mul_of_nonneg_right hh (sectionCost_nn tr a.tp.le _ _ _)),
    hf.weaken (mul_le_mul_of_nonneg_right hh (listBound_nn a.zp.le _))⟩

theorem large_orders {J₀ : ℝ} (hw : Windows (2*k) P.card Z w H M)
    (h : Normalized P U I ps axes J₀) (hs : w^100 ≤ J₀)
    (hp : ∀ i ∈ I, w^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (w^100)^(2^l))
    (a : Quotas k t d Z) (hd : Multiplicity I (fun i => prime (ps i)) d)
    (hl : (l:ℝ) ≤ t) (tr : Traffic P U C H M Z)
    (hh : H ≤ √(P.card:ℝ)*F₀^50) (hL : Spatial.LowOn U P.card F₀ C₀) (hc : 0 < cap) :
    ∃ D ⊆ U.offDiag, (((U ×ˢ U) \ D).card:ℝ) ≤ 4*t*sectionCost P C C₀ Z F₀ t cap ∧
      PerLength D (allocation axes ps I) (4*t*listBound t Z) := by
  obtain ⟨_,_,hnum,hsec,_⟩ := large_classes hw h hs hp hk
  exact hsec.patterns hnum h.bounded a hd hl tr hh hL hc
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

set_option linter.unusedSectionVars false

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

variable {live : Finset ℝ}

variable {j : Piece}

variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}

variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}

lemma image_refine {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {D : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) :
    (D.image g).card ≤ (D.image f).card := by
  have hs : Set.SurjOn g ↑D ↑(D.image g) := by rw [coe_image]; exact Set.surjOn_image .. 
  obtain ⟨B,hb,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hj : Set.InjOn f ↑B := fun _ hx _ hy hh => hi hx hy (h _ (hb hx) _ (hb hy) hh)
  rw [← he,card_image_of_injOn hi,← card_image_of_injOn hj]
  exact card_le_card (image_subset_image hb)

lemma PerLength.refine {β : Type*} [DecidableEq β] {g : Segment → β}
    (h : PerLength D f X) (hg : ∀ s ∈ D, ∀ z ∈ D, lengthOf s = lengthOf z →
      f s = f z → g s = g z) : PerLength D g X := by
  intro S hs x hx
  exact (Nat.cast_le.mpr (image_refine (f:=f) (fun s h₁ z h₂ =>
    hg s (hs h₁) z (hs h₂) ((hx s h₁).trans (hx z h₂).symm)))).trans (h S hs x hx)

lemma same_order (X Y : Axis P F b) (hs : s ∈ P.offDiag) (hz : z ∈ P.offDiag)
    (hh : val p (X.delta s) = val p (X.delta z)) :
    val p (Y.delta s) = val p (Y.delta z) := by
  have he : X.delta s * Y.delta z = X.delta z * Y.delta s := by
    obtain ⟨hs₁,hs₂,_⟩ := mem_offDiag.mp hs
    obtain ⟨hz₁,hz₂,_⟩ := mem_offDiag.mp hz
    apply Subtype.ext
    change (↑(X.delta s) : ℂ) * (↑(Y.delta z) : ℂ) =
      (↑(X.delta z) : ℂ) * (↑(Y.delta s) : ℂ)
    unfold Axis.delta
    rw [X.sub _ hs₂ _ hs₁,Y.sub _ hz₂ _ hz₁,X.sub _ hz₂ _ hz₁,Y.sub _ hs₂ _ hs₁]
    ring
  have hh' := congrArg (val p) he
  rw [map_mul,map_mul,hh] at hh'
  exact mul_left_cancel₀ ((val p).ne_zero_iff.mpr (X.delta_ne hz)) hh'.symm

def valuations (Y : Axis P F b) (ps : ι → Place F.K) (I : Finset ι) (s : Segment) :=
  fun i : I => val (ps i) (Y.delta s)

theorem original_orders (Y : Axis P F b) (h : PerLength D (allocation axes ps I) X)
    (hd : D ⊆ P.offDiag) : PerLength D (valuations Y ps I) X := by
  refine h.refine fun s hs z hz _ he => funext fun i => ?_
  exact same_order (axes i b) Y (hd hs) (hd hz) (congrFun (congrFun he i) b)
end Erdos89.Classes

end

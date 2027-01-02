module

public import Erdos89.BoundedOutliers

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

namespace Energy
open Classes
variable {G : Finset Motion} {o : Bool} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X₁ : ℂ → α} {X₂ : ℂ → β} {r e : ℝ} {σ : α → β}

lemma area_thin (hu : U ⊆ P) (hr : 0 < r) (hz : 0 < Z)
    (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16)) (σ : α → β) :
    area U V X₁ X₂ σ ≤ P.card/Z^8 := by
  have hm : (U.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hu)
  have hh : area U V X₁ X₂ σ ^ 2 ≤ (U.image X₁).card *
      ∑ a ∈ U.image X₁, ((Classes.bin U X₁ a).card:ℝ) * (Classes.bin V X₂ (σ a)).card := by
    unfold area
    apply le_trans sq_sum_le_card_mul_sum_sq
    simp_rw [sq_sqrt (by positivity : 0 ≤ ((Classes.bin U X₁ _).card:ℝ) *
      (Classes.bin V X₂ _).card)]
    exact le_rfl
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  calc
    _ ≤ r * ∑ a ∈ U.image X₁, ((Classes.bin U X₁ a).card:ℝ) * (P.card/(r*Z^16)) := by
      gcongr
      apply ht
    _ = r * (U.card*(P.card/(r*Z^16))) := by rw [← sum_mul,bin_sum]
    _ ≤ r * (P.card*(P.card/(r*Z^16))) := by gcongr
    _ = _ := by field_simp

lemma aligns_sq (h : Aligns o U V X₁ X₂ g σ)
    (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r) (hz : 0 < Z)
    (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16)) :
    num o U V g ^ 2 ≤ 4*r*num o P P g + tax o U V X₁ X₂ g*(P.card/Z^8) := by
  have hw := area_thin hu hr hz hs ht σ
  have hn := num_nn o U V g
  have hm := num_mono hu hv o g
  have hp := tax_nonneg o U V X₁ X₂ g
  have hq : 0 ≤ area U V X₁ X₂ σ := sum_nonneg fun _ _ => sqrt_nonneg _
  let x := tax o U V X₁ X₂ g * area U V X₁ X₂ σ
  have hh : 2*num o U V g * √x ≤ num o U V g ^ 2 + x := by
    have hx : 0 ≤ x := mul_nonneg hp hq
    nlinarith [sq_sqrt hx,sq_nonneg (num o U V g-√x)]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left h.sqrt hn,hh,mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul hs hm hn hr.le]

variable (j : Board P P C Z w H o G)
include j

lemma align_energy (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r)
    (hh : r*Z^8 ≤ H) (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16))
    (h : ∀ g ∈ G, ∃ σ, Aligns o U V X₁ X₂ g σ) :
    ∑ g ∈ G, num o U V g ^ 2 ≤ 1024*Local.scale P C / (Z^4)^2 := by
  have hz := j.zp; have hc := j.cp; have hl := j.lpos; have hn := j.np
  have he (g) (hg : g ∈ G) := aligns_sq (h g hg).choose_spec hu hv hr hz hs ht
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have hx := j.scale_pos
  have hm := ((le_div_iff₀ j.hp).mpr j.singletons).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hh)
  calc
    _ ≤ 4*r*(128*Local.scale P C/(r*Z^8)) +
        64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^8) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_right (j.tax_bound hu hv X₁ X₂) (by positivity))
    _ = 576*Local.scale P C/(Z^4)^2 := by unfold Local.scale; field_simp; ring
    _ ≤ _ := by gcongr; norm_num

lemma back_energy (hu : U ⊆ P) (hv : V ⊆ P) (hr : 0 < r)
    (hh : r*Z^8 ≤ H) (hs : ((U.image X₁).card:ℝ) ≤ r)
    (ht : ∀ b, ((Classes.bin V X₂ b).card:ℝ) ≤ P.card/(r*Z^16))
    (h : ∀ g ∈ G, ∃ σ, Aligns o U V X₁ X₂ (back o g) σ) :
    ∑ g ∈ G, num o V U g ^ 2 ≤ 1024*Local.scale P C / (Z^4)^2 := by
  have he (g) (hg : g ∈ G.image (back o)) : ∃ σ, Aligns o U V X₁ X₂ g σ := by
    obtain ⟨g,hg',rfl⟩ := mem_image.mp hg
    exact h g hg'
  have hh' := align_energy j.reverse hu hv hr hh hs ht he
  rw [sum_image (back_inj o j.unit)] at hh'
  exact le_trans (le_of_eq (sum_congr rfl fun g hg => by rw [back_num o U V (j.unit g hg)])) hh'

end Energy
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

namespace Energy
open Classes
variable {G : Finset Motion} {o : Bool} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X₁ : ℂ → α} {X₂ : ℂ → β} {r e : ℝ} {σ : α → β}

lemma match_count (ha : A ⊆ Motion.all P)
    (hs : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.1 ∈ W ∧ z.1.2 ∈ U ∧ z.2.2 ∈ V) :
    (A.card:ℝ) ≤ ∑ g ∈ A.image ofPair, num false S W g * num false U V g := by
  rw [card_eq_sum_card_fiberwise (f:=ofPair) (t:=A.image ofPair)
    (fun _ hx => mem_image_of_mem _ hx),Nat.cast_sum]
  apply sum_le_sum
  intro g hg
  have hh : Set.MapsTo (Prod.fst : Comparison → Segment) (A.filter fun z => ofPair z = g)
      (hit false S W g ×ˢ hit false U V g : Finset Segment) := by
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs z hz'
    have h₅ := vec_ne_zero (mem_comparisons.mp (ha hz')).1
    rw [← he]
    apply mem_product.mpr
    constructor
    · exact mem_filter.mpr ⟨h₁,show (ofPair z).act z.1.1 ∈ W by rw [first]; exact h₂⟩
    · exact mem_filter.mpr ⟨h₃,show (ofPair z).act z.1.2 ∈ V by rw [second h₅]; exact h₄⟩
  apply (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst hh (source_injective ha g))).trans
  rw [card_product,Nat.cast_mul]
  exact le_rfl

variable (j : Board P P C Z w H o G)
include j

lemma press (hs : S ⊆ P) (hw : W ⊆ P) (hu : U ⊆ P) (hv : V ⊆ P)
    (hS : P.card * Z^2 ≤ S.card * H)
    (hg : ∀ g ∈ G, Forced o S W g X₁)
    (he : 0 < e)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card * (e^2/Z^4)^2)
    (h : ∑ g ∈ G, num o U V g ^ 2 ≤ 1024*Local.scale P C/e^2) :
    ∑ g ∈ G, num o S W g * num o U V g ≤ pay P C S.card/Z := by
  have hh := j.forced_simple hs hw hg (by positivity) hm
  have hz := j.zp; have hc := j.cp; have hl := j.lpos; have hn := j.np
  have hk := j.pay_nn (Nat.cast_nonneg S.card)
  have ha : ∑ g ∈ G, rep o S W g * num o U V g ≤ 256*pay P C S.card/Z^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (Board.weight_cs hh h).trans
    rw [show (S.card:ℝ)*(S.card*(e^2/Z^4)^2) = (S.card*(e^2/Z^4))^2 by ring,
      Real.sqrt_sq (by positivity)]
    unfold pay Local.scale
    exact le_of_eq (by field_simp; ring)
  have hb : 2*∑ g ∈ G, num o U V g ≤ 256*pay P C S.card/Z^2 := by
    have hh := ((le_div_iff₀ j.hp).mpr j.singletons)
    apply (mul_le_mul_of_nonneg_left ((sum_le_sum fun g _ => num_mono hu hv o g).trans hh)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    have h' := j.hp
    unfold Local.scale pay
    rw [← mul_div_assoc, div_le_div_iff₀ h' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ 256*C*L P.card*(P.card:ℝ)^2)]
  have hsum (g) (hg : g ∈ G) := mul_le_mul_of_nonneg_right (num_le_rep o S W g) (num_nn o U V g)
  apply (sum_le_sum hsum).trans
  simp_rw [add_mul,sum_add_distrib,← mul_sum]
  apply (add_le_add ha hb).trans
  rw [← add_div, div_le_div_iff₀ (by positivity) hz]
  nlinarith only [mul_le_mul_of_nonneg_right (show 512 ≤ Z by linarith [j.base])
    (mul_nonneg hk hz.le)]

end Energy
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r : Comparison} {t : O → Bool}


structure Across (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι)
    (M : ℝ) (z : Comparison) : Prop where
  first : z.1.1 ∈ inside axes ps O
  last : z.1.2 ∈ partner axes ps O M z.1.1
  target : z.2.1 ∈ inside axes ps O
  other : z.2.2 ∈ inside axes ps O

lemma Across.swapped (h : Across axes ps O M z) : Across axes ps O M (opposite z) :=
  ⟨h.first,h.last,h.other,h.target⟩

lemma Across.flat (h : Across axes ps O M z) (hz : z ∈ all P) (hi : i ∈ O) :
    Classes.Straight (axes i) (ps i) false (ofPair z) := by
  have hu (b : Bool) : val (ps i) ((axes i b).delta z.1) = 1 :=
    (inside_axis hi b).unit h.first (safe_inside (partner_safe h.last)) (partner_ne h.last hi b)
  have he : (axes i).product (ps i) z.1 = 1 := by
    rw [Pair.both _ _ true,hu,hu,one_mul]
  have ht : z.2 ∈ (axes i).common (ps i) P ×ˢ (axes i).common (ps i) P :=
    mem_product.mpr ⟨(mem_filter.mp h.target).2 i hi,(mem_filter.mp h.other).2 i hi⟩
  exact fun b => (axes i b).coeff_unit _ hz (hu b) (Pair.is_unit b hz ht he)

structure MovesClass (D : Finset ℂ) {α : Type*} (X : ℂ → α) (g : Motion) : Prop where
  iff : ∀ x ∈ Classes.hit false D D g, ∀ y ∈ Classes.hit false D D g,
    X x = X y ↔ X (Spin.send false g x) = X (Spin.send false g y)

lemma Across.moves (h : Across axes ps O M z) (hz : z ∈ all P) (t : O → Bool) :
    MovesClass (inside axes ps O) (code axes ps O t) (ofPair z) := by
  constructor
  intro x hx y hy
  have he (i : O) : (axes i (t i)).residue (ps i) x = (axes i (t i)).residue (ps i) y ↔
      (axes i (t i)).residue (ps i) (Spin.send false (ofPair z) x) =
      (axes i (t i)).residue (ps i) (Spin.send false (ofPair z) y) := by
    have hv := inside_axis (axes:=axes) (ps:=ps) i.property (t i)
    have hh := Classes.tilt_scale (axes i) (ps i) (movable hz) (Subset.refl _) (t i)
      (Classes.hit_sub inside_sub_P hx) (Classes.hit_sub inside_sub_P hy)
    rw [h.flat hz i.property (t i),one_mul] at hh
    unfold Axis.residue
    rw [red_iff (hv _ (mem_filter.mp hx).1) (hv _ (mem_filter.mp hy).1),
      red_iff (hv _ (mem_filter.mp hx).2) (hv _ (mem_filter.mp hy).2)]
    exact (congrArg (· < 1) hh).symm.to_iff
  exact ⟨fun h => funext fun i => (he i).mp (congrFun h i),
    fun h => funext fun i => (he i).mpr (congrFun h i)⟩

namespace MovesClass
variable {α : Type*} [DecidableEq α] [Nonempty α] {X : ℂ → α}

lemma forces (h : MovesClass U X g) (ha : S ⊆ U) (hb : V ⊆ U)
    (hs : ∀ x ∈ S, ∀ y ∈ S, X x = X y) :
    Classes.Forced false S V g X := by
  have he (x) (hx : x ∈ Classes.hit false S V g) : x ∈ Classes.hit false U U g :=
    mem_filter.mpr ⟨ha (mem_filter.mp hx).1,hb (mem_filter.mp hx).2⟩
  obtain h'|⟨x,hx⟩ := eq_empty_or_nonempty (Classes.hit false S V g)
  · exact ⟨Classical.arbitrary α,by simp [h']⟩
  exact ⟨X (Spin.send false g x),fun y hy => (h.iff _ (he y hy) _ (he x hx)).mp
    (hs _ (mem_filter.mp hy).1 _ (mem_filter.mp hx).1)⟩

lemma inverse (h : MovesClass U X g) (hg : ‖g.u‖ = 1) (ha : S ⊆ U) (hb : V ⊆ U) :
    ∃ σ, Classes.Aligns false S V X X (Classes.back false g) σ := by
  let D := Classes.hit false S V (Classes.back false g)
  let j := Spin.send false (Classes.back false g)
  have he (x) (hx : x ∈ D) : j x ∈ Classes.hit false U U g := by
    apply mem_filter.mpr
    refine ⟨hb (mem_filter.mp hx).2,?_⟩
    unfold j
    rw [Classes.back_right false hg]
    exact ha (mem_filter.mp hx).1
  have hf (a : α) : ∃ b, ∀ x ∈ D, X x = a → X (j x) = b := by
    by_cases h' : ∃ x ∈ D, X x = a
    · obtain ⟨x,hx,rfl⟩ := h'
      refine ⟨X (j x),fun y hy h' => (h.iff _ (he y hy) _ (he x hx)).mpr ?_⟩
      unfold j
      rwa [Classes.back_right false hg,Classes.back_right false hg]
    exact ⟨Classical.arbitrary α,fun x hx he => (h' ⟨x,hx,he⟩).elim⟩
  choose σ hs using hf
  exact ⟨σ, fun x hx => hs _ x hx rfl⟩

end MovesClass
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {α : Type} [DecidableEq α] [Nonempty α] {X₁ : ℂ → α} {r : ℝ} {G : Finset Motion}

structure Contest (P : Finset ℂ) (C H Z : ℝ) : Prop extends Regular P C H where
  one : 1 ≤ C
  base : 1024 ≤ Z
  room : (Z^1024)^80 ≤ P.card
  height : (Z^1024)^40 ≤ H

namespace Contest
variable (j : Contest P C H Z)
include j

lemma z1 : 1 ≤ Z := by linarith [j.base]

lemma zp : 0 < Z := by linarith [j.base]

lemma board (h : Good P H A) : Classes.Board P P C Z (Z^1024) H false (A.image ofPair) := by
  have hg (g) (hg : g ∈ A.image ofPair) : Middle P H g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact h.mid z hz
  have he (g) : Classes.num false P P g = Motion.mass P g := rfl
  have hh : H ≤ H^2 := le_self_pow₀ (by linarith [j.size]) (by decide)
  refine ⟨j.sparse,j.one,j.base,le_rfl,j.room,j.height,Subset.refl _,
    fun g h => (hg g h).1,fun g h => hh.trans ((hg g h).2.1.trans_eq (he g).symm),?_⟩
  intro g h
  have := j.zp
  rw [he]
  exact (hg g h).2.2.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (j.height.trans hh))

lemma low (h : Good P H A) (hs : S ⊆ U) (hu : U ⊆ P) (hw : W ⊆ U)
    (hc : ∀ x ∈ S, ∀ y ∈ S, X₁ x = X₁ y)
    (hS : P.card * Z^2 ≤ S.card * H)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card/Z^8)
    (ht : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.1 ∈ W ∧ MovesClass U X₁ (ofPair z)) :
    (A.card:ℝ) ≤ Classes.pay P C S.card/Z := by
  have b := j.board h
  have hf (g) (hg : g ∈ A.image ofPair) : Classes.Forced false S W g X₁ := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact (ht z hz).2.2.forces hs hw hc
  have h' (z) (hz : z ∈ A) := h.back.sides.inside _ (mem_image_of_mem backwards hz)
  apply (Energy.match_count h.all (fun z hz =>
    ⟨(ht z hz).1,(ht z hz).2.1,(h' z hz).1,(h' z hz).2⟩)).trans
  apply Energy.press b (hs.trans hu) (hw.trans hu) (Subset.refl _) (Subset.refl _) hS hf
    (by norm_num : (0:ℝ) < 1)
  · intro a
    exact (hm a).trans_eq (by ring)
  · have := b.scale_pos
    rw [one_pow,div_one]
    exact b.energy.trans (by gcongr; norm_num)

lemma high (h : Good P H A) (hs : S ⊆ U) (hu : U ⊆ P) (hw : W ⊆ U)
    (hv : V ⊆ U) (hv' : V' ⊆ U)
    (hc : ∀ x ∈ S, ∀ y ∈ S, X₁ x = X₁ y)
    (hS : P.card * Z^2 ≤ S.card * H)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card * Z^8)
    (hr : 0 < r) (hh : r*Z^8 ≤ H) (hi : ((V'.image X₁).card:ℝ) ≤ r)
    (hd : ∀ b, ((Classes.bin V X₁ b).card:ℝ) ≤ P.card/(r*Z^16))
    (ht : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.1 ∈ W ∧ z.1.2 ∈ V ∧ z.2.2 ∈ V' ∧
      MovesClass U X₁ (ofPair z)) :
    (A.card:ℝ) ≤ Classes.pay P C S.card/Z := by
  have b := j.board h
  have hf (g) (hg : g ∈ A.image ofPair) : MovesClass U X₁ g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact (ht z hz).2.2.2.2
  have hz := j.zp
  apply (Energy.match_count h.all (fun z hz =>
    ⟨(ht z hz).1,(ht z hz).2.1,(ht z hz).2.2.1,(ht z hz).2.2.2.1⟩)).trans
  apply Energy.press b (hs.trans hu) (hw.trans hu) (hv.trans hu) (hv'.trans hu) hS
    (fun g hg => (hf g hg).forces hs hw hc) (by positivity : 0 < Z^4)
  · intro a
    exact (hm a).trans_eq (by field_simp)
  exact Energy.back_energy b (hv'.trans hu) (hv.trans hu) hr hh hi hd
    (fun g hg => (hf g hg).inverse (b.unit g hg) hv' hv)

end Contest
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

set_option linter.unusedSectionVars false

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {α : Type} [DecidableEq α] [Nonempty α] {X₁ : ℂ → α} {r : ℝ} {G : Finset Motion}

lemma bin_cap {E : Finset ℂ} (hM : 0 ≤ M)
    (h : ∀ x ∈ U, freq E X₁ (X₁ x) ≤ M) (hs : U ⊆ E) (a : α) :
    ((Classes.bin U X₁ a).card:ℝ) ≤ M := by
  obtain he|⟨x,hx⟩ := eq_empty_or_nonempty (Classes.bin U X₁ a)
  · rw [he,card_empty,Nat.cast_zero]; exact hM
  obtain ⟨hx',rfl⟩ := Classes.mem_bin.mp hx
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans (h x hx')

lemma Contest.cell (j : Contest P C H Z)
    (h : Both P H A) (hs : S ⊆ U) (hu : U ⊆ P) (hw : W ⊆ U) (hv : V ⊆ U)
    (hc : ∀ x ∈ S, ∀ y ∈ S, X₁ x = X₁ y)
    (hm : ∀ b, ((Classes.bin W X₁ b).card:ℝ) ≤ S.card * Z^8)
    (hr : 0 < r) (hh : r*Z^8 ≤ H) (hS : P.card * Z^8 ≤ S.card * r)
    (hd : ∀ b, ((Classes.bin V X₁ b).card:ℝ) ≤ P.card/(r*Z^16))
    (ht : ∀ z ∈ A, z.1.1 ∈ S ∧ z.1.2 ∈ V ∧ z.2.1 ∈ U ∧ z.2.2 ∈ W ∧
      MovesClass U X₁ (ofPair z) ∧ MovesClass U X₁ (ofPair (opposite z))) :
    (A.card:ℝ) ≤ 2*(Classes.pay P C S.card/Z) := by
  have hz := j.zp
  have hl : (P.card:ℝ)*Z^2 ≤ S.card*H := by
    have he : r ≤ H := (le_mul_of_one_le_right hr.le (one_le_pow₀ j.z1)).trans hh
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j.z1 (by decide))
      (Nat.cast_nonneg _)).trans (hS.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
  let W₂ := U.filter fun x => (P.card:ℝ) ≤ freq U X₁ (X₁ x)*r
  let W₀ := U \ W₂
  have hs₀ : W₀ ⊆ U := sdiff_subset
  have hs₂ : W₂ ⊆ U := filter_subset ..
  have hc₀ (a : α) : ((Classes.bin W₀ X₁ a).card:ℝ) ≤ S.card/Z^8 := by
    apply bin_cap (by positivity) _ hs₀
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have he : freq U X₁ (X₁ x)*r ≤ P.card :=
      le_of_not_ge fun h' => hx' (mem_filter.mpr ⟨hx,h'⟩)
    rw [le_div_iff₀ (by positivity : 0 < Z^8)]
    apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans hS
  have hi : ((W₂.image X₁).card:ℝ) ≤ r := by
    apply supported_card (f:=X₁) (by exact_mod_cast j.nonempty : 0 < (P.card:ℝ))
      (Nat.cast_le.mpr (card_le_card hu)) hr.le
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  rw [two_mul]
  have he (z) (hz : z ∈ A) : z.2.1 ∈ W₀ ∨ z.2.1 ∈ W₂ := by
    by_cases h' : z.2.1 ∈ W₂
    · exact Or.inr h'
    exact Or.inl (mem_sdiff.mpr ⟨(ht z hz).2.2.1,h'⟩)
  apply Classes.card_or _ _ he
  · intro B hb h'
    exact j.low (h.direct.mono hb) hs hu hs₀ hc hl hc₀ fun z hz =>
      ⟨(ht z (hb hz)).1,h' z hz,(ht z (hb hz)).2.2.2.2.1⟩
  intro B hb h'
  rw [← card_image_of_injective _ opposite_injective]
  apply j.high (h.mono hb).other hs hu hw hv hs₂ hc hl hm hr hh hi hd
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨h₁,h₂,_,h₃,_,h₄⟩ := ht z (hb hz')
  exact ⟨h₁,h₃,h₂,h' z hz',h₄⟩
end Erdos89.Small

end

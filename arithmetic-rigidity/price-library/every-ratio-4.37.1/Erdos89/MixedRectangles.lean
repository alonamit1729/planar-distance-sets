module

public import Erdos89.LargeOrders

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

def Outside (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :=
  ∀ x ∈ U, 1 < val p (X.atPt x)

def Separated (X : Axis P F b) (p : Place F.K) (U V : Finset ℂ) :=
  X.Normal p U V ∨ (X.inside p U ∧ Outside X p V) ∨ (Outside X p U ∧ X.inside p V)

lemma interior_sub (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :
    X.interior p U ⊆ U := filter_subset ..

lemma inside_sub (h : X.inside p U) (hs : S ⊆ U) : X.inside p S :=
  fun _ hx => h _ (hs hx)

lemma normal_sub (h : X.Normal p U V) (hu : U' ⊆ U) (hv : V' ⊆ V) :
    X.Normal p U' V' :=
  ⟨inside_sub h.bounded (union_subset_union hu hv),fun _ hs => h.cut _
    (product_subset_product hu hv hs)⟩

lemma Outside.sub (h : Outside X p U) (hs : S ⊆ U) : Outside X p S :=
  fun _ hx => h _ (hs hx)

lemma Separated.sub (h : Separated X p U V) (hu : U' ⊆ U) (hv : V' ⊆ V) :
    Separated X p U' V' := by
  rcases h with h|⟨hi,ho⟩|⟨ho,hi⟩
  · exact .inl (normal_sub h hu hv)
  · exact .inr (.inl ⟨inside_sub hi hu,ho.sub hv⟩)
  · exact .inr (.inr ⟨ho.sub hu,inside_sub hi hv⟩)

lemma normal_of_distinct (hu : X.inside p U) (hv : X.inside p V)
    (hd : ∀ x ∈ U, ∀ y ∈ V, X.residue p x ≠ X.residue p y) :
    X.Normal p U V := by
  have hi : X.inside p (U ∪ V) := by
    intro x hx
    exact (mem_union.mp hx).elim (hu x) (hv x)
  refine ⟨hi,fun s hs => ?_⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact hi.unit (mem_union_left _ hx) (mem_union_right _ hy) (hd _ hx _ hy)

lemma half_in_or_out (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :
    U.card ≤ 2*(X.interior p U).card ∨ U.card ≤ 2*(U \ X.interior p U).card := by
  have := card_sdiff_add_card_eq_card (interior_sub X p U)
  omega

theorem other_coordinate (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hc : 16 < U.card) (V : Finset ℂ) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 16*U'.card ∧ V.card ≤ 16*V'.card ∧
      ∃ Y : Axis P F b, Separated Y p U' V' := by
  have hc' : (16:ℝ) < U.card := by exact_mod_cast hc
  obtain ⟨Y,hY,hf⟩ := X.ball p hu (by linarith : (1:ℝ) < U.card/16)
    (by linarith : (U.card:ℝ)/16 ≤ U.card)
  have h₁ : U.card ≤ 16*(Y.interior p U).card :=
    by exact_mod_cast (by linarith : (U.card:ℝ) ≤ 16*(Y.interior p U).card)
  have hx := Y.inside_interior p U
  have hy := Y.inside_interior p V
  rcases half_in_or_out Y p V with hv|hv
  · rcases half_in_or_out Y p U with hw|hw
    · have hf' (i) : 4*((Y.interior p U).filter fun x => Y.residue p x = i).card ≤
          (Y.interior p U).card := by
        have ht := hf i
        unfold freq at ht
        have hs : (U.card:ℝ) ≤ 2*(Y.interior p U).card := by exact_mod_cast hw
        exact_mod_cast (by linarith : (4:ℝ)*((Y.interior p U).filter
          fun x => Y.residue p x = i).card ≤ (Y.interior p U).card)
      obtain ⟨B,hb,A,ha,hb',ha',hd⟩ := distinct_labels (D:=Y.interior p V) _ hf'
      exact ⟨A,ha.trans (interior_sub ..),B,hb.trans (interior_sub ..),by omega,by omega,Y,
        .inl (normal_of_distinct (inside_sub hx ha) (inside_sub hy hb)
          fun _ hx _ hy => (hd _ hy _ hx).symm)⟩
    exact ⟨_,sdiff_subset,_,interior_sub Y p V,by omega,by omega,Y,
      .inr (.inr ⟨fun _ hx => Axis.outside hx,hy⟩)⟩
  exact ⟨_,interior_sub Y p U,_,sdiff_subset,h₁,by omega,Y,
    .inr (.inl ⟨hx,fun _ hx => Axis.outside hx⟩)⟩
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

def shells (U V : Finset ℂ) (X₀ : FinitePlace.Axes P F colors) (places : β → Place F.K)
    (x : ℂ) (j : β × Bool) :=
  if Outside (X₀ j) (places j.1) U ∧ (X₀ j).inside (places j.1) V
    then (X₀ j).shell (places j.1) x else 0

lemma shell_mark (X₀ : FinitePlace.Axes P F colors) (places : β → Place F.K)
    (hz : z ∈ all P) (hs : z.1 ∈ U ×ˢ V) (ht : z.2 ∈ U ×ˢ V) :
    shells U V X₀ places z.2.1 - shells U V X₀ places z.1.1 =
      fun j => if Outside (X₀ j) (places j.1) U ∧ (X₀ j).inside (places j.1) V
        then (val (places j.1) ((X₀ j).coeff (X₀ j) (ofPair z))).log else 0 := by
  funext j
  simp only [Pi.sub_apply,shells]
  split
  · rename_i h
    exact (X₀ j).outer_mark hz (h.1 _ (mem_product.mp hs).1) (h.2 _ (mem_product.mp hs).2)
      (h.1 _ (mem_product.mp ht).1) (h.2 _ (mem_product.mp ht).2)
  · exact sub_zero _

lemma freeze_side (a : Stage P C H R Y J N K Q Z) (r : Room K Z B)
    (X₀ : FinitePlace.Axes P F colors) (places : β → Place F.K) (hu : U ⊆ P) (hv : V ⊆ P)
    (hh : 3*(P.card:ℝ)^2 ≤ R*U.card*V.card) :
    ∃ U' ⊆ U, ((U'.image (shells U V X₀ places)).card:ℝ) ≤ Y^8 ∧
      2*U.card ≤ 3*U'.card := by
  let f := shells U V X₀ places
  let h := weighty P f (Y^8)
  let D := U.filter fun x => ¬ h x
  have hd : D ⊆ P := (filter_subset ..).trans hu
  have hc : R*D.card*V.card < (P.card:ℝ)^2 := by
    by_contra! hb
    rw [mul_assoc,← Nat.cast_mul,← card_product] at hb
    obtain ⟨A,hA,h1,h2,hc⟩ := a.compare
      ((Tiled.rect _ _).mono (a.large.trans (a.budget r))) (product_subset_product hd hv) hb
    have h₁ : ∀ z ∈ A, z.1 ∈ U ×ˢ V :=
      fun _ hz => product_subset_product (filter_subset ..) (Subset.refl _) (h1 _ hz)
    have h₂ : ∀ z ∈ A, z.2 ∈ U ×ˢ V :=
      fun _ hz => product_subset_product (filter_subset ..) (Subset.refl _) (h2 _ hz)
    refine hc.not_ge (rare_cost a.toRegular hA.direct a.base
      ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) f
      (fun _ hz => (mem_filter.mp (mem_product.mp (h1 _ hz)).1).2) ?_)
    intro z hz w hw he
    unfold f
    rw [shell_mark X₀ places (hA.direct.all hz) (h₁ z hz) (h₂ z hz),
      shell_mark X₀ places (hA.direct.all hw) (h₁ w hw) (h₂ w hw),he]
  refine ⟨U.filter h,filter_subset ..,?_,?_⟩
  · apply le_trans _ (occupied_card a.nonempty f (pow_nonneg a.yp.le 8))
    exact Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr fun _ hx =>
      weighty.mem (mem_filter.mp hx).2 (hu (mem_filter.mp hx).1)))
  · have h₁ : 3*D.card < U.card := by
      by_contra! h'
      have hp := a.rp
      have he : (U.card:ℝ) ≤ 3*D.card := by exact_mod_cast h'
      have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le)
        (Nat.cast_nonneg V.card)
      linarith
    have h₂ : (U.filter h).card + D.card = U.card := card_filter_add_card_filter_not h
    omega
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

open Classes (bin_sub bin_sum)

variable {α : Type} [DecidableEq α]

theorem fiber_rectangle (a : Stage P C H R Y J N K Q Z) (r : Room K Z B)
    (hu : U ⊆ P) (hv : V ⊆ P) (f g : ℂ → α)
    (hf : ((U.image f).card:ℝ) ≤ Y^8) (hg : ((V.image g).card:ℝ) ≤ Y^8)
    (hh : (P.card:ℝ)^2 ≤ R*U.card*V.card) :
    ∃ t ∈ U.image f ×ˢ V.image g,
      Bed P (Classes.bin U f t.1) (Classes.bin V g t.2) (U.image f ×ˢ V.image g)
        (fun j => Classes.bin U f j.1 ×ˢ Classes.bin V g j.2) C H K Q Z := by
  refine a.select r ?_ ?_ (fun _ _ => (bin_sub ..).trans hu) (fun _ _ => (bin_sub ..).trans hv) ?_
  · rw [card_product,Nat.cast_mul]
    exact (mul_le_mul hf hg (Nat.cast_nonneg _) (by positivity)).trans
      ((pow_add Y 8 8).symm.le.trans (a.toJ (by decide)))
  · intro i _ j _ hn
    refine disjoint_left.mpr fun z hi hj => hn ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    obtain ⟨h₃,h₄⟩ := mem_product.mp hj
    exact Prod.ext ((Classes.mem_bin.mp h₁).2.symm.trans (Classes.mem_bin.mp h₃).2)
      ((Classes.mem_bin.mp h₂).2.symm.trans (Classes.mem_bin.mp h₄).2)
  · rw [sum_product]
    simp only [← mul_sum,bin_sum,← sum_mul,mul_assoc]
    rwa [← mul_assoc]

def Usable (U V : Finset ℂ) (places : β → Place F.K) (colors : β → Bool) (T : ℝ) :=
  ∃ X : FinitePlace.Axes P F colors,
    (∀ j, (X j).Normal (places j.1) U V) ∧
    ((U.image (FinitePlace.Axes.pattern places X)).card:ℝ) ≤ T

lemma bin_nonempty {f : ℂ → α} {a : α} (h : a ∈ U.image f) : (Classes.bin U f a).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,Classes.mem_bin.mpr ⟨hx,rfl⟩⟩

theorem many_patterns (a : Stage P C H R Y J N K Q Z)
    (ip : Function.Injective (prime ∘ places))
    (r : JointRoom (FinitePlace.system places ip) K Q Z B M k m)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal:ℝ) ≤ B)
    (hu : U ⊆ P) (hv : V ⊆ P) (f g : ℂ → α)
    (hf : ((U.image f).card:ℝ) ≤ Y^8) (hg : ((V.image g).card:ℝ) ≤ Y^8)
    (hh : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ U.image f, ∀ j ∈ V.image g,
      Usable (P:=P) (Classes.bin U f i) (Classes.bin V g j) places colors T) :
    ∏ i, (prime (places i):ℝ) ≤ M^9204*T := by
  obtain ⟨t,ht,bed⟩ := fiber_rectangle a r.toRoom hu hv f g hf hg hh
  obtain ⟨X,hX,hc'⟩ := h _ (mem_product.mp ht).1 _ (mem_product.mp ht).2
  refine (FinitePlace.Axes.test ip bed r hX hc ?_).trans
    (mul_le_mul_of_nonneg_left hc' (by positivity))
  intro i hi
  obtain ⟨X',hX',_⟩ := h _ (mem_product.mp hi).1 _ (mem_product.mp hi).2
  exact ⟨X',fun j => (hX' j).cut⟩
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

lemma normal_other (h : X.Normal p U V) : X.Normal p V U := by
  refine ⟨by rw [union_comm]; exact h.bounded,?_⟩
  intro s hs
  have hh := h.cut s.swap (mem_product.mpr ⟨(mem_product.mp hs).2,(mem_product.mp hs).1⟩)
  unfold Axis.delta at hh ⊢
  rw [← neg_sub,Valuation.map_neg]
  exact hh

structure Divided (U V : Finset ℂ) (X₀ : FinitePlace.Axes P F colors)
    (places : β → Place F.K) : Prop where
  first : ∀ i, (X₀ (i,false)).inside (places i) U ∧ Outside (X₀ (i,false)) (places i) V
  second : ∀ i, Separated (X₀ (i,true)) (places i) U V

lemma frozen_outer (hu : U' ⊆ U) (hv : V' ⊆ V) (hn : V'.Nonempty)
    (j : β × Bool) (h : (X₀ j).inside (places j.1) U ∧ Outside (X₀ j) (places j.1) V)
    {q : β × Bool → ℤ} (hq : ∀ x ∈ V', shells V U X₀ places x = q) :
    ∃ Z : Axis P F (side j.2 (colors j.1)), Z.Normal (places j.1) U' V' ∧
      ∀ x ∈ U', ∀ y ∈ U', Z.residue (places j.1) x = Z.residue (places j.1) y := by
  refine (X₀ j).constant_outer (q:=q j) hn (h.2.sub hv) (inside_sub h.1 hu) ?_
  intro x hx
  have he := congrFun (hq x hx) j
  simpa only [shells,if_pos (And.intro h.2 h.1)] using he

theorem Divided.fixed (h : Divided U V X₀ places)
    (hu : U' ⊆ U) (hv : V' ⊆ V) (hn : U'.Nonempty) (hm : V'.Nonempty)
    {q r : β × Bool → ℤ} (hq : ∀ x ∈ U', shells U V X₀ places x = q)
    (hr : ∀ x ∈ V', shells V U X₀ places x = r) :
    Usable (P:=P) U' V' places colors 1 := by
  have hx (j : β × Bool) : ∃ Z : Axis P F (side j.2 (colors j.1)), Z.Normal (places j.1) U' V' ∧
      (j.2 = false → ∀ x ∈ U', ∀ y ∈ U', Z.residue (places j.1) x = Z.residue (places j.1) y) := by
    obtain ⟨i,c⟩ := j
    cases c
    · obtain ⟨Z,hZ,hc⟩ := frozen_outer hu hv hm (i,false) (h.first i) hr
      exact ⟨Z,hZ,fun _ => hc⟩
    · have h' : ∃ Z : Axis P F (side true (colors i)), Z.Normal (places i) U' V' := by
        rcases h.second i with ht|ht|ht
        · exact ⟨_,normal_sub ht hu hv⟩
        · obtain ⟨Z,hZ,_⟩ := frozen_outer hu hv hm (i,true) ht hr
          exact ⟨Z,hZ⟩
        · obtain ⟨Z,hZ,_⟩ := frozen_outer hv hu hn (i,true) ⟨ht.2,ht.1⟩ hq
          exact ⟨Z,normal_other hZ⟩
      obtain ⟨Z,hZ⟩ := h'
      exact ⟨Z,hZ,by simp⟩
  choose Z hz hc using hx
  refine ⟨Z,hz,?_⟩
  rw [Nat.cast_le_one,card_le_one]
  intro x hx y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact funext fun i => hc (i,false) rfl _ hx' _ hy'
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

variable {β : Type} [DecidableEq β] [Fintype β] {places : β → Place F.K}
    {colors : β → Bool} {X₀ : FinitePlace.Axes P F colors}

theorem Divided.bound (h : Divided U V X₀ places)
    (a : Stage P C H R Y J N K Q Z)
    (ip : Function.Injective (prime ∘ places))
    (r : JointRoom (FinitePlace.system places ip) K Q Z B M k m)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal:ℝ) ≤ B)
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hh : 3*(P.card:ℝ)^2 ≤ R*U.card*V.card) :
    ∏ i, (prime (places i):ℝ) ≤ M^9204 := by
  obtain ⟨U',hu',h₁,hc₁⟩ := freeze_side a r.toRoom X₀ places hu hv hh
  obtain ⟨V',hv',h₂,hc₂⟩ := freeze_side a r.toRoom X₀ places hv hu (by linarith)
  have ht : (P.card:ℝ)^2 ≤ R*U'.card*V'.card := by
    have hU : 2*(U.card:ℝ) ≤ 3*U'.card := by exact_mod_cast hc₁
    have hV : 2*(V.card:ℝ) ≤ 3*V'.card := by exact_mod_cast hc₂
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul hU hV (by positivity) (by positivity)) a.rp.le
    nlinarith [sq_nonneg (P.card:ℝ)]
  rw [← mul_one (M^9204)]
  refine many_patterns (colors:=colors) a ip r hc (hu'.trans hu) (hv'.trans hv) _ _ h₁ h₂ ht ?_
  intro x hx y hy
  exact h.fixed ((Classes.bin_sub ..).trans hu') ((Classes.bin_sub ..).trans hv')
    (bin_nonempty hx) (bin_nonempty hy) (q:=x) (r:=y)
    (fun _ h => (Classes.mem_bin.mp h).2) (fun _ h => (Classes.mem_bin.mp h).2)

theorem one_pattern (a : Stage P C H R Y J N K Q Z)
    (ip : Function.Injective (prime ∘ places))
    (r : JointRoom (FinitePlace.system places ip) K Q Z B M k m)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal:ℝ) ≤ B)
    (hu : U ⊆ P) (hv : V ⊆ P) (hh : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (hx : ∀ j, (X₀ j).Normal (places j.1) U V) :
    ∏ i, (prime (places i):ℝ) ≤ M^9204*((U.image (FinitePlace.Axes.pattern places X₀)).card:ℝ) := by
  have hb (S : Finset ℂ) : ((S.image (fun _ => ())).card:ℝ) ≤ Y^8 := by
    refine le_trans ?_ (one_le_pow₀ a.yp₁)
    rw [Nat.cast_le_one,card_le_one]
    exact fun _ _ _ _ => Subsingleton.elim .. 
  refine many_patterns (colors:=colors) a ip r hc hu hv _ _ (hb U) (hb V) hh ?_
  intro i _ j _
  exact ⟨X₀,fun j => normal_sub (hx j) (Classes.bin_sub ..) (Classes.bin_sub ..),
    Nat.cast_le.mpr (card_le_card (image_subset_image (Classes.bin_sub ..)))⟩

abbrev atList (ps : ι → Place F.K) (O : Finset ι) : O → Place F.K := fun i => ps i

structure Campaign (P : Finset ℂ) (I : Finset ι) (ps : ι → Place F.K)
    (C H R Y J N K Q Z B M : ℝ) (k m n : ℕ) : Prop where
  stage : Stage P C H R Y J N K Q Z
  ip : Set.InjOn (prime ∘ ps) ↑I
  norm : ∀ i ∈ I, (Ideal.absNorm (ps i).asIdeal:ℝ) ≤ B
  joint : ∀ O ⊆ I, O.card ≤ n → ∀ ip : Function.Injective (prime ∘ atList ps O),
    JointRoom (FinitePlace.system (atList ps O) ip) K Q Z B M k m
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

variable {α : Type*} {L : Finset α} {f : ι → ℕ} {q : α → ι → Prop}

lemma crowded (hu : 0 < u) (hi : 0 < (I.card:ℝ))
    (h : ∀ i ∈ I, (L.card:ℝ) ≤ u*((L.filter fun x => q x i).card:ℝ)) :
    ∃ A ⊆ L, (L.card:ℝ) ≤ 2*u*A.card ∧
      ∀ x ∈ A, (I.card:ℝ)/(2*u) ≤ (I.filter (q x)).card := by
  let B := fun x => (I.card:ℝ)/(2*u) ≤ (I.filter (q x)).card
  refine ⟨L.filter B,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Spatial.swap_counts L I q,
    ← sum_filter_add_sum_filter_not L B] at hh
  have hh₁ : ∑ x ∈ L.filter B, ((I.filter (q x)).card:ℝ) ≤
      ((L.filter B).card:ℝ)*I.card := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)
  have hh₂ : ∑ x ∈ L.filter (fun x => ¬ B x), ((I.filter (q x)).card:ℝ) ≤
      (L.card:ℝ)*(I.card/(2*u)) := by
    refine (sum_le_card_nsmul _ _ _ (fun _ hx => le_of_not_ge (mem_filter.mp hx).2) :
      ∑ x ∈ L.filter (fun x => ¬ B x), ((I.filter (q x)).card:ℝ) ≤
        (L.filter (fun x => ¬ B x)).card • (I.card/(2*u))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)
  have he := hh.trans (mul_le_mul_of_nonneg_left (add_le_add hh₁ hh₂) hu.le)
  field_simp at he
  linarith

lemma joint_intersection (hu : 0 < u) (hi : 0 < (I.card:ℝ)) (hl : 0 < (L.card:ℝ))
    (hf : Set.InjOn f ↑I) (hk : 4*u*k ≤ I.card)
    (h : ∀ i ∈ I, (L.card:ℝ) ≤ u*((L.filter fun x => q x i).card:ℝ)) :
    ∃ O ⊆ I, O.card = k ∧ (L.card:ℝ) ≤ (4*u)^(k+1)*(Classes.part L q O).card := by
  obtain ⟨A,ha,hh,hq⟩ := crowded hu hi h
  have hm : Classes.Multiplicity I f 1 := by
    intro p
    rw [Nat.cast_le_one,card_le_one]
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact hf hx hy (hx'.trans hy'.symm)
  by_contra! h'
  have he := Classes.moment_bound (A:=A) (q:=q) (m:=k) (w:=fun _ => 1)
    (by positivity : 0 ≤ (I.card:ℝ)/(4*u))
    (by positivity : 0 ≤ (L.card:ℝ)/(4*u)^(k+1)) zero_le_one hm
    (fun _ _ => zero_le_one) (show ∑ _ ∈ I, (1:ℝ) ≤ I.card by simp)
  have h₁ : ∀ O ⊆ I, Set.InjOn f ↑O → O.card = k →
      ((Classes.part A q O).card:ℝ) ≤ (L.card:ℝ)/(4*u)^(k+1)*∏ _ ∈ O, (1:ℝ) := by
    intro O ho _ hk'
    rw [prod_const_one,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ha)))
      (by positivity : 0 ≤ (4*u)^(k+1))).trans (h' O ho hk').le
  have h₂ (x) (hx : x ∈ A) : (I.card:ℝ)/(4*u)+k*1 ≤ ((I.filter (q x)).card:ℝ) := by
    refine le_trans ?_ (hq x hx)
    field_simp; linarith
  have ht := he h₁ h₂
  rw [div_pow,pow_succ] at ht
  have hp : 0 < (4*u)^k := by positivity
  field_simp at ht
  linarith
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

def Split (P U V : Finset ℂ) (p : Place F.K) :=
  ∃ (b : Bool) (X : Axis P F b) (Y : Axis P F (!b)),
    X.inside p U ∧ Outside X p V ∧ Separated Y p U V

lemma Split.sub (h : Split (F:=F) P U V p) (hu : U' ⊆ U) (hv : V' ⊆ V) :
    Split (F:=F) P U' V' p := by
  obtain ⟨b,X,Y,h₁,h₂,h₃⟩ := h
  exact ⟨b,X,Y,inside_sub h₁ hu,h₂.sub hv,h₃.sub hu hv⟩

lemma split_together (h : ∀ i ∈ O, Split (F:=F) P U V (ps i)) :
    ∃ (colors : O → Bool) (X : FinitePlace.Axes P F colors), Divided U V X (atList ps O) := by
  choose b X Y hx hy hz using fun i : O => h i i.property
  let X₀ : FinitePlace.Axes P F b := fun j =>
    match j.2 with
    | false => X j.1
    | true => Y j.1
  exact ⟨b,X₀,fun i => ⟨hx i,hy i⟩,hz⟩

lemma common_rectangle (P : Finset ℂ) (O : Finset ι) (X Y : ι → Finset ℂ) :
    let U := P.filter fun x => ∀ i ∈ O, x ∈ X i
    let V := P.filter fun y => ∀ i ∈ O, y ∈ Y i
    Classes.part (P ×ˢ P) (fun z i => z ∈ X i ×ˢ Y i) O = U ×ˢ V := by
  intros
  ext z
  simp only [Classes.part,mem_filter,mem_product]
  grind

namespace Campaign
variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
include c

lemma injective (ho : O ⊆ I) : Function.Injective (prime ∘ atList ps O) :=
  fun i j he => Subtype.ext (c.ip (ho i.property) (ho j.property) he)

lemma one (ho : O ⊆ I) (hn : O.card ≤ n) (hu : U ⊆ P) (hv : V ⊆ P)
    (hh : 3*(P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ O, Split (F:=F) P U V (ps i)) :
    Classes.prodP ps O ≤ M^9204 := by
  obtain ⟨_,X₀,hX⟩ := split_together h
  rw [Classes.prodP_all]
  exact hX.bound c.stage (c.injective ho) (c.joint _ ho hn _)
    (fun i => c.norm i (ho i.property)) hu hv hh

def contains (X Y : ι → Finset ℂ) (z : Segment) (i : ι) := z ∈ X i ×ˢ Y i

set_option maxHeartbeats 75000 in
lemma no_family (ho : O ⊆ I) (hu : 0 < u)
    (ha : 1 ≤ a) (hn : a ≤ n) (hR : 3*(4*u)^(a+1) ≤ R)
    (hbig : ∀ D ⊆ I, D.card = a → M^9204 < Classes.prodP ps D)
    (h : ∀ i ∈ O, ∃ U ⊆ P, ∃ V ⊆ P, (P.card:ℝ)^2 ≤ u*U.card*V.card ∧
      Split (F:=F) P U V (ps i)) : (O.card:ℝ) < 4*u*a := by
  by_contra! hlarge
  have h₁ := c.stage.np
  have h₂ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn' : 0 < (O.card:ℝ) := lt_of_lt_of_le (by positivity) hlarge
  choose! X hx Y hy hh hs using h
  let q := contains X Y
  have hq i (hi : i ∈ O) :
      ((P ×ˢ P).card:ℝ) ≤ u * (((P ×ˢ P).filter fun z => q z i).card:ℝ) := by
    have he : X i ×ˢ Y i ⊆ (P ×ˢ P).filter fun z => q z i :=
      fun _ h => mem_filter.mpr ⟨product_subset_product (hx i hi) (hy i hi) h,h⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card he)) hu.le)
    simpa only [card_product,Nat.cast_mul,sq,mul_assoc] using hh i hi
  obtain ⟨D,hd,hm,hc⟩ := joint_intersection (f:=prime ∘ ps) (L:=P ×ˢ P) (I:=O) (q:=q) (k:=a) hu hn'
    (by rw [card_product,Nat.cast_mul]; positivity) (c.ip.mono ho) hlarge hq
  let S := P.filter fun x => ∀ i ∈ D, x ∈ X i
  let T := P.filter fun y => ∀ i ∈ D, y ∈ Y i
  have hD (i) (hi : i ∈ D) : Split (F:=F) P S T (ps i) :=
    (hs i (hd hi)).sub (fun _ h => (mem_filter.mp h).2 i hi)
      (fun _ h => (mem_filter.mp h).2 i hi)
  apply (hbig D (hd.trans ho) hm).not_ge
  apply c.one (hd.trans ho) (hm.le.trans hn) (filter_subset ..) (filter_subset ..) _ hD
  unfold q contains at hc
  rw [common_rectangle,card_product,card_product,Nat.cast_mul,Nat.cast_mul] at hc
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)).trans
    (by rw [← mul_assoc,← mul_assoc]; gcongr)

end Campaign
end Erdos89.Small

end

module

public import Erdos89.ForcedEnergy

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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

def pay (P : Finset ℂ) (C : ℝ) (m : ℝ) := C*L P.card*(P.card:ℝ)^2*m

def work (o : Bool) (G : Finset Motion) (A E : Finset ℂ) :=
  ∑ g ∈ G, rep o A E g * rep o E E g

def pile (E : Finset ℂ) (Y : ℂ → β) (m Z : ℝ) :=
  E.filter fun x => m/Z^10 ≤ (bin E Y (Y x)).card

lemma pay_id (P : Finset ℂ) (C : ℝ) : pay P C P.card = Local.scale P C := by
  unfold pay Local.scale; ring

lemma work_nn (o : Bool) (G : Finset Motion) (A E : Finset ℂ) : 0 ≤ work o G A E :=
  sum_nonneg fun _ _ => mul_nonneg (rep_nn ..) (rep_nn ..)

lemma pile_sum (E : Finset ℂ) (Y : ℂ → β) (m Z : ℝ) :
    ∑ b ∈ (E.image Y).filter (fun b => m/Z^10 ≤ (bin E Y b).card),
      ((bin E Y b).card:ℝ) = (pile E Y m Z).card := by
  unfold bin pile
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  congr 2
  exact filter_congr fun x hx => by simp [bin,mem_image_of_mem Y hx]

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma pay_nn (h : 0 ≤ M) : 0 ≤ pay P C M := by
  have := v.cp; have := v.lpos
  unfold pay; positivity

lemma pay_mono {m : ℝ} (h : M ≤ m) : pay P C M ≤ pay P C m := by
  have := v.cp; have := v.lpos
  unfold pay; gcongr

lemma work_bound {a b : ℝ}
    (ha : ∑ g ∈ G, rep o A E g^2 ≤ a) (hb : ∑ g ∈ G, rep o E E g^2 ≤ b)
    (hm : a*b ≤ (256*pay P C A.card/Z^2)^2) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have := v.pay_nn (Nat.cast_nonneg A.card)
  exact le_of_sq_le_sq ((weight_cs ha hb).trans hm) (by positivity)

lemma pile_bound (he : E ⊆ U)
    (hb : ∀ b, ((bin E Y b).card:ℝ) ≤ A.card)
    (hp : ((pile E Y A.card Z).card:ℝ) ≤ P.card/Z^4) :
    ∑ b ∈ E.image Y, (bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤
      P.card * (2*(A.card:ℝ)/Z^4) := by
  have hz := v.zp
  let p := fun b => (A.card:ℝ)/Z^10 ≤ (bin E Y b).card
  let u := fun b => ((bin E Y b).card:ℝ)
  have hh : ∑ b ∈ (E.image Y).filter p, u b ≤ P.card/Z^4 := (pile_sum ..).le.trans hp
  have hl : ∑ b ∈ (E.image Y).filter (fun b => ¬p b), u b ≤ P.card :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
      ((bin_sum ..).le.trans (v.size he))
  rw [← sum_filter_add_sum_filter_not (E.image Y) p]
  calc
    _ ≤ (∑ b ∈ (E.image Y).filter p, u b)*(A.card:ℝ) +
        (∑ b ∈ (E.image Y).filter (fun b => ¬p b), u b)*(A.card/Z^5) := by
      rw [sum_mul,sum_mul]
      refine add_le_add (sum_le_sum fun b _ => ?_) (sum_le_sum fun b h => ?_)
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [sqrt_le_iff,sq]
        exact ⟨Nat.cast_nonneg _,mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)⟩
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        refine (mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp h).2)
          (Nat.cast_nonneg A.card (α:=ℝ))).trans ?_
        exact le_of_eq (by field_simp)
    _ ≤ P.card/Z^4*A.card + P.card*(A.card/Z^4) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
        (mul_le_mul hl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (pow_le_pow_right₀ v.z1 (by decide))) (by positivity) (Nat.cast_nonneg _))
    _ = _ := by ring

end Board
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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

namespace Board
variable (v : Board P U C Z w H o G)
include v

lemma small_forced (ha : A ⊆ E) (he : E ⊆ U)
    (hb : ∀ b, ((bin E Y b).card:ℝ) ≤ A.card)
    (hp : ((pile E Y A.card Z).card:ℝ) ≤ P.card/Z^4)
    (hg : ∀ g ∈ G, Forced o A E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hz := v.zp; have hc := v.cp; have hl := v.lpos; have hn := v.np
  have hh := v.pile_bound he hb hp
  refine v.work_bound (v.one_target (ha.trans he) he hg (by positivity) hh) (v.rep_energy he) ?_
  unfold Local.scale pay
  calc
    _ = (128*(C*L P.card*(P.card:ℝ)^2*A.card)/Z^2)^2 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

lemma nonunit_full (he : E ⊆ U)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 64*Local.scale P C/w^80 := by
  have hw := v.wp
  exact (v.two_forced he hg (by positivity) hx hy).trans (le_of_eq (by unfold Local.scale; ring))

set_option maxRecDepth 8192 in
lemma nonunit_pair (ha : A ⊆ E) (he : E ⊆ U) (hs : (P.card:ℝ) ≤ A.card*w^210)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hz := v.zp; have hc := v.cp; have hl := v.lpos; have hn := v.np; have hw := v.wp
  have hh : ∀ g ∈ G, Forced o A E g Y := by
    intro g h
    obtain ⟨b,hb⟩ := (hg g h).2
    exact ⟨b,fun _ hx => hb _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)⟩
  have hq : √(A.card * ((P.card:ℝ)/w^80)) ≤ A.card*w^65 := by
    refine sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw.le _),?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
      (by positivity : 0 ≤ w^80)) (Nat.cast_nonneg _)) ?_
    exact le_of_eq (by field_simp)
  refine v.work_bound (v.forced_simple (ha.trans he) he hh (by positivity) hy)
    (v.nonunit_full he hx hy hg) ?_
  calc
    _ ≤ (64*C*L P.card*A.card*P.card*(A.card*w^65)) *
        (64*Local.scale P C/w^80) := by have := v.scale_pos; gcongr
    _ = (64*pay P C A.card)^2/w^15 := by unfold Local.scale pay; field_simp
    _ ≤ (256*pay P C A.card)^2/(Z^2)^2 := by
      have := v.pay_nn (Nat.cast_nonneg A.card)
      have hf : (Z^2)^2 ≤ w^15 := by
        rw [← pow_mul]; exact (v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide))
      exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity) hf
    _ = _ := (div_pow _ _ _).symm

end Board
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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

def tax (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (g : Motion) :=
  ∑ a ∈ A.image X, ∑ b ∈ E.image Y, due o (bin A X a) (bin E Y b) g

lemma tax_nonneg (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (g : Motion) :
    0 ≤ tax o A E X Y g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => due_nn ..

lemma due_sum (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (g : Motion)
    (σ : α → β) :
    ∑ a ∈ A.image X, due o (bin A X a) (bin E Y (σ a)) g ≤ tax o A E X Y g := by
  refine sum_le_sum fun a _ => ?_
  by_cases h : σ a ∈ E.image Y
  · exact single_le_sum (f:=fun b => due o (bin A X a) (bin E Y b) g)
      (fun _ _ => due_nn ..) h
  · have hh : bin E Y (σ a) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact h (mem_image.mpr ⟨x,(mem_bin.mp hx).1,(mem_bin.mp hx).2⟩)
    have he (D : Finset ℂ) : due o D ∅ g = 0 := by simp [due,charge]
    rw [hh,he]
    exact sum_nonneg fun _ _ => due_nn ..

theorem Board.tax_bound (v : Board P U C Z w H o G) (ha : A ⊆ U) (he : E ⊆ U)
    (X : ℂ → α) (Y : ℂ → β) :
    (∑ g ∈ G, tax o A E X Y g) ≤ 64*C*L P.card*(P.card:ℝ)^2 := by
  unfold tax
  rw [sum_comm]
  have hc := v.cp; have hl := v.lpos
  calc
    _ ≤ ∑ a ∈ A.image X, ∑ b ∈ E.image Y,
        64*C*L P.card*((bin A X a).card*(bin E Y b).card) := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun b _ => v.due_total ((bin_sub _ _ _).trans ha) ((bin_sub _ _ _).trans he)
    _ = 64*C*L P.card*((A.card:ℝ)*E.card) := by
      simp_rw [← mul_sum,bin_sum]
      rw [← sum_mul,bin_sum]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (v.size ha) (v.size he)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

def Aligns (o : Bool) (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β)
    (g : Motion) (σ : α → β) :=
  ∀ x ∈ hit o A E g, Y (send o g x) = σ (X x)

variable {σ : α → β}

lemma Aligns.sum (h : Aligns o A E X Y g σ) :
    (∑ a ∈ A.image X, num o (bin A X a) (bin E Y (σ a)) g) = num o A E g := by
  have hh : (hit o A E g).image X ⊆ A.image X := image_mono _ (filter_subset _ _)
  have he (a) : hit o (bin A X a) (bin E Y (σ a)) g =
      (hit o A E g).filter fun x => X x = a := by
    ext x
    simp only [hit,mem_filter,mem_bin]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
      fun ⟨he,hx⟩ => ⟨⟨he.1,hx⟩,he.2,(h _ (mem_filter.mpr he)).trans (congrArg _ hx)⟩⟩
  simp only [num,he]
  exact freq_sum (fun _ h => hh (mem_image_of_mem _ h))

def area (A E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (σ : α → β) :=
  ∑ a ∈ A.image X, √((bin A X a).card*(bin E Y (σ a)).card:ℝ)

lemma Aligns.sqrt (h : Aligns o A E X Y g σ) :
    num o A E g ≤ 2*(A.image X).card + √(tax o A E X Y g * area A E X Y σ) := by
  let p := fun a => due o (bin A X a) (bin E Y (σ a)) g
  let q := fun a => √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
  have hp (a) : 0 ≤ p a := due_nn ..
  have hq (a) : 0 ≤ q a := sqrt_nonneg _
  have hb (a) : num o (bin A X a) (bin E Y (σ a)) g ≤ 2 + √(p a)*√(q a) := by
    rw [← Real.sqrt_mul (hp a)]
    rw [show p a * q a = _ from (due_eq _ _ _ _).symm,sqrt_sq (rep_nn ..),add_comm]
    exact num_le_rep ..
  rw [← h.sum]
  refine (sum_le_sum (fun a _ => hb a)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ)]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  have hh := sum_mul_sq_le_sq_mul_sq (A.image X) (fun a => √(p a)) (fun a => √(q a))
  simp only [sq_sqrt (hp _),sq_sqrt (hq _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (due_sum o A E X Y g σ) (sum_nonneg fun _ _ => hq _))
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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

variable {σ : α → β}

def relation (E : Finset ℂ) (X : ℂ → α) (Y : ℂ → β) (σ : α → β) :=
  (E ×ˢ E).filter fun p => σ (X p.1) = Y p.2

lemma area_sq (ha : A ⊆ E) (X : ℂ → α) (Y : ℂ → β) (σ : α → β) :
    area A E X Y σ ^ 2 ≤ (A.image X).card * ((relation E X Y σ).card:ℝ) := by
  apply le_trans sq_sum_le_card_mul_sum_sq
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he (a : α) :
      bin A X a ×ˢ bin E Y (σ a) ⊆ (relation E X Y σ).filter (fun p => X p.1 = a) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := mem_bin.mp hx
    obtain ⟨hy,hy'⟩ := mem_bin.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,hy⟩,by rw [hx',hy']⟩,hx'⟩
  have hh := sum_le_sum (s:=A.image X) (fun a _ => card_le_card (he a))
  rw [sum_card_fiberwise_eq_card_filter] at hh
  have ht := hh.trans (card_filter_le _ _)
  simp_rw [sq_sqrt (by positivity : 0 ≤ ((bin A X _).card:ℝ)*(bin E Y _).card)]
  simpa only [card_product,Nat.cast_sum,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr ht

lemma Aligns.cost (h : Aligns o A E X Y g σ) (ha : A ⊆ E)
    (hn : 0 < N) (hz : 0 < Z) (hr : 0 < r)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (ht : ((relation E X Y σ).card:ℝ) ≤ N^2/(r*Z^200)) :
    num o A E g ^ 2 ≤ 4*(r*Z^10)*num o E E g + tax o A E X Y g*(N/Z^95) := by
  have hw : area A E X Y σ ≤ N/Z^95 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (area_sq ha X Y σ).trans ((mul_le_mul hs ht
      (Nat.cast_nonneg _) (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  have hn' := num_nn o A E g
  have hn'' := num_mono (B:=E) ha Subset.rfl o g
  have hp := tax_nonneg o A E X Y g
  have hq : 0 ≤ area A E X Y σ := sum_nonneg fun _ _ => sqrt_nonneg _
  let x := tax o A E X Y g * area A E X Y σ
  have hh : 2*num o A E g * √x ≤ num o A E g ^ 2 + x := by
    have he : 0 ≤ x := mul_nonneg hp hq
    nlinarith [sq_sqrt he,sq_nonneg (num o A E g-√x)]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left h.sqrt hn',hh,mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul hs hn'' hn' (by positivity)]

lemma pile_card (hr : 0 < r) (hz : 0 < Z) (hn : 0 < N)
    (hm : (E.card:ℝ) ≤ N) (X : ℂ → α) :
    (((pile E X (N/r) Z).image X).card:ℝ) ≤ r*Z^10 := by
  have he : ((pile E X (N/r) Z).image X).card * (N/r/Z^10) ≤ (E.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (bin_sum E X).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (image_mono X
      (filter_subset (fun x => N/r/Z^10 ≤ (bin E X (X x)).card) E))
      (fun _ _ _ => Nat.cast_nonneg _))
    refine sum_le_sum fun a ha => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  apply le_of_mul_le_mul_right _ (show 0 < N/r/Z^10 by positivity)
  exact (he.trans hm).trans (le_of_eq (by field_simp))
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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
lemma low_cost (ha : A ⊆ E) (he : E ⊆ U)
    (hr : 0 < r) (hH : r*Z^200 ≤ H)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (h : ∀ g ∈ G, ∃ σ, Aligns o A E X Y g σ ∧
      ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)) :
    ∑ g ∈ G, num o A E g^2 ≤ 576*Local.scale P C/Z^95 := by
  have hz := v.zp; have hc := v.cp; have hl := v.lpos; have hn := v.np
  have hh (g) (hg : g ∈ G) :
      num o A E g^2 ≤ 4*(r*Z^10)*num o U U g + tax o A E X Y g*(P.card/Z^95) := by
    obtain ⟨σ,hg₁,hg₂⟩ := h _ hg
    exact (hg₁.cost ha hn hz hr hs hg₂).trans (add_le_add
      (mul_le_mul_of_nonneg_left (num_mono he he _ _) (by positivity)) le_rfl)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have ht := v.tax_bound (ha.trans he) he X Y
  have hs := v.scale_pos
  have hm := ((le_div_iff₀ v.hp).mpr v.singletons).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hH)
  calc
    _ ≤ 4*(r*Z^10)*(128*Local.scale P C/(r*Z^200)) +
        64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^95) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = 512*Local.scale P C/Z^190 + 64*Local.scale P C/Z^95 := by
      unfold Local.scale; field_simp; ring
    _ ≤ 512*Local.scale P C/Z^95 + 64*Local.scale P C/Z^95 := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ v.z1 (by decide))) le_rfl
    _ = _ := by ring

lemma heavy_cs (ha : A ⊆ E) (he : E ⊆ U) (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (h : ∑ g ∈ G, rep o A E g ^ 2 ≤ 512*Local.scale P C/Z^12) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hs := v.scale_pos; have hz := v.zp
  have hl := v.lpos; have hc := v.cp
  have hh : pay P C P.card/Z^4 ≤ pay P C A.card := by
    unfold pay; rw [mul_div_assoc]; gcongr
  rw [pay_id] at hh
  refine v.work_bound h (v.rep_energy he) ?_
  calc
    _ ≤ (256*(Local.scale P C/Z^4)/Z^2)^2 := by
      field_simp <;> norm_num
    _ ≤ _ := by gcongr

lemma low_work (ha : A ⊆ E) (he : E ⊆ U)
    (hr : 0 < r) (hH : r*Z^200 ≤ H)
    (hp : (P.card:ℝ)/Z^4 ≤ A.card)
    (hs : ((A.image X).card:ℝ) ≤ r*Z^10)
    (h : ∀ g ∈ G, ∃ σ, Aligns o A E X Y g σ ∧
      ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)) :
    work o G A E ≤ 256*pay P C A.card/Z^2 := by
  have hz := v.zp; have hs' := v.scale_pos
  refine v.heavy_cs ha he hp ((sum_le_sum (fun _ _ => pow_le_pow_left₀
    (rep_nn ..) (rep_le ..) 2)).trans ((v.low_cost ha he hr hH hs h).trans ?_))
  rw [div_le_div_iff₀ (by positivity : 0 < Z ^ 95) (by positivity : 0 < Z ^ 12)]
  have hq : 576 * Z^12 ≤ 512 * Z^95 := by
    calc
      _ ≤ 512 * Z * Z^12 := by gcongr; linarith [v.base]
      _ = 512 * Z^13 := by ring
      _ ≤ _ := by gcongr; exact v.z1; norm_num
  linarith [mul_le_mul_of_nonneg_right hq hs'.le]

end Board
end Erdos89.Classes

end

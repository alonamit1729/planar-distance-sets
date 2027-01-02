module

public import Erdos89.ListCharge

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

def rep (o : Bool) (A B : Finset ℂ) (g : Motion) : ℝ :=
  if 2 ≤ num o A B g then num o A B g else 0

lemma rep_nn (o : Bool) (A B : Finset ℂ) (g : Motion) : 0 ≤ rep o A B g := by
  unfold rep; split
  · exact num_nn ..
  · exact le_rfl

lemma rep_le (o : Bool) (A B : Finset ℂ) (g : Motion) : rep o A B g ≤ num o A B g := by
  unfold rep; split
  · exact le_rfl
  · exact num_nn ..

lemma num_le_rep (o : Bool) (A B : Finset ℂ) (g : Motion) :
    num o A B g ≤ rep o A B g + 2 := by
  unfold rep; split <;> linarith

def due (o : Bool) (A B : Finset ℂ) (g : Motion) :=
  charge (A.image (twist o)) B g

lemma due_nn (o : Bool) (A B : Finset ℂ) (g : Motion) : 0 ≤ due o A B g := charge_nonneg ..

lemma due_eq (o : Bool) (A B : Finset ℂ) (g : Motion) :
    rep o A B g ^ 2 = due o A B g * √((A.card:ℝ)*B.card) := by
  rw [due,charge,← num_pop,card_image_of_injective _ (twist_iso _).injective,rep]
  split_ifs with h
  · have ha : A.Nonempty := by
      by_contra! ha
      norm_num [ha,num,hit] at h
    have hb : B.Nonempty := by
      by_contra! hb
      norm_num [hb,num,hit] at h
    have ha' := card_pos.mpr ha
    have hb' := card_pos.mpr hb
    exact (div_mul_cancel₀ _ (by positivity)).symm
  · simp

theorem Board.due_total (v : Board P U C Z w H o G) (ha : A ⊆ U) (hb : B ⊆ U) :
    ∑ g ∈ G, due o A B g ≤ 64*C*L P.card*(A.card*B.card) := by
  have hh := v.sparse.charge_le v.cp.le (Spatial.pool_sub o (ha.trans v.sub))
    ((hb.trans v.sub).trans subset_union_left) v.unit
  rw [card_image_of_injective _ (twist_iso o).injective] at hh
  have hc := v.cp
  refine hh.trans ?_
  calc
    _ ≤ 32*C*(2*L P.card)*((A.card:ℝ)*B.card) := by gcongr; exact v.pool_log
    _ = _ := by ring

theorem Board.rep_total (v : Board P U C Z w H o G) (ha : A ⊆ U) (hb : B ⊆ U) :
    ∑ g ∈ G, rep o A B g ^ 2 ≤
      64*C*L P.card*(A.card*B.card)*√((A.card:ℝ)*B.card) := by
  simp_rw [due_eq,← sum_mul]
  exact mul_le_mul_of_nonneg_right (v.due_total ha hb) (sqrt_nonneg _)

theorem Board.rep_energy (v : Board P U C Z w H o G) (he : E ⊆ U) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 128*Local.scale P C :=
  (sum_le_sum fun _ _ => pow_le_pow_left₀ (rep_nn ..) (rep_le ..) _).trans (v.local_energy he)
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

def bin (A : Finset ℂ) (X : ℂ → α) (a : α) := A.filter fun x => X x = a
def Forced (o : Bool) (A B : Finset ℂ) (g : Motion) (Y : ℂ → β) :=
  ∃ b, ∀ x ∈ hit o A B g, Y (send o g x) = b
def FixedInput (o : Bool) (E : Finset ℂ) (g : Motion) (X : ℂ → α) :=
  ∃ a, ∀ x ∈ hit o E E g, X x = a

lemma bin_sub (A : Finset ℂ) (X : ℂ → α) (a : α) : bin A X a ⊆ A := filter_subset _ _
lemma mem_bin : x ∈ bin A X a ↔ x ∈ A ∧ X x = a := mem_filter

lemma bin_sum (A : Finset ℂ) (X : ℂ → α) :
    ∑ a ∈ A.image X, ((bin A X a).card:ℝ) = A.card := by
  exact freq_sum (fun x h => mem_image_of_mem X h)

lemma rep_restrict (hA : D ⊆ A) (hB : E ⊆ B)
    (hh : ∀ x ∈ hit o A B g, x ∈ D ∧ send o g x ∈ E) :
    rep o A B g = rep o D E g := by
  have he : hit o A B g = hit o D E g := by
    apply Subset.antisymm
    · exact fun _ h => mem_filter.mpr (hh _ h)
    · exact fun _ h => mem_filter.mpr ⟨hA (mem_filter.mp h).1,hB (mem_filter.mp h).2⟩
  simp only [rep,num,he]
  rfl

lemma Forced.rep_sum (h : Forced o A B g Y) :
    rep o A B g ^ 2 ≤ ∑ b ∈ B.image Y, rep o A (bin B Y b) g ^ 2 := by
  by_cases he : (hit o A B g).Nonempty
  · obtain ⟨b,hb⟩ := h
    obtain ⟨x,hx⟩ := he
    have hm : b ∈ B.image Y := mem_image.mpr ⟨_,(mem_filter.mp hx).2,hb _ hx⟩
    rw [rep_restrict (D:=A) Subset.rfl (bin_sub B Y b) (fun y hy =>
      ⟨(mem_filter.mp hy).1,mem_bin.mpr ⟨(mem_filter.mp hy).2,hb y hy⟩⟩)]
    exact single_le_sum (f:=fun b => rep o A (bin B Y b) g ^ 2) (fun _ _ => sq_nonneg _) hm
  · have hn : rep o A B g = 0 := by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
    rw [hn,zero_pow (by decide)]
    exact sum_nonneg fun _ _ => sq_nonneg _

lemma forced_both (hx : FixedInput o E g X) (hy : Forced o E E g Y) :
    rep o E E g ^ 2 ≤
      ∑ a ∈ E.image X, ∑ b ∈ E.image Y, rep o (bin E X a) (bin E Y b) g ^ 2 := by
  by_cases he : (hit o E E g).Nonempty
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨x,hx⟩ := he
    have hm : a ∈ E.image X := mem_image.mpr ⟨_,(mem_filter.mp hx).1,ha _ hx⟩
    rw [rep_restrict (bin_sub E X a) (E:=E) Subset.rfl (fun y h =>
      ⟨mem_bin.mpr ⟨(mem_filter.mp h).1,ha y h⟩,(mem_filter.mp h).2⟩)]
    have hf : Forced o (bin E X a) E g Y := by
      obtain ⟨b,hb⟩ := hy
      exact ⟨b,fun _ h => hb _ (mem_filter.mpr ⟨(mem_bin.mp (mem_filter.mp h).1).1,
        (mem_filter.mp h).2⟩)⟩
    refine le_trans hf.rep_sum (single_le_sum (f:=fun a => ∑ b ∈ E.image Y, rep o (bin E X a) (bin E Y b) g ^ 2) (fun _ _ => sum_nonneg
      (fun _ _ => sq_nonneg _)) hm)
  · have hn : rep o E E g = 0 := by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
    rw [hn,zero_pow (by decide)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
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

lemma size (h : E ⊆ U) : (E.card:ℝ) ≤ P.card :=
  Nat.cast_le.mpr (card_le_card (h.trans v.sub))

lemma one_target (ha : A ⊆ U) (he : E ⊆ U) (hg : ∀ g ∈ G, Forced o A E g Y)
    (_hm : 0 ≤ M)
    (hs : ∑ b ∈ E.image Y, (bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤ P.card*M) :
    ∑ g ∈ G, rep o A E g ^ 2 ≤ 64*C*L P.card*A.card*P.card*M := by
  have hc := v.cp; have hl := v.lpos
  refine le_trans (sum_le_sum (fun g h => (hg _ h).rep_sum)) ?_
  rw [sum_comm]
  refine (sum_le_sum (fun b _ => v.rep_total ha ((bin_sub E Y b).trans he))).trans ?_
  have hh := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 64*C*L P.card*(A.card:ℝ))
  rw [mul_sum] at hh
  rw [mul_assoc _ (P.card:ℝ) M]
  refine le_trans ?_ hh
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

lemma forced_simple (ha : A ⊆ U) (he : E ⊆ U) (hg : ∀ g ∈ G, Forced o A E g Y)
    (_hm : 0 ≤ M) (hs : ∀ b, ((bin E Y b).card:ℝ) ≤ M) :
    ∑ g ∈ G, rep o A E g ^ 2 ≤ 64*C*L P.card*A.card*P.card*√(A.card*M) := by
  refine v.one_target ha he hg (sqrt_nonneg _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (v.size he) (sqrt_nonneg _))
  rw [← bin_sum E Y,sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hs _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

lemma two_forced (he : E ⊆ U) (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y)
    (hm : 0 ≤ M)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ M) (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ M) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 64*C*L P.card*(P.card:ℝ)^2*M := by
  have hc := v.cp; have hl := v.lpos
  refine le_trans (sum_le_sum (fun g h => forced_both (hg _ h).1 (hg _ h).2)) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ E.image X, ∑ b ∈ E.image Y,
        64*C*L P.card*((bin E X a).card*(bin E Y b).card)*M := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      refine (v.rep_total ((bin_sub _ _ _).trans he) ((bin_sub _ _ _).trans he)).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hm,?_⟩) (by positivity))
      rw [sq]
      exact mul_le_mul (hx _) (hy _) (Nat.cast_nonneg _) hm
    _ = 64*C*L P.card*(E.card:ℝ)^2*M := by
      simp_rw [← sum_mul,← mul_sum,bin_sum]
      rw [← sum_mul,bin_sum]; ring
    _ ≤ _ := by gcongr; exact he.trans v.sub

end Board
end Erdos89.Classes

end

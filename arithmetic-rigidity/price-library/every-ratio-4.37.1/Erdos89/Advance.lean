module

public import Erdos89.DoubleStep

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

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

def block (I : Finset ι) (ps : ι → Place F.K) (w M : ℝ) : Finset ι :=
  I.filter fun i => w^100 ≤ (prime (ps i):ℝ) ∧ (prime (ps i):ℝ) ≤ w^200 ∧
    (prime (ps i):ℝ) ≤ M

def prodP (ps : ι → Place F.K) (J : Finset ι) : ℝ := ∏ j ∈ J, (prime (ps j):ℝ)

def share (T : Pair P F) (p : Place F.K) (D : Finset ℂ) :=
  ∃ b, ∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y

def JointCap (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (J : Finset ι) (M Z : ℝ) :=
  ∀ D ⊆ E, (∀ i ∈ J, share (axes i) (ps i) D) →
    (D.card:ℝ)*min (prodP ps J) M ≤ P.card*Z^500

def Many (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m : ℕ) (M Z : ℝ) :=
  ∀ J ⊆ I, J.card ≤ m → Set.InjOn (fun i => prime (ps i)) ↑J → JointCap E axes ps J M Z

lemma JointCap.sub (h : JointCap E axes ps J M Z) (ha : A ⊆ E) :
    JointCap A axes ps J M Z :=
  fun D hd => h D (hd.trans ha)

lemma Many.sub (h : Many E axes ps I m M Z) (ha : A ⊆ E) :
    Many A axes ps I m M Z :=
  fun J hj hc hi => (h J hj hc hi).sub ha

lemma prodP_restrict (K : Finset J) :
    prodP ps (K.image Subtype.val) = moduli (Fields (fun i : J => ps i)) K := by
  unfold prodP
  rw [prod_image Subtype.val_injective.injOn]
  rfl

lemma prodP_all (ps : ι → Place F.K) (J : Finset ι) :
    prodP ps J = moduli (Fields (fun i : J => ps i)) univ := by
  have := prodP_restrict (ps:=ps) (univ : Finset J)
  rw [← attach_eq_univ,attach_image_val] at this
  exact this

lemma joint_of_labels (h : ∀ c, Limited E
    (vec (fun i : J => axes i) (fun i : J => ps i) c) univ (min (prodP ps J) M)
      (P.card*Z^500)) : JointCap E axes ps J M Z := by
  intro D hd hs
  choose c hc using fun i : J => hs i i.property
  exact h c D hd (fun x hx y hy i _ => hc i x hx y hy)

lemma share_of_labels {K : Finset J} {c : J → Bool}
    (h : Constant (vec (fun i : J => axes i) (fun i : J => ps i) c) D K) :
    ∀ i ∈ K.image Subtype.val, share (axes i) (ps i) D := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨c j,fun x hx y hy => h x hx y hy j hj⟩

lemma jointCap_empty (ha : E ⊆ P) (hz : 1 ≤ Z) :
    JointCap E axes ps ∅ M Z := by
  intro D hd _
  have hq : min (prodP ps ∅) M ≤ 1 := by simp [prodP]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hq).trans
    ((Nat.cast_le.mpr (card_le_card (hd.trans ha))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hz)))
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

lemma prime_product_pos (ps : ι → Place F.K) (J : Finset ι) :
    0 < prodP ps J := by
  unfold prodP
  apply prod_pos
  intro j _
  let _ := Fintype.ofFinite (Res (ps j))
  exact Symmetry.prime_pos _

lemma proper_limits (hf : ¬ JointCap E axes ps J M Z)
    (h : ∀ K, K ⊂ J → JointCap E axes ps K M Z)
    (c : J → Bool) (D : Finset J) (hd : D ≠ univ) :
    Limited E (vec (fun i : J => axes i) (fun i : J => ps i) c) D
      (moduli (Fields (fun i : J => ps i)) D) (P.card*Z^500) := by
  have hs : D.image Subtype.val ⊂ J := by
    refine ssubset_iff_of_subset ?_ |>.mpr ?_
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    · obtain ⟨i,hi⟩ := not_forall.mp (fun hh => hd (eq_univ_of_forall hh))
      refine ⟨i,i.property,?_⟩
      intro hx
      obtain ⟨j,hj,he⟩ := mem_image.mp hx
      exact hi ((Subtype.ext he : j = i) ▸ hj)
  have hh := h _ hs
  rw [← prodP_restrict]
  have hp : prodP ps (D.image Subtype.val) ≤ M := by
    by_contra! hb
    apply hf
    intro A ha hm
    have hq := hh A ha (fun i hi => hm i (hs.1 hi))
    rw [min_eq_right hb.le] at hq
    exact (mul_le_mul_of_nonneg_left (min_le_right _ M) (Nat.cast_nonneg _)).trans hq
  intro A ha hc
  simpa only [min_eq_left hp] using hh A ha (share_of_labels hc)

lemma many_fails (h : ¬ Many E axes ps I m M Z) :
    ∃ J ⊆ I, J.card ≤ m ∧ Set.InjOn (fun i => prime (ps i)) ↑J ∧
      (¬ JointCap E axes ps J M Z) ∧ ∀ K, K ⊂ J → JointCap E axes ps K M Z := by
  unfold Many at h
  push Not at h
  obtain ⟨J,hj,hc,hi,hf⟩ := h
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : ∀ K, K ⊂ J → JointCap E axes ps K M Z
    · exact ⟨J,hj,hc,hi,hf,h⟩
    push Not at h
    obtain ⟨K,hk,hh⟩ := h
    exact ih K hk (hk.1.trans hj) ((card_le_card hk.1).trans hc) (hi.mono hk.1) hh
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

def Integral (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) :=
  ∀ i ∈ I, U ⊆ (axes i).common (ps i) P

def Prefix (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (R Z : ℝ) := ∀ i ∈ I, Single E (axes i) (ps i) (min (prime (ps i):ℝ) R) (P.card*Z^500)

structure Passed (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (m : ℕ) (M Z : ℝ) : Prop where
  many : Many E axes ps I m M Z
  both : ∀ i ∈ I, Both E (axes i) (ps i) Z

lemma Passed.sub (h : Passed E axes ps I m M Z) (ha : A ⊆ E) :
    Passed A axes ps I m M Z :=
  ⟨h.many.sub ha,fun _ hi => (h.both _ hi).sub ha⟩

lemma Prefix.sub (h : Prefix E axes ps I R Z) (ha : A ⊆ E) :
    Prefix A axes ps I R Z := fun _ hi => (h _ hi).sub ha

lemma Prefix.here (h : Prefix E axes ps I (w^100) Z) (hi : i ∈ block I ps w M) :
    Single E (axes i) (ps i) (w^100) (P.card*Z^500) := by
  obtain ⟨hi,hp,_⟩ := mem_filter.mp hi
  simpa only [min_eq_right hp] using h i hi

lemma Prefix.next (h : Prefix E axes ps I (min (w^200) M) Z) (hi : i ∈ block I ps w M) :
    Single E (axes i) (ps i) (prime (ps i)) (P.card*Z^500) := by
  obtain ⟨hi,_,hp,hm⟩ := mem_filter.mp hi
  simpa only [min_eq_left (le_min hp hm)] using h i hi

lemma Prefix.mono (h : Prefix E axes ps I R Z) (ht : t ≤ R) :
    Prefix E axes ps I t Z :=
  fun i hi => (h i hi).weaken (min_le_min le_rfl ht) le_rfl

theorem many_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (w^100) Z)
    (h : ¬ Many E axes ps (block I ps w M) m M Z) : Step P U E Z w H := by
  obtain ⟨J,hj,hc,hd,hf,hp⟩ := many_fails h
  have hj' (i : J) := mem_filter.mp (hj i.property)
  have hn : J.Nonempty := nonempty_iff_ne_empty.mpr (fun h0 =>
    hf (h0.symm ▸ jointCap_empty (he.trans hu) a.z1))
  have hJ : Joint U E (fun i : J => axes i) (fun i : J => ps i) m Z w H M :=
    ⟨a,hu,he,hn.to_subtype,by simpa using hc,fun i => (hj' i).2.1,
      fun i j heq => Subtype.ext (hd i.property j.property heq),
      fun _ i => (hj' i).2.2.1,fun i => hi i (hj' i).1,fun i => hs.here (hj i.property),
      proper_limits hf hp⟩
  have hq : min (prodP ps J) M ≤ moduli (Fields (fun i : J => ps i)) univ :=
    (min_le_left _ _).trans_eq (prodP_all ps J)
  have hm := a.mp; have hq' := prime_product_pos ps J
  refine hJ.step (by positivity) (min_le_right ..) hq ?_ (fun h => hf (joint_of_labels h))
  let _ : ∀ i : J, Fintype (Res (ps i)) := fun i => Fintype.ofFinite _
  apply hq.trans
  apply moduli_le (one_le_pow₀ a.w1)
  · intro i
    rw [← pow_mul]
    exact (hj' i).2.2.1
  · simpa using hc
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

lemma advance_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (w^100) Z)
    (h : ¬ Prefix E axes ps I (min (w^200) M) Z) : Step P U E Z w H := by
  unfold Prefix at h
  push Not at h
  obtain ⟨i,hi',hf⟩ := h
  have hb := hs i hi'
  by_cases hp : w^100 ≤ (prime (ps i):ℝ)
  · rw [min_eq_right hp] at hb
    exact single_step a hu he (hi i hi') hp hb hf
  · rw [min_eq_left (le_of_not_ge hp)] at hb
    exact (hf (hb.weaken (min_le_left ..) le_rfl)).elim

lemma pass_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (min (w^200) M) Z)
    (h : ¬ Passed E axes ps (block I ps w M) m M Z) : Step P U E Z w H := by
  by_cases hh : Many E axes ps (block I ps w M) m M Z
  · have h' : ¬ ∀ i ∈ block I ps w M, Both E (axes i) (ps i) Z := fun hb => h ⟨hh,hb⟩
    push Not at h'
    obtain ⟨i,hj,hf⟩ := h'
    obtain ⟨hi',hp,ht,hm⟩ := mem_filter.mp hj
    exact DoubleTest.step ⟨a,hu,he,hp,ht,hm,hi i hi',hs.next hj⟩ hf
  · exact many_step a hu he hi (hs.mono (le_min
      (pow_le_pow_right₀ a.w1 (by decide)) a.large)) hh

theorem advance (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (w^100) Z) :
    ∃ A, Reduced P U E A Z w H ∧ Prefix A axes ps I (min (w^200) M) Z ∧
      Passed A axes ps (block I ps w M) m M Z := by
  apply finish_tests
  intro D hd hf
  by_cases hh : Prefix D axes ps I (min (w^200) M) Z
  · exact pass_step a hu (hd.trans he) hi hh (fun hh' => hf ⟨hh,hh'⟩)
  exact advance_step a hu (hd.trans he) hi (hs.sub hd) hh

lemma start_prefix {J₀ : ℝ} (h : Normalized P U I ps axes J₀) (he : E ⊆ U)
    (hz : 1 ≤ Z) (hr : 0 ≤ R) (hh : R ≤ J₀) :
    Prefix E axes ps I R Z := by
  intro i hi b A ha hx
  rcases A.eq_empty_or_nonempty with h0|⟨x,hx'⟩
  · simp only [h0,card_empty,Nat.cast_zero,zero_mul]; positivity
  have h' := h.diffuse i hi b ((axes i b).residue (ps i) x)
  have hsub : A ⊆ U.filter (fun y => (axes i b).residue (ps i) y =
      (axes i b).residue (ps i) x) :=
    fun y hy => mem_filter.mpr ⟨he (ha hy),hx _ hy _ hx'⟩
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) ((min_le_right ..).trans hh)
    (le_min (Nat.cast_nonneg _) hr) (Nat.cast_nonneg _)).trans
      (h'.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hz)))
end Erdos89.Classes

end

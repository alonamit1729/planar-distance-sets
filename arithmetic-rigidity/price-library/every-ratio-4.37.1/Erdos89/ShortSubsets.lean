module

public import Erdos89.Agreements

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

variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}

def hitsAt (axes : ι → Pair P F) (ps : ι → Place F.K) (J : Finset ι) (s : Segment) :=
  J.filter (touched axes ps s)

structure Quotas (k : ℕ) (t d Z : ℝ) : Prop where
  base : 8 ≤ t
  places : 0 ≤ d
  small : d ≤ t
  power : 1 ≤ k
  dim : 2*(k:ℝ) ≤ t
  fee : t ≤ Z
  room : Z^501 ≤ t^k

namespace Quotas
variable (a : Quotas k t d Z)
include a

lemma t1 : 1 ≤ t := by linarith [a.base]
lemma z1 : 1 ≤ Z := a.t1.trans a.fee
lemma zp : 0 < Z := zero_lt_one.trans_le a.z1
lemma tp : 0 < t := zero_lt_one.trans_le a.t1
lemma mul_cost : 8*d ≤ t^2 :=
  (mul_le_mul a.base a.small a.places a.tp.le).trans_eq (sq _).symm

lemma hit_cost (h : Many E axes ps (block I ps v M) (2*k) M Z) (he : E ⊆ P)
    (hm : Multiplicity I (fun i => prime (ps i)) d) (hv : 1 ≤ v)
    (hx : 1 ≤ X) (hk : l ≤ 2*k) (hl : l = 1 ∨ (v^200)^l ≤ M) (hr : Z^501 ≤ X^l)
    (hD : D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, t^2*X+l*d ≤ ((hitsAt axes ps (block I ps v M) s).card:ℝ)) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z := by
  have ht := a.tp; have hz := a.zp
  have hh := many_hits h he a.places hm hv (by positivity : 0 ≤ t^2*X) hk hl hD h'
  have h0 := a.mul_cost
  have h1 : D.card * ((t^2)^l * Z^501) ≤ (P.card:ℝ)^2*Z^500*(t^2)^l := by
    calc
      _ ≤ D.card*(t^2*X)^l := by rw [mul_pow]; gcongr
      _ ≤ (2:ℝ)^l*((P.card:ℝ)^2*Z^500)*(4*d)^l := hh
      _ = (P.card:ℝ)^2*Z^500*(8*d)^l := by
        rw [mul_comm (2^l),mul_assoc,← mul_pow,show (2:ℝ)*(4*d) = 8*d by ring]
      _ ≤ _ := by have := a.places; gcongr
  rw [le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Z^500*(t^2)^l)
  calc
    _ = D.card * ((t^2)^l * Z^501) := by ring
    _ ≤ _ := h1.trans_eq (by ring)

lemma total (h : Many E axes ps (block I ps v M) (2*k) M Z) (he : E ⊆ P)
    (hm : Multiplicity I (fun i => prime (ps i)) d) (hv : 1 ≤ v)
    (hD : D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, Z^510 < ((hitsAt axes ps (block I ps v M) s).card:ℝ)) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z := by
  refine a.hit_cost h he hm hv (one_le_pow₀ (n:=501) a.z1)
    (by have := a.power; omega) (.inl rfl) (by rw [pow_one]) hD (fun s hs => ?_)
  refine le_trans ?_ (h' s hs).le
  rw [Nat.cast_one,one_mul]
  have hz := a.z1
  have hx : t^2*Z^501 ≤ Z^503 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.tp.le a.fee 2) (by positivity)).trans_eq
      (pow_add Z 2 501).symm
  have hy := (a.small.trans a.fee).trans (le_self_pow₀ hz (by decide : 503 ≠ 0))
  calc
    _ ≤ Z^503 + Z^503 := add_le_add hx hy
    _ ≤ Z^504 := by
      rw [← two_mul,pow_succ Z 503,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [a.base,a.fee]) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ hz (by decide)

end Quotas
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

namespace Quotas
variable (a : Quotas k t d Z)
include a

lemma few (h : Many E axes ps (block I ps v M) (2*k) M Z) (he : E ⊆ P)
    (hm : Multiplicity I (fun i => prime (ps i)) d) (hv : 1 ≤ v)
    (hl : (v^200)^k ≤ M) (hD : D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, t^4 < ((hitsAt axes ps (block I ps v M) s).card:ℝ)) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z := by
  refine a.hit_cost h he hm hv a.t1 (by omega) (.inr hl) a.room hD
    (fun s hs => le_trans ?_ (h' s hs).le)
  have ht := a.tp
  have hh : k*d ≤ t^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [a.dim,(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      a.small a.places ht.le
  calc
    _ ≤ t^3 + t^3 := add_le_add (pow_succ t 2).symm.le
      (hh.trans (pow_le_pow_right₀ a.t1 (by decide)))
    _ ≤ _ := by
      rw [← two_mul,pow_succ t 3,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [a.base]) (by positivity)

lemma no_double (h : ∀ i ∈ block I ps v M, Both E (axes i) (ps i) Z) (he : E ⊆ P)
    (hm : Multiplicity I (fun i => prime (ps i)) d) (hv : 1 ≤ v)
    (hD : D ⊆ E ×ˢ E) (h' : ∀ s ∈ D, ∃ i ∈ block I ps v M, twice axes ps s i) :
    (D.card:ℝ) ≤ 4*(P.card:ℝ)^2/Z := by
  have hz := a.zp
  refine (card_cover (twice axes ps) h').trans ?_
  have hh i (hi : i ∈ block I ps v M) :=
    (h i hi).count (D:=D.filter fun s => twice axes ps s i)
      ((filter_subset _ _).trans hD) he hz (fun _ hs => (mem_filter.mp hs).2)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hg := (block_weight (M:=M) hm a.places hv).trans
    (mul_le_mul_of_nonneg_left (a.small.trans a.fee) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ (P.card:ℝ)^2/Z^2)).trans_eq (by field_simp)

end Quotas

def QuietAt (axes : ι → Pair P F) (ps : ι → Place F.K) (J : Finset ι) (k : ℕ)
    (M Z t v : ℝ) (s : Segment) :=
  (∀ i ∈ J, ¬ twice axes ps s i) ∧
  ((hitsAt axes ps J s).card:ℝ) ≤ Z^510 ∧
  ((v^200)^k ≤ M → ((hitsAt axes ps J s).card:ℝ) ≤ t^4)

lemma card_or {α : Type*} {D : Finset α} (p q : α → Prop)
    (h : ∀ s ∈ D, p s ∨ q s) {x y : ℝ}
    (h₁ : ∀ A ⊆ D, (∀ s ∈ A, p s) → (A.card:ℝ) ≤ x)
    (h₂ : ∀ A ⊆ D, (∀ s ∈ A, q s) → (A.card:ℝ) ≤ y) :
    (D.card:ℝ) ≤ x+y := by
  have hh : (D.card:ℝ) = ((D.filter p).card:ℝ) + (D.filter (fun s => ¬p s)).card := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not]
  rw [hh]
  exact add_le_add (h₁ _ (filter_subset ..) fun _ hs => (mem_filter.mp hs).2)
    (h₂ _ (filter_subset ..) fun _ hs => (h _ (mem_filter.mp hs).1).resolve_left (mem_filter.mp hs).2)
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

def Quiet (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (k : ℕ)
    (M Z t : ℝ) (live : Finset ℝ) (s : Segment) :=
  ∀ v ∈ live, QuietAt axes ps (block I ps v M) k M Z t v s

lemma Quotas.failures (a : Quotas k t d Z)
    (h : Passed E axes ps (block I ps v M) (2*k) M Z) (he : E ⊆ P)
    (hm : Multiplicity I (fun i => prime (ps i)) d) (hv : 1 ≤ v)
    (hD : D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, ¬ QuietAt axes ps (block I ps v M) k M Z t v s) :
    (D.card:ℝ) ≤ 6*(P.card:ℝ)^2/Z := by
  let J := block I ps v M
  let p := fun s => ∃ i ∈ J, twice axes ps s i
  let q := fun s => Z^510 < ((hitsAt axes ps J s).card:ℝ)
  let u := fun s => (v^200)^k ≤ M ∧ t^4 < ((hitsAt axes ps J s).card:ℝ)
  have hc (s) (hs : s ∈ D) : p s ∨ q s ∨ u s := by
    by_contra! hh
    apply h' s hs
    exact ⟨fun i hi ht => hh.1 ⟨i,hi,ht⟩,le_of_not_gt hh.2.1,
      fun hv => le_of_not_gt fun ht => hh.2.2 ⟨hv,ht⟩⟩
  rw [show 6*(P.card:ℝ)^2/Z = 4*(P.card:ℝ)^2/Z +
    ((P.card:ℝ)^2/Z+(P.card:ℝ)^2/Z) by ring]
  refine card_or p (fun s => q s ∨ u s) hc (fun _ hb =>
    a.no_double h.both he hm hv (hb.trans hD)) ?_
  intro B hb hh
  refine card_or q u hh (fun _ hb' => a.total h.many he hm hv
    (hb'.trans (hb.trans hD))) ?_
  intro A ha hA
  rcases A.eq_empty_or_nonempty with h0|⟨z,hz⟩
  · have := a.zp; rw [h0,card_empty,Nat.cast_zero]; positivity
  exact a.few h.many he hm hv (hA _ hz).1 (ha.trans (hb.trans hD)) (fun s hs => (hA s hs).2)

theorem Quotas.exclude (a : Quotas k t d Z) (he : E ⊆ P)
    (hm : Multiplicity I (fun i => prime (ps i)) d)
    (hh : ∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) (2*k) M Z)
    (hD : D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, ¬ Quiet axes ps I k M Z t live s) :
    (D.card:ℝ) ≤ live.card * (6*(P.card:ℝ)^2/Z) := by
  refine by_options (fun s v => ¬ QuietAt axes ps (block I ps v M) k M Z t v s) ?_
    (fun v hv _ hd => a.failures (hh _ hv).2 he hm (hh _ hv).1 (hd.trans hD))
  intro s hs
  have hh := h' s hs
  unfold Quiet at hh
  push Not at hh
  exact hh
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

lemma Multiplicity.select {f : ι → ℕ} (h : Multiplicity I f d) (hd : 0 ≤ d)
    (hm : m*d < (I.card:ℝ)) :
    ∃ J ⊆ I, J.card = m ∧ Set.InjOn f ↑J := by
  have hh := h.count (I.image f)
  have hf : I.filter (fun i => f i ∈ I.image f) = I :=
    filter_true_of_mem fun i hi => mem_image_of_mem f hi
  rw [hf] at hh
  have hm' : m ≤ (I.image f).card := by
    by_contra! h'
    exact hm.not_ge (hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h'.le) hd))
  obtain ⟨K,hK,hc⟩ := exists_subset_card_eq hm'
  have hs : Set.SurjOn f ↑I ↑K := by
    unfold Set.SurjOn; rw [← coe_image]; exact hK
  obtain ⟨J,hj,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  exact ⟨J,hj,by rw [← card_image_of_injOn hi,he,hc],hi⟩

structure Selected (P U : Finset ℂ) (j : Piece) (M Z : ℝ) (o : Bool) (g : Motion) : Prop where
  motion : Movable o U g
  many : P.card*Z^500 < num o j.rest j.rest g * min (j.mark^100) M

structure Frame (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (k l : ℕ) (M Z H t d : ℝ) (j : Piece) : Prop where
  quotas : Quotas k t d Z
  places : Multiplicity I (fun i => prime (ps i)) d
  sub : U ⊆ P
  integral : Integral U axes ps I
  piece : SectionOK U axes ps I (2*k) l M Z H j
  depth : (l:ℝ) ≤ t

def tilts (axes : ι → Pair P F) (ps : ι → Place F.K) (J : Finset ι)
    (o : Bool) (g : Motion) :=
  J.filter fun i => ¬ Straight (axes i) (ps i) o g

namespace Frame
variable (a : Frame U axes ps I k l M Z H t d j)
include a

lemma fixed (h : Selected P U j M Z o g) (hi : i ∈ I)
    (ht : ¬ Straight (axes i) (ps i) o g) :
    share (axes i) (ps i) (hit o j.rest j.rest g) := by
  obtain ⟨b,⟨_,hb⟩,_⟩ := tilt_force h.motion a.sub a.piece.sub (a.integral i hi) ht
  exact ⟨b,fun _ hx _ hy => (hb _ hx).trans (hb _ hy).symm⟩

lemma active (h : Selected P U j M Z o g) (hi : i ∈ I)
    (ht : ¬ Straight (axes i) (ps i) o g) :
    ∃ v ∈ j.used, i ∈ block I ps v M := by
  by_contra! hv
  have hs := a.piece.done.prefix_cap i hi
  obtain ⟨b,hb⟩ := a.fixed h hi ht
  rw [min_eq_right (a.piece.done.pending i hi hv)] at hs
  exact h.many.not_ge (hs b _ (filter_subset ..) hb)

lemma few_tilts (h : Selected P U j M Z o g) (hv : v ∈ j.used)
    (hl : M ≤ (v^200)^k) :
    ((tilts axes ps (block I ps v M) o g).card:ℝ) ≤ (2*k:ℕ)*d := by
  by_contra! hh
  have he : tilts axes ps (block I ps v M) o g ⊆ I :=
    (filter_subset ..).trans (filter_subset ..)
  obtain ⟨J,hj,hc,hi⟩ := (a.places.sub he).select a.quotas.places hh
  obtain ⟨hv',hpass⟩ := a.piece.done.active _ hv
  have hJ : J ⊆ block I ps v M := hj.trans (filter_subset ..)
  have hp : M ≤ prodP ps J := by
    have he' : (v^200)^k = (v^100)^J.card := by
      rw [hc,← pow_mul,← pow_mul]; ring_nf
    refine hl.trans (he'.le.trans ?_)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun i h' => (mem_filter.mp (hJ h')).2.1)
  have hm := hpass.many J hJ hc.le hi (hit o j.rest j.rest g) (filter_subset ..)
    fun i h' => a.fixed h (he (hj h')) (mem_filter.mp (hj h')).2
  rw [min_eq_right hp] at hm
  exact h.many.not_ge ((mul_le_mul_of_nonneg_left (min_le_right ..) (num_nn ..)).trans hm)

end Frame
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

namespace Frame
variable (a : Frame U axes ps I k l M Z H t d j)
include a

lemma used : (j.used.card:ℝ) ≤ t :=
  (Nat.cast_le.mpr a.piece.count).trans a.depth

lemma hits (h : Selected P U j M Z o g) (hi : i ∈ I)
    (ht : ¬ Straight (axes i) (ps i) o g)
    (hs : s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g) :
    touched axes ps s i := by
  obtain ⟨b,hb⟩ := a.fixed h hi ht
  exact ⟨b,hb _ (mem_product.mp hs).1 _ (mem_product.mp hs).2⟩

lemma few_here (h : Selected P U j M Z o g)
    (hs : s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g)
    (hq : Quiet axes ps I k M Z t j.used s) (hv : v ∈ j.used) :
    ((tilts axes ps (block I ps v M) o g).card:ℝ) ≤ t^4 := by
  rcases le_total ((v^200)^k) M with hl|hl
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((hq v hv).2.2 hl)
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,a.hits h (mem_filter.mp hi).1 ht hs⟩
  · refine (a.few_tilts h hv hl).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul a.quotas.dim a.quotas.small a.quotas.places a.quotas.tp.le).trans
      ((sq t).symm.le.trans (pow_le_pow_right₀ a.quotas.t1 (by decide)))

lemma few (h : Selected P U j M Z o g)
    (hs : s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g)
    (hq : Quiet axes ps I k M Z t j.used s) :
    ((tilts axes ps I o g).card:ℝ) ≤ t^5 := by
  have hh : ∀ i ∈ tilts axes ps I o g, ∃ v ∈ j.used,
      i ∈ tilts axes ps (block I ps v M) o g := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨v,hv,hb⟩ := a.active h hi ht
    exact ⟨v,hv,mem_filter.mpr ⟨hb,ht⟩⟩
  rw [pow_succ' t 4]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a.used (by positivity : 0 ≤ t^4))
  apply by_options (fun i v => i ∈ tilts axes ps (block I ps v M) o g) hh
  exact fun _ hv _ _ he => (Nat.cast_le.mpr (card_le_card (fun _ h' => he _ h'))).trans
    (a.few_here h hs hq hv)

end Frame

def support (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (M : ℝ) (live : Finset ℝ) (s : Segment) :=
  live.biUnion fun v => hitsAt axes ps (block I ps v M) s

namespace Frame
variable (a : Frame U axes ps I k l M Z H t d j)
include a

lemma positions (hq : Quiet axes ps I k M Z t j.used s) :
    ((support axes ps I M j.used s).card:ℝ) ≤ Z^511 := by
  rw [pow_succ' Z 510]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (a.used.trans a.quotas.fee)
    (by positivity : 0 ≤ Z^510))
  rw [← nsmul_eq_mul,← sum_const]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun v hv => (hq v hv).2.1

lemma supported (h : Selected P U j M Z o g)
    (hs : s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g) :
    tilts axes ps I o g ⊆ support axes ps I M j.used s := by
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hb⟩ := a.active h hi ht
  exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hb,a.hits h hi ht hs⟩⟩


end Frame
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

lemma all_sub (he : E ⊆ P) {z : Comparison} (hz : z ∈ all E) : z ∈ all P :=
  mem_comparisons.mpr ⟨offDiag_mono he (mem_comparisons.mp hz).1,
    offDiag_mono he (mem_comparisons.mp hz).2.1,(mem_comparisons.mp hz).2.2⟩

lemma no_twice (hi : E ⊆ T.common p P) (hs : s ∈ E.offDiag)
    (hr : relates T p s b) (hh : ¬ ∀ c, relates T p s c) :
    val p ((T (!b)).delta s) = 1 ∧ val p ((T b).delta s) = T.product p s := by
  have hd : ¬ relates T p s (!b) := by
    intro h'
    exact hh (fun c => by cases c <;> cases b <;> first | exact h' | exact hr)
  have hu := (Pair.within hi (!b)).unit (mem_offDiag.mp hs).1 (mem_offDiag.mp hs).2.1 hd
  exact ⟨hu,by rw [T.both p b s,hu,mul_one]⟩

lemma swap_places (hi : E ⊆ T.common p P) (he : E ⊆ P) (h : (s,z) ∈ all E)
    (h₁ : ¬ ∀ b, relates T p s b) (h₂ : ¬ ∀ b, relates T p z b)
    (ht : ¬ Straight T p o (move o (s,z))) (b : Bool) :
    val p ((T (side o (!b))).delta z) = val p ((T b).delta s) := by
  have hg : Movable o E (move o (s,z)) := by
    refine ⟨unit_move o h,?_⟩
    rw [num_self,Spatial.mass]
    exact_mod_cast freq_two o h
  obtain ⟨c,⟨_,hc⟩,_,hd⟩ := tilt_force hg he (Subset.refl _) hi ht
  have hs : relates T p s c :=
    (hc _ (fst_mem o h)).trans (hc _ (snd_mem o h)).symm
  have hz : relates T p z (side o (!c)) := by
    have h' := (hd _ (fst_mem o h)).trans (hd _ (snd_mem o h)).symm
    rw [send_fst,send_snd o h] at h'
    exact h'
  have hh := no_twice hi (mem_comparisons.mp h).1 hs h₁
  have hh' := no_twice hi (mem_comparisons.mp h).2.1 hz h₂
  by_cases hb : b = c
  · subst b
    exact hh'.2.trans ((T.product_eq p (all_sub he h)).symm.trans hh.2.symm)
  · have heq : b = !c := by cases b <;> cases c <;> simp_all only [Bool.not_false,Bool.not_true,
        not_true_eq_false] <;> rfl
    rw [heq,opposite o (!c)]
    exact hh'.1.trans hh.1.symm

lemma straight_places (h : (s,z) ∈ all P) (ht : Straight T p o (move o (s,z))) (b : Bool) :
    val p ((T (side o b)).delta z) = val p ((T b).delta s) := by
  have hv : val p (mult T o (move o (s,z)) b) = 1 := ht b
  unfold mult at hv
  rw [Axis.moved (T b) (T (side o b)) h,map_mul,hv,one_mul]

def allocation (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (s : Segment) :=
  fun i : I => fun b : Bool => val (ps i) ((axes i b).delta s)

def pattern (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (s : Segment)
    (o : Bool) (J : Finset ι) :=
  fun i : I => fun b : Bool =>
    allocation axes ps I s i (if i.val ∈ J then !(side o b) else side o b)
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

namespace Frame
variable (a : Frame U axes ps I k l M Z H t d j)
include a

lemma swap_pattern (h : Selected P U j M Z o (move o (s,z)))
    (hs : (s,z) ∈ all j.rest)
    (hq : Quiet axes ps I k M Z t j.used s) (hq' : Quiet axes ps I k M Z t j.used z) :
    allocation axes ps I z = pattern axes ps I s o (tilts axes ps I o (move o (s,z))) := by
  have hp := a.piece.sub.trans a.sub
  funext i b
  unfold pattern
  by_cases hi : i.val ∈ tilts axes ps I o (move o (s,z))
  · rw [if_pos hi]
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨v,hv,hb⟩ := a.active h hi ht
    have he := swap_places (a.piece.sub.trans (a.integral _ hi)) hp hs
      ((hq _ hv).1 _ hb) ((hq' _ hv).1 _ hb) ht (!(side o b))
    rw [Bool.not_not,same_side] at he
    exact he
  · rw [if_neg hi]
    have ht : Straight (axes i) (ps i) o (move o (s,z)) :=
      Classical.byContradiction fun ht => hi (mem_filter.mpr ⟨i.property,ht⟩)
    have he := straight_places (all_sub hp hs) ht (side o b)
    rw [same_side] at he
    exact he

lemma locate (h : Selected P U j M Z o (move o (s,z)))
    (hs : (s,z) ∈ all j.rest)
    (hq : Quiet axes ps I k M Z t j.used s) (hq' : Quiet axes ps I k M Z t j.used z) :
    ∃ J ⊆ support axes ps I M j.used s, (J.card:ℝ) ≤ t^5 ∧
      allocation axes ps I z = pattern axes ps I s o J := by
  have hh : s ∈ hit o j.rest j.rest (move o (s,z)) ×ˢ hit o j.rest j.rest (move o (s,z)) :=
    mem_product.mpr ⟨fst_mem o hs,snd_mem o hs⟩
  exact ⟨_,a.supported h hh,a.few h hh hq,a.swap_pattern h hs hq hq'⟩


end Frame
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

def shortLists {α : Type*} [DecidableEq α] (S : Finset α) (R : ℝ) :=
  (range (⌊R⌋₊+1)).biUnion fun i => powersetCard i S

lemma mem_shortLists {α : Type*} [DecidableEq α] {K S : Finset α}
    (hs : K ⊆ S) (hr : (K.card:ℝ) ≤ R) : K ∈ shortLists S R :=
  mem_biUnion.mpr ⟨K.card,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),
    mem_powersetCard.mpr ⟨hs,rfl⟩⟩

lemma card_shortLists {α : Type*} [DecidableEq α] {S : Finset α}
    (h1 : 1 ≤ N) (hs : (S.card:ℝ) ≤ N) (R : ℝ) :
    ((shortLists S R).card:ℝ) ≤ (⌊R⌋₊+1:ℕ)*N^⌊R⌋₊ := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul]
  nth_rw 2 [← card_range (⌊R⌋₊+1)]
  rw [← sum_const]
  apply sum_le_sum
  intro i hi
  rw [card_powersetCard]
  refine (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans ?_
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _).trans
    (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ (mem_range.mp hi)))

def patternSet (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (M t : ℝ) (live : Finset ℝ) (s : Segment) :=
  (univ ×ˢ shortLists (support axes ps I M live s) (t^5)).image
    (fun q : Bool × Finset ι => pattern axes ps I s q.1 q.2)

def listBound (t Z : ℝ) := 2 * ((⌊t^5⌋₊+1:ℕ):ℝ) * (Z^511)^⌊t^5⌋₊

lemma listBound_nn (ht : 0 ≤ Z) (t : ℝ) : 0 ≤ listBound t Z := by unfold listBound; positivity

namespace Frame
variable (a : Frame U axes ps I k l M Z H t d j)
include a

lemma list_count (hq : Quiet axes ps I k M Z t j.used s) :
    ((patternSet axes ps I M t j.used s).card:ℝ) ≤ listBound t Z := by
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  unfold listBound
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (card_shortLists (one_le_pow₀ a.quotas.z1)
    (a.positions hq) _) (by norm_num)

lemma in_list (h : Selected P U j M Z o (move o (s,z)))
    (hs : (s,z) ∈ all j.rest)
    (hq : Quiet axes ps I k M Z t j.used s) (hq' : Quiet axes ps I k M Z t j.used z) :
    allocation axes ps I z ∈ patternSet axes ps I M t j.used s := by
  obtain ⟨J,hJ,hm,he⟩ := a.locate h hs hq hq'
  exact mem_image.mpr ⟨(o,J),mem_product.mpr ⟨mem_univ _,mem_shortLists hJ hm⟩,he.symm⟩

end Frame
end Erdos89.Classes

end

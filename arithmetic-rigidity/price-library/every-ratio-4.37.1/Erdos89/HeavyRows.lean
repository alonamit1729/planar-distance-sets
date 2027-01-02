module

public import Erdos89.PairReading

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

/-- The comparison budget, area threshold and rectangle selection parameters.
In the two applications Y and J are fixed powers of the loss parameter. -/
structure Stage (P : Finset ℂ) (C H R Y J N K Q Z : ℝ) : Prop extends Regular P C H where
  base : 1024 ≤ Y
  broad : 256 ≤ Q
  small : 1 ≤ R
  density : R ≤ Y
  rows : Y^110 ≤ J
  tests : J*K ≤ N
  units : J^2*1024*Y ≤ Z
  sides : 4*R*J ≤ Z
  room : K^2 ≤ H
  cap : K ≤ P.card
  cut : Y^100 ≤ H
  law : RectLaw P H N (2*R*Q^2) (scale P C/Y)

namespace Stage
variable (a : Stage P C H R Y J N K Q Z)
include a

theorem yp : 0 < Y := by linarith [a.base]
theorem rp : 0 < R := by linarith [a.small]
theorem qp : 0 < Q := by linarith [a.broad]
theorem nn : 0 ≤ scale P C := scale_nn P a.pos
theorem np : 0 < (P.card:ℝ) := Nat.cast_pos.mpr a.nonempty
theorem yp₁ : 1 ≤ Y := by linarith [a.base]
theorem toJ {n : ℕ} (hn : n ≤ 110) : Y^n ≤ J :=
  (pow_le_pow_right₀ a.yp₁ hn).trans a.rows

theorem large : 1 ≤ J := by simpa using a.toJ (n := 0) (by decide)
theorem jp : 0 < J := one_pos.trans_le a.large
theorem zp : 0 < Z := by have := a.yp; have := a.jp; exact lt_of_lt_of_le (by positivity) a.units

theorem spend (hi : (I.card:ℝ) ≤ J) :
    (I.card:ℝ)^2 * threshold P C Z ≤ scale P C/Y := by
  have hz := a.zp
  have hp := a.yp
  have h : (I.card:ℝ)^2 * 1024 * Y ≤ Z := by apply le_trans _ a.units; gcongr
  rw [threshold,← div_eq_mul_inv,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hz hp]
  linarith only [mul_le_mul_of_nonneg_right h a.nn]

theorem sum_ok (hi : (I.card:ℝ) ≤ J)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, ((F i).card : ℝ)) :
    (P.card:ℝ)^2 * Q^2 ≤ 2*R*Q^2 * (∑ i ∈ I, ((F i).card : ℝ)) -
      (2*R*Q^2) * I.card * (2*(P.card:ℝ)^2 / Z) := by
  have hr := a.rp
  have hi' : 4*R*I.card ≤ Z := (mul_le_mul_of_nonneg_left hi (by positivity)).trans a.sides
  have hq := a.qp
  have hz := a.zp
  have hl : (2*R*Q^2)*I.card*(2*(P.card:ℝ)^2 / Z) ≤ (P.card:ℝ)^2 * Q^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hi' (show 0 ≤ (P.card:ℝ)^2 * Q^2 by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_right hs (sq_nonneg Q)]

theorem select (h : Room K Z B) (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => X i ×ˢ X' i)
    (hu : ∀ i ∈ I, X i ⊆ P) (hv : ∀ i ∈ I, X' i ⊆ P)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card : ℝ) * (X' i).card)) :
    ∃ i ∈ I, Bed P (X i) (X' i) I (fun i => X i ×ˢ X' i) C H K Q Z := by
  have hr := a.rp
  have hq := a.qp
  have hn := a.nn
  have hz := a.zp
  have hk := h.kpos
  have hp := a.np
  obtain ⟨i,hi,hb,he⟩ := a.law.select ho (fun _ hx => product_subset_product (hu _ hx) (hv _ hx))
    (by unfold threshold; positivity) hk.le (by positivity) (by positivity) (a.spend hi)
    ((mul_le_mul_of_nonneg_right hi hk.le).trans a.tests)
    (by positivity) (a.sum_ok hi (by simpa only [card_product,Nat.cast_mul] using hs))
  rw [card_product,Nat.cast_mul,div_le_iff₀ hz] at hb
  refine ⟨i,hi,a.toRegular,hu i hi,hv i hi,h.base,a.broad,?_,?_,a.room,a.cap,he⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hv i hi))) (show 0 ≤ Z*(X i).card by positivity)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hu i hi))) (show 0 ≤ Z*(X' i).card by positivity)]

theorem compare (ht : Tiled D N) (hd : D ⊆ P ×ˢ P) (hs : (P.card:ℝ)^2 ≤ R*D.card) :
    Many P H (scale P C/Y) D D := by
  apply a.law D hd ht
  apply hs.trans
  have hr := a.rp
  have hq : 1 ≤ Q^2 := one_le_pow₀ (by linarith [a.broad])
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hr,mul_le_mul_of_nonneg_left hq hr.le]) (Nat.cast_nonneg _)

end Stage

end Erdos89.Local

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

theorem restrict_bed (a : Bed P U V I G C H K Q Z) {G' : α → Finset Segment}
    (h : ∀ i ∈ I, ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i → z.2 ∈ G' i) :
    Bed P U V I G' C H K Q Z := by
  refine {a with tests := ?_}
  intro D hd ht hs
  obtain ⟨i,hi,A,ha,h₁,h₂,he⟩ := a.tests D hd ht hs
  exact ⟨i,hi,A,ha,h₁,fun _ hz => h i hi _ (ha.direct.all hz) (hd (h₁ _ hz)) (h₂ _ hz),he⟩

/-- For this source rectangle a single normalized coordinate has fixed
first residue on its first side. Only actual target segments are constrained. -/
def FixedFirst (P U V : Finset ℂ) (F : StableField) (I : Finset α)
    (G : α → Finset Segment) (M : ℝ) : Prop :=
  ∃ (p : Place F.K) (b : Bool) (X : Axis P F b),
    M^50 ≤ (prime p:ℝ) ∧ X.Normal p U V ∧
    (∀ x ∈ U, ∀ y ∈ U, X.residue p x = X.residue p y) ∧
    ∀ i ∈ I, ∃ Y : Axis P F b, ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i →
      val p (Y.delta z.2) = 1

theorem FixedFirst.impossible (a : Bed P U V I G C H K Q Z) (r : Reserves K Z B M k m)
    (f : FixedFirst P U V F I G M) : False := by
  obtain ⟨p,b,X,hp,hx,hc,ht⟩ := f
  have : ∀ i, ∃ Y : Axis P F b, i ∈ I → ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i →
      val p (Y.delta z.2) = 1 := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨Y,hy⟩ := ht i hi
      exact ⟨Y,fun _ => hy⟩
    exact ⟨X,fun h => (hi h).elim⟩
  choose Y hy using this
  let G' := fun i => (G i).filter fun s => val p ((Y i).delta s) = 1
  have a' : Bed P U V I G' C H K Q Z := restrict_bed a
    (fun i hi z hz hu hv => mem_filter.mpr ⟨hv,hy i hi z hz hu hv⟩)
  exact hp.not_gt (hx.characteristic a' r hc
    (fun i _ => ⟨Y i,fun _ hs => (mem_filter.mp hs).2⟩))

theorem small_family {R Y J N : ℝ} {L T : α → Finset ℂ}
    (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => L i ×ˢ T i)
    (hu : ∀ i ∈ I, L i ⊆ P) (hv : ∀ i ∈ I, T i ⊆ P)
    (hf : ∀ i ∈ I, FixedFirst P (L i) (T i) F I (fun j => L j ×ˢ T j) M) :
    R * ∑ i ∈ I, (((L i).card : ℝ) * (T i).card) < (P.card:ℝ)^2 := by
  by_contra! h
  obtain ⟨i,hi,b⟩ := a.select r.toRoom hi ho hu hv h
  exact (hf _ hi).impossible b r

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

/-- Cost of a single allowed part of a partition for each motion. -/
theorem one_mark (r : Regular P C H) (a : Good P H A) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (f : Segment → ι)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (left z) = f (left w))
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : ∀ i, ((bin D f i).card:ℝ) * Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ scale P C / Z := by
  have hp : 0 < Z := by linarith
  have hr : 1 ≤ Z := by linarith
  have hn := scale_nn P r.pos
  have hs : 2 / Z^2 ≤ 1 := (div_le_one (by positivity)).mpr
    ((by linarith : 2 ≤ Z).trans (le_self_pow₀ hr (by decide)))
  refine (marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid he hl f ?_
    (by positivity) hs).trans ?_
  · intro g hg
    have hcnt : (marked A f g).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨z,hz,ez,rfl⟩ := marked_iff.mp hi
      obtain ⟨w,hw,ew,rfl⟩ := marked_iff.mp hj
      exact hf _ hz _ hw (ez.trans ew.symm)
    refine (sum_le_card_nsmul _ _ (((2:ℝ)/Z^2)^2 * P.card) ?_).trans ?_
    · intro i _
      have h₁ : √((bin D f i).card:ℝ) ≤ P.card / Z^4 := by
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
        exact hc i
      have h₂ : (P.card:ℝ)/H ≤ P.card/Z^4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hh
      rw [weight,div_pow,← pow_mul,div_mul_eq_mul_div,mul_div_assoc,show 2*2 = (4:ℕ) by rfl]
      linarith only [h₁,h₂,show 0 ≤ (P.card:ℝ) / Z^4 by positivity]
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcnt)
  · rw [← mul_div_assoc,div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp]
    have he' : 64*Z ≤ Z^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he' hn]

theorem single_part (r : Regular P C H) (a : Good P H A) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : (D.card:ℝ) * Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ scale P C / Z := by
  apply one_mark r a he hl (fun _ => ()) (by intros; rfl) hz hh
  intro i
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ D)))
    (by positivity)).trans hc

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

/-- The first endpoint has a rare label, and at a fixed motion the change
of this label on first matches is prescribed. -/
theorem rare_cost [AddCommGroup ι] (r : Regular P C H) (a : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (f : ℂ → ι) (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.1.1)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
      f z.2.1 - f z.1.1 = f w.2.1 - f w.1.1) :
    (A.card:ℝ) ≤ scale P C / Z := by
  let U := P.filter fun x => ¬weighty P f (Z^8) x
  have hs : ∀ z ∈ A, left z ∈ U ×ˢ P := by
    intro z h
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (a.all h)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_offDiag.mp h₁).1,hl _ h⟩,
      (mem_offDiag.mp h₂).1⟩
  have hp : 0 < Z := by linarith
  apply one_mark r a (product_subset_product (filter_subset _ _) Subset.rfl) hs
    (fun p => f p.2 - f p.1) hf hz hh
  intro i
  rw [← le_div_iff₀ (by positivity : 0 < Z^8)]
  rw [sq,mul_div_assoc]
  apply Spatial.count_by (I := P) (f := Prod.snd) _ le_rfl (by positivity)
  · intro B hb he
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp only [card_empty,Nat.cast_zero]; positivity
    have h₁ : ¬weighty P f (Z^8) x.1 :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (hb hx)).1).1).2
    unfold weighty loads at h₁
    apply le_trans _ ((le_div_iff₀ (by positivity)).mpr (le_of_not_ge h₁))
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro y hy
      obtain ⟨h',hf'⟩ := mem_filter.mp (hb hy)
      refine mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp h').1).1,?_⟩
      have hh : f y.2 - f y.1 = f x.2 - f x.1 :=
        hf'.trans (mem_filter.mp (hb hx)).2.symm
      rw [show y.2 = x.2 from he _ hy _ hx] at hh
      exact sub_right_inj.mp hh
    · exact fun _ ha _ hb h => Prod.ext h (he _ ha _ hb)
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

/-- A collection of rectangles with disjoint sets of lengths. -/
structure Separate (P : Finset ℂ) (I : Finset α) (U V : α → Finset ℂ) : Prop where
  sub : ∀ i ∈ I, U i ⊆ P
  sub' : ∀ i ∈ I, V i ⊆ P
  disj : (I : Set α).PairwiseDisjoint U
  key : ∀ i ∈ I, ∀ j ∈ I, ∀ z ∈ all P, z.1 ∈ U i ×ˢ V i → z.2 ∈ U j ×ˢ V j → i = j

namespace Separate
variable (a : Stage P C H R Y J N K Q Z) (h : Separate P I X X')
include h

theorem sum : ∑ i ∈ I, ((X i).card : ℝ) ≤ P.card := by
  rw [← Nat.cast_sum,← card_biUnion h.disj]
  exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr h.sub))

theorem trim {I' : Finset α} (hi : I' ⊆ I) {W : α → Finset ℂ} (hw : ∀ i ∈ I', W i ⊆ X i) :
    Separate P I' W X' where
  sub i h := (hw i h).trans (Separate.sub (by assumption) i (hi h))
  sub' i ht := h.sub' i (hi ht)
  disj := fun _ ha _ hb he => (h.disj (hi ha) (hi hb) he).mono (hw _ ha) (hw _ hb)
  key i ha j hb z hz hs ht := h.key _ (hi ha) _ (hi hb) z hz
    (product_subset_product (hw i ha) Subset.rfl hs)
    (product_subset_product (hw j hb) Subset.rfl ht)

include a

theorem collect (hi : (I.card:ℝ) ≤ N)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card)) :
    ∃ A : Finset Comparison, Both P H A ∧
    (∀ z ∈ A, ∃ i ∈ I, z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) ∧
    scale P C / Y < A.card := by
  let F := fun i => X i ×ˢ X' i
  have ho : (I:Set α).PairwiseDisjoint F := fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inl (h.disj hx hy he))
  have ht : Tiled (I.biUnion F) N :=
    (Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)).mono (by simpa using hi)
  obtain ⟨A,ha,h₁,h₂,he⟩ := a.compare ht (biUnion_subset.mpr
    (fun _ hx => product_subset_product (h.sub _ hx) (h.sub' _ hx)))
    (by rw [card_biUnion ho,Nat.cast_sum];simpa only [F,card_product,Nat.cast_mul] using hs)
  refine ⟨A,ha,?_,he⟩
  intro z hz
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (h₁ _ hz)
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp (h₂ _ hz)
  have he := h.key _ hi _ hj _ (ha.direct.all hz) hx hy
  subst j
  exact ⟨i,hi,hx,hy⟩

theorem light (hi : (I.card:ℝ) ≤ N)
    (hl : ∀ i ∈ I, ((X i).card:ℝ)*Y^8 ≤ P.card) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.collect a hi hs
  let D := I.biUnion fun i => X i ×ˢ X i
  apply he.not_ge
  have hy := a.yp
  refine single_part a.toRegular ha.direct (D := D) (biUnion_subset.mpr
    fun _ hx => product_subset_product (h.sub _ hx) (h.sub _ hx)) ?_ a.base
    ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) ?_
  · intro z hz
    obtain ⟨i,hi,h₁,h₂⟩ := hb _ hz
    exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1⟩⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity))
    rw [Nat.cast_sum,sum_mul,sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.sum (Nat.cast_nonneg P.card))
    rw [sum_mul]
    apply sum_le_sum
    intro i h'
    rw [card_product,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ h') (Nat.cast_nonneg _)

end Separate

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option linter.unusedSectionVars false

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

theorem Stage.budget (a : Stage P C H R Y J N K Q Z) (h : Room K Z B) : J ≤ N := by
  have hk : 1 ≤ K := by linarith [h.ble,h.top]
  exact (le_mul_of_one_le_right a.jp.le hk).trans a.tests

theorem rare_sum [AddCommGroup ι] (a : Stage P C H R Y J N K Q Z)
    (h : Separate P I X X') (hi : (I.card:ℝ) ≤ N) (hi' : (I.card:ℝ) ≤ Y^8)
    (f : α → ℂ → ι)
    (hl : ∀ i ∈ I, ∀ x ∈ X i, ¬weighty P (f i) (Y^80) x)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.collect a hi hs
  have hp := a.yp
  have hn := a.nn
  have hz : 1024 ≤ Y^10 := a.base.trans (le_self_pow₀ a.yp₁ (by decide))
  apply he.not_ge
  have hh : (I.card:ℝ)*(scale P C/Y^10) ≤ scale P C/Y := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    have : (I.card:ℝ) * Y ≤ Y^10 :=
      (mul_le_mul_of_nonneg_right hi' hp.le).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ a.yp₁ (by decide))
    linarith only [mul_le_mul_of_nonneg_right this hn]
  apply le_trans _ hh
  apply cover_cost (fun i z => z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) hb
  intro i hm D hd hc
  obtain ⟨u,hu⟩ := hf _ hm
  apply rare_cost a.toRegular (ha.direct.mono hd) hz
    (by rw [← pow_mul]; exact (pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) (f i)
  · rw [← pow_mul]
    exact fun _ hx => hl _ hm _ (mem_product.mp (hc _ hx).1).1
  · intro z hz w hw hh'
    rw [hu _ (ha.direct.all (hd hz)) (hc _ hz).1 (hc _ hz).2,
      hu _ (ha.direct.all (hd hw)) (hc _ hw).1 (hc _ hw).2,hh']

theorem Separate.reduce [AddCommGroup ι] (a : Stage P C H R Y J N K Q Z)
    (h : Separate P I X X') (hi : (I.card:ℝ) ≤ N) (f : α → ℂ → ι)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    ∃ I' ⊆ I, (I'.card:ℝ) ≤ Y^8 ∧
      R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) ≤
      R * (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ) * (X' i).card)
        + 2*(P.card:ℝ)^2 := by
  let I' := I.filter fun i => (P.card:ℝ) ≤ (X i).card * Y^8
  have hs : I' ⊆ I := filter_subset _ _
  have hp := a.yp
  have hn := a.np
  have h' : Separate P I' X X' := h.trim hs (fun _ _ => Subset.rfl)
  have hc : (I'.card:ℝ) ≤ Y^8 := by
    apply le_of_mul_le_mul_right _ hn
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ I') => (mem_filter.mp hi).2))
    rw [← sum_mul,mul_comm (Y^8)]
    exact mul_le_mul_of_nonneg_right h'.sum (by positivity)
  have h₁ := (h.trim (show I \ I' ⊆ I from sdiff_subset) (fun _ _ => Subset.rfl)).light a
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hi) (by
      intro i hx
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun hc => hv (mem_filter.mpr ⟨hu,hc⟩)))
  let D := fun i => (X i).filter fun x => ¬ weighty P (f i) (Y^80) x
  have hd : ∀ i, D i ⊆ X i := fun _ => filter_subset _ _
  have h₂ := rare_sum a (h.trim hs (fun _ _ => hd _))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hi) hc f (fun _ _ _ hx => (mem_filter.mp hx).2)
    (fun i hi => by
      obtain ⟨u,hu⟩ := hf _ (hs hi)
      exact ⟨u,fun z hz hu' hv' => hu _ hz (product_subset_product (hd _) Subset.rfl hu')
        (product_subset_product (hd _) Subset.rfl hv')⟩)
  refine ⟨I',hs,hc,?_⟩
  have he : (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ)*(X' i).card) +
      (∑ i ∈ I', ((D i).card:ℝ)*(X' i).card) =
      ∑ i ∈ I', ((X i).card:ℝ)*(X' i).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    rw [← add_mul,← Nat.cast_add,card_filter_add_card_filter_not]
  have ht := sum_sdiff (f := fun i => ((X i).card:ℝ)*(X' i).card) hs
  linarith only [h₁,h₂,congrArg (R * ·) ht,congrArg (R * ·) he]

end Erdos89.Local

end

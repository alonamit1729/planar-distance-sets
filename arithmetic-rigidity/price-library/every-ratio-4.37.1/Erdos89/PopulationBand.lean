module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.LabelAction

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

/-- A disjoint union of rectangles with a budget for the number of pieces.
We keep diagonal points in the rectangles and remove them for comparisons. -/
inductive Tiled : Finset Segment → ℝ → Prop where
  | rect (U V : Finset ℂ) : Tiled (U ×ˢ V) 1
  | empty : Tiled ∅ 0
  | join {D E : Finset Segment} {x y : ℝ} :
      Tiled D x → Tiled E y → Disjoint D E → Tiled (D ∪ E) (x+y)
  | mono {D : Finset Segment} {x y : ℝ} : Tiled D x → x ≤ y → Tiled D y

variable {M K Q W d J : ℝ} {I : Finset ι} {F : ι → Finset Segment}

theorem Tiled.biUnion (ho : (I:Set ι).PairwiseDisjoint F)
    (h : ∀ i ∈ I, Tiled (F i) K) : Tiled (I.biUnion F) (I.card*K) := by
  induction I using Finset.induction_on with
  | empty => simpa using Tiled.empty
  | @insert i I hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply Tiled.join (h i (mem_insert_self ..))
      (ih (fun _ hx _ hy => ho (mem_insert_of_mem hx) (mem_insert_of_mem hy)) (fun _ hx => h _ (mem_insert_of_mem hx)))
    rw [disjoint_biUnion_right]
    exact fun j hj => ho (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)

theorem Tiled.by_first (X : ℂ → ι) (p : ι → ℂ → Prop) :
    Tiled ((U ×ˢ V).filter fun t => p (X t.1) t.2) (U.image X).card := by
  let F := fun i => (U.filter fun u => X u = i) ×ˢ V.filter (p i)
  have ho : (U.image X : Set ι).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht ht'
    exact hij (((mem_filter.mp (mem_product.mp ht).1).2).symm.trans
      (mem_filter.mp (mem_product.mp ht').1).2)
  have he : ((U ×ˢ V).filter fun t => p (X t.1) t.2) = (U.image X).biUnion F := by
    ext t
    simp only [F,mem_filter,mem_product,mem_biUnion]
    exact ⟨fun h => ⟨_,mem_image_of_mem _ h.1.1,⟨h.1.1,rfl⟩,h.1.2,h.2⟩,
      by rintro ⟨i,-,⟨hx,rfl⟩,hy,hp⟩; exact ⟨⟨hx,hy⟩,hp⟩⟩
  rw [he]
  simpa only [mul_one] using Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)

theorem Tiled.sum {w : Segment → ℝ} (h : Tiled D K) (hs : D ⊆ P ×ˢ P)
    (hm : 0 ≤ M) (hb : ∀ U ⊆ P, ∀ V ⊆ P, |∑ p ∈ U ×ˢ V, w p| ≤ M) :
    |∑ p ∈ D, w p| ≤ K*M := by
  induction h with
  | rect U V =>
    rw [one_mul]
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simpa
    rcases V.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · simpa
    exact hb U (fun u hu => (mem_product.mp (hs (mem_product.mpr ⟨hu,hy⟩ : (u,y) ∈ _))).1)
      V (fun v hv => (mem_product.mp (hs (mem_product.mpr ⟨hx,hv⟩ : (x,v) ∈ _))).2)
  | empty => simp
  | mono _ h ih => exact (ih hs).trans (mul_le_mul_of_nonneg_right h hm)
  | join _ _ h ih jh =>
    rw [sum_union h,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (union_subset_iff.mp hs).1)
      (jh (union_subset_iff.mp hs).2))

def Many (P : Finset ℂ) (H d : ℝ) (D E : Finset Segment) :=
  ∃ A : Finset Comparison, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D) ∧
    (∀ z ∈ A, z.2 ∈ E) ∧ d < A.card

def RectLaw (P : Finset ℂ) (H K W d : ℝ) : Prop :=
  ∀ D ⊆ P ×ˢ P, Tiled D K → (P.card:ℝ)^2 ≤ W * D.card → Many P H d D D

def Tests (P : Finset ℂ) (H K Q d : ℝ) (D : Finset Segment)
    (I : Finset ι) (F : ι → Finset Segment) :=
  ∀ E ⊆ D, Tiled E K → (D.card:ℝ) ≤ Q * E.card → ∃ j ∈ I, Many P H d E (F j)

theorem Both.target (b : Both P H A) {E F : Finset Segment}
    (hs : ∀ z ∈ A, z.1 ∈ E) (ht : ∀ z ∈ A, z.2 ∈ F)
    (h : ¬Many P H d E F) : (A.card:ℝ) ≤ d :=
  le_of_not_gt fun he => h ⟨A,b,hs,ht,he⟩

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

variable {M K Q W d J : ℝ} {I : Finset ι} {F F' : ι → Finset Segment}

theorem cover_cost {β : Type*} {T : Finset β}
    (p : ι → β → Prop) (hi : ∀ x ∈ T, ∃ i ∈ I, p i x)
    (he : ∀ i ∈ I, ∀ E ⊆ T, (∀ x ∈ E, p i x) → (E.card:ℝ) ≤ d) :
    (T.card:ℝ) ≤ I.card * d := by
  let G i := T.filter (p i)
  have hs : T ⊆ I.biUnion G := by
    intro x hx
    obtain ⟨i,hj,hk⟩ := hi x hx
    exact mem_biUnion.mpr ⟨i,hj,mem_filter.mpr ⟨hx,hk⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i h => he i h _ (filter_subset ..) (fun _ ht => (mem_filter.mp ht).2)

theorem Many.localize (h : Many P H M (I.biUnion F) (I.biUnion F'))
    (hm : (I.card:ℝ)^2 * d ≤ M) :
    ∃ i ∈ I, ∃ j ∈ I, Many P H d (F i) (F' j) := by
  obtain ⟨A,a,hs,ht,ha⟩ := h
  by_contra! h
  apply ha.not_ge
  apply le_trans _ hm
  rw [sq,mul_assoc]
  apply cover_cost (fun i z => z.1 ∈ F i) (fun _ hz => mem_biUnion.mp (hs _ hz))
  intro i hi B hb he
  apply cover_cost (fun j z => z.2 ∈ F' j) (fun _ hz => mem_biUnion.mp (ht _ (hb hz)))
  intro j hj E hE h'
  exact (a.mono (hE.trans hb)).target (fun _ hz => he _ (hE hz)) h' (h _ hi _ hj)

/-- If each candidate source has an unsuccessful test, unite one
such test from each candidate. A single application of the rectangle bound
would give a successful comparison between two of the original rectangles. -/
theorem RectLaw.select (l : RectLaw P H K W M)
    (ho : (I:Set ι).PairwiseDisjoint F)
    (hu : ∀ i ∈ I, F i ⊆ P ×ˢ P)
    (hd : 0 ≤ d) (hk : 0 ≤ J) (hw : 0 ≤ W) (hq : 0 < Q)
    (h₁ : (I.card:ℝ)^2 * d ≤ M) (h₂ : (I.card:ℝ)*J ≤ K)
    (hm : 0 ≤ B)
    (h₃ : (P.card:ℝ)^2 * Q ≤ W * (∑ i ∈ I, ((F i).card:ℝ)) - W*I.card*B) :
    ∃ i ∈ I, B ≤ (F i).card ∧ Tests P H J Q d (F i) I F := by
  by_contra! h
  have h₀ : ∀ i ∈ I, ∃ E ⊆ F i, Tiled E J ∧ (↑(F i).card:ℝ) ≤ Q * E.card+B ∧
      ∀ j ∈ I, ¬Many P H d E (F j) := by
    intro i hi
    by_cases hb : B ≤ (F i).card
    · have hh := h i hi hb
      unfold Tests at hh
      push Not at hh
      obtain ⟨E,hE,ht,he,hj⟩ := hh
      exact ⟨E,hE,ht,he.trans (le_add_of_nonneg_right hm),hj⟩
    · refine ⟨∅,empty_subset _,Tiled.empty.mono hk,by simpa using (le_of_not_ge hb),?_⟩
      rintro j _ ⟨A,-,he,-,hA⟩
      have := eq_empty_of_forall_notMem (s:=A) fun z hz => notMem_empty _ (he z hz)
      rw [this,card_empty,Nat.cast_zero] at hA
      exact hd.not_gt hA
  choose! E he ht ha hj using h₀
  have ho' : (I:Set ι).PairwiseDisjoint E := ho.mono_on fun _ hi => he _ hi
  have hs : I.biUnion E ⊆ P ×ˢ P :=
    biUnion_subset.mpr fun _ hi => (he _ hi).trans (hu _ hi)
  have hx := l _ hs ((Tiled.biUnion ho' ht).mono h₂)
  have ha' := sum_le_sum ha
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ha'
  have hf : (P.card:ℝ)^2 ≤ W*(I.biUnion E).card := by
    rw [card_biUnion ho',Nat.cast_sum]
    exact le_of_mul_le_mul_right (by linarith only [h₃,mul_le_mul_of_nonneg_left ha' hw]) hq
  have hl : Many P H M (I.biUnion E) (I.biUnion F) := by
    obtain ⟨A,a,hu,hv,hA⟩ := hx hf
    exact ⟨A,a,hu,fun _ hz => biUnion_mono he (hv _ hz),hA⟩
  obtain ⟨i,hi,j,hj',hij⟩ := hl.localize h₁
  exact hj i hi j hj' hij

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

variable {M K Q W d J : ℝ}

theorem Regular.trim (r : Regular P C H) (ha : A ⊆ Motion.all P) :
    ∃ B ⊆ A, Both P H B ∧ (A.card:ℝ) ≤ B.card + 128*C*P.card^3*log H := by
  obtain ⟨F,hf,hf',hf''⟩ := retain (F:=A) (fun z => Middle P H (ofPair z))
    (d:=64*C*P.card^3*log H) fun _ h => r.sparse.outside r.pos r.size (h.trans ha)
  obtain ⟨B,hb,hb',hb''⟩ := retain_image (F:=F) opposite_injective
    (fun z => Middle P H (ofPair z)) (d:=64*C*P.card^3*log H)
    (fun _ h => r.sparse.outside r.pos r.size
      (fun _ hz => by obtain ⟨z,hz',rfl⟩ := mem_image.mp (h hz); exact opposite_mem (ha (hf hz'))))
  refine ⟨B,hb.trans hf,⟨⟨(hb.trans hf).trans ha,fun _ h => hf' _ (hb h)⟩,?_⟩,
    by linarith only [hf'',hb'']⟩
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  · exact opposite_mem (ha (hf (hb ht)))
  · exact hb' _ ht

def Inner (P : Finset ℂ) (D : Finset Segment) := D ∩ P.offDiag

theorem many_of_bound (r : Regular P C H)
    (h : d + 128*C*P.card^3*log H < (comparisons (Inner P D) lengthOf).card) :
    Many P H d D D := by
  obtain ⟨A,ha,hb,hs⟩ := r.trim (comparisons_mono (inter_subset_right (s₁:=D) (s₂:=P.offDiag)) _)
  exact ⟨A,hb,fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).1).1,
    fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).2.1).1,by unfold Inner at h; linarith⟩

theorem card_inner (hs : D ⊆ P ×ˢ P) :
    (D.card:ℝ) ≤ (Inner P D).card + P.card := by
  have hh : D \ P.offDiag ⊆ P.diag := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (hs hp)
    exact mem_diag.mpr ⟨hx,by_contra fun he => hn (mem_offDiag.mpr ⟨hx,hy,he⟩)⟩
  have h := card_le_card hh
  rw [diag_card] at h
  unfold Inner
  have he := card_sdiff_add_card_inter D P.offDiag
  exact_mod_cast (show D.card ≤ (D ∩ P.offDiag).card + P.card by omega)

theorem rectangle_cs {Kr : ℝ} (hn : 0 < P.card) (hp : ratio P ≤ Kr)
    (hs : D ⊆ P ×ˢ P) (hw : 0 ≤ W)
    (ha : (P.card:ℝ)^2 ≤ W * D.card) (hb : 2*W ≤ P.card) :
    (P.card:ℝ)^3 * √(L P.card) ≤ 4*W^2*Kr*(comparisons (Inner P D) lengthOf).card := by
  have h₀ : (P.card:ℝ)^2 ≤ 2*W*(Inner P D).card := by
    linarith only [ha,mul_le_mul_of_nonneg_left (card_inner hs) hw,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₁ := comparisons_cs (S:=Inner P D) (f:=lengthOf) (B:=distanceSet P)
    fun p h => mem_image_of_mem _ (mem_inter.mp h).2
  have h₂ : ((Inner P D).card:ℝ)^2 ≤
      distinctDistances P * (comparisons (Inner P D) lengthOf).card := by exact_mod_cast h₁
  unfold ratio at hp
  rw [div_le_iff₀ (by positivity)] at hp
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h₀ 2) (sqrt_nonneg (L P.card))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ W^2*√(L P.card)),
    mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ W^2*(comparisons (Inner P D) lengthOf).card)]

theorem Regular.first {Kr : ℝ} (r : Regular P C H) (hp : ratio P ≤ Kr)
    (hw : 0 ≤ W) (hb : 2*W ≤ P.card)
    (he : 4*W^2*Kr*(d+128*C*P.card^3*log H) < (P.card:ℝ)^3 * √(L P.card)) :
    RectLaw P H K W d := by
  intro D hs _ ha
  apply many_of_bound r
  have hk : 0 ≤ Kr := le_trans (by unfold ratio; positivity) hp
  exact lt_of_mul_lt_mul_left (he.trans_le (rectangle_cs r.nonempty hp hs hw ha hb))
    (by positivity)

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

variable {X : ℂ → ι} {Y : ℂ → κ} {x y t v d : ℝ}

def shield (P : Finset ℂ) (H Z x y : ℝ) :=
  2*P.card*Z^2 ≤ H*(x+y) → comparable Z x y

def near (P : Finset ℂ) (H Z x y : ℝ) :=
  2*P.card*Z^6 ≤ H*x → x ≤ Z^8 * y

theorem shield.near (r : Regular P C H) (hz : 2 ≤ Z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (h : shield P H Z x t) (h' : shield P H Z y t) : near P H Z x y := by
  have hp : 0 < Z := by linarith
  have hh : 0 < H := by linarith [r.size]
  intro ha
  have h₁ := (h (by
    linarith only [ha,mul_nonneg hh.le ht,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ Z) (show (2:ℕ) ≤ 6 by decide))
        (Nat.cast_nonneg (α:=ℝ) P.card)])).1
  have h₂ := (h' (by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Z^4)
    linarith only [ha,mul_le_mul_of_nonneg_left h₁ hh.le,
      mul_nonneg (by positivity : 0 ≤ Z^4 * H) hy])).2
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Z^4)]

def protect (P : Finset ℂ) (H Z : ℝ) (X : ℂ → ι) (Y : ℂ → κ) (z : Comparison) :=
  shield P H Z (freq P X (X z.1.1)) (freq P Y (Y z.2.1))

theorem protection_cost (r : Regular P C H) (a : Good P H A)
    (b : aligned A X Y) (hz : 2 ≤ Z)
    (he : ∀ z ∈ A, ¬protect P H Z X Y z) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hp : 0 < Z := by linarith
  apply skew_cost r a a.sides b (by positivity) (Zsmall hz)
  · exact fun _ hx => skew_of_not_comparable (fun h => he _ hx (fun _ => h)) hp
  · intro z hx
    apply allowance r hp _ le_rfl
    exact of_not_not fun h => he _ hx fun hc => False.elim (h hc)

def close (P : Finset ℂ) (H Z : ℝ) (X : ℂ → ι) (p : Segment) :=
  near P H Z (freq P X (X p.1)) (freq P X (X p.2)) ∧
  near P H Z (freq P X (X p.2)) (freq P X (X p.1))

theorem some_close (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C < A.card) :
    ∃ z ∈ A, close P H Z X z.1 := by
  obtain ⟨F,hF,he,h₀⟩ := retain (protect P H Z X Y) (F:=A)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
  obtain ⟨B,hB,hf,h₁⟩ := retain_image
    (F:=F) Cells.flip_inj (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.flip.mono (hs.trans (image_mono _ hF))) (b.flip.mono (hs.trans (image_mono _ hF))) hz
  have hp : 0 < (B.card:ℝ) := by linarith only [h,h₀,h₁]
  obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨z,hF (hB hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..) (freq_nonneg ..)
    (he _ (hB hz')) (hf _ hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..)
      (freq_nonneg ..) (hf _ hz') (he _ (hB hz'))⟩

variable {K Q : ℝ} {I : Finset α} {F : α → Finset Segment}

def AlignedOn (P : Finset ℂ) (H : ℝ) (D : Finset Segment) (X : ℂ → ι)
    (I : Finset α) (F : α → Finset Segment) :=
  ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ D) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ Y : ℂ → ι, Link A X Y

theorem Tests.near (r : Regular P C H) (test : Tests P H K Q d D I F)
    (hb : AlignedOn P H D X I F) (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C ≤ d)
    (he : E ⊆ D) (ht : Tiled E K) (ha : (D.card:ℝ) ≤ Q * E.card) :
    ∃ p ∈ E, close P H Z X p := by
  obtain ⟨i,hi,A,a,hl,hr,h₀⟩ := test E he ht ha
  obtain ⟨Y,b⟩ := hb i hi A a (fun _ hx => he (hl _ hx)) hr
  obtain ⟨z,hz,hc⟩ := some_close r a b hz (h.trans_lt h₀)
  exact ⟨_,hl _ hz,hc⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion
set_option linter.unusedSectionVars false

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {K Q M d x : ℝ} {f : ι → ℝ} {I J : Finset ι}

/-- Median over the points of the set, with ties retained on both sides. -/
structure Median (I : Finset ι) (f : ι → ℝ) (x : ℝ) : Prop where
  value : x ∈ I.image f
  below : (I.card:ℝ) ≤ 2*((I.filter fun i => f i ≤ x).card:ℝ)
  above : (I.card:ℝ) ≤ 2*((I.filter fun i => x ≤ f i).card:ℝ)

theorem exists_median (hi : I.Nonempty) (f : ι → ℝ) : ∃ x, Median I f x := by
  let T := I.filter fun i => (I.card:ℝ) ≤ 2*((I.filter fun j => f i ≤ f j).card:ℝ)
  have ht : T.Nonempty := by
    obtain ⟨a,ha,h⟩ := I.exists_min_image f hi
    exact ⟨a,mem_filter.mpr ⟨ha,by rw [filter_true_of_mem h]; linarith [Nat.cast_nonneg (α:=ℝ) I.card]⟩⟩
  obtain ⟨a,ha,h⟩ := T.exists_max_image f ht
  refine ⟨f a,mem_image_of_mem _ (mem_filter.mp ha).1,?_,(mem_filter.mp ha).2⟩
  by_contra! h'
  let J := I.filter fun i => ¬f i ≤ f a
  have hj : (I.card:ℝ) < 2*(J.card:ℝ) := by
    have he := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) fun i => f i ≤ f a)
    rw [Nat.cast_add] at he
    unfold J
    linarith
  have hp : 0 < (J.card:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) I.card]
  obtain ⟨b,hb,h₀⟩ := J.exists_min_image f (card_pos.mp (Nat.cast_pos.mp hp))
  apply (mem_filter.mp hb).2
  apply h
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp hb).1,hj.le.trans ?_⟩
  gcongr
  exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,h₀ _ hj⟩

theorem Median.low (h : Median I f x) {T : ℝ} (hx : x < T) :
    (I.card:ℝ) ≤ 2*((I.filter fun i => f i < T).card:ℝ) := by
  apply h.below.trans
  gcongr

theorem Median.high (h : Median I f x) {T : ℝ} (hx : T ≤ x) :
    (I.card:ℝ) ≤ 2*((I.filter fun i => T ≤ f i).card:ℝ) := by
  apply h.above.trans
  gcongr

def Few (I : Finset ι) (Q M : ℝ) (p : ι → Prop) :=
  ∀ J ⊆ I, (∀ i ∈ J, p i) → Q*J.card ≤ M*I.card

def Most (I : Finset ι) (Q M : ℝ) (p : ι → Prop) :=
  Few I Q M (fun i => ¬p i)

variable {p₁ p₂ : ι → Prop}

theorem Few.mono (h : Few I Q M p₁) (he : ∀ i ∈ I, p₂ i → p₁ i) : Few I Q M p₂ :=
  fun J hj ht => h J hj fun i hi => he i (hj hi) (ht i hi)

theorem Most.mono (h : Most I Q M p₁) (he : ∀ i ∈ I, p₁ i → p₂ i) : Most I Q M p₂ :=
  Few.mono h fun i hi hn h => hn (he _ hi h)

theorem Few.union (h : Few I Q M p₁) (h' : Few I Q K p₂) :
    Few I Q (M+K) (fun i => p₁ i ∨ p₂ i) := by
  intro J hj h₀
  have ha := h _ ((filter_subset p₁ J).trans hj) fun _ hx => (mem_filter.mp hx).2
  have hb := h' _ ((filter_subset (fun i => ¬p₁ i) J).trans hj)
    fun _ hx => (h₀ _ (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  rw [← card_filter_add_card_filter_not (s:=J) p₁,Nat.cast_add,mul_add,add_mul]
  exact add_le_add ha hb

theorem Most.inter (h : Most I Q M p₁) (h' : Most I Q K p₂) :
    Most I Q (M+K) (fun i => p₁ i ∧ p₂ i) :=
  (Few.union h h').mono fun _ _ hn => or_iff_not_imp_left.mpr fun he h' => hn ⟨of_not_not he,h'⟩

theorem Most.size (h : Most I Q M p₁) [DecidablePred p₁] :
    (Q-M) * I.card ≤ Q*(I.filter p₁).card := by
  have hb := h _ (filter_subset (fun i => ¬p₁ i) I) fun _ hx => (mem_filter.mp hx).2
  have hh := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) p₁)
  rw [Nat.cast_add] at hh
  linarith only [hb,congrArg (Q * ·) hh]

theorem Most.half (h : Most I Q M p₁) [DecidablePred p₁] (hq : 0 < Q) (he : 2*M ≤ Q) :
    (I.card:ℝ) ≤ 2*((I.filter p₁).card:ℝ) :=
  le_of_mul_le_mul_left (by linarith only [h.size,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) I.card)]) hq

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

variable {f : ℂ → ℝ} {K Q d x v y : ℝ} {X : ℂ → ι} {I : Finset α} {F : α → Finset Segment}

def hits (P U V : Finset ℂ) (H Z Q : ℝ) (f : ℂ → ℝ) :=
  ∀ E ⊆ U, (U.card:ℝ) ≤ Q*E.card →
    ∀ T ⊆ V, (V.card:ℝ) ≤ Q*T.card →
    ∃ u ∈ E, ∃ v ∈ T, near P H Z (f u) (f v) ∧ near P H Z (f v) (f u)

def loads (P : Finset ℂ) (X : ℂ → ι) (x : ℂ) := freq P X (X x)

theorem Tests.hits (r : Regular P C H) (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : AlignedOn P H (U ×ˢ V) X I F) (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C ≤ d)
    (hk : 1 ≤ K) (hq : 0 ≤ Q) :
    Local.hits P U V H Z Q (loads P X) := by
  intro E he he' T ht ht'
  have ha : ((U ×ˢ V).card:ℝ) ≤ Q^2*(E ×ˢ T).card := by
    simp only [card_product,Nat.cast_mul]
    exact (mul_le_mul he' ht' (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨⟨x,y⟩,hp,hc⟩ := test.near r hb hz h (product_subset_product he ht)
    ((Tiled.rect E T).mono hk) ha
  exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,hc⟩

theorem hits.symm (h : hits P U V H Z Q f) : hits P V U H Z Q f := by
  intro E he he' T ht ht'
  obtain ⟨x,hx,y,hy,h₀,h₁⟩ := h T ht ht' E he he'
  exact ⟨y,hy,x,hx,h₁,h₀⟩

def Band (Z v x : ℝ) := v ≤ Z*x ∧ x ≤ Z*v

theorem hits.limits (h : hits P U V H Z Q f) (hh : 0 < H)
    {E T : Finset ℂ} (he : E ⊆ U) (he' : (U.card:ℝ) ≤ Q*E.card)
    (ht : T ⊆ U) (ht' : (U.card:ℝ) ≤ Q*T.card)
    (hx : ∀ u ∈ E, f u ≤ x) (hy : ∀ u ∈ T, y ≤ f u)
    (hy' : 2*P.card*Z^6 ≤ H*y) (hx' : 2*P.card*Z^6 ≤ H*(Z^8*x)) :
    Most V Q 2 (fun u => y ≤ Z^8*f u ∧ f u ≤ Z^8*x) := by
  have ha : Most V Q 1 (fun u => y ≤ Z^8*f u) := by
    intro D hd hd'
    rw [one_mul]
    by_contra! ha
    obtain ⟨a,ha,b,hb,h₁,-⟩ := h T ht ht' D hd ha.le
    have h₂ := hy _ ha
    exact hd' _ hb (h₂.trans (h₁ (hy'.trans (mul_le_mul_of_nonneg_left h₂ hh.le))))
  have hb : Most V Q 1 (fun u => f u ≤ Z^8*x) := by
    intro D hd hd'
    rw [one_mul]
    by_contra! hb
    obtain ⟨a,ha,b,hb,-,h₁⟩ := h E he he' D hd hb.le
    have h₂ := le_of_not_ge (hd' _ hb)
    exact hd' _ hb ((h₁ (hx'.trans (mul_le_mul_of_nonneg_left h₂ hh.le))).trans
      (mul_le_mul_of_nonneg_left (hx _ ha) (by positivity)))
  simpa only [one_add_one_eq_two] using ha.inter hb

theorem hits.bands (h : hits P U V H Z Q f) (hh : 0 < H) (hz : 2 ≤ Z)
    (hq : 4 ≤ Q) (hf : Median U f v) (hv : 2*P.card*Z^14 ≤ H*v) :
    Most U Q 2 (fun u => Band (Z^16) v (f u)) ∧
    Most V Q 2 (fun u => Band (Z^16) v (f u)) := by
  have hp : 0 < Z := by linarith
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*P.card*Z^14).trans hv) hh
  have hz' : 1 ≤ Z := by linarith
  have hx : 2*P.card*Z^6 ≤ H*v := le_trans (by gcongr; norm_num) hv
  have ht : ∀ (k : ℕ), 2*P.card*Z^6 ≤ H*(Z^k*v) := fun k =>
    hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv' (one_le_pow₀ hz')) hh.le)
  have he : Most V Q 2 (fun u => Band (Z^8) v (f u)) :=
    h.limits hh (filter_subset ..)
      (hf.below.trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _)))
      (filter_subset ..) (hf.above.trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _)))
      (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2) hx (ht 8)
  have hV := (he.half (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _))
  have hx' : 2*P.card*Z^6 ≤ H*(v/Z^8) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hv]
  have ht' : 2*P.card*Z^6 ≤ H*(Z^8*(Z^8*v)) := by rw [← mul_assoc (Z^8),← pow_add]; exact ht _
  have h' := h.symm.limits hh (filter_subset ..) hV (filter_subset ..) hV
    (fun _ hx => (mem_filter.mp hx).2.2)
    (fun _ hx => (div_le_iff₀ (by positivity : 0 < Z^8)).mpr
      (by rw [mul_comm]; exact (mem_filter.mp hx).2.1)) hx' ht'
  constructor
  · apply h'.mono
    intro u _ hu
    exact ⟨by linarith only [(div_le_iff₀ (by positivity : 0 < Z^8)).mp hu.1],
      by linarith only [hu.2]⟩
  · apply he.mono
    intro u _ hu
    have hp' := pow_le_pow_right₀ hz' (show (8:ℕ) ≤ 16 by decide)
    have hn := nonneg_of_mul_nonneg_right (hv'.trans hu.1) (by positivity : 0 < Z^8)
    exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right hp' hn),
      hu.2.trans (mul_le_mul_of_nonneg_right hp' hv')⟩

end Erdos89.Local

end

module

public import Erdos89.RayActions

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {U V : Finset F} {x y a b : F}

def ways (D : Finset (Aff1 F)) (a b x y : F) : ℝ :=
  (D.filter (fun g => g • a = b ∧ g • x = y)).card

def affineBase (F : Type*) [Field F] [Fintype F] : Finset (Aff1 F) :=
  univ.filter fun g => g.slope ∈ (⊥ : Subfield F)

lemma base_match {s : F} (hs : s ∈ (⊥ : Subfield F)) (hs' : s ≠ 0) (a b : F) :
    ∃ g ∈ affineBase F, g.slope = s ∧ g • a = b := by
  let g : Aff1 F := ⟨Units.mk0 _ hs',b-s*a⟩
  exact ⟨g,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl,by change s*a+(b-s*a) = b; ring⟩

lemma ways_same (a b : F) : ways (affineBase F) a b a b = (ringChar F:ℝ)-1 := by
  let D := (affineBase F).filter fun g => g • a = b ∧ g • a = b
  have hd : D.card = ((base F).erase 0).card := by
    refine card_bij (fun g _ => g.slope) ?_ ?_ ?_
    · intro g hg
      exact mem_erase.mpr ⟨g.slope_ne,in_base.mpr (mem_filter.mp (mem_filter.mp hg).1).2⟩
    · intro g hg h hh he
      exact Aff1.eq_of_image he ((mem_filter.mp hg).2.1.trans (mem_filter.mp hh).2.1.symm)
    · intro s hs
      obtain ⟨hs,hb⟩ := mem_erase.mp hs
      obtain ⟨g,hg,he,h⟩ := base_match (in_base.mp hb) hs a b
      exact ⟨g,mem_filter.mpr ⟨hg,h,h⟩,he⟩
  change (D.card:ℝ) = _
  have hh := card_erase_add_one (show (0:F) ∈ base F from in_base.mpr (zero_mem _))
  rw [← hd,base_card] at hh
  rw [← hh,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

lemma ways_one (h : Ray V) (ha : x-a ∈ V) (hb : y-b ∈ V)
    (hx : a ≠ x) (hy : b ≠ y) : ways (affineBase F) a b x y = 1 := by
  let s := (y-b)/(x-a)
  have hn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)
  obtain ⟨g,hg,he,he'⟩ := base_match (h.det ha (sub_ne_zero.mpr hx.symm) hb) hn a b
  have he'' : g • x = y := by
    rw [Aff1.smul_def] at he' ⊢
    have he₂ : g.slope * (x-a) = y-b := by rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)]
    linear_combination he' + he₂
  unfold ways
  rw [Nat.cast_eq_one]
  refine card_eq_one.mpr ⟨g,?_⟩
  ext k
  rw [mem_singleton]
  refine ⟨fun hk => ?_,by rintro rfl; exact mem_filter.mpr ⟨hg,he',he''⟩⟩
  obtain ⟨_,hk₁,hk₂⟩ := mem_filter.mp hk
  exact Aff1.eq_of_two hx (hk₁.trans he'.symm) (hk₂.trans he''.symm)

def delta {α : Type*} [DecidableEq α] (x y : α) : ℝ := if x = y then 1 else 0

theorem ways_formula (h : Ray V) (ha : x-a ∈ V) (hb : y-b ∈ V) :
    ways (affineBase F) a b x y =
      (ringChar F:ℝ) * delta a x * delta b y - delta a x - delta b y + 1 := by
  by_cases hx : a = x
  · subst x
    by_cases hy : b = y
    · subst y
      rw [ways_same]
      simp [delta]
    · have he : ((affineBase F).filter fun g => g • a = b ∧ g • a = y) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun _ hg =>
          hy ((mem_filter.mp hg).2.1.symm.trans (mem_filter.mp hg).2.2)
      simp [ways,delta,he,hy]
  · by_cases hy : b = y
    · subst y
      have he : ((affineBase F).filter fun g => g • a = b ∧ g • x = b) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun g hg => hx ((MulAction.toPerm g).injective
          ((mem_filter.mp hg).2.1.trans (mem_filter.mp hg).2.2.symm))
      simp [ways,delta,he,hx]
    · simp [ways_one h ha hb hx hy,delta,hx,hy]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

def countAt (U : ∀ i, Finset (Aff1 (F i))) (p q : Space F × Space F) (i : ι) :=
  ways (U i) (p.1 i) (p.2 i) (q.1 i) (q.2 i)

def joint (a b : Space F → ℝ) (p : Space F × Space F) := a p.1 * b p.2

def earned (a b : Space F → ℝ) (p : Space F × Space F) (g : Moves F) :=
  if g • p.1 = p.2 then joint a b p else 0

lemma sum_earned (a b : Space F → ℝ) (g : Moves F) :
    ∑ p, earned a b p g = corr b a g := by
  rw [Fintype.sum_prod_type]
  simp [earned,joint,corr,mul_comm]

lemma path_count (U : ∀ i, Finset (Aff1 (F i))) (p q : Space F × Space F) :
    (((Fintype.piFinset U).filter fun g => g • p.1 = p.2 ∧ g • q.1 = q.2).card:ℝ)
      = ∏ i, countAt U p q i := by
  let D := fun i => (U i).filter (fun g => g • p.1 i = p.2 i ∧ g • q.1 i = q.2 i)
  have he : ((Fintype.piFinset U).filter fun g => g • p.1 = p.2 ∧ g • q.1 = q.2) =
      Fintype.piFinset D := by
    ext g
    simp only [D,mem_filter,Fintype.mem_piFinset,funext_iff,act_coord]
    exact ⟨fun h i => ⟨h.1 i,h.2.1 i,h.2.2 i⟩,fun h =>
      ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩⟩
  rw [he,Fintype.card_piFinset,Nat.cast_prod]
  rfl

lemma sum_earned_pair (a b : Space F → ℝ) (U : ∀ i, Finset (Aff1 (F i)))
    (p q : Space F × Space F) :
    ∑ g ∈ Fintype.piFinset U, earned a b p g * earned a b q g =
      joint a b p * (joint a b q * ∏ i, countAt U p q i) := by
  rw [← path_count,← sum_boole,mul_sum,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : g • p.1 = p.2 <;> by_cases hq : g • q.1 = q.2 <;> simp [earned,hp,hq]

theorem product_moment (a b : Space F → ℝ) (U : ∀ i, Finset (Aff1 (F i))) :
    ∑ g ∈ Fintype.piFinset U, corr b a g ^ 2 =
      ∑ p, joint a b p * ∑ q, joint a b q * ∏ i, countAt U p q i := by
  calc
    _ = ∑ g ∈ Fintype.piFinset U, ∑ p, ∑ q, earned a b p g * earned a b q g := by
      refine sum_congr rfl fun g _ => ?_
      simp_rw [← mul_sum,← sum_mul,sum_earned,sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun q _ => sum_earned_pair _ _ _ _ _

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

def Center (f : Space F → ℝ) (i : ι) (U : Finset (F i)) :=
  ∀ x, (∑ t ∈ U, f (x+Pi.single i t)) = 0

def OnBlock (f : Space F → ℝ) (X : Finset (Space F)) :=
  ∀ x, f x ≠ 0 → x ∈ X

def restrictTo (X : Finset (Space F)) (f : Space F → ℝ) (x : Space F) :=
  if x ∈ X then f x else 0

lemma on_restrict (X : Finset (Space F)) (f : Space F → ℝ) : OnBlock (restrictTo X f) X := by
  intro x hx
  by_contra h
  exact hx (if_neg h)

lemma Bands.restrict_center (d : Bands H I V c T n) (hX : X ∈ cells V)
    (ha : Center a i (V i)) : Center (restrictTo X a) i (V i) := by
  intro x
  have he : (∑ t ∈ V i, restrictTo X a (x+Pi.single i t)) =
      ∑ t ∈ V i, if x ∈ X then a (x+Pi.single i t) else 0 := by
    refine sum_congr rfl fun t ht => ?_
    simp only [restrictTo,d.axis_set ht x hX]
  rw [he,sum_ite_irrel,ha,sum_const_zero,ite_self]

lemma Center.cancel {W : Finset (F i)} (h : Center f i W) (hw : W.Nonempty)
    (k : Space F → ℝ) (hk : ∀ x, ∀ t ∈ W, k (x + Pi.single i t) = k x) :
    (∑ x, f x * k x) = 0 := by
  have hm : (W.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hw).ne'
  apply mul_left_cancel₀ hm
  rw [← nsmul_eq_mul,← sum_const,mul_zero]
  have he (t) (ht : t ∈ W) :
      (∑ x, f x * k x) = ∑ x, f (x+Pi.single i t) * k x := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i t)) (fun x => f x * k x)]
    exact sum_congr rfl fun x _ => congrArg _ (hk _ _ ht)
  rw [sum_congr rfl he,sum_comm]
  exact sum_eq_zero fun x _ => by rw [← sum_mul,h x,zero_mul]

lemma Center.first {W : Finset (F i)} (h : Center a i W) (hw : W.Nonempty)
    (k : Space F × Space F → ℝ)
    (hk : ∀ x y, ∀ t ∈ W, k (x + Pi.single i t,y) = k (x,y)) :
    (∑ q, joint a b q * k q) = 0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_eq_zero fun y _ => by
    simp only [joint,mul_assoc]
    exact h.cancel hw (fun x => b y * k (x,y)) (fun _ _ ht => by rw [hk _ _ _ ht])

lemma Center.second {W : Finset (F i)} (h : Center b i W) (hw : W.Nonempty)
    (k : Space F × Space F → ℝ)
    (hk : ∀ x y, ∀ t ∈ W, k (x,y + Pi.single i t) = k (x,y)) :
    (∑ q, joint a b q * k q) = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun x _ => by
    simp only [joint,mul_comm (a x),mul_assoc]
    exact h.cancel hw (fun y => k (x,y) * a x) (fun _ _ ht => by rw [hk _ _ _ ht])

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

def diagAt (p q : Space F × Space F) (i : ι) :=
  (ringChar (F i):ℝ) * delta (p.1 i) (q.1 i) * delta (p.2 i) (q.2 i)
def ker (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι) (p q : Space F × Space F) (i : ι) :=
  if i ∈ J then diagAt p q i else countAt U p q i
def rest (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι) (p : Space F × Space F)
    (i : ι) (q : Space F × Space F) := ∏ j ∈ univ.erase i, ker U J p q j

lemma rest_eq {q' : Space F × Space F}
    (h : ∀ j, j ≠ i → q.1 j = q'.1 j ∧ q.2 j = q'.2 j) :
    rest U J p i q = rest U J p i q' := by
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := h j (mem_erase.mp hj).1
  rw [ker,ker,diagAt,diagAt,countAt,countAt,h₁,h₂]

lemma rest_left (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι)
    (p : Space F × Space F) (x y : Space F) (v : F i) :
    rest U J p i (x+Pi.single i v,y) = rest U J p i (x,y) := by
  refine rest_eq (fun j hj => ?_)
  exact ⟨by simp [Pi.single_eq_of_ne hj],rfl⟩

lemma rest_right (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι)
    (p : Space F × Space F) (x y : Space F) (v : F i) :
    rest U J p i (x,y+Pi.single i v) = rest U J p i (x,y) := by
  refine rest_eq (fun j hj => ?_)
  exact ⟨rfl,by simp [Pi.single_eq_of_ne hj]⟩

lemma ker_insert (U : ∀ i, Finset (Aff1 (F i))) (J : Finset ι)
    (p q : Space F × Space F) (i : ι) :
    (∏ j, ker U (insert i J) p q j) = diagAt p q i * rest U J p i q := by
  rw [← mul_prod_erase _ _ (mem_univ i),show ker U (insert i J) p q i = diagAt p q i by
    simp [ker]]
  exact congrArg _ (prod_congr rfl fun j hj => by
    simp only [ker,mem_insert,(mem_erase.mp hj).1,false_or])

lemma cancel_ways (p : Space F × Space F) (J : Finset ι) (hi : i ∉ J)
    (U : ∀ i, Finset (Aff1 (F i))) (ha : Center a i (V i)) (hb : Center b i (V i))
    (hv : Ray (V i)) (hu : U i = affineBase (F i))
    (h : ∀ q, joint a b q ≠ 0 → q.1 i - p.1 i ∈ V i ∧ q.2 i - p.2 i ∈ V i) :
    (∑ q, joint a b q * ∏ j, ker U J p q j) =
      ∑ q, joint a b q * ∏ j, ker U (insert i J) p q j := by
  let w := rest U J p i
  have hw : (V i).Nonempty := ⟨0,hv.zero⟩
  have hc := ha.first (b:=b) hw w (fun _ _ _ _ => rest_left _ _ _ _ _ _)
  have hd := ha.first (b:=b) hw (fun q => delta (p.2 i) (q.2 i) * w q)
    (fun x y v _ => by unfold w; rw [rest_left])
  have he := hb.second (a:=a) hw (fun q => delta (p.1 i) (q.1 i) * w q)
    (fun x y v _ => by unfold w; rw [rest_right])
  nth_rw 1 [← sub_zero (∑ q, joint a b q * ∏ j, ker U (insert i J) p q j)]
  rw [← he]
  conv_rhs => rw [← sub_zero (_ - _), ← hd, ← add_zero (_ - _), ← hc]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : joint a b q = 0
  · simp [hq]
  rw [ker_insert,← mul_prod_erase _ _ (mem_univ i),ker,if_neg hi,countAt,hu,
    ways_formula hv (h q hq).1 (h q hq).2]
  unfold w rest diagAt
  ring

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

def allowance (H : Finset (Moves F)) (I : Finset ι) (i : ι) :=
  if i ∈ I then affineBase (F i) else projected H i

lemma Bands.in_product (d : Bands H I V c T n) :
    H ⊆ Fintype.piFinset (allowance H I) := by
  intro g hg
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i ∈ I
  · rw [allowance,if_pos hi]
    exact mem_filter.mpr ⟨mem_univ _,(d.on _ hi).prime _ hg⟩
  · rw [allowance,if_neg hi]
    exact mem_image_of_mem (fun g => g i) hg

lemma Bands.local_diag (d : Bands H I V c T n) (p : Space F × Space F)
    (h : GoodInput c I p.1) :
    ∏ i, ker (allowance H I) I p p i ≤ vol V * (T^2)^Fintype.card ι := by
  have he : vol V * (T^2)^Fintype.card ι = ∏ i, (V i).card * T^2 := by
    rw [prod_mul_distrib,prod_const,card_univ,vol,blockSet,Fintype.card_piFinset,Nat.cast_prod]
  rw [he]
  have hi (i) : 0 ≤ ker (allowance H I) I p p i := by
    by_cases h : i ∈ I
    · simp [ker,h,diagAt,delta]
    · rw [ker,if_neg h,countAt,ways]
      exact Nat.cast_nonneg _
  refine prod_le_prod₀ (fun i _ => hi i) fun i _ => ?_
  by_cases h' : i ∈ I
  · rw [ker,if_pos h',diagAt,(d.on _ h').line.card]
    simp only [delta,if_true,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith [d.large])
  · rw [ker,if_neg h',countAt,allowance,if_neg h',ways,(d.off _ h').1]
    simpa using (d.off _ h').2 _ (h i h') (p.2 i)

lemma Bands.local_zero (d : Bands H I V c T n) (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (hp : p.1 ∈ X ∧ p.2 ∈ Y) (hq : q.1 ∈ X ∧ q.2 ∈ Y) (he : q ≠ p) :
    ∏ i, ker U I p q i = 0 := by
  by_contra hn
  apply he
  have hv (i) : q.1 i = p.1 i ∧ q.2 i = p.2 i := by
    by_cases hi : i ∈ I
    · by_contra hu
      apply hn
      refine prod_eq_zero (mem_univ i) ?_
      rw [ker,if_pos hi,diagAt]
      rcases not_and_or.mp hu with hh | hh <;> simp [delta,Ne.symm hh]
    · exact ⟨d.same_off hX hq.1 hp.1 hi,d.same_off hY hq.2 hp.2 hi⟩
  exact Prod.ext (funext fun i => (hv i).1) (funext fun i => (hv i).2)

lemma joint_mem (ha : OnBlock a X) (hb : OnBlock b Y) (hp : joint a b p ≠ 0) :
    p.1 ∈ X ∧ p.2 ∈ Y := by
  rw [joint,mul_ne_zero_iff] at hp
  exact ⟨ha _ hp.1,hb _ hp.2⟩

lemma Bands.diagonalize (d : Bands H I V c T n) (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (ha : OnBlock a X) (hb : OnBlock b Y) (ca : ∀ i ∈ I, Center a i (V i))
    (cb : ∀ i ∈ I, Center b i (V i)) (hp : p.1 ∈ X ∧ p.2 ∈ Y) :
    (∑ q, joint a b q * ∏ i, countAt (allowance H I) p q i) =
      joint a b p * ∏ i, ker (allowance H I) I p p i := by
  let D := allowance H I
  have h (J : Finset ι) (hj : J ⊆ I) :
      (∑ q, joint a b q * ∏ i, countAt D p q i) =
      ∑ q, joint a b q * ∏ i, ker D J p q i := by
    induction J using Finset.induction_on with
    | empty => simp only [ker,notMem_empty,if_false]
    | @insert i J hi ih =>
      obtain ⟨hi',hj⟩ := insert_subset_iff.mp hj
      refine (ih hj).trans (cancel_ways p J hi D (ca _ hi') (cb _ hi')
        (d.on _ hi').line (if_pos hi') ?_)
      intro q hq
      obtain ⟨hx,hy⟩ := joint_mem ha hb hq
      exact ⟨mem_block.mp (d.parallel hX hx hp.1) _,mem_block.mp (d.parallel hY hy hp.2) _⟩
  rw [h I Subset.rfl]
  refine sum_eq_single_of_mem p (mem_univ _) fun q _ he => ?_
  by_cases hq : joint a b q = 0
  · exact mul_eq_zero_of_left hq _
  · exact mul_eq_zero_of_right _ (d.local_zero hX hY hp (joint_mem ha hb hq) he)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {U : ∀ i, Finset (Aff1 (F i))} {p q : Space F × Space F}

lemma joint_mass (a b : Space F → ℝ) :
    (∑ p, joint a b p ^ 2) = sqMass a * sqMass b := by
  rw [Fintype.sum_prod_type]
  simp_rw [joint,mul_pow,← mul_sum,← sum_mul]
  rfl

/-- Second moment inside a pair of cosets. Only full diagonal terms survive. -/
theorem Bands.pair_variance (d : Bands H I V c T n) (hX : X ∈ cells V) (hY : Y ∈ cells V)
    (ha : OnBlock a X) (hb : OnBlock b Y) (ca : ∀ i ∈ I, Center a i (V i))
    (cb : ∀ i ∈ I, Center b i (V i)) (hx : ∀ x ∈ X, GoodInput c I x) :
    ∑ g ∈ H, corr b a g ^ 2 ≤ sqMass a * sqMass b * (vol V * (T^2)^Fintype.card ι) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg d.in_product (fun _ _ _ => sq_nonneg _))
  rw [product_moment,← joint_mass,sum_mul]
  refine sum_le_sum fun p _ => ?_
  by_cases he : joint a b p = 0
  · simp [he]
  obtain hp := joint_mem ha hb he
  rw [d.diagonalize hX hY ha hb ca cb hp,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (d.local_diag p (hx _ hp.1)) (sq_nonneg _)

lemma sqMass_restrict (f : Space F → ℝ) (X : Finset (Space F)) :
    sqMass (restrictTo X f) = ∑ x ∈ X, f x ^ 2 := by
  simp [sqMass,restrictTo,ite_pow]

lemma Bands.sqMass_sum (d : Bands H I V c T n) (f : Space F → ℝ) :
    (∑ X ∈ cells V, sqMass (restrictTo X f)) = sqMass f := by
  simp_rw [sqMass_restrict]
  exact d.split_sum _

lemma Bands.restrict_split (d : Bands H I V c T n) (hX : X ∈ cells V) (ha : OnBlock a X)
    (b : Space F → ℝ) (hg : g ∈ H) :
    corr b a g ^ 2 = ∑ Y ∈ cells V, corr (restrictTo Y b) a g ^ 2 := by
  obtain ⟨x,hx⟩ : X.Nonempty := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    exact ⟨x,d.own _⟩
  let Y := cell V (g • x)
  rw [sum_eq_single_of_mem Y (mem_image_of_mem _ (mem_univ _))]
  · congr 1
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : a u = 0
    · simp [hu]
    · have h : g • u ∈ Y := mem_cell.mpr (d.act_parallel hg hX (ha _ hu) hx)
      rw [restrictTo,if_pos h]
  · intro Z hZ he
    suffices hh : corr (restrictTo Z b) a g = 0 by rw [hh,zero_pow (by decide)]
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : a u = 0
    · simp [hu]
    · have h : g • u ∉ Z := fun h => he (((d.within hZ).mp h).symm.trans
        (d.transport hg hX (ha _ hu) hx))
      rw [restrictTo,if_neg h,zero_mul]

theorem Bands.variance (d : Bands H I V c T n) (hX : X ∈ cells V)
    (ca : ∀ i ∈ I, Center a i (V i)) (cb : ∀ i ∈ I, Center b i (V i))
    (hx : ∀ x ∈ X, GoodInput c I x) :
    ∑ g ∈ H, corr b (restrictTo X a) g ^ 2 ≤
      sqMass (restrictTo X a) * sqMass b * (vol V * (T^2)^Fintype.card ι) := by
  rw [sum_congr rfl (fun g hg => d.restrict_split hX (on_restrict X a) b hg),sum_comm,
    ← d.sqMass_sum b,mul_sum,sum_mul]
  exact sum_le_sum fun Y hY => d.pair_variance hX hY (on_restrict _ _) (on_restrict _ _)
    (fun _ hi => d.restrict_center hX (ca _ hi))
    (fun _ hi => d.restrict_center hY (cb _ hi)) hx

end Erdos89.Symmetry

end

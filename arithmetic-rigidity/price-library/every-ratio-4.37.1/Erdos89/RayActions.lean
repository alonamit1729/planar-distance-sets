module

public import Erdos89.FullDirection

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

abbrev Twin (F : Type*) := fun _ : Bool => F

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {B H S : Finset (Moves (Twin F))} {g h z : Moves (Twin F)} {f : Space (Twin F) → ℝ}
    {r T L K : ℝ} {n : ℕ} {i j : Bool}

def Reciprocal (g : Moves (Twin F)) := (g false).slope * (g true).slope = 1

def reciprocal (F : Type*) [Field F] : Subgroup (Moves (Twin F)) where
  carrier := {g | Reciprocal g}
  mul_mem' := by
    intro x y hx hy
    change Reciprocal x at hx
    change Reciprocal y at hy
    change Reciprocal (x*y)
    simp only [Reciprocal,Pi.mul_apply,Aff1.slope_mul]
    rw [mul_mul_mul_comm,hx,hy,mul_one]
  one_mem' := by change Reciprocal 1; simp [Reciprocal]
  inv_mem' := by
    intro x hx
    change Reciprocal x at hx
    change Reciprocal x⁻¹
    simp only [Reciprocal,Pi.inv_apply,Aff1.slope_inv]
    rw [← mul_inv,hx,inv_one]

lemma Reciprocal.pair (hg : Reciprocal g) (he : i ≠ j) :
    (g i).slope * (g j).slope = 1 := by
  cases i <;> cases j <;> first | contradiction | exact hg | exact (mul_comm _ _).trans hg

lemma Strong.reciprocal_separates (w : Strong H B z K T n f r)
    (h : ∀ g ∈ H, Reciprocal g) (hr : T^3 * (r*T) < (ringChar F:ℝ)^2) :
    Separates H T n := by
  intro i hi j hj he
  by_contra hn
  have ht : 10 ≤ T := w.scale
  have h₁ : 0 ≤ T := by linarith
  have hu := (w.section_count j false (mul_nonneg w.pos.le h₁) (by simp)
    (fun _ => w.weightBound)).trans_lt hr
  have hp : pot H i ⊆ {1,-1} := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    have e := w.prime_slopes hj false (by simp) hu hg
    obtain ⟨k,hk⟩ := base_nat e
    have ha := w.toControl.cast_agree hj hn k (slopes g)
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) _) hk.symm
    have hh : (g i).slope = (g j).slope := ha.trans hk
    simp only [mem_insert,mem_singleton,← mul_self_eq_one_iff]
    exact (congrArg (fun x => (g i).slope*x) hh).trans ((h g hg).pair he)
  have hh : ((pot H i).card:ℝ) ≤ 2 := by
    have he' := (card_le_card hp).trans (card_insert_le _ _)
    rw [card_singleton] at he'
    exact_mod_cast he'
  nlinarith [hi.1]

theorem Strong.reciprocal_inactive (w : Strong H B z K T n f r)
    (h : ∀ g ∈ H, Reciprocal g) (hr : T^3 * (r*T) < (ringChar F:ℝ)^2)
    (hp : T^4 < (ringChar F:ℝ)) (hs : ∀ i, SliceBound f i T) (i : Bool) :
    ¬Active H T i := by
  intro hi
  have ht := w.scale
  have h₁ : 0 ≤ T := by linarith
  have he := w.reciprocal_separates h hr
  have hm : T^3*T < (ringChar F:ℝ)^2 := by
    rw [← pow_succ]
    exact hp.trans_le (le_self_pow₀ (by nlinarith [ten_pow ht (by decide : 4 ≠ 0)]) (by decide))
  obtain ⟨V,hv⟩ := w.direction hi he h₁ (hs i) hm
  have hu := w.section_count i true h₁ (fun _ => hs i) (by simp)
  rw [← pow_succ] at hu
  refine (not_le.mpr hp) (le_trans ?_ hu)
  rw [← hv.line.card]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (Pi.single i) ?_ (Pi.single_injective i).injOn
  intro y hy
  exact mem_filter.mpr ⟨mem_shifts.mpr (hv.move _ hy),fun _ _ hj => Pi.single_eq_of_ne hj.symm _⟩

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

def Different (x y : Space F) := ∀ i, x i ≠ y i

structure Thin (f : Space F → ℝ) (r L : ℝ) : Prop where
  large : 10 ≤ L
  dim : (Fintype.card ι:ℝ) ≤ L
  pos : 0 < r
  total : mass f ≤ r*L
  bound : ∀ x, |f x| ≤ L
  marginal : ∀ i c, ∑ x with x i = c, |f x| ≤ r/L^8

lemma Thin.positive (h : Thin f r L) : 0 < L := by linarith [h.large]

lemma Thin.omit (h : Thin f r L) (g : Moves F) (a : Space F → ℝ)
    (ha : ∀ x, |a x| ≤ L) (x : Space F) :
    ∑ y with ¬Different y x, |a (g • y)| * |f y| ≤ r/L^6 := by
  have hr := h.pos
  have hl := h.positive
  let p := fun i (y : Space F) => y i = x i
  let w := fun y => |a (g • y)| * |f y|
  have hh : ∑ y with ¬Different y x, w y ≤ ∑ i, ∑ y with p i y, w y := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    have hn (i) : 0 ≤ if p i y then w y else 0 := by unfold w; split <;> positivity
    by_cases he : ¬Different y x
    · rw [if_pos he]
      simp only [Different, not_forall, ne_eq, not_not] at he
      obtain ⟨i,hi⟩ := he
      exact le_trans (le_of_eq (if_pos (show p i y from hi)).symm)
        (single_le_sum (fun i _ => hn i) (mem_univ i))
    · rw [if_neg he]
      exact sum_nonneg (fun i _ => hn i)
  apply hh.trans
  have hp (i) : ∑ y with p i y, w y ≤ L * (r/L^8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.marginal i (x i)) hl.le)
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)
  refine (sum_le_sum (fun i _ => hp i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine le_trans (mul_le_mul_of_nonneg_right h.dim (by positivity)) ?_
  apply le_of_eq; field_simp

def wt (f : Space F → ℝ) (g : Moves F) (x : Space F) := |f (g • x)| * |f x|

lemma wt_nn (f : Space F → ℝ) (g : Moves F) (x : Space F) : 0 ≤ wt f g x :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)

lemma Thin.matches (h : Thin f r L) (hg : r/L ≤ corr f f g) (x : Space F) :
    r/L^2 ≤ ∑ y with Different y x, wt f g y := by
  have hr := h.pos
  have hl := h.positive
  have hw : r/L ≤ ∑ y, wt f g y := hg.trans ((le_abs_self _).trans (le_absCorr _ _ _))
  rw [← sum_filter_add_sum_filter_not _ (fun y => Different y x)] at hw
  have h' : ∑ y with ¬Different y x, wt f g y ≤ r/L^6 := h.omit _ f h.bound x
  have he : r/L^2 + r/L^6 ≤ r/L := by
    field_simp
    have hp : L^4 ≤ L^5 := pow_le_pow_right₀ (by linarith [h.large]) (by decide)
    have hq : 1 ≤ L^4 := one_le_pow₀ (by linarith [h.large])
    nlinarith [mul_le_mul_of_nonneg_right h.large (show 0 ≤ L^4 by positivity)]
  linarith

lemma Thin.twins (h : Thin f r L) (hg : r/L ≤ corr f f g) :
    (r/L^2)^2 ≤ ∑ x, ∑ y with Different y x, wt f g x * wt f g y := by
  have hr := h.pos
  have hl := h.positive
  have hw : r/L^2 ≤ ∑ y, wt f g y := (div_le_div_of_nonneg_left hr.le hl
    (le_self_pow₀ (by linarith [h.large]) (by decide))).trans (hg.trans
    ((le_abs_self _).trans (le_absCorr _ _ _)))
  rw [sq]
  refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) ?_
  rw [sum_mul]
  exact sum_le_sum fun x _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.matches hg _) (wt_nn _ _ _)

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

lemma pair_images (f : Space F → ℝ) (S : Finset (Moves F)) (he : Different y x) :
    ∑ g ∈ S, wt f g x * wt f g y ≤ |f x| * |f y| * mass f ^ 2 := by
  let w := fun p : Space F × Space F => |f p.1| * |f p.2|
  have hi : Function.Injective (fun g : Moves F => (g • x,g • y)) := by
    intro g h he'
    obtain ⟨ha,hb⟩ := Prod.mk.inj he'
    exact funext fun i => Aff1.eq_of_two (he i) (congrFun hb i) (congrFun ha i)
  have hm : mass f ^ 2 = ∑ p ∈ (univ : Finset (Space F)) ×ˢ univ, w p := by
    rw [sum_product,sq]
    simp only [mass,w,sum_mul,mul_sum]
    rw [sum_comm]
  rw [hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (inject_sum (A:=S) (B:=univ ×ˢ univ) _ (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) hi.injOn w
      (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by positivity))
  rw [mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun g _ => by simp only [wt,w]; ring

lemma twin_total (f : Space F → ℝ) (S : Finset (Moves F)) :
    ∑ g ∈ S, ∑ x, ∑ y with Different y x, wt f g x * wt f g y ≤ mass f ^ 4 := by
  rw [sum_comm]
  have hm : mass f ^ 4 = ∑ x, ∑ y, |f x| * |f y| * mass f ^ 2 := by
    simp_rw [← sum_mul,← mul_sum,← sum_mul]
    unfold mass
    ring
  rw [hm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact (sum_le_sum (fun y h => pair_images f S (x:=x) (y:=y) (mem_filter.mp h).2)).trans
    (sum_le_univ_sum_of_nonneg fun y => by positivity)

lemma Thin.rich_upper (h : Thin f r L) (hz : Z ≤ L) (hz' : 0 < Z) :
    ((rich (Moves F) f r Z).card:ℝ) ≤ r^2 * L^10 := by
  have hr := h.pos
  have hl := h.positive
  let S := rich (Moves F) f r Z
  have he : S.card * (r/L^2)^2 ≤ mass f ^ 4 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact le_trans (sum_le_sum fun g hg => h.twins (g:=g) ((div_le_div_of_nonneg_left hr.le
      hz' hz).trans (mem_rich.mp hg))) (twin_total _ _)
  apply le_of_mul_le_mul_right _ (show 0 < (r/L^2)^2 by positivity)
  refine he.trans ?_
  calc
    _ ≤ (r*L)^4 := by
      have h₀ : 0 ≤ mass f := sum_nonneg fun _ _ => abs_nonneg _
      gcongr
      exact h.total
    _ = r^2 * L^8 * (r/L^2)^2 := by field_simp
    _ ≤ _ := by gcongr <;> linarith [h.large]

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

def projected (H : Finset (Moves F)) (i : ι) := H.image fun g => g i

def Few (H : Finset (Moves F)) (i : ι) (T : ℝ) (c : F i) :=
  ∀ a, a ≠ c → ∀ b, (((projected H i).filter (fun g => g • a = b)).card:ℝ) ≤ T^2

theorem inactive_few (hi : ¬Active H T i) (ht : 10 ≤ T) :
    ∃ c, Few H i T c := by
  by_cases hp : ((pot H i).card:ℝ) ≤ T^2
  · refine ⟨0,fun a _ b => le_trans (Nat.cast_le.mpr
      (card_le_card_of_injOn Aff1.slope ?_ ?_)) hp⟩
    · intro g hg
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
      exact mem_image_of_mem (fun k => (k i).slope) hk
    · intro g hg h hh he
      exact Aff1.eq_of_image he ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
  have hc : ∀ g ∈ projected H i, ∀ h ∈ projected H i, g*h = h*g := by
    intro g hg h hh
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hg
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    exact by_contra fun h => hi ⟨lt_of_not_ge hp,l,hl,k,hk,h⟩
  obtain ⟨g,hg,he⟩ : ∃ g ∈ projected H i, g.slope ≠ 1 := by
    by_contra! h
    have ha : pot H i ⊆ {1} := by
      intro a ha
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (h _ (mem_image_of_mem (fun g => g i) hg))
    have h₁ := card_le_card ha
    rw [card_singleton] at h₁
    exact hp (le_trans (Nat.cast_le_one.mpr h₁) (by nlinarith))
  refine ⟨-g.v/(g.slope-1),fun a ha b => le_trans (Nat.cast_le_one.mpr
    (card_le_one.mpr ?_)) (by nlinarith)⟩
  intro x hx y hy
  exact Aff1.commute_image he ha (hc _ hg _ (mem_filter.mp hx).1)
    (hc _ hg _ (mem_filter.mp hy).1) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

structure Bands (H : Finset (Moves F)) (I : Finset ι) (V : ∀ i, Finset (F i))
    (c : Space F) (T : ℝ) (n : ℕ) : Prop where
  large : 10 ≤ T
  unit : 1 ∈ H
  on : ∀ i ∈ I, Direction H n i (V i)
  off : ∀ i ∉ I, V i = {0} ∧ Few H i T (c i)

def Framed (H : Finset (Moves F)) (T : ℝ) (n : ℕ) :=
  ∃ I V c, Bands H I V c T n

lemma Strong.frame (w : Strong H B z K T n f r)
    (hd : ∀ i, Active H T i → ∃ V, Direction H n i V) : Framed H T n := by
  let I := univ.filter (Active H T)
  have he (i) : ∃ (V : Finset (F i)) (c : F i), (i ∈ I → Direction H n i V) ∧
      (i ∉ I → V = {0} ∧ Few H i T c) := by
    by_cases hi : Active H T i
    · obtain ⟨V,hV⟩ := hd i hi
      exact ⟨V,0,fun _ => hV,fun h => (h (mem_filter.mpr ⟨mem_univ _,hi⟩)).elim⟩
    · obtain ⟨c,hc⟩ := inactive_few hi w.scale
      exact ⟨{0},c,fun h => (hi (mem_filter.mp h).2).elim,fun _ => ⟨rfl,hc⟩⟩
  choose V c hV hc using he
  exact ⟨I,V,c,w.scale,w.c.unit,hV,hc⟩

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

def blockSet (V : ∀ i, Finset (F i)) := Fintype.piFinset V
def cell (V : ∀ i, Finset (F i)) (x : Space F) := (blockSet V).image fun t => x+t
def cells (V : ∀ i, Finset (F i)) := univ.image (cell V)
def vol (V : ∀ i, Finset (F i)) : ℝ := (blockSet V).card
def GoodInput (c : Space F) (I : Finset ι) (x : Space F) := ∀ i ∉ I, x i ≠ c i

lemma mem_block : t ∈ blockSet V ↔ ∀ i, t i ∈ V i := Fintype.mem_piFinset
lemma mem_cell : y ∈ cell V x ↔ y-x ∈ blockSet V := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rwa [add_sub_cancel_left]
  · intro h
    exact mem_image.mpr ⟨_,h,by abel⟩

namespace Bands
variable (d : Bands H I V c T n)
include d

lemma zero (i) : 0 ∈ V i := by
  by_cases hi : i ∈ I
  · exact (d.on _ hi).line.zero
  · rw [(d.off _ hi).1]; exact mem_singleton_self _

lemma sub (i) {x y : F i} (hx : x ∈ V i) (hy : y ∈ V i) : x-y ∈ V i := by
  by_cases hi : i ∈ I
  · exact (d.on _ hi).line.sub hx hy
  · simp [(d.off _ hi).1] at hx hy ⊢
    rw [hx,hy,sub_zero]

lemma block_zero : (0 : Space F) ∈ blockSet V := mem_block.mpr d.zero
lemma vol_pos : 0 < vol V := Nat.cast_pos.mpr (card_pos.mpr ⟨_,d.block_zero⟩)

lemma sub_mem (hx : x ∈ blockSet V) (hy : y ∈ blockSet V) : x-y ∈ blockSet V :=
  mem_block.mpr fun i => d.sub i (mem_block.mp hx _) (mem_block.mp hy _)

lemma add_mem (hx : x ∈ blockSet V) (hy : y ∈ blockSet V) : x+y ∈ blockSet V := by
  simpa using d.sub_mem hx (d.sub_mem d.block_zero hy)

lemma own (x : Space F) : x ∈ cell V x := mem_cell.mpr (by rw [sub_self]; exact d.block_zero)

lemma cell_eq (h : y ∈ cell V x) : cell V y = cell V x := by
  ext z
  rw [mem_cell,mem_cell]
  exact ⟨fun h' => by simpa using d.add_mem h' (mem_cell.mp h),fun h' => by
    have ht := d.sub_mem h' (mem_cell.mp h)
    rwa [show z-x-(y-x) = z-y by abel] at ht⟩

lemma within (hX : X ∈ cells V) : x ∈ X ↔ cell V x = X := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hX
  exact ⟨d.cell_eq,fun h => h ▸ d.own x⟩

lemma parallel (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) : x-y ∈ blockSet V :=
  mem_cell.mp (by rw [(d.within hX).mp hy]; exact hx)

lemma same_off (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) (hi : i ∉ I) : x i = y i := by
  have he := mem_block.mp (d.parallel hX hx hy) i
  rwa [(d.off _ hi).1,mem_singleton,Pi.sub_apply,sub_eq_zero] at he

lemma split_sum (f : Space F → ℝ) : (∑ X ∈ cells V, ∑ x ∈ X, f x) = ∑ x, f x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s:=univ) (t:=cells V) (g:=cell V)
    (fun x hx => mem_image_of_mem _ hx) f)
  refine sum_congr rfl fun X hX => ?_
  nth_rw 1 [show X = univ.filter (fun x => cell V x = X) from Finset.ext fun x => by
    simp only [mem_filter,mem_univ,true_and,d.within hX]]

lemma block_axis {a : F i} (hv : a ∈ V i) : (Pi.single i a : Space F) ∈ blockSet V := by
  apply mem_block.mpr
  intro j
  by_cases h : j = i
  · subst j; rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]; exact d.zero _

lemma move_axis {a : F i} (hv : a ∈ V i) :
    trans (Pi.single i a : Space F) ∈ H^(extent n (Fintype.card ι)) := by
  by_cases hi : i ∈ I
  · exact (d.on _ hi).move _ hv
  · rw [(d.off i hi).1,mem_singleton] at hv
    rw [hv,Pi.single_zero,trans_zero]
    exact one_mem_pow d.unit

end Bands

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

namespace Bands
variable (d : Bands H I V c T n)
include d

lemma block_move (ht : t ∈ blockSet V) :
    trans t ∈ H^(extent n (Fintype.card ι)*Fintype.card ι) := by
  let a := extent n (Fintype.card ι)
  have h (J : Finset ι) :
      trans (∑ i ∈ J, Pi.single i (t i)) ∈ H^(a*J.card) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (a*J.card) a,
        pow_add,trans_add]
      exact mul_mem_mul (d.move_axis (mem_block.mp ht i)) ih
  simpa [a,univ_sum_single] using h univ

omit d in
lemma product_limit (n : ℕ) (ι : Type*) [Fintype ι] :
    1 + extent n (Fintype.card ι)*Fintype.card ι ≤ total n (Fintype.card ι) := by
  unfold total
  rw [mul_add]; omega

lemma act_parallel (hg : g ∈ H) (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) :
    g • x - g • y ∈ blockSet V := by
  refine mem_block.mpr fun i => ?_
  have he := mem_block.mp (d.parallel hX hx hy) i
  rw [Pi.sub_apply] at he
  rw [Pi.sub_apply,act_coord,act_coord,Aff1.smul_def,Aff1.smul_def,
    add_sub_add_right_eq_sub,← mul_sub]
  by_cases hi : i ∈ I
  · exact (d.on _ hi).line.mul ((d.on _ hi).prime _ hg) he
  · simp only [(d.off _ hi).1,mem_singleton] at he ⊢
    rw [he,mul_zero]

lemma transport (hg : g ∈ H) (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) :
    cell V (g • x) = cell V (g • y) :=
  d.cell_eq (mem_cell.mpr (d.act_parallel hg hX hx hy))

lemma cell_axis {a : F i} (ha : a ∈ V i) (x : Space F) :
    cell V (x+Pi.single i a) = cell V x :=
  d.cell_eq (mem_image.mpr ⟨_,d.block_axis ha,rfl⟩)

lemma axis_set {a : F i} (ha : a ∈ V i) (x : Space F) (hX : X ∈ cells V) :
    x+Pi.single i a ∈ X ↔ x ∈ X := by
  rw [d.within hX,d.within hX,d.cell_axis ha]

lemma good (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X)
    (h : GoodInput c I x) : GoodInput c I y := by
  intro i hi
  rw [d.same_off hX hy hx hi]
  exact h i hi

omit d in
lemma shifts_sum (V : ∀ i, Finset (F i)) (a : Space F → ℝ) (x : Space F) :
    (∑ t ∈ blockSet V, a (x+t)) = ∑ y ∈ cell V x, a y :=
  (sum_image (add_right_injective x).injOn).symm

end Bands

end Erdos89.Symmetry

end

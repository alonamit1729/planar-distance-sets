module

public import Erdos89.FieldDepth

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

@[ext] structure Aff1 (F : Type*) [Field F] where
  u : Fˣ
  v : F
deriving DecidableEq

namespace Aff1
variable {F : Type*} [Field F] {g h : Aff1 F} {x y : F}

instance [Fintype F] : Fintype (Aff1 F) :=
  Fintype.ofInjective (fun g => (g.u,g.v)) fun _ _ h =>
    Aff1.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

def slope (g : Aff1 F) := (g.u : F)
def tr (x : F) : Aff1 F := ⟨1,x⟩

instance : One (Aff1 F) := ⟨⟨1,0⟩⟩
instance : Mul (Aff1 F) := ⟨fun g h => ⟨g.u*h.u,g.u*h.v+g.v⟩⟩
instance : Inv (Aff1 F) := ⟨fun g => ⟨g.u⁻¹,-((↑(g.u⁻¹) : F)*g.v)⟩⟩

@[simp] lemma one_u : (1 : Aff1 F).u = 1 := rfl
@[simp] lemma one_v : (1 : Aff1 F).v = 0 := rfl
@[simp] lemma mul_u (g h : Aff1 F) : (g*h).u = g.u*h.u := rfl
@[simp] lemma mul_v (g h : Aff1 F) : (g*h).v = g.u*h.v+g.v := rfl
@[simp] lemma inv_u (g : Aff1 F) : (g⁻¹).u = g.u⁻¹ := rfl
@[simp] lemma inv_v (g : Aff1 F) : (g⁻¹).v = -((↑(g.u⁻¹) : F)*g.v) := rfl

instance : Group (Aff1 F) where
  one_mul g := by apply Aff1.ext <;> simp
  mul_one g := by apply Aff1.ext <;> simp
  mul_assoc g h k := by apply Aff1.ext <;> simp [mul_add, mul_assoc, add_assoc]
  inv_mul_cancel g := by apply Aff1.ext <;> simp

instance : MulAction (Aff1 F) F where
  smul g x := g.u*x+g.v
  one_smul x := by change (1:F)*x+0=x; simp
  mul_smul g h x := by
    change ((g.u*h.u:F)*x+(g.u*h.v+g.v))=g.u*(h.u*x+h.v)+g.v
    ring

lemma slope_ne (g : Aff1 F) : g.slope ≠ 0 := g.u.ne_zero
@[simp] lemma slope_one : (1 : Aff1 F).slope = 1 := rfl
@[simp] lemma slope_mul (g h : Aff1 F) : (g*h).slope = g.slope*h.slope := rfl
@[simp] lemma slope_inv (g : Aff1 F) : (g⁻¹).slope = g.slope⁻¹ := by simp [slope]
@[simp] lemma tr_slope (x : F) : (tr x).slope = 1 := rfl

lemma smul_def (g : Aff1 F) (x : F) : g • x = g.slope*x+g.v := rfl
@[simp] lemma tr_smul (x y : F) : tr x • y = y+x := by simp [smul_def,tr,slope]
@[simp] lemma tr_zero : tr (0 : F) = 1 := rfl
lemma tr_add (x y : F) : tr (x+y) = tr x * tr y := by
  change tr (x+y) = ⟨1*1,(1:F)*y+x⟩
  simp [tr,add_comm]
lemma tr_neg (x : F) : tr (-x) = (tr x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← tr_add,neg_add_cancel,tr_zero]
lemma tr_iff (g : Aff1 F) : tr g.v = g ↔ g.slope = 1 := by
  refine ⟨fun h => h ▸ ?_,fun h => Aff1.ext (Units.ext h.symm) rfl⟩
  rfl

lemma eq_of_image (hs : g.slope = h.slope) (hx : g • x = h • x) : g = h := by
  rw [smul_def,smul_def,hs] at hx
  exact Aff1.ext (Units.ext hs) (add_left_cancel hx)

lemma eq_of_two (he : x ≠ y) (hx : g • x = h • x) (hy : g • y = h • y) : g = h := by
  refine eq_of_image ?_ hx
  simp only [smul_def] at hx hy
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  linear_combination hx - hy

lemma conj_tr (g : Aff1 F) (x : F) : tr (g.slope*x) = g * tr x * g⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply eq_of_image (x:=0)
  · simp
  · simp [mul_smul,smul_def,slope,tr]; ring

lemma commute_image (hk : g.slope ≠ 1) (hx : x ≠ -g.v/(g.slope-1))
    {a b : Aff1 F} (ha : g*a = a*g) (hb : g*b = b*g) (he : a • x = b • x) :
    a = b := by
  have hf : g • x ≠ x := fun h => hx ((eq_div_iff (sub_ne_zero.mpr hk)).mpr (by
    rw [smul_def] at h
    linear_combination h))
  apply eq_of_two hf _ he
  rw [← mul_smul,← mul_smul,← ha,← hb,mul_smul,mul_smul,he]

end Aff1

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

lemma Cluster.reverse {G : Type*} [Group G] [DecidableEq G] {H B : Finset G}
    {x y : G} {K : ℝ} {n : ℕ} (c : Cluster H B x K) (h : y ∈ H^n) : y⁻¹ ∈ H^n := by
  induction n generalizing y with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    rw [pow_succ',mul_inv_rev]
    exact mul_mem_mul (c.symm _ hb) (ih ha)

def weight : ℕ → ℕ
  | 0 => 4
  | n + 1 => weight n * weight n

lemma weight_ge (n : ℕ) : 4 ≤ weight n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [weight]; nlinarith

abbrev Space {ι : Type*} (F : ι → Type*) := ∀ i, F i
abbrev Moves {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)] := ∀ i, Aff1 (F i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

def slopes (g : Moves F) : Space F := fun i => (g i).slope
def trans (x : Space F) : Moves F := fun i => Aff1.tr (x i)
def seeds (H : Finset (Moves F)) := insert 0 (insert 1 (H.image slopes))

lemma act_coord (g : Moves F) (x : Space F) (i : ι) : (g • x) i = (g i) • (x i) := rfl
lemma trans_act (x y : Space F) : trans x • y = y + x := by
  ext i
  exact Aff1.tr_smul _ _
lemma trans_injective : Function.Injective (trans (F:=F)) := by
  intro x y h
  exact funext fun i => congrArg (fun g : Moves F => (g i).v) h
@[simp] lemma trans_zero : trans (0 : Space F) = 1 := rfl
lemma trans_neg (x : Space F) : trans (-x) = (trans x)⁻¹ := funext fun _ => Aff1.tr_neg _
lemma trans_add (x y : Space F) : trans (x+y) = trans x * trans y := funext fun _ => Aff1.tr_add _ _
lemma trans_mul (g : Moves F) (x : Space F) : trans (slopes g*x) = g*trans x*g⁻¹ :=
  funext fun _ => Aff1.conj_tr _ _

lemma Cluster.trans_power (c : Cluster H B z K) (hs : s ∈ pool (seeds H) n)
    (ht : trans t ∈ H^m) (hm : 1 ≤ m) : trans (s*t) ∈ H^(weight n*m) := by
  induction n generalizing s t m with
  | zero =>
    change s ∈ insert _ (insert _ _) at hs
    rcases mem_insert.mp hs with rfl | h
    · rw [zero_mul,trans_zero]
      exact one_mem_pow c.unit
    rcases mem_insert.mp h with rfl | h
    · rw [one_mul]
      exact pow_subset_pow_right c.unit (by simp [weight]; omega : m ≤ weight 0*m) ht
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    rw [trans_mul]
    apply pow_subset_pow_right c.unit (by simp [weight]; omega : 1+m+1 ≤ weight 0*m)
    rw [pow_add,pow_add,pow_one]
    exact mul_mem_mul (mul_mem_mul hg ht) (c.symm _ hg)
  | succ n ih =>
    have hw : 2*(weight n*m) ≤ weight (n+1)*m := by
      rw [weight,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := weight_ge n; omega))
    have hw' : weight n*m ≤ weight (n+1)*m := by omega
    simp only [pool.eq_2,mem_union] at hs
    rcases hs with h | h | h | h
    · exact pow_subset_pow_right c.unit hw' (ih h ht hm)
    · obtain ⟨s,hs,rfl⟩ := mem_neg.mp h
      rw [neg_mul,trans_neg]
      exact pow_subset_pow_right c.unit hw' (c.reverse (ih hs ht hm))
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
      rw [add_mul,trans_add]
      rw [two_mul] at hw
      apply pow_subset_pow_right c.unit hw
      rw [pow_add]
      exact mul_mem_mul (ih ha ht hm) (ih hb ht hm)
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
      rw [mul_assoc,weight,mul_assoc]
      exact ih ha (ih hb ht hm) (Nat.mul_pos (by have := weight_ge n; omega) hm)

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

def pot (H : Finset (Moves F)) (i : ι) := H.image fun g => (g i).slope
def Noncomm (H : Finset (Moves F)) (i : ι) :=
  ∃ g ∈ H, ∃ h ∈ H, g i*h i ≠ h i*g i

def Active (H : Finset (Moves F)) (T : ℝ) (i : ι) : Prop :=
  T^2 < ((pot H i).card:ℝ) ∧ Noncomm H i

def extent (n m : ℕ) := weight (8*n+3+m+1)*4
def total (n m : ℕ) := 1 + extent n m * (m+1)

structure Control (H B : Finset (Moves F)) (z : Moves F) (K T : ℝ) (n : ℕ) : Prop where
  c : Cluster H B z K
  scale : 10 ≤ T
  limit : (B.card:ℝ) ≤ T^n
  size : ∀ k ≤ total n (Fintype.card ι), ((H^k).card:ℝ) ≤ B.card*T

lemma Control.commutator (w : Control H B z K T n) (hg : g ∈ H) (hh : h ∈ H) :
    ∃ t : Space F, trans t ∈ H^4 ∧ ∀ i, t i = 0 ↔ g i*h i = h i*g i := by
  let u := (g*h)*(h*g)⁻¹
  let t : Space F := fun i => (u i).v
  have ht : trans t = u := by
    ext i : 1
    apply ((u i).tr_iff).mpr
    simp only [u,Pi.mul_apply,Pi.inv_apply,Aff1.slope_mul,Aff1.slope_inv]
    rw [mul_comm (h i).slope,mul_inv_cancel₀
      (mul_ne_zero (g i).slope_ne (h i).slope_ne)]
  refine ⟨t,?_,fun i => ?_⟩
  · rw [ht,show 4 = 2 + 2 from rfl,pow_add,sq]
    exact mul_mem_mul (mul_mem_mul hg hh) (by
      rw [← sq]; exact w.c.reverse (by rw [sq]; exact mul_mem_mul hh hg))
  · have hi : Aff1.tr (t i) = (g i*h i)*(h i*g i)⁻¹ := congrFun ht i
    rw [← mul_inv_eq_one (a:=g i*h i),← hi]
    exact ⟨fun he => by rw [he,Aff1.tr_zero],fun he => congrArg Aff1.v he⟩

lemma Control.visible (w : Control H B z K T n) (h : Noncomm H i) :
    ∃ t : Space F, trans t ∈ H^4 ∧ t i ≠ 0 ∧ ∀ j, ¬Noncomm H j → t j = 0 := by
  obtain ⟨g,hg,k,hk,he⟩ := h
  obtain ⟨t,ht,hc⟩ := w.commutator hg hk
  exact ⟨t,ht,fun hz => he ((hc i).mp hz),fun j hj => (hc j).mpr
    (by_contra fun h => hj ⟨g,hg,k,hk,h⟩)⟩

lemma Control.power (w : Control H B z K T n) (hs : s ∈ pool (seeds H) m)
    (hm : m ≤ 8*n+3+Fintype.card ι+1) (ht : trans t ∈ H^4) :
    trans (s*t) ∈ H^(extent n (Fintype.card ι)) :=
  w.c.trans_power (pool_mono hm hs) ht (by decide)

theorem Control.field (w : Control H B z K T n) (hi : Active H T i) :
    ∃ E : Subfield (F i), ∀ a, a ∈ E ↔ ∃ s ∈ pool (seeds H) (8*n), s i = a := by
  let A := (seeds H).image (Pi.evalRingHom F i)
  have h₀ : 0 ∈ A := mem_image.mpr ⟨0,mem_insert_self _ _,rfl⟩
  have h₁ : 1 ∈ A := mem_image.mpr ⟨1,mem_insert_of_mem (mem_insert_self _ _),rfl⟩
  have ha : T^2 < (A.card:ℝ) := by
    refine hi.1.trans_le (Nat.cast_le.mpr (card_le_card ?_))
    intro a h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨slopes g,mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem slopes hg)),rfl⟩
  let d := extent n (Fintype.card ι)
  have hd : d ≤ total n (Fintype.card ι) := by
    unfold total; rw [mul_add,mul_one]; unfold d; omega
  have hu : ((pool A (8*n)).card:ℝ) ≤ T^(n+1) := by
    obtain ⟨t,ht,ht',_⟩ := w.visible hi.2
    rw [pow_succ]
    have ht'' : 0 ≤ T := by linarith [w.scale]
    refine le_trans ?_ ((w.size d hd).trans (mul_le_mul_of_nonneg_right w.limit ht''))
    apply Nat.cast_le.mpr
    unfold A
    rw [← pool_image]
    refine card_le_card_of_surjOn (fun g : Moves F => (g i).v / t i) ?_
    intro a h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨trans (s*t),w.power hs (by omega) ht,mul_div_cancel_right₀ _ ht'⟩
  obtain ⟨E,hE⟩ := field_depth w.scale h₀ h₁ ha n hu
  refine ⟨E,fun a => ?_⟩
  unfold A at hE
  rw [hE,← pool_image]
  exact mem_image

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

def SplitAt (H : Finset (Moves F)) (n : ℕ) (i j : ι) : Prop :=
  ∃ s ∈ pool (seeds H) (8*n+3), s i ≠ 0 ∧ s j = 0

lemma Control.cast_agree (w : Control H B z K T n) (hj : Active H T j)
    (h : ¬SplitAt H n i j) (k : ℕ) :
    ∀ s ∈ pool (seeds H) (8*n), s j = k → s i = k := by
  obtain ⟨E,hE⟩ := w.field hj
  have he : ∀ a ∈ pool (seeds H) (8*n+1), ∀ b ∈ pool (seeds H) (8*n+1),
      a j = b j → a i = b i := by
    intro a ha b hb hab
    by_contra hn
    exact h ⟨a-b,pool_sub ha hb,sub_ne_zero.mpr hn,sub_eq_zero.mpr hab⟩
  have h₁ : (1 : Space F) ∈ pool (seeds H) (8*n) :=
    pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _
  induction k with
  | zero =>
    intro s hs hs'
    simp only [Nat.cast_zero] at *
    exact he _ (pool_succ _ _ hs) 0 (pool_mem (mem_insert_self _ _) _) hs'
  | succ k ih =>
    intro s hs hs'
    obtain ⟨t,ht,ht'⟩ := (hE k).mp (natCast_mem E _)
    have hh := he s (pool_succ _ _ hs) _ (pool_add ht h₁) (by
      rw [hs',Nat.cast_succ,Pi.add_apply,Pi.one_apply,ht'])
    rw [hh,Pi.add_apply,Pi.one_apply,ih t ht ht',Nat.cast_succ]

lemma Control.split_char (w : Control H B z K T n) (hj : Active H T j)
    (hp : ringChar (F i) ≠ ringChar (F j)) : SplitAt H n i j := by
  by_contra hn
  have hc := w.cast_agree hj hn (ringChar (F j)) 0 (pool_mem (mem_insert_self _ _) _)
    ((ringChar.spec _ _).mpr dvd_rfl).symm
  exact hp ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar _) (CharP.prime_ringChar _)).mp
    (ringChar.dvd hc.symm))

lemma split_small (hi : Active H T i) (hj : ((pot H j).card:ℝ) ≤ T^2) (n : ℕ) :
    SplitAt H n i j := by
  by_contra hn
  have hh : ∀ g ∈ H, ∀ h ∈ H, (g j).slope = (h j).slope → (g i).slope = (h i).slope := by
    intro g hg h hh he
    by_contra hc
    exact hn ⟨slopes g - slopes h,pool_sub
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) (8*n+1))
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hh))) (8*n+1)),
      sub_ne_zero.mpr hc,sub_eq_zero.mpr he⟩
  have he : ∀ a ∈ pot H j, ∃ g ∈ H, (g j).slope = a := fun _ h => mem_image.mp h
  choose! g hg h' using he
  refine (not_le.mpr hi.1) (le_trans (Nat.cast_le.mpr
    (card_le_card_of_surjOn (fun a => (g a i).slope) ?_)) hj)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have ha : (u j).slope ∈ pot H j := mem_image_of_mem (fun g => (g j).slope) hu
  exact ⟨_,ha,hh _ (hg _ ha) _ hu (h' _ ha)⟩

def Separates (H : Finset (Moves F)) (T : ℝ) (n : ℕ) :=
  ∀ i, Active H T i → ∀ j, Active H T j → i ≠ j → SplitAt H n i j

lemma Control.distinct (w : Control H B z K T n)
    (hp : Function.Injective (fun i => ringChar (F i))) : Separates H T n :=
  fun _ _ _ hj he => w.split_char hj (hp.ne he)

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

lemma isolate_factor (e : Separates H T n) (hi : Active H T i) (I : Finset ι) :
    ∃ s ∈ pool (seeds H) (8*n+3+I.card), s i ≠ 0 ∧
      ∀ j ∈ I, i ≠ j → Noncomm H j → s j = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1,pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
      fun j hj => False.elim (notMem_empty _ hj)⟩
  | @insert j I hj ih =>
    obtain ⟨s,hs,hs',he⟩ := ih
    rw [card_insert_of_notMem hj,← add_assoc]
    by_cases h : i ≠ j ∧ Noncomm H j
    · have ht : SplitAt H n i j := by
        rcases lt_or_ge (T^2) ((pot H j).card:ℝ) with ht | ht
        · exact e _ hi _ ⟨ht,h.2⟩ h.1
        · exact split_small hi ht _
      obtain ⟨t,ht,ht₁,ht₂⟩ := ht
      refine ⟨s*t,pool_mul hs (pool_mono (by omega) ht),mul_ne_zero hs' ht₁,?_⟩
      intro k hk hk' hc
      rw [Pi.mul_apply]
      rcases mem_insert.mp hk with rfl | hk
      · rw [ht₂,mul_zero]
      · rw [he _ hk hk' hc,zero_mul]
    · refine ⟨s,pool_succ _ _ hs,hs',?_⟩
      intro k hk hk' hc
      rcases mem_insert.mp hk with rfl | hk
      · exact False.elim (h ⟨hk',hc⟩)
      · exact he _ hk hk' hc

def Solo (i : ι) (t : Space F) := ∀ j, i ≠ j → t j = 0

def shifts (H : Finset (Moves F)) (k : ℕ) : Finset (Space F) :=
  univ.filter fun t => trans t ∈ H^k

lemma mem_shifts : t ∈ shifts H k ↔ trans t ∈ H^k := by simp [shifts]

def sectionAt (H : Finset (Moves F)) (k : ℕ) (i : ι) (b : Bool) :=
  (shifts H k).filter (fun t => b = true → Solo i t)

theorem Control.access (w : Control H B z K T n) (hi : Active H T i)
    (b : Bool) (e : b = true → Separates H T n) :
    ∃ (E : Subfield (F i)) (u : F i), u ≠ 0 ∧
      (∀ g ∈ H, (g i).slope ∈ E) ∧ (∀ a ∈ E, ∃ s ∈ pool (seeds H) (8*n), s i = a) ∧
      (∀ a ∈ E, ∃ t ∈ sectionAt H (extent n (Fintype.card ι)) i b, t i = a*u) := by
  obtain ⟨t,ht,ht',ht''⟩ := w.visible hi.2
  obtain ⟨E,hE⟩ := w.field hi
  obtain ⟨v,hv,hv',hv''⟩ : ∃ v ∈ pool (seeds H) (8*n+3+Fintype.card ι),
      v i ≠ 0 ∧ (b = true → Solo i (v*t)) := by
    by_cases hb : b = true
    · obtain ⟨v,hv,hv',hv''⟩ := isolate_factor (e hb) hi univ
      rw [card_univ] at hv
      refine ⟨v,hv,hv',fun _ j hj => ?_⟩
      rw [Pi.mul_apply]
      by_cases hc : Noncomm H j
      · rw [hv'' _ (mem_univ _) hj hc,zero_mul]
      · rw [ht'' _ hc,mul_zero]
    · exact ⟨1,pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
        fun h => (hb h).elim⟩
  refine ⟨E,(v*t) i,mul_ne_zero hv' ht',?_,fun a => (hE a).mp,?_⟩
  · intro g hg
    exact (hE _).mpr ⟨slopes g,pool_mem
      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) _,rfl⟩
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := (hE a).mp ha
    refine ⟨s*(v*t),mem_filter.mpr ⟨mem_shifts.mpr ?_,?_⟩,rfl⟩
    · rw [← mul_assoc]
      exact w.power (pool_mul (pool_mono (by omega) hs) hv) le_rfl ht
    · intro hb j hj
      rw [Pi.mul_apply,hv'' hb j hj,mul_zero]

end Erdos89.Symmetry

end

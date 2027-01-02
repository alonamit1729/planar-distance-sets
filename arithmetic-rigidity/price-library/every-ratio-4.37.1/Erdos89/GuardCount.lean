module

public import Erdos89.LocalVariance

@[expose] public section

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

def blockMass (f : Space F → ℝ) (X : Finset (Space F)) := ∑ x ∈ X, |f x|

def dense (a : Space F → ℝ) (V : ∀ i, Finset (F i)) (T : ℝ) (c : Space F)
    (I : Finset ι) := (cells V).filter fun X =>
  vol V / T^6 ≤ blockMass a X ∧ ∀ x ∈ X, GoodInput c I x

def sparse (a : Space F → ℝ) (V : ∀ i, Finset (F i)) (T : ℝ) (x : Space F) :=
  if blockMass a (cell V x) < vol V / T^6 then a x else 0

def mainPay (a b : Space F → ℝ) (V : ∀ i, Finset (F i)) (T : ℝ) (c : Space F)
    (I : Finset ι) (g : Moves F) :=
  ∑ X ∈ dense a V T c I, corr b (restrictTo X a) g

namespace Bands
variable (d : Bands H I V c T n)
include d

lemma dense_card (a : Space F → ℝ) :
    (dense a V T c I).card * (vol V / T^6) ≤ mass a := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g:=blockMass a) (fun _ h => (mem_filter.mp h).2.1)) ?_
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _))
  exact (d.split_sum fun x => |a x|).le

lemma sparse_bound (a : Space F → ℝ) (x : Space F) :
    ∑ t ∈ blockSet V, |sparse a V T (x+t)| ≤ vol V / T^6 := by
  rw [shifts_sum V (fun x => |sparse a V T x|)]
  by_cases h : blockMass a (cell V x) < vol V / T^6
  · refine le_trans (sum_le_sum (g:=fun y => |a y|) ?_) h.le
    exact fun y hy => by rw [sparse,d.cell_eq hy,if_pos h]
  · have hh : (∑ y ∈ cell V x, |sparse a V T y|) = 0 :=
      sum_eq_zero fun y hy => by rw [sparse,d.cell_eq hy,if_neg h,abs_zero]
    rw [hh]
    exact div_nonneg d.vol_pos.le (by positivity)

lemma pay_eq (a b : Space F → ℝ) (g : Moves F) :
    mainPay a b V T c I g =
      ∑ x, if cell V x ∈ dense a V T c I then b (g • x)*a x else 0 := by
  rw [← d.split_sum (fun x => if cell V x ∈ dense a V T c I then b (g • x)*a x else 0)]
  unfold mainPay
  have he (X) (hX : X ∈ cells V) :
      (∑ x ∈ X, if cell V x ∈ dense a V T c I then b (g • x)*a x else 0) =
      if X ∈ dense a V T c I then corr b (restrictTo X a) g else 0 := by
    rw [show corr b (restrictTo X a) g = ∑ x ∈ X, b (g • x)*a x by
      simp [corr,restrictTo,mul_ite]]
    calc
      _ = ∑ x ∈ X, if X ∈ dense a V T c I then b (g • x)*a x else 0 :=
        sum_congr rfl fun x hx => by rw [(d.within hX).mp hx]
      _ = _ := by rw [sum_ite_irrel,sum_const_zero]
  rw [sum_congr rfl he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show dense a V T c I ⊆ cells V from filter_subset _ _)]

lemma pay_lower (ha : Thin a r T) (hb : Thin b r T) (g : Moves F) :
    corr b a g ≤ mainPay a b V T c I g + absCorr b (sparse a V T) g + r/T^6 := by
  refine le_trans ?_ (add_le_add le_rfl (ha.omit g b hb.bound c))
  rw [d.pay_eq,corr,absCorr,corr,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : cell V x ∈ dense a V T c I
  · rw [if_pos hx]
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    split <;> positivity
  rw [if_neg hx,zero_add]
  have he : b (g • x)*a x ≤ |b (g • x)| * |a x| := (le_abs_self _).trans (abs_mul _ _).le
  by_cases h : Different x c
  · have h' : blockMass a (cell V x) < vol V / T^6 := by
      by_contra! h'
      have hm : cell V x ∈ cells V := mem_image_of_mem _ (mem_univ _)
      exact hx (mem_filter.mpr ⟨hm,h',fun y hy => d.good hm (d.own x) hy (fun i _ => h i)⟩)
    rw [sparse,if_pos h',if_neg (not_not.mpr h),add_zero]
    exact he
  · rw [if_pos h]
    exact he.trans (le_add_of_nonneg_left (by positivity))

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

structure Guard (H B : Finset (Moves F)) (z : Moves F) (K T : ℝ) (n : ℕ)
    (I : Finset ι) (V : ∀ i, Finset (F i)) (c : Space F) (a b : Space F → ℝ) (r : ℝ)
    : Prop where
  w : Control H B z K T n
  d : Bands H I V c T n
  ha : Thin a r T
  hb : Thin b r T
  ca : ∀ i ∈ I, Center a i (V i)
  cb : ∀ i ∈ I, Center b i (V i)
  sa : sqMass a ≤ r*T
  sb : sqMass b ≤ r*T
  work : ∀ g ∈ B, r/T ≤ corr b a (z⁻¹*g)

namespace Guard
variable (u : Guard H B z K T n I V c a b r)
include u

lemma sparse_cost :
    ∑ g ∈ B, absCorr b (sparse a V T) (z⁻¹*g) ≤ B.card * (r/T^4) := by
  have hv := u.d.vol_pos
  have hr := u.ha.pos
  have ht := u.ha.positive
  let p := fun g => absCorr b (sparse a V T) (z⁻¹*g)
  have hh (g) :
      ∑ t ∈ blockSet V, p (g * (trans t)⁻¹) ≤ vol V / T^6 * (r*T) := by
    unfold p
    simp_rw [← mul_assoc z⁻¹ g]
    exact (sum_absCorr b _ _ (u.d.sparse_bound a)).trans
      (mul_le_mul_of_nonneg_left u.hb.total (by positivity))
  have hm := u.w.average (Bands.product_limit _ ι) (fun _ => u.d.block_move)
    p (fun _ => absCorr_nn _ _ _) (by positivity) hh
  apply le_of_mul_le_mul_left _ hv
  refine hm.trans (le_of_eq ?_)
  field_simp

lemma main_cost :
    B.card * (r/T^2) ≤ ∑ g ∈ B, mainPay a b V T c I (z⁻¹*g) := by
  have hh : ∀ g ∈ B, r/T ≤ mainPay a b V T c I (z⁻¹*g) +
      absCorr b (sparse a V T) (z⁻¹*g) + r/T^6 := fun g hg =>
    (u.work g hg).trans (u.d.pay_lower u.ha u.hb _)
  have hc := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at hc
  have ht := u.ha.positive
  have hr := u.ha.pos
  have hl := u.ha.large
  have h' : r/T^2 + r/T^4 + r/T^6 ≤ r/T := by
    field_simp
    have hp : 1 ≤ T^4 := one_le_pow₀ (by linarith)
    have hq : T^2 ≤ T^4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ T^4 by positivity)]
  linarith only [hc,u.sparse_cost,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg B.card)]

lemma second :
    (∑ g ∈ B, ∑ X ∈ dense a V T c I, corr b (restrictTo X a) (z⁻¹*g) ^ 2) ≤
      (r*T)*(r*T)*(vol V * (T^2)^Fintype.card ι) := by
  have hv := u.d.vol_pos
  have ht := u.ha.positive
  have hr := u.ha.pos
  have he (X) (hX : X ∈ dense a V T c I) :
      ∑ g ∈ B, corr b (restrictTo X a) (z⁻¹*g) ^ 2 ≤
      sqMass (restrictTo X a) * sqMass b * (vol V * (T^2)^Fintype.card ι) := by
    obtain ⟨hX,_,hx⟩ := mem_filter.mp hX
    refine le_trans ?_ (u.d.variance hX u.ca u.cb hx)
    exact inject_sum _ (fun g hg => u.w.c.sub _ hg) (mul_right_injective z⁻¹).injOn
      (fun g => corr b (restrictTo X a) g ^ 2) (fun _ => sq_nonneg _)
  rw [sum_comm]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul ?_ u.sb (sqMass_nn b) (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (show dense a V T c I ⊆ cells V from filter_subset _ _)
    (fun _ _ _ => sqMass_nn _)).trans ((u.d.sqMass_sum _).le.trans u.sa)

end Guard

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

namespace Guard
variable (u : Guard H B z K T n I V c a b r)
include u

theorem bound (hp : 0 < (B.card:ℝ)) : (B.card:ℝ) ≤ r * T^(13+2*Fintype.card ι) := by
  have hv := u.d.vol_pos
  have ht := u.ha.positive
  have hr := u.ha.pos
  let D := dense a V T c I
  let p := fun v : Moves F × Finset (Space F) => corr b (restrictTo v.2 a) (z⁻¹*v.1)
  let Q := (r*T)*(r*T)*(vol V*(T^2)^Fintype.card ι)
  have hd : (D.card:ℝ) ≤ r*T^7 / vol V := by
    rw [le_div_iff₀ hv]
    have h := (u.d.dense_card a).trans u.ha.total
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    exact h.trans (by rw [pow_succ' T 6,mul_assoc])
  have hc := sum_mul_sq_le_sq_mul_sq (B ×ˢ D) (fun _ => (1:ℝ)) p
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,
    sum_product] at hc
  have hu : (B.card * (r/T^2))^2 ≤ B.card * (r*T^7 / vol V) * Q := by
    refine le_trans (pow_le_pow_left₀ (by positivity) u.main_cost 2) ?_
    refine hc.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd hp.le) u.second
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ)*(r/T^2)^2 by positivity)
  rw [show (B.card:ℝ)*(r/T^2)^2*B.card = (B.card*(r/T^2))^2 by ring]
  refine hu.trans (le_of_eq ?_)
  unfold Q
  rw [pow_add,pow_mul]
  field_simp

end Guard

end Erdos89.Symmetry

end

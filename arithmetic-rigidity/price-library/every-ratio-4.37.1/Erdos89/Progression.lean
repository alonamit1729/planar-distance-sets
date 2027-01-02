module

public import Erdos89.Phase

@[expose] public section

/-!
# Proper symmetric coset progressions

An inductive formulation allows adjoining one direction at a time.
Properness is the exact multiplication of cardinality by the side length.
A radius of zero just records an unused direction.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}

variable [AddCommGroup G] [DecidableEq G]

def interval (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)

@[simp] theorem interval_card (m : ℕ) : (interval m).card = 2*m+1 := by
  rw [interval,Int.card_Icc]
  omega

theorem interval_abs {m : ℕ} {i : ℤ} (hi : i ∈ interval m) : |(i:ℝ)| ≤ m := by
  have h := mem_Icc.mp hi
  exact_mod_cast (abs_le.mpr h : |i| ≤ (m:ℤ))

def extend (B : Finset G) (v : G) (m : ℕ) :=
  (interval m ×ˢ B).image fun p => p.1 • v + p.2

theorem mem_extend {B : Finset G} {v x : G} {m : ℕ} :
    x ∈ extend B v m ↔ ∃ i ∈ interval m, ∃ b ∈ B, i • v + b = x := by
  simp only [extend,mem_image,Prod.exists,mem_product]
  grind

/-- A proper coset progression of rank at most k. -/
inductive Boxed : ℕ → Finset G → Prop where
  | base {B : Finset G} (h₀ : 0 ∈ B) (hB : ∀ a ∈ B, ∀ b ∈ B, a-b ∈ B) : Boxed 0 B
  | step {k : ℕ} {B : Finset G} (v : G) (m : ℕ) (h : Boxed k B)
      (he : (extend B v m).card = (2*m+1)*B.card) : Boxed (k+1) (extend B v m)

theorem Boxed.zero_mem {B : Finset G} {k : ℕ} (h : Boxed k B) : 0 ∈ B := by
  induction h with
  | base h _ => exact h
  | step v m _ _ ih => exact mem_extend.mpr ⟨0,by simp [interval],0,ih,by simp⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.nat (hf : Phase f) (v : G) (n : ℕ) (h : (n:ℝ)*‖f v‖ ≤ 1) :
    f (n • v) = n • f v := by
  induction n with
  | zero => simp [hf.zero]
  | succ n ih =>
    have h' : (n:ℝ) * ‖f v‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (norm_nonneg _)).trans h
    rw [succ_nsmul, hf.add, ih h',succ_nsmul]
    rw [ih h',← succ_nsmul]
    exact norm_nsmul_le.trans h

omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.int (hf : Phase f) (v : G) (n : ℤ) (h : |(n:ℝ)| *‖f v‖ ≤ 1) :
    f (n • v) = (n:ℝ) • f v := by
  rw [Int.cast_smul_eq_zsmul]
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul,natCast_zsmul]
    exact hf.nat v _ (by simpa using h)
  have h' : (k:ℝ)*‖f v‖ ≤ 1 := by simpa using h
  rw [neg_smul,natCast_zsmul,neg_smul,natCast_zsmul,← zero_sub,hf.sub]
  · rw [hf.zero,hf.nat v _ h',zero_sub]
  rw [hf.zero,hf.nat v _ h',zero_sub,norm_neg]
  exact norm_nsmul_le.trans h'


omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.inject {v : G} {W : Submodule ℝ V} (hn : f v ∉ W)
    {a b : G} (ha : f a ∈ W) (hb : f b ∈ W)
    {i j : ℤ} (h : i • v + a = j • v + b)
    (he : (i:ℝ) • f v + f a = (j:ℝ) • f v + f b) : (i,a) = (j,b) := by
  have he' : (i:ℝ) = j := by
    by_contra hi
    have hu : ((i:ℝ) - (j:ℝ)) • f v = f b - f a := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using he
    exact hn ((W.smul_mem_iff (sub_ne_zero.mpr hi)).mp (hu.symm ▸ W.sub_mem hb ha))
  have hi : i = j := by exact_mod_cast he'
  subst i
  rw [add_left_cancel h]

omit [FiniteDimensional ℝ V] in
theorem Phase.extend_card (hf : Phase f) {B : Finset G} {W : Submodule ℝ V}
    {v : G} {δ : ℝ} {m k : ℕ} (hn : f v ∉ W)
    (hp : (k+1:ℝ)*δ ≤ 1) (hδ : 0 ≤ δ) (hm : m*‖f v‖ ≤ δ)
    (hb : ∀ b ∈ B, f b ∈ W ∧ ‖f b‖ ≤ k*δ) :
    (extend B v m).card = (2*m+1)*B.card ∧
      ∀ z ∈ extend B v m, ‖f z‖ ≤ (k+1:ℝ)*δ ∧ f z ∈ W ⊔ ℝ ∙ f v := by
  have he {i : ℤ} {b : G} (hi : i ∈ interval m) (hx : b ∈ B) :
      f (i • v+b) = (i:ℝ) • f v + f b ∧ ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ := by
    have h₁ := (mul_le_mul_of_nonneg_right (interval_abs hi) (norm_nonneg _)).trans hm
    have h₂ : ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      linarith [(hb b hx).2]
    have h₃ := hf.int v i (h₁.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]))
    exact ⟨(hf.add _ _ (by rw [h₃]; exact h₂.trans hp)).trans (by rw [h₃]),h₂⟩
  constructor
  · unfold extend
    rw [← interval_card,← card_product,card_image_iff]
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb' e
    obtain ⟨hi,hx⟩ := mem_product.mp ha
    obtain ⟨hj,hy⟩ := mem_product.mp hb'
    exact Phase.inject hn (hb a hx).1 (hb b hy).1 e
      ((he hi hx).1.symm.trans ((congrArg f e).trans (he hj hy).1))
  intro z hz
  obtain ⟨i,hi,b,hx,rfl⟩ := mem_extend.mp hz
  rw [(he hi hx).1]
  refine ⟨(he hi hx).2,Submodule.mem_sup.mpr ⟨f b,(hb b hx).1,_,?_,add_comm _ _⟩⟩
  exact Submodule.smul_mem _ (i:ℝ) (Submodule.mem_span_singleton_self (f v))

end Erdos89.Additive

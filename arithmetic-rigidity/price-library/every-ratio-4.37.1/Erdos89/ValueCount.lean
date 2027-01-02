module

public import Erdos89.GeneratedField

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

/-- Multipliers admitting a motion on a large subset. -/
def Hit (P : Finset ℂ) (u : ℂ) (a : ℝ) :=
  ∃ v : ℂ, ∃ V ⊆ P, V ⊆ copy P u v ∧ (P.card:ℝ) ≤ exp a * V.card

def Close (P : Finset ℂ) (u : ℂ) (a : ℝ) := ((u • P-P).card:ℝ) ≤ exp a * P.card

theorem copy_sub (h : V ⊆ copy P u v) : (u • P - V).card ≤ (P-P).card := by
  apply le_trans _ (card_image_le (s := P-P) (f := fun x => u*x-v))
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_smul_finset.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (h hb)
  exact mem_image.mpr ⟨_,mem_sub.mpr ⟨_,hp,_,hq,rfl⟩,by simp only [smul_eq_mul]; ring⟩

theorem Hit.close (h : Hit P u a) (hp : Additive.Small P k) : Close P u (a + 2*k) := by
  obtain ⟨v,V,hv,ht,he⟩ := h
  have hn : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp.nonempty
  have hb := (ruzsa_triangle_inequality_sub_sub_sub (u • P) V P).trans
    (Nat.mul_le_mul (copy_sub ht) (card_le_card (sub_subset_sub (Subset.refl _) hv)))
  have hl : ((u • P-P).card:ℝ) * V.card ≤ ((P-P).card:ℝ)^2 := by rw [sq]; exact_mod_cast hb
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ ((u • P-P).card:ℝ) * (exp a*V.card) := by gcongr
    _ = exp a * (((u • P-P).card:ℝ) * V.card) := by ring
    _ ≤ exp a * (exp k * P.card)^2 :=
      mul_le_mul_of_nonneg_left (hl.trans (pow_le_pow_left₀ (by positivity) hp.diff _)) (exp_pos _).le
    _ = _ := by rw [exp_add,two_mul,exp_add]; ring

theorem sub_swap (P Q : Finset ℂ) : (P-Q).card = (Q-P).card := by
  have h : P-Q = (Q-P).image Neg.neg := by
    ext x
    simp only [Finset.mem_sub,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,q,hq,rfl⟩
      exact ⟨_,⟨_,hq,_,hp,rfl⟩,by ring⟩
    · rintro ⟨_,⟨q,hq,p,hp,rfl⟩,rfl⟩
      exact ⟨_,hp,_,hq,by ring⟩
  rw [h,card_image_of_injective _ neg_injective]

theorem Close.mul (h : Close P u a) (h' : Close P v b) (hn : 0 < P.card) (hu : u ≠ 0) :
    Close P (u*v) (a+b) := by
  have h₀ : ((u*v) • P-u • P).card ≤ (v • P-P).card := by
    refine le_trans (b := (u • (v • P-P)).card) (card_le_card ?_) card_smul_finset_le
    intro x hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_smul_finset.mp hq
    exact mem_smul_finset.mpr ⟨_,mem_sub.mpr ⟨_,mem_smul_finset.mpr ⟨_,hz,rfl⟩,_,hy,rfl⟩,
      by simp only [smul_eq_mul]; ring⟩
  have hh := ruzsa_triangle_inequality_sub_sub_sub ((u*v) • P) (u • P) P
  rw [card_smul_finset₀ hu P,sub_swap P] at hh
  have ht := (Nat.cast_le (α := ℝ)).mpr (hh.trans (Nat.mul_le_mul_right _ h₀))
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  refine ht.trans ((mul_le_mul h' h (by positivity) (by positivity)).trans_eq ?_)
  rw [exp_add]
  ring
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

theorem Close.symm (h : Close P u a) :
    ((P-u • P).card:ℝ) ≤ exp a * P.card := by rw [sub_swap];exact h

theorem Close.pair (h : Close P u a) (h' : Close P v b) (hn : 0 < P.card) :
    ((u • P-v • P).card:ℝ) ≤ exp (a+b) * P.card := by
  have ht := (Nat.cast_le (α := ℝ)).mpr (ruzsa_triangle_inequality_sub_sub_sub
    (u • P) P (v • P))
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  refine ht.trans ((mul_le_mul h h' (by positivity) (by positivity)).trans_eq ?_)
  rw [exp_add]
  ring

theorem Hit.unit (P : Finset ℂ) (ha : 0 ≤ a) : Hit P 1 a := by
  refine ⟨0,P,Subset.refl _,?_,le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr ha)⟩
  intro x hx
  exact mem_image.mpr ⟨x,hx,by simp⟩

theorem close_word (hp : Additive.Small P k)
    (hs : ∀ u ∈ U, u ≠ 0 ∧ Hit P u a) (hu : u ∈ U^n) :
    u ≠ 0 ∧ Close P u (k + n * (a+2*k)) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hu
    rw [hu]
    exact ⟨one_ne_zero,by simpa [Close] using hp.diff⟩
  | succ n ih =>
    rw [pow_succ'] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hu
    obtain ⟨h₁,h₂⟩ := ih hw
    obtain ⟨hv',ht⟩ := hs v hv
    refine ⟨mul_ne_zero hv' h₁,?_⟩
    rw [Nat.cast_succ,show (k:ℝ) + (n+1)*(a+2*k) = (a+2*k)+(k+n*(a+2*k)) by ring]
    exact (ht.close hp).mul h₂ (card_pos.mpr hp.nonempty) hv'

def cloud (P U : Finset ℂ) := U.biUnion fun u => u • P

theorem cloud_sub (hu : u ∈ U) : u • P ⊆ cloud P U :=
  subset_biUnion_of_mem (fun u => u • P) hu

theorem cloud_diff (hc : ∀ u ∈ U, Close P u a) (hn : 0 < P.card) :
    ((cloud P U - cloud P U).card:ℝ) ≤ (U.card:ℝ)^2 * (exp (a+a)*P.card) := by
  let f := fun t : ℂ × ℂ => t.1 • P - t.2 • P
  have ht : cloud P U - cloud P U ⊆ (U ×ˢ U).biUnion f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  have hh : ∑ t ∈ U ×ˢ U, ((f t).card:ℝ) ≤ ∑ _ ∈ U ×ˢ U, exp (a+a)*P.card :=
    sum_le_sum fun _ ht => (hc _ (mem_product.mp ht).1).pair (hc _ (mem_product.mp ht).2) hn
  simpa [sq] using hh
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

theorem cloud_le (h : (U.card:ℝ) ≤ exp d) : ((cloud P U).card:ℝ) ≤ exp d * P.card := by
  have hh := card_biUnion_le_card_mul U (fun u => u • P) P.card fun _ _ => card_smul_finset_le
  rw [cloud]
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr)

theorem cloud_small (h : (U.card:ℝ) ≤ exp d) (h₁ : 1 ∈ U) (hn : 0 < P.card)
    (hc : ∀ u ∈ U, Close P u a) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Additive.Small (cloud P U) ⌈2*(a+d)+1⌉₊ := by
  have ht : P ⊆ cloud P U := by simpa using (cloud_sub (P := P) h₁)
  refine ⟨Nat.ceil_pos.mpr (by positivity),(card_pos.mp hn).mono ht,(cloud_diff hc hn).trans ?_⟩
  calc
    _ ≤ (exp d)^2 * (exp (a+a)*P.card) := by gcongr
    _ = exp (2*(a+d)) * P.card := by rw [sq,← exp_add,← mul_assoc,← exp_add]; congr 2;ring
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr ((le_add_of_nonneg_right zero_le_one).trans
      (Nat.le_ceil _))) (Nat.cast_le.mpr (card_le_card ht)) (by positivity) (by positivity)

theorem sum_mem_smul {α : Type} (A : Finset α) {f : α → ℂ}
    (h : ∀ x ∈ A, f x ∈ P) : ∑ x ∈ A, f x ∈ A.card • P := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,succ_nsmul,add_comm _ P]
    exact mem_add.mpr ⟨_,h _ (mem_insert_self ..),_,ih (fun _ hz => h _ (mem_insert_of_mem hz)),rfl⟩

theorem mul_region (hu : u ∈ U) (hp : x ∈ region P j) : u*x ∈ region (cloud P U) j := by
  have ht : ∀ j : ℕ, ∀ x ∈ j • P, u*x ∈ j • cloud P U := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      rw [succ_nsmul] at hy ⊢
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
      exact mem_add.mpr ⟨_,ih _ ha,_,cloud_sub hu (mem_smul_finset.mpr ⟨_,hb,rfl⟩),
        by rw [mul_add];rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hp
  exact mem_sub.mpr ⟨_,ht _ _ ha,_,ht _ _ hb,(mul_sub ..).symm⟩

theorem sum_region {f : ι → ℂ} (h : ∀ i, f i ∈ region P j) :
    ∑ i, f i ∈ region P (Fintype.card ι * j) := by
  rw [region_eq,mul_smul,← card_univ]
  exact sum_mem_smul _ (fun i _ => (region_eq _ _) ▸ h i)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

def unionPrice (r k : ℕ) (a : ℝ) := k + r*(a+2*k)

def wordPrice (r k : ℕ) (a : ℝ) := 8*r * (2*(unionPrice r k a+r+1)+2) + (r+1)

def wordSet (P : Finset ℂ) (w : ι → ℂ) :=
  region (cloud P (insert 1 (univ.image w))) (Fintype.card ι*4)

theorem word_count_aux (hp : Additive.Small P k) (ha : 0 ≤ a)
    (h₁ : 1 ∈ U) (ht : (U.card:ℝ) ≤ exp (r+1))
    (hc : ∀ u ∈ U, Close P u (unionPrice r k a)) :
    ((region (cloud P U) (r*4)).card:ℝ) ≤ exp (wordPrice r k a)*P.card := by
  have hz : 0 ≤ unionPrice r k a := by unfold unionPrice; positivity
  have hh := cloud_small ht h₁ (card_pos.mpr hp.nonempty) hc hz (by positivity)
  have he := Nat.ceil_lt_add_one
    (show 0 ≤ 2*(unionPrice r k a+(r+1))+1 by positivity)
  refine (hh.growth (r*4) (r*4)).trans ?_
  refine (mul_le_mul_of_nonneg_left (cloud_le ht) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  unfold wordPrice
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg r)]

theorem word_count (hp : Additive.Small P k) (ha : 0 ≤ a)
    (hs : ∀ u ∈ U, u ≠ 0 ∧ Hit P u a) {w : ι → ℂ} (hw : ∀ i, w i ∈ U^Fintype.card ι) :
    ((wordSet P w).card:ℝ) ≤ exp (wordPrice (Fintype.card ι) k a)*P.card := by
  apply word_count_aux hp ha (mem_insert_self ..)
  · have ht := (card_insert_le 1 (univ.image w)).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_univ] at ht
    exact (Nat.cast_le.mpr ht).trans (by push_cast; linarith [add_one_le_exp (Fintype.card ι+1)])
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · unfold Close
    rw [one_smul]
    apply hp.diff.trans
    unfold unionPrice
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) (by positivity)
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (close_word hp hs (hw i)).2

theorem word_sum (p : Chart P ι) (w : κ → ℂ) (f : κ → ι → ℤ)
    (h : ∀ i, f i ∈ sides p.M) :
    ∑ i, w i * form p.β (f i) ∈ wordSet P w := by
  apply sum_region
  intro i
  apply mul_region (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  apply p.inside
  rw [← p.proper.image]
  exact mem_image_of_mem _ (h i)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

def breadth (a : ℝ) := ⌈exp a + 1⌉₊

theorem split_integer (hm : 0 < m) {z : ℤ} (hz : |(z:ℝ)| ≤ exp a * m) :
    ∃ q ∈ interval (breadth a), ∃ y ∈ interval m, q*m+y = z := by
  let q := z / (m:ℤ)
  let y := z % (m:ℤ)
  have hl : 0 ≤ y := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have hu : y < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  have he : q*m+y = z := Int.ediv_mul_add_emod ..
  refine ⟨q,mem_Icc.mpr ?_,y,mem_Icc.mpr ⟨by omega,hu.le⟩,he⟩
  have ht : (q:ℝ)*m+y = z := by exact_mod_cast he
  have hm' : (0:ℝ) < m := by positivity
  have hr := mul_le_mul_of_nonneg_right (show exp a + 1 ≤ (breadth a:ℝ) from Nat.le_ceil _) hm'.le
  have hl' : (0:ℝ) ≤ y := by exact_mod_cast hl
  have hu' : (y:ℝ) < m := by exact_mod_cast hu
  have hh := abs_le.mp hz
  have hk : -(breadth a:ℝ) ≤ q ∧ (q:ℝ) ≤ breadth a :=
    ⟨le_of_mul_le_mul_right (by linarith) hm',le_of_mul_le_mul_right (by linarith) hm'⟩
  exact_mod_cast hk

def offset (p : Chart P ι) (w : κ → ℂ) (q : κ × ι → ℤ) :=
  ∑ i, w i * form p.β (fun j => q (i,j)*p.M j)

def larger (p : Chart P ι) (w : κ → ℂ) (a : ℝ) :=
  (sides (fun _ => breadth a)).image (offset p w) + wordSet P w

theorem larger_mem (p : Chart P ι) (w : κ → ℂ) (f : κ → ι → ℤ)
    (h : ∀ i j, |(f i j:ℝ)| ≤ exp a * p.M j) :
    ∑ i, w i * form p.β (f i) ∈ larger p w a := by
  choose q hq y hy he using fun i j => split_integer (p.proper.positive j) (h i j)
  let q' : κ × ι → ℤ := fun t => q t.1 t.2
  have hq' : q' ∈ sides (fun _ => breadth a) := Fintype.mem_piFinset.mpr fun t => hq _ _
  have hy' : ∀ i, y i ∈ sides p.M := fun _ => Fintype.mem_piFinset.mpr fun _ => hy _ _
  refine mem_add.mpr ⟨_,mem_image_of_mem _ hq',_,word_sum p w y hy',?_⟩
  rw [offset,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add,← form_add]
  exact congrArg (fun l => w i * form p.β l) (funext (he i))

theorem breadth_le (ha : 0 ≤ a) : 2*(breadth a:ℝ)+1 ≤ exp (a+3) := by
  have hn := Nat.ceil_lt_add_one (show 0 ≤ exp a + 1 by positivity)
  rw [show a+3 = a+1+1+1 by ring,exp_add,exp_add,exp_add]
  have ht (x : ℝ) (hx : 0 ≤ x) : 2*x ≤ x*exp 1 :=
    by nlinarith [add_one_le_exp 1]
  unfold breadth
  linarith [ht (exp a) (by positivity),ht (exp a * exp 1) (by positivity),
    ht (exp a * exp 1 * exp 1) (by positivity),one_le_exp_iff.mpr ha]

theorem larger_bound (p : Chart P ι) (w : κ → ℂ) (ha : 0 ≤ a) :
    ((larger p w a).card:ℝ) ≤ exp (Fintype.card κ * (Fintype.card ι:ℝ) * (a+3)) *
      (wordSet P w).card := by
  refine (Nat.cast_le.mpr (card_add_le.trans (Nat.mul_le_mul_right _ card_image_le))).trans ?_
  rw [Nat.cast_mul,card_sides,prod_const,card_univ,Fintype.card_prod,Nat.cast_pow]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (breadth_le ha) _).trans_eq ?_
  rw [← exp_nat_mul,Nat.cast_mul]
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

def lin (F : StableField) (β : ι → ℂ) : (ι → F.K) →ₗ[F.K] ℂ where
  toFun x := ∑ i, (x i:ℂ) * β i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by
    simp [Algebra.smul_def,mul_sum,mul_assoc]
    rfl

def cast (F : StableField) (x : ι → 𝓞 F.K) : ι → F.K := fun i => x i
def value (F : StableField) (β : ι → ℂ) (x : ι → 𝓞 F.K) := lin F β (cast F x)
def sized (F : StableField) (M : ι → ℕ) (a : ℝ) :=
  Fintype.piFinset fun i => Lattice.box F.K (exp a*M i)

def values (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) :=
  (sized F M a).image (value F β)

theorem value_eq (F : StableField) (β : ι → ℂ) (x : ι → 𝓞 F.K) :
    value F β x = ∑ i, inc F (x i)*β i := rfl

theorem mem_sized {x : ι → 𝓞 F.K} :
    x ∈ sized F M a ↔ ∀ i σ, ‖emb σ (x i)‖ ≤ exp a * M i := by
  simp [sized,mem_box]

namespace Frame
variable (B₀ : Frame F a) {w : Idx F → ℂ} {L : Idx F → ℕ}

def entry (L : Idx F → ℕ) (x : ι → 𝓞 F.K) (j : Idx F) (i : ι) :=
  (L j:ℤ) * B₀.rep (x i) j

theorem form_expansion (hw : ∀ i, inc F (B₀.v i) = (L i:ℂ)*w i) (β : ι → ℂ)
    (x : ι → 𝓞 F.K) :
    (B₀.mat.det:ℂ)*value F β x = ∑ i, w i * form β (B₀.entry L x i) := by
  rw [value_eq,mul_sum]
  simp only [form,mul_sum]
  rw [sum_comm (f := fun j i => w j * ((B₀.entry L x j i:ℂ)*β i))]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,B₀.expansion,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [hw,entry,Int.cast_mul,Int.cast_natCast]
  ring

theorem entry_bound (ha : 0 ≤ a) (hl : ∀ i, (L i:ℝ) ≤ exp a) (hm : ∀ i, 0 < M i)
    {x : ι → 𝓞 F.K} (hx : x ∈ sized F M b) (j : Idx F) (i : ι) :
    |(B₀.entry L x j i:ℝ)| ≤ exp (a+b+frameCost F a) * M i := by
  rw [entry,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  have he := B₀.rep_bound ha (by have := hm i; positivity)
    (Fintype.mem_piFinset.mp hx i) j
  refine (mul_le_mul (hl j) he (by positivity) (by positivity)).trans_eq ?_
  rw [exp_add,exp_add]; ring

end Frame
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

def enlargement (F : StableField) (a t : ℝ) := a+t+frameCost F a

theorem Frame.value_count (p : Chart P ι) (B₀ : Frame F a)
    {w : Idx F → ℂ} {L : Idx F → ℕ} (hw : ∀ i, inc F (B₀.v i) = (L i:ℂ)*w i)
    (ha : 0 ≤ a) (hl : ∀ i, (L i:ℝ) ≤ exp a) (t : ℝ) :
    (values F p.β p.M t).card ≤ (larger p w (enlargement F a t)).card := by
  have hd : (B₀.mat.det:ℂ) ≠ 0 := Int.cast_ne_zero.mpr B₀.mat_ne
  refine card_le_card_of_injOn (fun x => (B₀.mat.det:ℂ)*x) ?_
    (fun _ _ _ _ he => mul_left_cancel₀ hd he)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  change (B₀.mat.det:ℂ)*value F p.β x ∈ _
  rw [B₀.form_expansion hw]
  exact larger_mem _ _ _ (B₀.entry_bound ha hl p.proper.positive hx)

structure Source (P U : Finset ℂ) (F : StableField) (a b : ℝ) : Prop where
  generates : Generates F U
  unit : 1 ∈ U
  nonzero : ∀ u ∈ U, u ≠ 0
  height : ∀ u ∈ U, Limited F u a
  hit : ∀ u ∈ U, Hit P u b

def volumePrice (F : StableField) (r k : ℕ) (a b t : ℝ) :=
  F.degree * (r:ℝ) * (enlargement F (F.degree*a) t + 3) + wordPrice F.degree k b

theorem Source.value_count (h : Source P U F a b) (p : Chart P ι) (hp : Additive.Small P k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ T) :
    ((values F p.β p.M T).card:ℝ) ≤ exp (volumePrice F (Fintype.card ι) k a b T)*P.card := by
  obtain ⟨B,m,hm⟩ := h.generates.frame h.unit h.height
  choose w hw he using fun i => (hm i).2.2
  have hv := B.value_count p he (by positivity) (fun i => (hm i).2.1) T
  have hn : 0 ≤ enlargement F (F.degree*a) T := by unfold enlargement frameCost; positivity
  have hl := (Nat.cast_le.mpr hv).trans (larger_bound p w hn)
  have hw' : ∀ i, w i ∈ U^Fintype.card (Idx F) := by rwa [Fintype.card_fin]
  have hs := word_count hp hb (fun u hu => ⟨h.nonzero u hu,h.hit u hu⟩) hw'
  refine hl.trans ((mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add,Fintype.card_fin]
  rfl

theorem Source.discr (h : Source P U F a b) :
    log |(NumberField.discr F.K:ℝ)| ≤ frameCost F (F.degree*a) := by
  obtain ⟨B,_,_⟩ := h.generates.frame h.unit h.height
  exact B.discr_bound
end Erdos89.Rotation

end

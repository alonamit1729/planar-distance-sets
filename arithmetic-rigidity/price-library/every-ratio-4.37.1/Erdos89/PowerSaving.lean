module

public import Erdos89.OverlapFree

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

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

section Common

variable {α : Type} [DecidableEq α] {R₀ : ℂ → Finset α}

def fit (R₀ : ℂ → Finset α) (U : Finset ℂ) (S : Finset α) := U.filter fun u => S ⊆ R₀ u

def Rare (R₀ : ℂ → Finset α) (U : Finset ℂ) (Y : ℝ) :=
  ∀ p, ((U.filter fun u => p ∈ R₀ u).card:ℝ) * exp Y ≤ U.card

theorem freeze_common (hu : U.Nonempty) (hy : 0 ≤ Y) (hm : ∀ u ∈ U, (R₀ u).card ≤ m) :
    ∃ V ⊆ U, ∃ S : Finset α, (∀ u ∈ V, S ⊆ R₀ u) ∧
      (U.card:ℝ) ≤ V.card * exp (m*Y) ∧ Rare (fun u => R₀ u \ S) V Y := by
  let B := U.biUnion R₀
  let f (S : Finset α) := ((fit R₀ U S).card:ℝ) * exp (S.card*Y)
  obtain ⟨S,hS,he⟩ := exists_max_image B.powerset f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let V := fit R₀ U S
  have ht : (U.card:ℝ) ≤ V.card * exp (S.card*Y) := by
    have hh := he ∅ (mem_powerset.mpr (empty_subset _))
    simpa [f,V,fit] using hh
  have hp : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hn := pos_of_mul_pos_left (hp.trans_le ht) (exp_pos _).le
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hn)
  obtain ⟨hx',hs⟩ := mem_filter.mp hx
  refine ⟨V,filter_subset _ _,S,fun u hv => (mem_filter.mp hv).2,ht.trans ?_,?_⟩
  · have hk := (card_le_card hs).trans (hm x hx')
    gcongr
  intro p
  rcases (V.filter fun u => p ∈ R₀ u \ S).eq_empty_or_nonempty with h|⟨u,hu⟩
  · rw [h]; simp
  obtain ⟨hv,hp⟩ := mem_filter.mp hu
  obtain ⟨hp,hnp⟩ := mem_sdiff.mp hp
  have hi : insert p S ⊆ B := insert_subset
    (mem_biUnion.mpr ⟨u,(mem_filter.mp hv).1,hp⟩) (mem_powerset.mp hS)
  have hk := he _ (mem_powerset.mpr hi)
  have hh : V.filter (fun u => p ∈ R₀ u \ S) = fit R₀ U (insert p S) := by
    ext y
    simp [fit,V,insert_subset_iff,hnp,and_comm,and_left_comm,and_assoc]
  unfold f at hk
  rw [card_insert_of_notMem hnp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_comm
    (exp (S.card*Y)),← mul_assoc] at hk
  rw [hh]
  exact (mul_le_mul_iff_left₀ (exp_pos _)).mp hk

theorem rare_choice {S : Finset α} (hr : Rare R₀ V Y) (hy : 2*S.card ≤ exp Y) :
    (V.card:ℝ) / 2 ≤ (V.filter fun u => Disjoint (R₀ u) S).card := by
  let D := V.filter fun u => ¬ Disjoint (R₀ u) S
  have he : ((D.card:ℝ) * exp Y) ≤ S.card * V.card := by
    have hh := Classes.card_cover (D := D) (I := S) (fun u p => p ∈ R₀ u)
      (fun u hu => by
        obtain ⟨p,h₁,h₂⟩ := not_disjoint_iff.mp (mem_filter.mp hu).2
        exact ⟨p,h₂,h₁⟩)
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => (V.card:ℝ)) fun p _ => ?_) (by simp)
    refine le_trans ?_ (hr p)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    simp only [D,mem_filter] at hu ⊢
    exact ⟨hu.1.1,hu.2⟩
  have ht := congrArg (Nat.cast (R := ℝ))
    (card_filter_add_card_filter_not (s := V) (fun u => Disjoint (R₀ u) S))
  rw [Nat.cast_add] at ht
  apply le_of_mul_le_mul_right _ (exp_pos Y)
  dsimp [D] at he
  linarith only [he,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) V.card),
    congrArg (·*exp Y) ht]

end Common


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

structure Batch (B₀ : Ideal (𝓞 F.K)) (U : Finset ℂ) (R₀ : ℂ → Finset (Place F.K))
    (m : ℕ) (X b : ℝ) : Prop where
  data : ∀ u ∈ U, Profile B₀ u (R₀ u)
  count : ∀ u ∈ U, (R₀ u).card ≤ m
  bounds : ∀ u ∈ U, X-b ≤ price (R₀ u) ∧ price (R₀ u) ≤ X
  close : ∀ u ∈ U, ∀ v ∈ U, ∀ σ, logs F u σ ≤ logs F v σ + b

def Aligned (F : StableField) (U : Finset ℂ) :=
  ∀ u ∈ U, ∀ v ∈ U, flags F u = flags F v

theorem Aligned.close (h : Aligned F U) (hu : u ∈ U) (hv : v ∈ U) (σ : F.K →+* ℂ) :
    logs F u σ ≤ logs F v σ + 1 := by
  have he : ⌊logs F u σ⌋ = ⌊logs F v σ⌋ := congrFun (h u hu v hv) σ
  have hh := Int.lt_floor_add_one (logs F u σ)
  rw [he] at hh
  linarith [Int.floor_le (logs F v σ)]

theorem price_nonneg (T₀ : Finset (Place L₀)) : 0 ≤ price T₀ :=
  sum_nonneg fun p _ => (Real.log_pos (one_lt_primeSize p)).le

theorem price_diff (h : S₀ ⊆ T₀) : price (T₀ \ S₀) = price T₀ - price S₀ :=
  eq_sub_of_add_eq (sum_sdiff h)

theorem tiny_count (h : Nonreal F) (ha : Aligned F U) (hp : ∀ u ∈ U, Profile B₀ u (R₀ u))
    (he : ∀ u ∈ U, ∀ v ∈ U, R₀ u = R₀ v) :
    (U.card:ℝ) ≤ exp (4*F.degree) := by
  refine le_trans (order_flag_size (F := F) (fun u hu => ⟨(hp u hu).field,(hp u hu).nz⟩)
    (fun u hu v hv => Profile.same h (hp u hu) (he _ hu _ hv ▸ hp v hv)) ha) ?_
  rw [mul_comm 4,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show (4:ℝ) = 1+3 by norm_num,exp_add]
  nlinarith [one_le_exp (by norm_num : (0:ℝ) ≤ 1),add_one_le_exp 3]

theorem Batch.few (q : Batch B₀ U R₀ m X b) (h : Nonreal F) (ha : Aligned F U) (hx : 0 ≤ X) :
    (U.card:ℝ) ≤ exp (X + Counting.bonus F.K X + 4*F.degree) := by
  have he : ((U.image (fun u => factors (R₀ u))).card:ℝ) ≤ exp (X + Counting.bonus F.K X) := by
    apply Counting.ideal_count hx
    intro I hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact ⟨factors_ne _,by rw [price_log]; exact (q.bounds u hu).2⟩
  rw [exp_add]
  refine Spatial.count_by (f := fun u => factors (R₀ u))
    (fun u hu => mem_image_of_mem (fun u => factors (R₀ u)) hu) he (exp_pos _).le ?_
  intro V hv hh
  refine tiny_count h (B₀ := B₀) (R₀ := R₀)
    (fun x hx y hy => ha _ (hv hx) _ (hv hy)) (fun x hx => q.data _ (hv hx)) ?_
  intro x hx y hy
  ext p
  have hh := congrArg (ord p) (hh x hx y hy)
  rw [order_factors,order_factors] at hh
  by_cases hp : p ∈ R₀ x <;> by_cases hp' : p ∈ R₀ y <;> simp_all [bit]

theorem Batch.restrict (q : Batch B₀ U R₀ m X b) (hv : V ⊆ U)
    (hs : ∀ u ∈ V, S₀ ⊆ R₀ u) :
    Batch (B₀ * factors S₀) V (fun u => R₀ u \ S₀) m (X-price S₀) b := by
  refine ⟨fun u hu => (q.data _ (hv hu)).take_out (hs _ hu),fun u hu =>
    (card_le_card sdiff_subset).trans (q.count _ (hv hu)),?_,
    fun x hx y hy => q.close _ (hv hx) _ (hv hy)⟩
  intro u hu
  obtain ⟨hl,hh⟩ := q.bounds _ (hv hu)
  rw [price_diff (hs _ hu)]
  constructor <;> linarith


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

namespace Batch

def eligible (R₁ R₀ : ℂ → Finset (Place F.K)) (V U : Finset ℂ) :=
  (V ×ˢ U).filter fun t => Disjoint (R₀ t.2) (barred F (R₁ t.1))

def multiplied (t : ℂ × ℂ) := t.1*t.2

def products (R₁ R₀ : ℂ → Finset (Place F.K)) (V U : Finset ℂ) :=
  (eligible R₁ R₀ V U).image multiplied

theorem partner_count (hr : Rare R₀ U Y) (hc : ∀ v ∈ V, (R₁ v).card ≤ n*m)
    (hy : 4*n*m ≤ exp Y) :
    V.card*((U.card:ℝ)/2) ≤ (eligible R₁ R₀ V U).card := by
  have he : (eligible R₁ R₀ V U).card =
      ∑ v ∈ V, (U.filter (fun u => Disjoint (R₀ u) (barred F (R₁ v)))).card := by
    simp only [eligible,card_filter,sum_product]
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v hv => rare_choice hr ?_
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    ((barred_size (F := F) (R₁ v)).trans (Nat.mul_le_mul_left 2 (hc v hv)))
  push_cast at ht
  linarith

theorem disjoint_actual (hd : Disjoint S₀ (barred F T₀)) : Disjoint T₀ S₀ :=
  (disjoint_of_subset_right subset_union_left hd).symm

theorem product_batch (q : Batch B₀ U R₀ m X 1)
    (q' : Batch (B₀ ^ n) V R₁ (n*m) (n*X) n) (h : Nonreal F) (hn : 0 < n) :
    ∃ R : ℂ → Finset (Place F.K),
      Batch (B₀ ^ (n+1)) (products R₁ R₀ V U) R ((n+1)*m) ((n+1:ℝ)*X) (n+1) := by
  have hex (z : ℂ) (hz : z ∈ products R₁ R₀ V U) :
      ∃ x y, x ∈ V ∧ y ∈ U ∧ Disjoint (R₀ y) (barred F (R₁ x)) ∧ z = x*y := by
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
    simp only [eligible,mem_filter,mem_product] at hx
    exact ⟨x,y,hx.1.1,hx.1.2,hx.2,rfl⟩
  choose! x y hxy using hex
  have hl (z) (hz : z ∈ products R₁ R₀ V U) (σ : F.K →+* ℂ) :
      logs F z σ = logs F (x z) σ + logs F (y z) σ := by
    obtain ⟨hx,hy,_,he⟩ := hxy _ hz
    have a := q'.data _ hx
    have b := q.data _ hy
    exact (congrArg (fun t => logs F t σ) he).trans
      (log_mul_coord a.field b.field a.nz b.nz _)
  refine ⟨fun z => R₁ (x z) ∪ R₀ (y z),?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hx,hy,hd,he⟩ := hxy _ hz
    have ht := Profile.times h (q'.data _ hx) (q.data _ hy) hn hd
    exact (congrArg (fun u => Profile (B₀ ^ (n+1)) u (R₁ (x z) ∪ R₀ (y z))) he).mpr ht
  · intro z hz
    obtain ⟨hx,hy,_⟩ := hxy _ hz
    rw [Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (q'.count _ hx) (q.count _ hy))
  · intro z hz
    obtain ⟨hx,hy,hd,_⟩ := hxy _ hz
    rw [price,sum_union (disjoint_actual hd)]
    change _ ≤ price (R₁ (x z)) + price (R₀ (y z)) ∧ price (R₁ (x z)) + price (R₀ (y z)) ≤ _
    obtain ⟨h₁,h₂⟩ := q'.bounds _ hx
    obtain ⟨h₃,h₄⟩ := q.bounds _ hy
    constructor <;> linarith
  · intro u hu v hv σ
    rw [hl _ hu,hl _ hv]
    linarith only [q'.close _ (hxy _ hu).1 _ (hxy _ hv).1 σ,
      q.close _ (hxy _ hu).2.1 _ (hxy _ hv).2.1 σ]

end Batch


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

namespace Batch
variable {M₀ : Finset (ℂ × ℂ)}

theorem same_charge (q : Batch B₀ U R₀ m X 1) (ha : Aligned F U) (h : Nonreal F)
    (ht : M₀ ⊆ eligible R₁ R₀ V U)
    (hm : ∀ x ∈ M₀, ∀ y ∈ M₀, multiplied x = multiplied y)
    (he : ∀ x ∈ M₀, ∀ y ∈ M₀, R₀ x.2 = R₀ y.2) :
    (M₀.card:ℝ) ≤ exp (4*F.degree) := by
  have hu (t) (ht' : t ∈ M₀) := (mem_product.mp (mem_filter.mp (ht ht')).1).2
  have hi : Set.InjOn (Prod.snd : ℂ × ℂ → ℂ) ↑M₀ := by
    intro s hs t ht he
    have hh : s.1*s.2 = t.1*t.2 := hm _ hs _ ht
    rw [he] at hh
    exact Prod.ext (mul_right_cancel₀ (q.data _ (hu t ht)).nz hh) he
  have hU : M₀.image Prod.snd ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact hu t ht
  rw [← card_image_of_injOn hi]
  refine tiny_count (R₀ := R₀) (B₀ := B₀) h (fun x hx y hy => ha _ (hU hx) _ (hU hy))
    (fun x hx => q.data _ (hU hx)) ?_
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  exact he _ hs _ ht

theorem collision_count (q : Batch B₀ U R₀ m X 1)
    (q' : Batch (B₀ ^ n) V R₁ (n*m) (n*X) n) (h : Nonreal F) (hn : 0 < n)
    (ha : Aligned F U) (hy : ((n:ℝ)+1)*m+1 ≤ exp Y)
    (ht : M₀ ⊆ eligible R₁ R₀ V U)
    (hm : ∀ x ∈ M₀, ∀ y ∈ M₀, multiplied x = multiplied y) :
    (M₀.card:ℝ) ≤ exp (m*Y+4*F.degree) := by
  rcases M₀.eq_empty_or_nonempty with rfl|⟨t,ht'⟩
  · simp; positivity
  let f (s : ℂ × ℂ) := R₁ s.1 ∪ R₀ s.2
  have hp (s) (hs : s ∈ M₀) : Profile (B₀ ^ (n+1)) (multiplied s) (f s) := by
    obtain ⟨hz,hd⟩ := mem_filter.mp (ht hs)
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact Profile.times h (q'.data _ hx) (q.data _ hy) hn hd
  have hc : (f t).card ≤ (n+1)*m := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (ht ht')).1
    rw [Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (q'.count _ hx) (q.count _ hy))
  have he (s) (hs : s ∈ M₀) : R₀ s.2 ∈ lists (f t) m := by
    have hf : f s = f t :=
      (hp s hs).equal_set ((hm _ hs _ ht').symm ▸ hp t ht')
    rw [← hf]
    exact lists_mem subset_union_right (q.count _ (mem_product.mp (mem_filter.mp (ht hs)).1).2)
  rw [exp_add]
  refine Spatial.count_by (f := fun s => R₀ s.2) he ?_ (exp_pos _).le
    (fun B hB => same_charge q ha h (hB.trans ht) (fun x hx y hy => hm _ (hB hx) _ (hB hy)))
  refine (Nat.cast_le.mpr (lists_card _ _)).trans ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ hy
  exact_mod_cast Nat.add_le_add_right hc 1

end Batch


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

namespace Batch

def perFactor (F : StableField) (m : ℕ) (Y : ℝ) := 1 + m*Y + 4*F.degree

theorem many (q : Batch B₀ U R₀ m X 1) (h : Nonreal F) (ha : Aligned F U)
    (hr : Rare R₀ U Y) (hy : 0 ≤ Y) (hl : exp (Z + perFactor F m Y) ≤ U.card)
    (hn : 0 < n) (hk : 4*n*m+1 ≤ exp Y) :
    ∃ V R₁, Batch (B₀ ^ n) V R₁ (n*m) (n*X) n ∧ exp (n*Z) ≤ V.card := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨U,R₀,by simpa,?_⟩
    rw [Nat.cast_one,one_mul]
    exact le_trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (by unfold perFactor; positivity))) hl
  | succ n hn ih =>
    rw [Nat.cast_succ] at hk
    have hk' : 4*n*m ≤ exp Y := by linarith [Nat.cast_nonneg (α := ℝ) m]
    obtain ⟨V,R₁,q',hc⟩ := ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
    obtain ⟨R,hq⟩ := product_batch q q' h hn
    refine ⟨products R₁ R₀ V U,R,by rw [Nat.cast_succ]; exact hq,?_⟩
    have hup : ((eligible R₁ R₀ V U).card:ℝ) ≤
        (products R₁ R₀ V U).card * exp (m*Y+4*F.degree) := by
      refine Spatial.count_by (f := multiplied) (fun t ht => mem_image_of_mem multiplied ht)
        le_rfl (exp_pos _).le (fun M hM => collision_count q q' h hn ha ?_ hM)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hlow := partner_count (n := n) hr q'.count hk'
    apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*Y+4*F.degree))
    rw [Nat.cast_succ,add_mul,one_mul]
    calc
      _ = exp (n*Z)*exp (Z+m*Y+4*F.degree) := by simp only [← exp_add]; congr 1; ring
      _ ≤ V.card*((U.card:ℝ)/2) := by
        refine mul_le_mul hc ?_ (exp_pos _).le (by positivity)
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        refine le_trans ?_ hl
        refine (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ exp 1 by
          linarith [add_one_le_exp 1]) (exp_pos _).le).trans_eq ?_
        rw [← exp_add,perFactor]; congr 1; ring
      _ ≤ _ := hlow.trans hup

theorem upper (q : Batch B₀ U R₀ m X b) (h : Nonreal F) (hb : 0 ≤ b)
    (hx : F.degree * delta F.K/2 ≤ X) :
    (U.card:ℝ) ≤ exp (X - delta F.K/5 + charge F b) :=
  rotation_card (B₀ := B₀) h hb hx
    (fun u hu => (q.data _ hu).toPartial h (q.bounds _ hu).1 (q.bounds _ hu).2) q.close

end Batch


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

namespace Batch

def debit (F : StableField) (m : ℕ) (Y Z : ℝ) := Z + m*Y + perFactor F m Y

theorem saving (q : Batch B₀ U R₀ m X 1) (h : Nonreal F) (ha : Aligned F U)
    (hy : 0 ≤ Y) (hn : 0 < n) (hk : 4*n*m+1 ≤ exp Y)
    (hx : 2*(debit F m Y Z + Counting.bonus F.K X) ≤ X)
    (hX : F.degree*delta F.K ≤ n*X)
    (ht : n*debit F m Y Z + charge F n < delta F.K/5) :
    (U.card:ℝ) ≤ exp (X-Z) := by
  by_contra! hc
  have hu := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ((exp_pos _).trans hc))
  obtain ⟨V,hv,S,hs,hc',hr⟩ := freeze_common hu hy q.count
  have hl : exp (X-(Z+m*Y)) ≤ V.card := by
    apply le_of_mul_le_mul_right _ (exp_pos (m*Y))
    rw [← exp_add]
    exact le_trans (by apply exp_le_exp.mpr; linarith) (hc.le.trans hc')
  have q' := q.restrict hv hs
  have ha' : Aligned F V := fun u hu v h => ha _ (hv hu) _ (hv h)
  obtain ⟨v,hv'⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ((exp_pos _).trans_le hl))
  have hp := (price_nonneg _).trans (q'.bounds _ hv').2
  have he := exp_le_exp.mp (hl.trans (q'.few h ha' hp))
  have hf : Counting.bonus F.K (X-price S) ≤ Counting.bonus F.K X := by
    unfold Counting.bonus
    apply mul_le_mul_of_nonneg_right _ (deg_pos _).le
    have hg := price_nonneg S
    gcongr <;> linarith
  have hy' : X/2 ≤ X-price S := by
    unfold debit perFactor at hx
    linarith only [hx,hf,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hy]
  obtain ⟨W,R,hW,hw⟩ := q'.many (Z := X-debit F m Y Z) h ha' hr hy
    (by refine le_trans ?_ hl; unfold debit; rw [exp_le_exp]; linarith) hn hk
  have hlim : F.degree*delta F.K/2 ≤ n*(X-price S) := by
    linarith only [hX,mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) n)]
  have hbad := exp_le_exp.mp (hw.trans (hW.upper h (Nat.cast_nonneg _) hlim))
  linarith only [hbad,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (price_nonneg S)]

end Batch


end Descent
end Erdos89.Rotation

end

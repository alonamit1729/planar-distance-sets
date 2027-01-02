module

public import Erdos89.LargeDiscriminant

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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

namespace Bonferroni
variable {Ω : Type} [DecidableEq α] {I J : Finset α} {R₀ : Finset Ω} {f g : α → ℝ} {i₀ : α}

/-- Subsets indexing the terms of degree strictly less than k. -/
def chunks (k : ℕ) (I : Finset α) := I.powerset.filter fun S => S.card < k

theorem mem_chunks : J ∈ chunks k I ↔ J ⊆ I ∧ J.card < k := by simp [chunks]

theorem chunks_insert (hi : i₀ ∉ I) :
    chunks (k+1) (insert i₀ I) = chunks (k+1) I ∪ (chunks k I).image (insert i₀) := by
  unfold chunks
  rw [powerset_insert,filter_union,filter_image]
  congr 2
  exact filter_congr fun S hs => by
    have ha : i₀ ∉ S := fun h => hi (mem_powerset.mp hs h)
    simp [card_insert_of_notMem ha]

def poly (D : Finset (Finset α)) (f : α → ℝ) : ℝ := ∑ S ∈ D, ∏ p ∈ S, f p

theorem poly_decomp {D E : Finset (Finset α)}
    (hi : i₀ ∉ I) (hd : ∀ S ∈ D, S ⊆ I) (he : ∀ S ∈ E, S ⊆ I) (f : α → ℝ) :
    poly (D ∪ E.image (insert i₀)) f = poly D f + f i₀ * poly E f := by
  have hn : ∀ S ∈ E, i₀ ∉ S := fun S h hi' => hi (he _ h hi')
  have hm : Disjoint D (E.image (insert i₀)) := by
    rw [Finset.disjoint_left]
    intro S hs hh
    obtain ⟨_,_,rfl⟩ := mem_image.mp hh
    exact hi (hd _ hs (mem_insert_self ..))
  have hj : Set.InjOn (insert i₀) (E:Set (Finset α)) := by
    intro S hs T ht h
    simpa only [erase_insert (hn S hs), erase_insert (hn T ht)] using congrArg (·.erase i₀) h
  rw [poly,sum_union hm,sum_image hj,poly,poly,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ h => prod_insert (hn _ h))

def approx (k : ℕ) (I : Finset α) (f : α → ℝ) := poly (chunks k I) (-f)
def level (k : ℕ) (I : Finset α) (f : α → ℝ) := poly (I.powersetCard k) f

theorem approx_insert (hi : i₀ ∉ I) :
    approx (k+1) (insert i₀ I) f = approx (k+1) I f - f i₀ * approx k I f := by
  rw [approx,chunks_insert hi,poly_decomp hi (fun _ h => (mem_chunks.mp h).1)
    (fun _ h => (mem_chunks.mp h).1),Pi.neg_apply,neg_mul,sub_eq_add_neg]
  rfl

theorem level_insert (hi : i₀ ∉ I) :
    level (k+1) (insert i₀ I) f = level (k+1) I f + f i₀ * level k I f := by
  rw [level,powersetCard_succ_insert hi]
  exact poly_decomp hi (fun _ h => (mem_powersetCard.mp h).1)
    (fun _ h => (mem_powersetCard.mp h).1) _


end Bonferroni

end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

namespace Bonferroni
variable {Ω : Type} [DecidableEq α] {I J : Finset α} {R₀ : Finset Ω} {f g : α → ℝ} {i₀ : α}

def avoid (I : Finset α) (f : α → ℝ) := ∏ p ∈ I, (1 - f p)

theorem bound (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (k : ℕ) :
    |avoid I f - approx k I f| ≤ level k I f := by
  induction I using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [avoid,approx,chunks,level,poly]
    | succ k =>
      have h : chunks (k+1) (∅:Finset α) = {∅} := by ext; simp [mem_chunks]; aesop
      have h' : powersetCard (k+1) (∅:Finset α) = ∅ := by
        ext; simp [mem_powersetCard]; aesop
      simp [avoid,approx,level,h,h',poly]
  | @insert i I hi ih =>
    cases k with
    | zero =>
      have hh : ∀ p ∈ insert i I, 0 ≤ 1-f p := fun _ h => sub_nonneg.mpr (hf _ h).2
      simp only [avoid,approx,chunks,level,poly,Nat.not_lt_zero,filter_false,sum_empty,
        sub_zero,powersetCard_zero,sum_singleton,prod_empty,abs_of_nonneg (prod_nonneg hh)]
      exact prod_le_one₀ hh (fun _ h => sub_le_self _ (hf _ h).1)
    | succ k =>
      have hi' := (hf i (mem_insert_self ..)).1
      have ha := ih (fun _ h => hf _ (mem_insert_of_mem h))
      have he : avoid (insert i I) f = (1-f i)*avoid I f := prod_insert hi
      rw [he,approx_insert hi,level_insert hi,show (1-f i)*avoid I f -
        (approx (k+1) I f - f i * approx k I f) =
        (avoid I f - approx (k+1) I f) - f i * (avoid I f - approx k I f) by ring]
      refine (abs_sub ..).trans (add_le_add (ha _) ?_)
      rw [abs_mul,abs_of_nonneg hi']
      exact mul_le_mul_of_nonneg_left (ha _) hi'

theorem level_scaled (hf : ∀ p ∈ I, 0 ≤ f p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    level k I (fun i => a*f i) ≤ exp (exp 1 * ∑ i ∈ I, f i - k * 1) := by
  refine le_trans ?_ (elementary_tail hf (fun _ h => (mem_powersetCard.mp h).imp_right
    (fun h => h.ge)) zero_le_one)
  refine sum_le_sum fun S hs => prod_le_prod₀ ?_ ?_
  · exact fun i hi => mul_nonneg ha (hf i ((mem_powersetCard.mp hs).1 hi))
  exact fun i hi => mul_le_of_le_one_left (hf i ((mem_powersetCard.mp hs).1 hi)) ha'

theorem exp_product_error (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) :
    |avoid I f - exp (-(∑ p ∈ I, f p))| ≤ ∑ p ∈ I, (f p)^2 := by
  induction I using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i I hi ih =>
    have hh := hf i (mem_insert_self ..)
    have ht : ∀ p ∈ I, f p ∈ Set.Icc 0 1 := fun _ h => hf _ (mem_insert_of_mem h)
    have ha := ih ht
    have hm : |1 - f i - exp (-f i)| ≤ (f i)^2 := by
      rw [abs_of_nonpos (by linarith only [add_one_le_exp (-f i)])]
      have hs := add_one_le_exp (f i)
      have hl : exp (-f i) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hh.1)
      have hx := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh.2)
      have he := mul_le_mul_of_nonneg_right hx (exp_pos (-f i)).le
      rw [mul_assoc (1-f i) (exp (f i)),← exp_add,add_neg_cancel,exp_zero,mul_one] at he
      nlinarith only [he, mul_le_mul_of_nonneg_right hl (sq_nonneg (f i))]
    have hb : exp (-(∑ p ∈ I, f p)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun _ h => (ht _ h).1)))
    rw [sum_insert hi,sum_insert hi,neg_add,exp_add,show avoid (insert i I) f =
      (1-f i)*avoid I f from prod_insert hi]
    rw [show (1-f i)*avoid I f - exp (-f i)*exp (-(∑ p ∈ I, f p)) =
      (1-f i-exp (-f i))*exp (-(∑ p ∈ I, f p)) +
      (1-f i)*(avoid I f-exp (-(∑ p ∈ I, f p))) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hm
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1)).trans ha


end Bonferroni

end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

namespace Bonferroni
variable {Ω : Type} [DecidableEq α] {I J : Finset α} {R₀ : Finset Ω} {f g : α → ℝ} {i₀ : α}

variable {w : Ω → ℝ} {data : Ω → α → ℝ} {N₀ : ℝ}
    {𝒟 : Finset (Finset α)}

def scale (a : ℝ) (f : α → ℝ) := fun p => a * f p

theorem poly_scale (w : Ω → ℝ) (data : Ω → α → ℝ) (N : ℝ) (f : α → ℝ)
    (D : Finset (Finset α)) (a : ℝ) (R : Finset Ω) :
    (∑ x ∈ R, w x * poly D (scale a (data x))) - N * poly D (scale a f) =
      ∑ S ∈ D, a^S.card * ((∑ x ∈ R, w x * ∏ p ∈ S, data x p) - N * ∏ p ∈ S, f p) := by
  simp only [poly,scale,Finset.prod_mul_distrib,prod_const,Finset.mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sub,Finset.mul_sum]
  have hh : ∑ x ∈ R, w x * (a^S.card * ∏ p ∈ S, data x p) =
    ∑ x ∈ R, a^S.card * (w x * ∏ p ∈ S, data x p) :=
      sum_congr rfl fun x _ => mul_left_comm ..
  rw [hh,mul_left_comm N]

def totalError (w : Ω → ℝ) (data : Ω → α → ℝ) (N : ℝ) (f : α → ℝ)
    (D : Finset (Finset α)) (R : Finset Ω) :=
  ∑ S ∈ D, |(∑ x ∈ R, w x * ∏ p ∈ S, data x p) - N * ∏ p ∈ S, f p|

theorem poly_error (ha : |a| ≤ 1) (hd : 𝒟 ⊆ chunks (k+1) I)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * poly 𝒟 (scale a (data x))) - N₀ * poly 𝒟 (scale a f)| ≤ ε := by
  rw [poly_scale]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => abs_nonneg _)).trans he))
  intro S _
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)

theorem level_bound (hf : ∀ p ∈ I, 0 ≤ f p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 0 ≤ N₀) (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    ∑ x ∈ R₀, w x * level k I (scale a (data x)) ≤
      N₀ * exp (exp 1 * ∑ i ∈ I, f i - k) + ε := by
  have hc : I.powersetCard k ⊆ chunks (k+1) I := by
    intro S hs
    exact mem_chunks.mpr ((mem_powersetCard.mp hs).imp_right fun h => by omega)
  have hb := (le_abs_self _).trans (poly_error (by rwa [abs_of_nonneg ha]) hc he)
  have hl : level k I (scale a f) ≤ exp (exp 1 * ∑ i ∈ I, f i - k) := by
    have hh := level_scaled (k := k) hf ha ha'
    rw [mul_one] at hh
    exact hh
  have ht := mul_le_mul_of_nonneg_left hl hn
  unfold level at ht ⊢
  linarith only [ht,hb]


end Bonferroni

end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

namespace Bonferroni
variable {Ω : Type} [DecidableEq α] {I J : Finset α} {R₀ : Finset Ω} {f g : α → ℝ} {i₀ : α}

variable {w : Ω → ℝ} {data : Ω → α → ℝ} {N₀ : ℝ}
    {𝒟 : Finset (Finset α)}

theorem scale_range (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∀ p ∈ I, scale a f p ∈ Set.Icc 0 1 := by
  intro p hp
  have h := hf _ hp
  exact ⟨mul_nonneg ha h.1,mul_le_one₀ ha' h.1 h.2⟩

theorem approx_error (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * approx k I (scale a (data x))) - N₀ * approx k I (scale a f)| ≤ ε := by
  have hc : chunks k I ⊆ chunks (k+1) I := fun _ hs =>
    mem_chunks.mpr ((mem_chunks.mp hs).imp_right fun h => by omega)
  have hs (g : α → ℝ) : -scale a g = scale (-a) g := by funext p; simp [scale]
  simp only [approx,hs]
  exact poly_error (by rwa [abs_neg,abs_of_nonneg ha]) hc he

theorem transfer (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 0 ≤ N₀) (hw : ∀ x ∈ R₀, 0 ≤ w x)
    (hd : ∀ x ∈ R₀, ∀ p ∈ I, data x p ∈ Set.Icc 0 1)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * avoid I (scale a (data x))) - N₀ * avoid I (scale a f)| ≤
      2*ε + 2*N₀*exp (exp 1 * ∑ i ∈ I, f i - k) := by
  have h₁ : |(∑ x ∈ R₀, w x * avoid I (scale a (data x))) -
      (∑ x ∈ R₀, w x * approx k I (scale a (data x)))| ≤
      N₀*exp (exp 1 * ∑ i ∈ I, f i - k) + ε := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum ?_)
      (level_bound (fun _ h => (hf _ h).1) ha ha' hn he))
    intro x hx
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw _ hx)]
    exact mul_le_mul_of_nonneg_left (bound (scale_range (hd _ hx) ha ha') k) (hw _ hx)
  have h₂ := approx_error ha ha' he
  have h₃ : |N₀ * approx k I (scale a f) - N₀ * avoid I (scale a f)| ≤
      N₀ * exp (exp 1 * ∑ i ∈ I, f i - k) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hn,abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ hn
    have hh := level_scaled (k := k) (fun _ h => (hf _ h).1) ha ha'
    rw [mul_one] at hh
    exact (bound (scale_range hf ha ha') k).trans hh
  refine (abs_sub_le _ (∑ x ∈ R₀, w x * approx k I (scale a (data x))) _).trans ?_
  refine le_trans (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))) ?_
  exact le_of_eq (by ring)

theorem exponential_model (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 0 ≤ N₀) (hw : ∀ x ∈ R₀, 0 ≤ w x)
    (hd : ∀ x ∈ R₀, ∀ p ∈ I, data x p ∈ Set.Icc 0 1)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * avoid I (scale a (data x))) - N₀ * exp (-(a * ∑ i ∈ I, f i))| ≤
      2*ε + N₀*(2*exp (exp 1 * ∑ i ∈ I, f i - k) + ∑ p ∈ I, (f p)^2) := by
  have hh := transfer hf ha ha' hn hw hd he
  have ht : |avoid I (scale a f) - exp (-(a * ∑ i ∈ I, f i))| ≤ ∑ p ∈ I, (f p)^2 := by
    rw [Finset.mul_sum]
    refine (exp_product_error (scale_range hf ha ha')).trans (sum_le_sum ?_)
    intro i hi
    exact pow_le_pow_left₀ ((scale_range hf ha ha' _ hi).1)
      (mul_le_of_le_one_left (hf _ hi).1 ha') 2
  refine (abs_sub_le _ (N₀ * avoid I (scale a f)) _).trans ?_
  rw [← mul_sub N₀,abs_mul,abs_of_nonneg hn]
  exact (add_le_add hh (mul_le_mul_of_nonneg_left ht hn)).trans_eq (by ring)


end Bonferroni

end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def chance (p : Place L₀) := (primeSize p)⁻¹

def volume (I : Finset (Place L₀)) := ∑ p ∈ I, chance p

theorem chance_pos (p : Place L₀) : 0 < chance p := inv_pos.mpr (primeSize_pos _)

theorem chance_range (p : Place L₀) : chance p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(chance_pos _).le,inv_le_one_of_one_le₀ (one_lt_primeSize _).le⟩

theorem volume_nonneg (I : Finset (Place L₀)) : 0 ≤ volume I :=
  sum_nonneg fun _ _ => (chance_pos _).le

theorem volume_mono (h : I ⊆ J) : volume I ≤ volume J :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (chance_pos _).le)

def outcome (F : StableField) (s : Segment) (p : Place F.K) : ℝ :=
  if agrees F s p then 1 else 0

theorem outcome_range (F : StableField) (s : Segment) (p : Place F.K) :
    outcome F s p ∈ Set.Icc (0:ℝ) 1 := by unfold outcome; split <;> simp

theorem realization (F : StableField) (s : Segment) (T : Finset (Place F.K)) :
    ∏ p ∈ T, outcome F s p = if ∀ p ∈ T, agrees F s p then 1 else 0 := by
  unfold outcome; exact prod_boole

theorem thinning (F : StableField) (s : Segment) (T : Finset (Place F.K)) (a : ℝ) :
    Bonferroni.avoid T (Bonferroni.scale (1-a) (outcome F s)) = a^(markedAt F T s).card := by
  rw [avoid,markedAt,← prod_const,prod_filter]
  refine prod_congr rfl (fun _ _ => ?_)
  simp only [Bonferroni.scale,outcome]
  split <;> ring

def weight (F : StableField) (𝒜 : Finset (Finset (Place F.K))) (s : Segment) :=
  poly 𝒜 (outcome F s)

def mainTerm (𝒜 : Finset (Finset (Place L₀))) := poly 𝒜 chance

theorem weight_nonneg (F : StableField) (𝒜 : Finset (Finset (Place F.K))) (s : Segment) :
    0 ≤ weight F 𝒜 s :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (outcome_range ..).1

theorem main_nonneg (𝒜 : Finset (Finset (Place L₀))) : 0 ≤ mainTerm 𝒜 :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (chance_pos _).le

theorem count_hits (sh : Scene P F b X) (hu : U ⊆ P) (hv : V ⊆ P)
    (T : Finset (Place F.K)) :
    ∑ s ∈ U ×ˢ V, ∏ p ∈ T, outcome F s p =
      ((Signal.hits (label F 1 T) U V).card:ℝ) := by
  rw [Signal.hits,← sum_boole]
  refine sum_congr rfl fun s hs => ?_
  have ht : s ∈ P ×ˢ P := product_subset_product hu hv hs
  rw [realization]
  simp only [joint_agrees sh ht]


theorem cost_eq (sh : Scene P F b X) (hu : U ⊆ P) (hv : V ⊆ P) (T : Finset (Place F.K)) :
    cost F T U V = |(∑ s ∈ U ×ˢ V, ∏ p ∈ T, outcome F s p) -
      (U.card:ℝ)*V.card * ∏ p ∈ T, chance p| := by
  rw [cost,packet_discrepancy,count_hits sh hu hv]
  rfl


end Initial

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def extras (𝒜 𝓑 : Finset (Finset (Place L₀))) :=
  (𝒜 ×ˢ 𝓑).image (fun e => e.1 ∪ e.2)

theorem extras_iff :
    T₀ ∈ extras 𝒜 𝓑 ↔ ∃ A ∈ 𝒜, ∃ B ∈ 𝓑, A ∪ B = T₀ := by simp [extras]; grind

theorem extra_inj (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝓑, Disjoint A B) :
    Set.InjOn (fun e : Finset (Place F.K) × Finset (Place F.K) => e.1 ∪ e.2) ↑(𝒜 ×ˢ 𝓑) := by
  intro x hx y hy he
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have h₁ := disjoint_left.mp (h _ hx₁ _ hy₂)
  have h₂ := disjoint_left.mp (h _ hy₁ _ hx₂)
  change x.1 ∪ x.2 = y.1 ∪ y.2 at he
  have hk (p) := Finset.ext_iff.mp he p
  simp only [mem_union] at hk
  apply Prod.ext <;> ext p <;> specialize hk p <;> grind

theorem moment_error (sh : Scene P F b X) (hu : U ⊆ P) (hv : V ⊆ P)
    (h : ∀ A ∈ 𝒜, Disjoint A T₀) :
    |(∑ s ∈ U ×ˢ V, weight F 𝒜 s * ∏ p ∈ T₀, outcome F s p) -
      ((U.card:ℝ)*V.card * mainTerm 𝒜) * ∏ p ∈ T₀, chance p| ≤
      ∑ A ∈ 𝒜, cost F (A ∪ T₀) U V := by
  simp only [weight,mainTerm,poly,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_of_eq (sum_congr rfl fun A ha => ?_))
  rw [cost_eq sh hu hv,prod_union (h A ha),mul_assoc]
  simp only [prod_union (h A ha)]

theorem total_error (sh : Scene P F b X) (hu : U ⊆ P) (hv : V ⊆ P)
    (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝓑, Disjoint A B) :
    totalError (weight F 𝒜) (outcome F) ((U.card:ℝ)*V.card * mainTerm 𝒜) chance 𝓑 (U ×ˢ V) ≤
      ∑ S ∈ extras 𝒜 𝓑, cost F S U V := by
  rw [extras,sum_image (extra_inj h),sum_product,sum_comm]
  exact sum_le_sum fun B hb => moment_error sh hu hv (fun _ ha => h _ ha B hb)


end Initial

end Signal
end Erdos89.Rotation

end

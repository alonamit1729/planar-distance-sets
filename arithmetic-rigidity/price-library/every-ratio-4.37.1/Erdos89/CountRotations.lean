module

public import Erdos89.ExceptionalDivisors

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

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

theorem nonreal_deg (F : StableField) : (1:ℝ) ≤ F.degree := by exact_mod_cast F.degree_pos

theorem drift_le {t : ℝ} (hz : v₀ ≠ 0) (h : ∀ σ, drift σ v₀ ≤ t) : 0 ≤ t := by
  have hh := sum_le_sum (s := univ) (fun σ _ => h σ)
  rw [drift_sum hz,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,← StableField.degree] at hh
  exact nonneg_of_mul_nonneg_right hh (by linarith [nonreal_deg F])

theorem drift_lower (hz : v₀ ≠ 0) (h : ∀ σ, drift σ v₀ ≤ T) (σ : F.K →+* ℂ) :
    -(F.degree*T) ≤ drift σ v₀ := by
  have ht := drift_le hz h
  have he := sum_le_sum (s := univ.erase σ) (fun τ _ => h τ)
  rw [sum_const,nsmul_eq_mul] at he
  have hc : ((univ.erase σ).card:ℝ) ≤ F.degree := by
    exact_mod_cast (card_le_card (erase_subset σ univ)).trans_eq
      (by rw [card_univ,Embeddings.card]; rfl)
  have hs := sum_erase_add univ (fun τ => drift τ v₀) (mem_univ σ)
  rw [drift_sum hz] at hs
  linarith only [hs,he,mul_le_mul_of_nonneg_right hc ht]

theorem eval_ne (hv : v₀ ≠ 0) : F.evalC v₀ ≠ 0 :=
  fun h => hv (F.evalC_injective (h.trans (map_zero _).symm))

theorem Spins.inj (hv : v₀ ≠ 0) (h : Spins v₀ u) (h' : Spins v₀ v) : u = v :=
  mul_right_cancel₀ (eval_ne (flip_ne hv)) (h.symm.trans h')

theorem Spins.raw (h : Spins v₀ u) (hu : u ∈ F.K) :
    (v₀:F.K) = pick F u * (F.flip v₀:F.K) := by
  apply F.K.subtype.injective
  change F.evalC v₀ = _
  rw [map_mul]
  exact h.trans (by rw [show F.K.subtype (pick F u) = u from pick_spec hu]; rfl)

theorem Spins.log_mag (h : Spins v₀ u) (hv : v₀ ≠ 0) (hu : u ∈ F.K) (σ : F.K →+* ℂ) :
    ell σ v₀ = logs F u σ + ell σ (F.flip v₀) := by
  have hn : u ≠ 0 := by
    intro he
    exact eval_ne hv (h.trans (by rw [he,zero_mul]))
  change log ‖σ (v₀:F.K)‖ = _
  rw [h.raw hu,map_mul,norm_mul,log_mul
    (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hn))) (show ‖σ (F.flip v₀:F.K)‖ ≠ 0 from (ell_pos σ (flip_ne hv)).ne')]
  rfl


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

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

def Partial (B₀ : Ideal (𝓞 F.K)) (X b : ℝ) (u : ℂ) : Prop :=
  u ∈ F.K ∧ ∃ (z : 𝓞 F.K) (C₀ : Ideal (𝓞 F.K)),
    z ≠ 0 ∧ Spins z u ∧ principal z = overlap z * (B₀*C₀) ∧ X-b ≤ logN C₀ ∧ logN C₀ ≤ X

def ambient (B₀ : Ideal (𝓞 F.K)) (A₀ : Ideal (Lower F)) (J : Ideal (𝓞 F.K)) :=
  B₀ * above A₀ * pad J

structure Reduced (I : Ideal (𝓞 F.K)) (X b : ℝ) (u : ℂ) (w : 𝓞 F.K) : Prop where
  nz : w ≠ 0
  spin : Spins w u
  field : u ∈ F.K
  mem : w ∈ I
  ne : I ≠ 0
  upper : logN (principal w) ≤ logN I + X
  lower : logN I + X - b ≤ logN (principal w)
  bound : ∀ σ, drift σ w ≤ loss F

theorem Partial.reduce (hp : Partial B₀ X b u) (h : Nonreal F) :
    ∃ (J : Ideal (𝓞 F.K)) (A₀ : Ideal (Lower F)) (w : 𝓞 F.K),
      J ∣ exceptional F ∧ (A₀ ≠ 0 ∧ logN A₀ ≤ loss F / 2) ∧
        Reduced (ambient B₀ A₀ J) X b u w := by
  obtain ⟨hu,z,C,hz,hs,he,hlo,hhi⟩ := hp
  obtain ⟨J,hJ,A,w,hw⟩ : ∃ J, J ∣ exceptional F ∧ ∃ A : Ideal (Lower F), ∃ w : 𝓞 F.K,
      A ≠ 0 ∧ w ≠ 0 ∧ Spins w u ∧ principal w = B₀*C * above A * pad J ∧
      ∀ σ, drift σ w + 2*logN A ≤ loss F := by
    obtain ⟨J,A,w,hJ,hw⟩ := down h hz hs he
    exact ⟨J,hJ,A,w,hw⟩
  obtain ⟨ha,hw,ht,hwI,hb⟩ := hw
  have hl := drift_le (t := loss F - 2*logN A) hw (fun σ => le_sub_iff_add_le.mpr (hb σ))
  have heq : principal w = ambient B₀ A J*C := by rw [hwI,ambient]; ac_rfl
  have hh : ambient B₀ A J*C ≠ 0 := heq ▸ principal_ne.mpr hw
  have hi := left_ne_zero_of_mul hh
  have hn : logN (principal w) = logN (ambient B₀ A J) + logN C := by
    rw [heq,logN_mul hi (right_ne_zero_of_mul hh)]
  exact ⟨J,A,w,hJ,⟨ha,by linarith⟩,hw,ht,hu,Ideal.dvd_span_singleton.mp ⟨C,heq⟩,hi,
    by linarith,by linarith,fun σ => by linarith [hb σ,logN_nonneg ha]⟩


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

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

def kinds (v : 𝓞 F.K) (σ : F.K →+* ℂ) := ⌊drift σ v⌋

theorem Reduced.near (h : Reduced B₀ X b u v₀) (h' : Reduced B₀ X b v w₀)
    (hk : kinds v₀ = kinds w₀) (hl : logs F u σ ≤ logs F v σ + b) (hb : 0 ≤ b) :
    ell σ v₀ ≤ ell σ w₀ + (1+2*b) := by
  have hf : ⌊drift σ v₀⌋ = ⌊drift σ w₀⌋ := congrFun hk σ
  have he := Int.lt_floor_add_one (drift σ v₀)
  rw [hf] at he
  have hd : drift σ v₀ ≤ drift σ w₀ + 1 := by linarith [Int.floor_le (drift σ w₀)]
  unfold drift at hd
  have hn := nonreal_deg F
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (F.degree:ℝ))
  linarith only [hd,hb, h.upper, h'.lower, hn,mul_le_mul_of_nonneg_right hn hb,
    congrArg (· * (F.degree:ℝ)) (h.spin.log_mag h.nz h.field σ),
    congrArg (· * (F.degree:ℝ)) (h'.spin.log_mag h'.nz h'.field σ),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) F.degree)]

def expense (F : StableField) (b : ℝ) := F.degree^2 + (3+2*b)*F.degree

theorem slice {w : ℂ → 𝓞 F.K} (hb : 0 ≤ b) (hx : F.degree*delta F.K/2 ≤ X)
    (h : ∀ u ∈ U, Reduced B₀ X b u (w u))
    (hk : ∀ u ∈ U, ∀ v ∈ U, kinds (w u) = kinds (w v))
    (hl : ∀ u ∈ U, ∀ v ∈ U, ∀ σ, logs F u σ ≤ logs F v σ + b) :
    (U.card:ℝ) ≤ exp (X + expense F b - delta F.K/2) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simp; positivity
  have hi : Set.InjOn w U := by
    intro x hx y hy he
    exact (h x hx).spin.inj (h x hx).nz (he.symm ▸ (h y hy).spin)
  let f (σ : F.K →+* ℂ) := ell σ (w v)+(1+2*b)
  have hs : Packing.Contained B₀ (U.image w) f := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact ⟨(h u hu).mem,fun σ => (log_le_iff_le_exp (ell_pos σ (h u hu).nz)).mp
      ((h u hu).near (h v hv) (hk _ hu _ hv) (hl _ hu _ hv σ) hb)⟩
  have he : ∑ σ, f σ ≤ logN B₀ + (X + F.degree*(1+2*b)) := by
    unfold f
    rw [sum_add_distrib,ell_sum (h v hv).nz,sum_const,nsmul_eq_mul,
      card_univ,Embeddings.card,← StableField.degree]
    linarith [(h v hv).upper]
  have ho := Packing.box_bound (h v hv).ne hs he (by
    change (F.degree:ℝ)*delta F.K/2 ≤ _
    exact hx.trans (le_add_of_nonneg_right (by positivity)))
  rw [card_image_of_injOn hi] at ho
  exact ho.trans_eq (by unfold deg expense StableField.degree; congr 1; ring)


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

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

def tagCost (F : StableField) := F.degree * (4 + 2*F.degree + log (delta F.K+1))

theorem tag_base (h : Nonreal F) :
    (2:ℝ)*⌈F.degree*loss F + 1⌉₊+1 ≤ exp (4 + 2*F.degree + log (delta F.K+1)) := by
  obtain ⟨hl,hu⟩ := loss_bounds h
  have hd := nonreal_deg F
  have hh : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ F.degree*loss F + 1)
  have he : (16:ℝ) ≤ exp 4 := by
    have hf := pow_le_pow_left₀ (by norm_num)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 4
    rw [← exp_nat_mul] at hf
    norm_num at hf
    exact hf
  have hf : (F.degree:ℝ) ≤ exp F.degree := by linarith [add_one_le_exp (F.degree:ℝ)]
  rw [exp_add,exp_log (by positivity),exp_add,two_mul (F.degree:ℝ),exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul he (mul_self_le_mul_self (by positivity) hf) (by positivity) (exp_pos _).le)
    (by positivity))
  have h1 : (1:ℝ) ≤ F.degree*F.degree := one_le_mul_of_one_le_of_one_le hd hd
  linarith only [ht,h1,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) F.degree),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (F.degree:ℝ)*delta F.K by positivity),
    mul_nonneg (show 0 ≤ (F.degree:ℝ) by positivity) hh]

theorem tags {w : ℂ → 𝓞 F.K} (h : Nonreal F) (hw : ∀ u ∈ U,
    w u ≠ 0 ∧ ∀ σ, drift σ (w u) ≤ loss F) :
    ((U.image (fun u => kinds (w u))).card:ℝ) ≤ exp (tagCost F) := by
  let N := ⌈F.degree*loss F + 1⌉₊
  let I := Fintype.piFinset (fun _ : F.K →+* ℂ => interval N)
  have hi : U.image (fun u => kinds (w u)) ⊆ I := by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    apply Fintype.mem_piFinset.mpr
    intro σ
    obtain ⟨hne,hd⟩ := hw u hu
    apply interval_of_abs
    rw [kinds,abs_le]
    exact ⟨by linarith [drift_lower hne hd σ,Int.lt_floor_add_one (drift σ (w u))],
      by linarith [Int.floor_le (drift σ (w u)),hd σ,
        mul_le_mul_of_nonneg_right (nonreal_deg F) (loss_bounds h).1]⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  unfold I
  rw [Fintype.card_piFinset,prod_const,card_univ,Embeddings.card,
    ← StableField.degree, interval_count,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,tagCost,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (tag_base h) _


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

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

theorem exc_le (h : Nonreal F) : logN (exceptional F) ≤ delta F.K := by
  have he : delta F.K = logN (exceptional F) + 2*delta (base F) := by
    apply exp_injective
    rw [exp_delta,exp_add,exp_logN (exceptional_ne F),two_mul,exp_add,exp_delta,← sq]
    simpa [exceptional] using congrArg (Nat.cast (R := ℝ)) (disc h)
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (PrimeMass.discr_log_nonneg _))

def charge (F : StableField) (b : ℝ) :=
  overhead F.K + bonus (base F) (loss F/2) + tagCost F + expense F b + F.degree

theorem rotation_card (h : Nonreal F) (hb : 0 ≤ b) (hx : F.degree*delta F.K/2 ≤ X)
    (hp : ∀ u ∈ U, Partial B₀ X b u)
    (hl : ∀ u ∈ U, ∀ v ∈ U, ∀ σ, logs F u σ ≤ logs F v σ + b) :
    (U.card:ℝ) ≤ exp (X - delta F.K/5 + charge F b) := by
  choose! J A w hw using fun u hu => (hp u hu).reduce h
  have ht := tags (w := w) (U := U) h
    (fun u hu => ⟨(hw u hu).2.2.nz,(hw u hu).2.2.bound⟩)
  have hj : ((U.image J).card:ℝ) ≤ exp (delta F.K/32 + overhead F.K) := by
    refine le_trans (divisor_bound (exceptional_ne F) ?_) (exp_le_exp.mpr ?_)
    · intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact (hw u hu).1
    linarith [exc_le h]
  have ha : ((U.image A).card:ℝ) ≤ exp (loss F/2 + bonus (base F) (loss F/2)) := by
    refine ideal_count (div_nonneg (loss_bounds h).1 (by norm_num)) ?_
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact (hw u hu).2.1
  refine le_trans ?_ (show exp (delta F.K/32 + overhead F.K) *
    (exp (loss F/2 + bonus (base F) (loss F/2)) *
      (exp (tagCost F) * exp (X + expense F b - delta F.K/2))) ≤ _ from ?_)
  · refine Spatial.count_by (f := J) (fun u hu => mem_image_of_mem J hu) hj (by positivity) ?_
    intro T hT he
    refine Spatial.count_by (f := A) (fun u hu => mem_image_of_mem A (hT hu)) ha (by positivity) ?_
    intro S hS hj
    refine Spatial.count_by (f := fun u => kinds (w u))
      (fun u hu => mem_image_of_mem (fun u => kinds (w u)) (hT (hS hu))) ht (exp_pos _).le ?_
    intro V hV hk
    rcases V.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp; positivity
    refine slice (w := w) (B₀ := ambient B₀ (A v) (J v)) hb hx ?_ hk
      (fun x hx y hy => hl _ (hT (hS (hV hx))) _ (hT (hS (hV hy))))
    intro x hx
    rw [he _ (hS (hV hv)) _ (hS (hV hx)),hj _ (hV hv) _ (hV hx)]
    exact (hw _ (hT (hS (hV hx)))).2.2
  simp only [← exp_add,exp_le_exp,charge]
  linarith only [(loss_bounds h).2,show 0 ≤ delta F.K from PrimeMass.discr_log_nonneg _,
    show 0 ≤ deg F.K from (deg_pos _).le]


end Descent
end Erdos89.Rotation

end

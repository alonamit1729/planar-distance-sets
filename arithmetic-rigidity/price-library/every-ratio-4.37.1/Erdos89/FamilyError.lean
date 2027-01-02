module

public import Erdos89.RotationMass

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

structure Phase (A : AddSubgroup ℂ) (φ : ℂ → ℂ) : Prop where
  unit : ∀ z, ‖φ z‖ = 1
  add : ∀ x ∈ A, ∀ y ∈ A, φ (x+y) = φ x*φ y

theorem two_term {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*(s*u)*(t*v) ≤ s*u^2*t+t*v^2*s := by
  linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u-v))]

theorem schur_sum {K : ι₀ → ι₀ → ℝ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hn : ∀ i ∈ Q₀, ∀ j ∈ Q₀, 0 ≤ K i j)
    (hs : ∀ i ∈ Q₀, ∀ j ∈ Q₀, K i j = K j i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * K i j ≤ C)
    (v : ι₀ → ℝ) :
    ∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j ≤
      C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
  let g i j := W₀ i*(v i)^2 * (W₀ j*K i j)
  have h₀ : ∑ i ∈ Q₀, ∑ j ∈ Q₀, g i j ≤ C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    unfold g
    rw [← Finset.mul_sum,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hr _ hi) (mul_nonneg (hw _ hi) (sq_nonneg _))
  have h₁ : 2 * (∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j) ≤
      ∑ i ∈ Q₀, ∑ j ∈ Q₀, (g i j + g j i) := by
    simp only [Finset.mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold g
    rw [hs j hj i hi]
    linarith only [mul_le_mul_of_nonneg_right
      (two_term (u := v i) (v := v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
  simp only [sum_add_distrib] at h₁
  have he := sum_comm (s := Q₀) (t := Q₀) (f := g)
  linarith only [h₀,h₁,he]

def corr {α : Type} (G : Finset α) (f g : α → ℂ) :=
  ∑ x ∈ G, f x * conj (g x)

theorem corr_swap {f g : α → ℂ} (G : Finset α) :
    ‖corr G f g‖ = ‖corr G g f‖ := by
  rw [← Complex.norm_conj (corr G f g)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

def Energy (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) :=
  ∑ i ∈ Q, W i * ‖a i‖^2

def blend (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) (f : ι₀ → α → ℂ) (x : α) :=
  ∑ i ∈ Q, W i * a i * f i x

theorem schur {T : Finset α} {f : ι₀ → α → ℂ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * ‖corr T (f i) (f j)‖ ≤ C) (a : ι₀ → ℂ) :
    ∑ x ∈ T, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a := by
  have he := Beat.gram_sum Q₀ T (fun x i => f i x) (fun i => (W₀ i:ℂ)*a i)
  unfold blend
  rw [← abs_of_nonneg (by positivity : 0 ≤ ∑ x ∈ T, ‖∑ i ∈ Q₀, (W₀ i:ℂ)*a i*f i x‖^2),
    ← Real.norm_eq_abs,← Complex.norm_real,he]
  refine (norm_sum_le ..).trans (le_trans ?_ (schur_sum (K := fun i j => ‖corr T (f i) (f j)‖)
    hw (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ _ => corr_swap _) hr (fun i => ‖a i‖)))
  refine sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real, Real.norm_of_nonneg (hw i hi),
    Real.norm_of_nonneg (hw j hj)]
  exact le_rfl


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

theorem Phase.zero (h : Phase A₀ Ξ) : Ξ 0 = 1 := by
  have ht := h.add _ A₀.zero_mem _ A₀.zero_mem
  rw [zero_add] at ht
  exact (mul_left_cancel₀ (show Ξ 0 ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
    (ht.symm.trans (mul_one _).symm))

theorem Phase.neg (h : Phase A₀ Ξ) (hx : x ∈ A₀) : Ξ (-x) = conj (Ξ x) := by
  apply mul_left_cancel₀ (show Ξ x ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  rw [← h.add _ hx _ (A₀.neg_mem hx),add_neg_cancel,h.zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h.unit]
  simp

theorem Phase.sub (h : Phase A₀ Ξ) (hx : x ∈ A₀) (hy : y ∈ A₀) :
    Ξ (x-y) = Ξ x * conj (Ξ y) := by
  rw [sub_eq_add_neg,h.add _ hx _ (A₀.neg_mem hy),h.neg hy]

theorem Phase.pairs (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) :
    Phase A₀ (fun z => Ξ z * conj (Ψ z)) :=
  ⟨fun z => by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
    fun x hx y hy => by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩

def walk (t : Fin m → B) := ∑ i, (t i).val

theorem walk_mem (t : Fin m → B) : walk t ∈ m • B :=
  mem_nsmul.mpr ⟨t,List.sum_ofFn⟩

theorem walk_in (hb : ∀ z ∈ B, z ∈ A₀) (t : Fin m → B) :
    walk t ∈ A₀ := A₀.sum_mem fun i _ => hb _ (t i).property

theorem Phase.sum (h : Phase A₀ Ξ) {T : Finset α} {f : α → ℂ}
    (hf : ∀ i ∈ T, f i ∈ A₀) :
    Ξ (∑ i ∈ T, f i) = ∏ i ∈ T, Ξ (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]

theorem walk_sum (m : ℕ) (h : Phase A₀ Ξ) (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ∑ t : Fin m → B, Ξ (y+walk t) = Ξ y * (∑ z ∈ B, Ξ z)^m := by
  have he (t : Fin m → B) : Ξ (y+walk t) = Ξ y * ∏ i, Ξ (t i).val := by
    rw [h.add _ hy _ (walk_in hb t),walk,h.sum (fun i _ => hb _ (t i).property)]
  simp_rw [he]
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun _ : Fin m => fun t : B => Ξ t.val),
    prod_const,card_univ,Fintype.card_fin,sum_coe_sort]

theorem walk_corr (m : ℕ) (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ‖corr (univ : Finset (Fin m → B)) (fun t => Ξ (y+walk t)) (fun t => Ψ (y+walk t))‖ =
      ‖corr B Ξ Ψ‖^m := by
  have he := walk_sum m (h.pairs h') hb hy
  simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]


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

def Synthesis (P : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ)
    (f : ι₀ → ℂ → ℂ) (C : ℝ) :=
  ∀ a, ∑ x ∈ P, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a

def Tested (B : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ) (f : ι₀ → ℂ → ℂ)
    (m : ℕ) (C : ℝ) :=
  ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * (‖corr B (f i) (f j)‖ / B.card)^m ≤ C

theorem in_sumset (hb : ∀ z ∈ B, z ∈ A₀) (hx : x ∈ m • B) : x ∈ A₀ := by
  obtain ⟨t,ht⟩ := mem_nsmul.mp hx
  rw [List.sum_ofFn] at ht
  exact ht ▸ A₀.sum_mem fun i _ => hb _ (t i).property

theorem gain_shift (t : Fin m → B) (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) (P : Finset ℂ) :
    ∑ x ∈ P, f x ≤ ∑ y ∈ P - m • B, f (y+walk t) := by
  let g (x : ℂ) := x - walk t
  have h : P.image g ⊆ P - m • B := by
    exact image_subset_iff.mpr (fun x hx => sub_mem_sub hx (walk_mem t))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hf _))
  rw [sum_image (show Set.InjOn g ↑P from fun _ _ _ _ h => sub_left_inj.mp h)]
  simp [g]

theorem Tested.lift (h : Tested B Q₀ W₀ f₀ m C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (he : ∀ i ∈ Q₀, Phase A₀ (f₀ i))
    (hn : B.Nonempty) (hb : ∀ z ∈ B, z ∈ A₀) (hp : ∀ z ∈ P, z ∈ A₀) :
    Synthesis P Q₀ W₀ f₀ ((P - m • B).card * C) := by
  have ht : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hn
  intro a
  let T := (univ : Finset (Fin m → B))
  let D := P - m • B
  let g x := ‖blend Q₀ W₀ a f₀ x‖^2
  have hg : ∀ x, 0 ≤ g x := fun _ => sq_nonneg _
  have hc (y) (hy : y ∈ D) :
      ∑ t ∈ T, g (y+walk t) ≤ (C * (B.card:ℝ)^m) * Energy Q₀ W₀ a := by
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_sub.mp hy
    have hs := A₀.sub_mem (hp _ hx) (in_sumset hb hz)
    refine schur (f := fun i t => f₀ i (x-z+walk t)) hw ?_ a
    intro i hi
    have hmul := mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg ht.le m)
    rw [Finset.sum_mul] at hmul
    refine le_trans ?_ hmul
    refine sum_le_sum fun j hj => ?_
    rw [walk_corr m (he _ hi) (he _ hj) hb hs,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
  apply le_of_mul_le_mul_left _ (pow_pos ht m)
  change (B.card:ℝ)^m * (∑ x ∈ P, g x) ≤ _
  calc
    _ = ∑ _ ∈ T, ∑ x ∈ P, g x := by
      simp [T,nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, ∑ y ∈ D, g (y+walk t) := sum_le_sum fun t _ => gain_shift t g hg P
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
      rw [nsmul_eq_mul]; unfold D; ring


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

theorem Energy.nonneg (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (a : ι₀ → ℂ) :
    0 ≤ Energy Q₀ W₀ a :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

theorem pairing {d : ℂ → ℂ}
    (a : ι₀ → ℂ) (ha : ∀ i, a i = conj (∑ x ∈ V, d x * f₀ i x)) :
    ∑ x ∈ V, d x * blend Q₀ W₀ a f₀ x = (Energy Q₀ W₀ a : ℂ) := by
  simp only [blend,Finset.mul_sum,Energy, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (d _) ((W₀ i:ℂ) * a i)]
  rw [← Finset.mul_sum,ha,mul_assoc, mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]

theorem Synthesis.dual (h : Synthesis P Q₀ W₀ f₀ C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (hc : 0 ≤ C) (hv : V ⊆ P) (d : ℂ → ℂ) :
    ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 ≤ C * ∑ x ∈ V, ‖d x‖^2 := by
  let a i := conj (∑ x ∈ V, d x * f₀ i x)
  have hp := pairing (V := V) (W₀ := W₀) (Q₀ := Q₀) (f₀ := f₀) (d := d) a (fun i => rfl)
  have he : Energy Q₀ W₀ a = ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 := by
    simp only [Energy,a,Complex.norm_conj]
  have hn := Energy.nonneg hw a
  have hl : Energy Q₀ W₀ a ≤ ∑ x ∈ V, ‖d x‖ * ‖blend Q₀ W₀ a f₀ x‖ := by
    rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← hp]
    simpa only [norm_mul] using norm_sum_le V (fun x => d x * blend Q₀ W₀ a f₀ x)
  rw [← he]
  by_cases hz : Energy Q₀ W₀ a = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
  rw [← sq]
  refine (pow_le_pow_left₀ hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hv (fun x _ _ => sq_nonneg _)).trans (h a))
    (sum_nonneg fun x _ => sq_nonneg _)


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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

def hits {α : Type} (r : ℂ → α) (V U : Finset ℂ) :=
  (V ×ˢ U).filter fun z => r z.1 = r z.2

def q (Γ : Type) [Fintype Γ] : ℝ := Fintype.card Γ

theorem qp (Γ : Type) [AddCommGroup Γ] [Fintype Γ] : 0 < q Γ :=
  Nat.cast_pos.mpr Fintype.card_pos

def active (Γ : Type) [AddCommGroup Γ] [Fintype Γ] :=
  (univ : Finset (AddChar Γ ℂ)).erase 1

theorem full_orth (x y : Γ) :
    ∑ ψ : AddChar Γ ℂ, ψ x * conj (ψ y) = if x = y then (q Γ:ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [q]

def coef (r : ℂ → Γ) (V : Finset ℂ) (ψ : AddChar Γ ℂ) := ∑ x ∈ V, ψ (r x)

theorem hits_sum (r : ℂ → Γ) (V U : Finset ℂ) :
    ∑ ψ, coef r V ψ * conj (coef r U ψ) = ((hits r V U).card:ℂ) * q Γ := by
  simp only [coef,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  rw [hits,← sum_boole,Finset.sum_mul,sum_product]
  rw [sum_comm (s := V) (t := U)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp_rw [full_orth]
  simp

theorem hits_err (r : ℂ → Γ) (V U : Finset ℂ) :
    |((hits r V U).card:ℝ) - V.card * U.card / q Γ| ≤
      ∑ ψ ∈ active Γ, (q Γ)⁻¹ * ((‖coef r V ψ‖^2 + ‖coef r U ψ‖^2)/2) := by
  have he := hits_sum r V U
  rw [← sum_erase_add _ _ (mem_univ 1)] at he
  have h₁ (V) : coef r V 1 = (V.card:ℂ) := by simp [coef]
  rw [h₁,h₁,map_natCast] at he
  have hp := qp Γ
  rw [← Finset.mul_sum,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  rw [← mul_div_cancel_right₀ ((hits r V U).card:ℂ) (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← sub_div,← eq_sub_of_add_eq he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le ..).trans (sum_le_sum fun ψ hψ => ?_)
  rw [norm_mul,Complex.norm_conj]
  linarith only [sq_nonneg (‖coef r V ψ‖ - ‖coef r U ψ‖)]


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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

def tone (r : ℂ → Γ) (ψ : AddChar Γ ℂ) (x : ℂ) := ψ (r x)

def Admits (A : AddSubgroup ℂ) (r : ℂ → Γ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, r (x+y) = r x + r y

theorem Admits.phase (ha : Admits A₀ r₀) (ψ : AddChar Γ ℂ) : Phase A₀ (tone r₀ ψ) :=
  ⟨fun _ => ψ.norm_apply _,fun x hx y hy => by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩

theorem full_energy (h : Phase A₀ Ξ) (r : ℂ → Γ) (B : Finset ℂ) :
    ∑ ψ, ‖corr B Ξ (tone r ψ)‖^2 ≤ ((hits r B B).card:ℝ) * q Γ := by
  have he := Beat.gram_sum B (univ : Finset (AddChar Γ ℂ)) (fun ψ x => conj (ψ (r x))) Ξ
  simp only [starRingEnd_self_apply] at he
  rw [← abs_of_nonneg (by positivity : 0 ≤ ∑ ψ, ‖corr B Ξ (tone r ψ)‖^2),← Real.norm_eq_abs,
    ← Complex.norm_real]
  unfold corr tone
  rw [he]
  refine (norm_sum_le ..).trans ?_
  rw [hits,← sum_boole,Finset.sum_mul,sum_product]
  refine sum_le_sum fun x _ => (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  simp only [show ∀ ψ : AddChar Γ ℂ, conj (ψ (r x)) * ψ (r y) = ψ (r y)*conj (ψ (r x)) from fun _ => mul_comm _ _,full_orth,norm_mul,Complex.norm_conj,h.unit,
    one_mul]
  by_cases hs : r x = r y <;> simp [hs,Ne.symm,Complex.norm_real,abs_of_pos (qp Γ)]

def overlap (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) := ‖corr B Ξ Ψ‖ / B.card

theorem overlap_le (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) (B : Finset ℂ) :
    overlap B Ξ Ψ ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,h'.unit]

theorem overlap_nonneg (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) : 0 ≤ overlap B Ξ Ψ := by
  unfold overlap; positivity

theorem overlap_energy (h : Phase A₀ Ξ) (r : ℂ → Γ) (B : Finset ℂ) :
    ∑ ψ ∈ active Γ, (q Γ)⁻¹ * overlap B Ξ (tone r ψ)^2 ≤
      ((hits r B B).card:ℝ) / (B.card:ℝ)^2 := by
  have hp := qp Γ
  simp only [overlap,div_pow,← Finset.mul_sum,← Finset.sum_div]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [inv_mul_le_iff₀ hp, mul_comm (q Γ)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)).trans
    (full_energy h r B)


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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

def Family (Δ : ι₀ → Type) [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)] (I : Finset ι₀) :=
  I.sigma fun i => active (Δ i)

def weight (z : Σ i, AddChar (Δ i) ℂ) := (q (Δ z.1))⁻¹

def sound (r : ∀ i, ℂ → Δ i) (z : Σ i, AddChar (Δ i) ℂ) := tone (r z.1) z.2

theorem weight_nonneg (z : Σ i, AddChar (Δ i) ℂ) : 0 ≤ weight z :=
  inv_nonneg.mpr (qp _).le

theorem sound_phase (ha : ∀ i ∈ I, Admits A₀ (res i)) {z} (hz : z ∈ Family Δ I) :
    Phase A₀ (sound res z) := (ha _ (mem_sigma.mp hz).1).phase _

theorem family_energy (hs : Synthesis P (Family Δ I) weight (sound res) C)
    (hc : 0 ≤ C) (hv : V ⊆ P) :
    ∑ i ∈ I, ∑ ψ ∈ active (Δ i), (q (Δ i))⁻¹ * ‖coef (res i) V ψ‖^2 ≤ C * V.card := by
  have hh := hs.dual (fun _ _ => weight_nonneg _) hc hv (fun _ => 1)
  simp only [Family,sum_sigma,weight,sound,tone,one_mul,norm_one,one_pow,sum_const,nsmul_one] at hh
  exact hh

def discrepancy (r : ℂ → Γ) (V U : Finset ℂ) : ℝ :=
  |((hits r V U).card:ℝ) - V.card * U.card / q Γ|

theorem family_err (hs : Synthesis P (Family Δ I) weight (sound res) C)
    (hc : 0 ≤ C) (hv : V ⊆ P) (hu : U ⊆ P) :
    ∑ i ∈ I, discrepancy (res i) V U ≤ C * P.card := by
  refine (sum_le_sum fun i _ => hits_err (res i) V U).trans ?_
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  have hv' := (family_energy hs hc hv).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv)) hc)
  have hu' := (family_energy hs hc hu).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) hc)
  linarith only [hv',hu']


end Signal
end Erdos89.Rotation

end

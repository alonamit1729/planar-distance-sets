module

public import Erdos89.UniformSamples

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

def moments (R : Finset Ω) (f : Ω → Place F.K → ℝ) (𝒟 : Finset (Finset (Place F.K)))
    (w : Ω → ℝ) := totalError w f (∑ x ∈ R, w x) chance 𝒟 R

theorem combine_moments (R : Finset Ω) (f : Ω → Place F.K → ℝ)
    (𝒟 : Finset (Finset (Place F.K))) (U : Finset α) (c : α → ℝ)
    (g : α → Ω → ℝ) (hc : ∀ i ∈ U, |c i| ≤ 1) :
    moments R f 𝒟 (fun x => ∑ i ∈ U, c i * g i x) ≤
      ∑ i ∈ U, moments R f 𝒟 (g i) := by
  unfold moments totalError
  rw [sum_comm (s := U)]
  refine sum_le_sum fun S _ => ?_
  have he :
      (∑ x ∈ R, (∑ i ∈ U, c i * g i x) * ∏ p ∈ S, f x p) -
        (∑ x ∈ R, ∑ i ∈ U, c i * g i x) * ∏ p ∈ S, chance p =
        ∑ i ∈ U, c i * ((∑ x ∈ R, g i x * ∏ p ∈ S, f x p) -
        (∑ x ∈ R, g i x) * ∏ p ∈ S, chance p) := by
    rw [sum_comm (s := R) (t := U)]
    simp only [sum_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
    rw [sum_comm (s := R)]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i hi => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc i hi)

theorem Flat.weigh (h : Flat R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (hc : 0 ≤ C) (ha : |a| ≤ 1) (hw : 𝒟 ⊆ S₀.powerset) (hk : ∀ S ∈ 𝒟, price S + H ≤ K)
    (hb : volume S₀ ≤ X) :
    Flat R₀ f T₀ H (C * exp X)
      (fun x => w₁ x * poly 𝒟 (Bonferroni.scale a (f x))) := by
  intro U V hu hv huv 𝒜 hs ht y hy
  let g := fun (S : Finset (Place F.K)) (x : Ω) => w₁ x * ∏ p ∈ S ∪ U, f x p
  let c := fun (S : Finset (Place F.K)) => a ^ S.card
  have hsu (S) (hs : S ∈ 𝒟) := mem_powerset.mp (hw hs)
  have he : (fun x => w₁ x * poly 𝒟 (Bonferroni.scale a (f x)) * ∏ p ∈ U, f x p) =
      fun x => ∑ S ∈ 𝒟, c S * g S x := by
    funext x
    rw [poly,mul_sum,sum_mul]
    apply sum_congr rfl
    intro S hS
    have hd' : Disjoint S U := hd.mono (hsu S hS) hu
    unfold c g Bonferroni.scale
    rw [prod_union hd',prod_mul_distrib,prod_const]
    ring
  have hh (S) (hS : S ∈ 𝒟) :
      moments R₀ f 𝒜 (g S) ≤ prob S * ((C * prob U) * exp (volume V - y)) := by
    have hh := hsu S hS
    have hd' : Disjoint S U := hd.mono hh hu
    have hp (D) (hD : D ∈ 𝒜) : price (S ∪ U) + price D ≤ K := by
      rw [show price (S ∪ U) = price S + price U from sum_union hd']
      linarith [hk _ hS,ht _ hD]
    have ho := h (S ∪ U) V (union_subset_union hh hu) (hv.trans subset_union_right)
      (disjoint_union_left.mpr ⟨hd.mono hh hv,huv⟩) 𝒜 hs hp y hy
    rw [prob_union hd'] at ho
    apply ho.trans
    exact le_of_eq (by ring)
  change moments R₀ f 𝒜 _ ≤ _
  rw [he]
  refine (combine_moments R₀ f 𝒜 𝒟 c g (fun S _ => ?_)).trans
    ((sum_le_sum hh).trans ?_)
  · unfold c; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  rw [← sum_mul]
  have hl : ∑ S ∈ 𝒟, prob S ≤ exp X :=
    (sum_le_sum_of_subset_of_nonneg hw (fun S _ _ => (prob_pos S).le)).trans
      ((prob_powerset _).trans (exp_le_exp.mpr hb))
  exact (mul_le_mul_of_nonneg_right hl (by have := prob_pos U; positivity)).trans
    (le_of_eq (by ring))

end Wide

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

theorem avoid_ge {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1) :
    0 ≤ avoid T f := prod_nonneg fun i hi => sub_nonneg.mpr (h i hi).2

theorem bonf_sign {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1)
    (k : ℕ) : 0 ≤ (-1:ℝ)^k * (avoid T f - approx k T f) := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [approx,poly,chunks,avoid,filter_singleton]
  | @insert i T hi ih =>
    cases k with
    | zero =>
      have e : chunks 0 (insert i T) = ∅ := by ext; simp [chunks]
      rw [pow_zero,one_mul,approx,e,poly,sum_empty,sub_zero]
      exact avoid_ge h
    | succ k =>
      have hn : 0 ≤ f i := (h i (mem_insert_self _ _)).1
      have hh : ∀ j ∈ T, f j ∈ Set.Icc 0 1 := fun _ hj => h _ (mem_insert_of_mem hj)
      rw [approx_insert hi,show avoid (insert i T) f = (1-f i)*avoid T f from prod_insert hi]
      have hs := add_nonneg (ih hh (k+1)) (mul_nonneg hn (ih hh k))
      rw [pow_succ] at hs ⊢
      linarith

def order (j : ℕ) := 2*j+201

def upper (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  approx (order j) T (Bonferroni.scale a f)

def tail (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  level (order j) T (Bonferroni.scale a f)

def survive (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  avoid T (Bonferroni.scale a f)

theorem upper_poly (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :
    upper j a T f = poly (chunks (order j) T) (Bonferroni.scale (-a) f) := by
  unfold upper approx Bonferroni.scale
  simp only [Pi.neg_def,neg_mul]

theorem upper_sandwich {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    0 ≤ survive a T f ∧ survive a T f ≤ upper j a T f ∧
      upper j a T f ≤ survive a T f + tail j a T f := by
  have h' := scale_range h ha ha'
  have he := bonf_sign h' (order j)
  rw [order,pow_add,pow_mul] at he
  norm_num at he
  refine ⟨avoid_ge h',?_,?_⟩
  · exact he
  · exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound h' (order j))).2

def model (a : ℝ) (S : Finset (Place L₀)) := exp (-(a*volume S))

theorem model_pos (a : ℝ) (S : Finset (Place L₀)) : 0 < model a S := exp_pos _

theorem model_one (ha : 0 ≤ a) (S : Finset (Place L₀)) : model a S ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (volume_nonneg _)))

theorem model_union (a : ℝ) (hs : Disjoint S₀ T₀) :
    model a (S₀ ∪ T₀) = model a S₀ * model a T₀ := by
  simp only [model,volume,sum_union hs,mul_add,neg_add,exp_add]

theorem survive_union {T V : Finset α} (a : ℝ) (h : Disjoint T V) (f : α → ℝ) :
    survive a (T ∪ V) f = survive a T f * survive a V f :=
  prod_union h

end Wide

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

structure Block (S₀ : Finset (Place F.K)) (Y : ℝ) : Prop where
  start : 1000 ≤ Y
  half : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y
  thin : volume S₀ ≤ 14

def slack (j : ℕ) (Y C N : ℝ) := exp (-(j:ℝ)-20)*N + exp (-3*Y/4)*C

theorem slack_small (hc : 0 ≤ C) (hn : 0 ≤ N) (hm : N ≤ C) (hy : 1000 ≤ Y) :
    slack j Y C N ≤ 2*C := by
  have h : exp (-(j:ℝ)-20) ≤ 1 := exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h' : exp (-3*Y/4) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold slack
  nlinarith

namespace Block
variable (bl : Block S₀ Y)
include bl

theorem price_le (ht : T₀ ⊆ S₀) (hk : T₀.card ≤ k) :
    price T₀ ≤ k*(2*Y) := by
  unfold price
  apply (sum_le_sum (fun p hp => (bl.half p (ht hp)).2)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by linarith [bl.start])

theorem squares : ∑ p ∈ S₀, chance p ^ 2 ≤ exp (14-Y) := by
  calc
    _ ≤ ∑ p ∈ S₀, chance p * exp (-Y) := sum_le_sum fun p hp => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (p_cost (bl.half _ hp).1) (chance_pos _).le
    _ ≤ _ := by
      rw [← sum_mul,sub_eq_add_neg,exp_add]
      exact mul_le_mul_of_nonneg_right (bl.thin.trans (by linarith [add_one_le_exp 14]))
        (exp_pos _).le

theorem pay (ha : a ≤ 1) (hn : 0 ≤ N) (hm : N ≤ C) (j : ℕ) :
    C*exp (volume S₀-Y) + N*(exp (exp 1 * volume S₀ - order j) + exp (14-Y))
      ≤ model a S₀ * slack j Y C N := by
  have h1 : a*volume S₀ ≤ 14 := (mul_le_of_le_one_left (volume_nonneg _) ha).trans bl.thin
  have hl : exp (exp 1 * volume S₀ - order j) ≤ model a S₀ * exp (-(j:ℝ)-20) := by
    rw [model,← exp_add,exp_le_exp,order]
    push_cast
    nlinarith [exp_one_lt_three,bl.thin,volume_nonneg S₀,Nat.cast_nonneg (α := ℝ) j]
  have hh : 2*exp (14-Y) ≤ model a S₀ * exp (-3*Y/4) := by
    apply (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
    rw [model,← exp_add,← exp_add,exp_le_exp]
    linarith [bl.start]
  have hr : exp (volume S₀ - Y) ≤ exp (14-Y) := exp_le_exp.mpr (by linarith [bl.thin])
  have hc := hn.trans hm
  unfold slack
  linarith [mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_right hm (exp_pos (14-Y)).le]

theorem error (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    |upper j a S₀ chance - model a S₀| ≤
      exp (exp 1 * volume S₀ - order j) + exp (14-Y) := by
  have hf := scale_range (I := S₀) (fun p _ => chance_range p) ha ha'
  have hh := exp_product_error hf
  have he : (∑ i ∈ S₀, Bonferroni.scale a chance i) = a * volume S₀ := by
    rw [volume,mul_sum]; rfl
  rw [he] at hh
  apply (abs_sub_le (upper j a S₀ chance) (survive a S₀ chance) (model a S₀)).trans
  apply add_le_add
  · rw [abs_sub_comm]
    exact (bound hf (order j)).trans (by
      unfold Bonferroni.scale
      simpa only [mul_one,volume] using level_scaled (I := S₀) (k := order j) (fun p _ => (chance_pos p).le) ha ha')
  · apply hh.trans
    refine (sum_le_sum ?_).trans bl.squares
    intro p _
    exact pow_le_pow_left₀ (by have := chance_pos p; positivity)
      (mul_le_of_le_one_left (chance_pos p).le ha') _
end Block

end Wide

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

theorem Regular.total (h : Regular R₀ f S₀ K C w₁) : 0 ≤ ∑ x ∈ R₀, w₁ x :=
  sum_nonneg h.nonneg

theorem Regular.cost_pos (h : Regular R₀ f S₀ K C w₁) : 0 ≤ C :=
  h.total.trans h.mass

def applyTop (j : ℕ) (a : ℝ) (S₀ : Finset (Place F.K)) (w : Ω → ℝ)
    (f : Ω → Place F.K → ℝ) (x : Ω) := w x * upper j a S₀ (f x)

def applyTail (j : ℕ) (a : ℝ) (S₀ : Finset (Place F.K)) (w : Ω → ℝ)
    (f : Ω → Place F.K → ℝ) (x : Ω) := w x * tail j a S₀ (f x)

theorem Block.one_step (bl : Block S₀ Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (hh : 0 ≤ H) (hk : order j * (2*Y) + H ≤ K) :
    let u := applyTop j a S₀ w₁ f
    let v := applyTail j a S₀ w₁ f
    let q := model a S₀
    let n := ∑ x ∈ R₀, w₁ x
    |∑ x ∈ R₀, u x - n * q| ≤ q * slack j Y C n ∧
    ∑ x ∈ R₀, v x ≤ q * slack j Y C n ∧
    Regular R₀ f T₀ H (C*exp 14) u ∧ Regular R₀ f T₀ H (C*exp 14) v := by
  let n := ∑ x ∈ R₀, w₁ x
  let q := model a S₀
  let u := applyTop j a S₀ w₁ f
  let v := applyTail j a S₀ w₁ f
  have hc := h.cost_pos
  have hn : 0 ≤ n := h.total
  have hm : n ≤ C := h.mass
  have hb : ∀ D ∈ chunks (order j + 1) S₀, price D + H ≤ K := by
    intro D hD
    obtain ⟨h1,h2⟩ := mem_chunks.mp hD
    linarith [bl.price_le h1 (Nat.le_of_lt_succ h2)]
  have he : totalError w₁ f n chance (chunks (order j+1) S₀) R₀ ≤
      C*exp (volume S₀-Y) := by
    have he := h.flat ∅ S₀ (empty_subset _) subset_union_left (disjoint_empty_left _)
      (chunks (order j+1) S₀) (filter_subset _ _)
      (fun D hD => by rw [price,sum_empty,zero_add]; linarith [hb _ hD])
      Y (fun _ hp => (bl.half _ hp).1)
    simpa only [prob,prod_empty,mul_one] using he
  have hu : |∑ x ∈ R₀, u x - n*q| ≤ q * slack j Y C n := by
    apply (abs_sub_le _ (n * upper j a S₀ chance) _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg hn]
    exact (add_le_add (approx_error ha ha' he)
      (mul_le_mul_of_nonneg_left (bl.error ha ha' j) hn)).trans (bl.pay ha' hn hm j)
  have hv : ∑ x ∈ R₀, v x ≤ q * slack j Y C n := by
    apply (level_bound (fun p _ => (chance_pos p).le) ha ha' hn he).trans
    apply le_trans _ (bl.pay ha' hn hm j)
    unfold volume
    linarith [mul_nonneg hn (exp_pos (14-Y)).le]
  have hl : q * slack j Y C n ≤ 2*C := by
    have hs : 0 ≤ slack j Y C n := by unfold slack; positivity
    exact (mul_le_of_le_one_left hs (model_one ha S₀)).trans
      (slack_small hc hn hm bl.start)
  have hu' : ∑ x ∈ R₀, u x ≤ C*exp 14 := by
    have hz : n*q ≤ C := (mul_le_of_le_one_right hn (model_one ha S₀)).trans hm
    linarith [le_trans (le_abs_self _) hu,
      mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
  have hv' : ∑ x ∈ R₀, v x ≤ C*exp 14 := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
  have hm' (x) (hx : x ∈ R₀) := upper_sandwich
    (fun i hi => h.data x hx i (mem_union_left T₀ (show i ∈ S₀ from hi))) ha ha' j
  have hdata : ∀ x ∈ R₀, ∀ p ∈ T₀, f x p ∈ Set.Icc 0 1 :=
    fun x hx p hp => h.data x hx p (mem_union_right _ hp)
  have ha0 : |a| ≤ 1 := by rwa [abs_of_nonneg ha]
  refine ⟨hu,hv,⟨?_,?_,hu',hdata⟩,⟨?_,?_,hv',hdata⟩⟩
  · unfold applyTop
    simp only [upper_poly]
    exact h.flat.weigh hd hc (by rwa [abs_neg]) (filter_subset _ _)
      (fun D hD => hb D (mem_chunks.mpr ⟨(mem_chunks.mp hD).1,
        (mem_chunks.mp hD).2.trans (Nat.lt_succ_self _)⟩)) bl.thin
  · intro x hx
    obtain ⟨e,e',_⟩ := hm' x hx
    exact mul_nonneg (h.nonneg _ hx) (e.trans e')
  · exact h.flat.weigh hd hc ha0 (fun _ hD => mem_powerset.mpr (mem_powersetCard.mp hD).1)
      (fun D hD => hb D (mem_chunks.mpr ⟨(mem_powersetCard.mp hD).1,
        by rw [(mem_powersetCard.mp hD).2]; exact Nat.lt_succ_self _⟩)) bl.thin
  · intro x hx
    obtain ⟨_,e,e'⟩ := hm' x hx
    exact mul_nonneg (h.nonneg _ hx) (by linarith)

end Wide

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

def margin (j : ℕ) := (1 - exp (-(j:ℝ))) / 20

theorem margin_nonneg (j : ℕ) : 0 ≤ margin j :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))) (by norm_num)

theorem margin_le (j : ℕ) : margin j ≤ 1/20 := by
  unfold margin
  linarith [exp_pos (-(j:ℝ))]

theorem margin_increase (j : ℕ) : margin j + 5*exp (-(j:ℝ)-20) ≤ margin (j+1) := by
  have he : exp 1 ≥ 2 := by linarith [add_one_le_exp 1]
  have h1 : exp (-1) ≤ 1/2 := by rw [exp_neg,inv_eq_one_div]; gcongr
  have h2 : exp (-20) ≤ 1/200 := by
    rw [exp_neg,inv_eq_one_div]
    gcongr
    apply le_trans (b := (2:ℝ)^20)
    · norm_num
    simpa only [← exp_nat_mul, Nat.cast_ofNat, mul_one] using
      pow_le_pow_left₀ (by norm_num) he 20
  unfold margin
  rw [Nat.cast_succ,neg_add,exp_add,sub_eq_add_neg (-(j:ℝ)) 20,exp_add (-(j:ℝ)) (-20)]
  linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (-(j:ℝ))).le,
    mul_le_mul_of_nonneg_left h2 (exp_pos (-(j:ℝ))).le]

def allowance (j : ℕ) (Y C N : ℝ) := margin j*N + exp (-Y/2)*C

theorem slack_sum (hy : 1000 ≤ Y) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (hq : exp (-14) ≤ μ) (j : ℕ) :
    margin j*(N*μ) + 5*(μ*slack j Y C N) + 2*(exp (-(2*Y)/2)*(C*exp 14))
      ≤ μ*allowance (j+1) Y C N := by
  have h1 : 5*exp (-3*Y/4) ≤ (1/2)*exp (-Y/2) := by
    have h : 10*exp (-3*Y/4) ≤ exp (-Y/2) := by
      refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10] : 10 ≤ exp 10)
        (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]; linarith
    linarith
  have h2 : 4*exp (-(2*Y)/2)*exp 14 ≤ μ*exp (-Y/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hq (exp_pos _).le)
    apply le_trans (b := exp 4 * exp (-(2*Y)/2) * exp 14)
    · gcongr; linarith [add_one_le_exp 4]
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith
  have hm := (exp_pos _).le.trans hq
  unfold slack allowance
  linarith [mul_le_mul_of_nonneg_right (margin_increase j) (mul_nonneg hn hm),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hm),
    mul_le_mul_of_nonneg_right h2 hc]

theorem join_bounds {u v z r₁ r₂ : ℝ}
    (hy : 1000 ≤ Y) (hc : 0 ≤ C) (hn : 0 ≤ N) (hq : exp (-14) ≤ μ) (hw : 0 ≤ ω)
    (hu : |u-N*μ| ≤ μ*slack j Y C N) (hv : v ≤ μ*slack j Y C N)
    (hr : |r₁-u*ω| ≤ ω*allowance j (2*Y) (C*exp 14) u)
    (ht : |r₂-v*ω| ≤ ω*allowance j (2*Y) (C*exp 14) v)
    (hr' : z ≤ r₁) (ht' : r₁ ≤ z+r₂) :
    |z-N*(μ*ω)| ≤ (μ*ω)*allowance (j+1) Y C N := by
  have he := slack_sum hy hc hn hq j
  have hz := (abs_nonneg _).trans hu
  have hs := margin_nonneg j
  have hs' : margin j ≤ 1 := by linarith [margin_le j]
  have hb := mul_le_mul_of_nonneg_right hs' hz
  have he' : allowance j (2*Y) (C*exp 14) u + allowance j (2*Y) (C*exp 14) v +
      2*(μ*slack j Y C N) ≤ μ*allowance (j+1) Y C N := by
    unfold allowance at *
    linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hu) hs,
      mul_le_mul_of_nonneg_left hv hs]
  have hep := mul_le_mul_of_nonneg_right he' hw
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  have ht2 := (abs_le.mp ht).2
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu1 hw, mul_le_mul_of_nonneg_right hv hw]
  · linarith [mul_le_mul_of_nonneg_right hu2 hw, mul_nonneg hw hz,
      (abs_nonneg _).trans ht]

end Wide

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

def budget (j : ℕ) (Y : ℝ) := (408*(2:ℝ)^j - (4*j+408))*Y

theorem budget_step (j : ℕ) (hy : 0 ≤ Y) :
    order j * (2*Y) + budget j (2*Y) ≤ budget (j+1) Y := by
  unfold order budget; rw [pow_succ]; push_cast
  linarith

theorem budget_nonneg (j : ℕ) (hy : 0 ≤ Y) : 0 ≤ budget j Y := by
  induction j generalizing Y with
  | zero => simp [budget]
  | succ j ih =>
    exact (add_nonneg (by positivity) (ih (by positivity))).trans (budget_step j hy)

def measure (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (a : ℝ) (w : Ω → ℝ) :=
  ∑ x ∈ R, w x * survive a S (f x)

theorem as_union (h : Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    let u := measure R₀ f T₀ a (applyTop j a S₀ w₁ f)
    let v := measure R₀ f T₀ a (applyTail j a S₀ w₁ f)
    let z := measure R₀ f (S₀ ∪ T₀) a w₁
    z ≤ u ∧ u ≤ z + v := by
  have ht (x) (hx : x ∈ R₀) : 0 ≤ w₁ x * survive a T₀ (f x) :=
    mul_nonneg (h.nonneg x hx) (avoid_ge (scale_range
      (fun i hi => h.data x hx i (mem_union_right _ hi)) ha ha'))
  have hs (x) (hx : x ∈ R₀) := (upper_sandwich (fun i hi =>
    h.data x hx i (mem_union_left T₀ (show i ∈ S₀ from hi))) ha ha' j).2
  unfold measure
  simp only [applyTop,applyTail,survive_union a hd,← sum_add_distrib]
  constructor
  · apply sum_le_sum; intro x hx
    linarith [mul_le_mul_of_nonneg_left (hs x hx).1 (ht x hx)]
  · apply sum_le_sum; intro x hx
    linarith [mul_le_mul_of_nonneg_left (hs x hx).2 (ht x hx)]

theorem vol_band (hd : delta F.K ≤ H) (hy : 1 ≤ Y) (ht : PrimeMass.threshold F H ≤ Y)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y) :
    volume S₀ ≤ 14 := by
  have h := PrimeMass.mertens hd hy ht (by linarith : Y ≤ 2*Y) hp
  rw [mul_div_cancel_right₀ _ (show Y ≠ 0 by linarith)] at h
  simp only [volume,chance,← one_div]
  linarith [log_two_lt_d9]

theorem Regular.blocks (j : ℕ) (hd : delta F.K ≤ H) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F H ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y)
    (h : Regular R₀ f S₀ K C w₁) (hk : budget j Y ≤ K) :
    |measure R₀ f S₀ a w₁ - (∑ x ∈ R₀, w₁ x)*model a S₀| ≤
      model a S₀ * allowance j Y C (∑ x ∈ R₀, w₁ x) := by
  induction j generalizing Y S₀ K C w₁ with
  | zero =>
    have hs : S₀ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h'
      have hh := hp _ h'
      simp only [pow_zero,one_mul] at hh
      exact (not_lt.mpr hh.2) hh.1
    have hc := h.cost_pos
    simp [hs,measure,survive,avoid,model,volume,allowance,margin]
    positivity
  | succ j ih =>
    let U := S₀.filter fun p => log (primeSize p) ≤ 2*Y
    let V := S₀.filter fun p => 2*Y < log (primeSize p)
    have he : S₀ = U ∪ V := by
      ext p
      simp only [U,V,mem_union,mem_filter]
      exact ⟨fun hx => (le_or_gt (log (primeSize p)) (2*Y)).imp (And.intro hx)
        (And.intro hx),fun h => h.elim And.left And.left⟩
    have ds : Disjoint U V :=
      disjoint_left.mpr (fun _ hu hv => (not_lt.mpr (mem_filter.mp hu).2) (mem_filter.mp hv).2)
    have hv (p) (h : p ∈ V) : 2*Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*(2*Y) := by
      obtain ⟨hs,hv⟩ := mem_filter.mp h
      exact ⟨hv,by simpa only [pow_succ,mul_assoc] using (hp _ hs).2⟩
    have hu (p) (h : p ∈ U) : Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y :=
      ⟨(hp p (mem_filter.mp h).1).1.le,(mem_filter.mp h).2⟩
    have bl : Block U Y := ⟨hy,hu,vol_band hd (by linarith) ht hu⟩
    rw [he] at h ⊢
    obtain ⟨hu',hv',hu'',hv''⟩ := bl.one_step ha ha' h ds
      (budget_nonneg j (by linarith)) ((budget_step j (by linarith)).trans hk)
    have hm : exp (-14) ≤ model a U := exp_le_exp.mpr
      (neg_le_neg ((mul_le_of_le_one_left (volume_nonneg _) ha').trans bl.thin))
    rw [model_union _ ds]
    obtain ⟨hz,hz'⟩ := as_union h ds ha ha' j
    exact join_bounds hy h.cost_pos h.total hm (model_pos _ _).le hu' hv'
      (ih (by linarith) (by linarith) hv hu'' le_rfl)
      (ih (by linarith) (by linarith) hv hv'' le_rfl) hz hz'

end Wide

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

namespace Wide
open Growth Initial
set_option maxHeartbeats 1000000
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

/-- Upper endpoint of the sieve measured in log norm. -/
def limit (Λ : ℝ) := Λ / 1000000

structure Interval (S₀ : Finset (Place F.K)) (Λ Y : ℝ) : Prop where
  start : 1000 ≤ Y
  good : PrimeMass.threshold F (delta F.K) ≤ Y
  range : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ

theorem Interval.mono (h : Interval S₀ Λ Y) (hs : T₀ ⊆ S₀) : Interval T₀ Λ Y :=
  ⟨h.start,h.good,fun _ hp => h.range _ (hs hp)⟩

theorem Interval.depth (h : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∃ j, budget j Y ≤ Λ/32 ∧
      ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y := by
  by_cases hr : limit Λ < Y
  · refine ⟨0,by simp [budget]; positivity,?_⟩
    intro p hp
    exact ((not_lt.mpr (h.range p hp).2) (hr.trans (h.range p hp).1)).elim
  have hy : 0 < Y := by linarith [h.start]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    ((one_le_div hy).mpr (not_lt.mp hr)) (by norm_num : (1:ℝ)<2)
  have hb := (le_div_iff₀ hy).mp hj
  have hb' := (div_lt_iff₀ hy).mp hj'
  refine ⟨j+1,?_,fun p hp => ⟨(h.range _ hp).1,(h.range _ hp).2.trans hb'.le⟩⟩
  unfold limit at hb
  rw [budget,pow_succ]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hy.le]

def Estimate (W N μ E : ℝ) := |W - N*μ| ≤ μ * (N/20 + E)

theorem Estimate.upper {W : ℝ} (he : Estimate W N μ ε) :
    W ≤ μ * (1.05*N+ε) := by unfold Estimate at he; linarith [(abs_le.mp he).2]

theorem Estimate.lower {W : ℝ} (he : Estimate W N μ ε) :
    μ * (0.95*N-ε) ≤ W := by unfold Estimate at he; linarith [(abs_le.mp he).1]

theorem Estimate.weaken {W : ℝ} (he : Estimate W N μ ε) (hm : 0 ≤ μ) (h : ε ≤ e) :
    Estimate W N μ e :=
  he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hm)

theorem Regular.sieve (h : Regular R₀ f S₀ (Λ/32) C w₁)
    (hd : Interval S₀ Λ Y) (hl : 0 ≤ Λ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (measure R₀ f S₀ a w₁) (∑ x ∈ R₀, w₁ x) (model a S₀) (exp (-Y/2)*C) := by
  obtain ⟨j,hk,hp⟩ := hd.depth hl
  apply (h.blocks j le_rfl hd.start hd.good ha ha' hp hk).trans
  apply mul_le_mul_of_nonneg_left _ (model_pos _ _).le
  unfold allowance
  linarith [mul_le_mul_of_nonneg_right (margin_le j) h.total]

theorem SumBound.sieve (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hd : Interval S₀ Λ Y) (hf : Free I₀ S₀)
    (hi : logN I₀.val ≤ Λ/32) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (measure (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ a (collision I₀ r₁ r₂))
      (incidence I₀ A₁ r₁ B₁ r₂) (model a S₀) (exp (-Y/2)*((sizeI I₀)⁻¹ * C)) := by
  have hl : 0 ≤ Λ := by linarith [logN_nonneg (nz I₀)]
  exact (hb.regular hf (by positivity : 0 ≤ Λ/32) (by linarith)).sieve hd hl ha ha'

end Wide

end Signal
end Erdos89.Rotation

end

module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) so that it builds with the fixed-ratio patch (2027-01-01).

public import Erdos89.DoubleLoss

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

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

def cutoff (S₀ : Finset (Place F.K)) := exp (-0.342*volume S₀)

theorem tilt (h : cutoff S₀ < value F 0.5 S₀ s) :
    value F 0.5 S₀ s ≤ exp (0.002475*volume S₀)*value F 0.50249 S₀ s := by
  let j := (hitList F S₀ s).card
  rw [cutoff,half_eq,exp_lt_exp] at h
  have hm : (j:ℝ) ≤ 0.495*volume S₀ := by
    change _ < -(log 2 * (j:ℝ)) at h
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) j,volume_nonneg S₀]
  have hp : 1-0.5 ≤ exp 0.005 * (1-0.50249) := by
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.005)]
  rw [value_eq,value_eq]
  refine (pow_le_pow_left₀ (by norm_num) hp j).trans ?_
  rw [mul_pow,← exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith))
    (pow_nonneg (by norm_num) _)

theorem full_weight (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∑ s ∈ P ×ˢ P, value F a S₀ s ≤ 2 * model a S₀ * P.card^2 := by
  have h := (Room.sieve (rm:=rm) hh hy hr ha ha' (Subset.refl _) (Subset.refl _)).upper
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (tiny_error (hy.lower rm.min))
    (by have := model_pos a S₀; positivity : 0 ≤ model a S₀ * P.card^2),
    show 0 ≤ model a S₀ * P.card^2 by have := model_pos a S₀; positivity]

theorem tilt_loss (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) :
    ∑ s ∈ P ×ˢ P with cutoff S₀ < value F 0.5 S₀ s, value F 0.5 S₀ s ≤
      model 0.5 S₀ * P.card^2 * (2*exp (-0.000015*volume S₀)) := by
  have hw := full_weight rm hh hy hr (by norm_num : (0:ℝ) ≤ 0.50249) (by norm_num)
  calc
    _ ≤ ∑ s ∈ P ×ˢ P, exp (0.002475*volume S₀)*value F 0.50249 S₀ s := by
      rw [sum_filter]
      apply sum_le_sum
      intro s _
      split_ifs with hs
      · exact tilt hs
      exact mul_nonneg (exp_pos _).le (val_nonneg _ (by norm_num) _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans (le_of_eq ?_)
      have he : exp (0.002475*volume S₀)*model 0.50249 S₀ =
          model 0.5 S₀ * exp (-0.000015*volume S₀) := by
        rw [model,model,← exp_add,← exp_add]
        congr 1
        ring
      linarith only [congrArg (fun x : ℝ => x * P.card^2) he]


end Weighted

end Terminal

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

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

def lineLimit (n : ℕ) := ⌈exp (0.17*W n)⌉₊

theorem lineLimit_pos (n : ℕ) : 0 < lineLimit n := Nat.ceil_pos.mpr (exp_pos _)

theorem lineLimit_le (hw : 0 ≤ W n) : (lineLimit n : ℝ) ≤ 2*exp (0.17*W n) := by
  unfold lineLimit
  linarith [Nat.ceil_lt_add_one (exp_pos (0.17*W n)).le,
    one_le_exp_iff.mpr (by positivity : 0 ≤ 0.17*W n)]

theorem exp_W (hl : 0 < L n) : exp (W n) = L n := exp_log hl

theorem sqrt_W (hl : 0 < L n) : exp (W n/2) = √(L n) := by rw [exp_half,exp_W hl]

theorem exp_frac (ctx : Conditions P F θ) : exp (W P.card/2) ≤ P.card := by
  rw [sqrt_W ctx.Lpos]
  have hp := ctx.npos
  exact (Real.sqrt_le_iff.mpr ⟨hp.le,
    by unfold L; nlinarith [sq_nonneg ((P.card:ℝ)-1),log_le_sub_one_of_pos (show 0 < 2*(P.card:ℝ) by positivity)]⟩)

theorem line_cost (ctx : Conditions P F θ) (hw : 0 ≤ W P.card) :
    Classes.lineCost P (lineLimit P.card) ≤ 201*P.card^2*exp (-(0.17*W P.card)) := by
  let R := exp (0.17*W P.card)
  have hp := ctx.npos
  have hh : R*R ≤ √(L P.card) := by
    rw [← sqrt_W ctx.Lpos]
    unfold R
    rw [← exp_add,exp_le_exp]
    linarith
  have hn : R ≤ P.card :=
    (exp_le_exp.mpr (by linarith : 0.17*W P.card ≤ W P.card/2)).trans (exp_frac ctx)
  have hb : (2*distinctDistances P+2:ℝ)*R*R ≤ 4*P.card := by
    -- Local diagnostic fix (Claude, 2027-01-01): `Conditions.count` now carries exp (0.000001*θ).
    have hθ : 0.000001*θ ≤ 0.16*W P.card := by
      have h1 : 1000000000000*θ ≤ W P.card := by
        have h0 := Real.log_le_log (exp_pos _) ctx.space
        rwa [Real.log_exp] at h0
      linarith
    have hh' : R*R*exp (0.000001*θ) ≤ √(L P.card) := by
      rw [← sqrt_W ctx.Lpos]
      unfold R
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith
    have hD : (distinctDistances P:ℝ)*(R*R) ≤ P.card := by
      have h4 : (distinctDistances P:ℝ)*(R*R)*exp (0.000001*θ) ≤ P.card*exp (0.000001*θ) := by
        calc (distinctDistances P:ℝ)*(R*R)*exp (0.000001*θ)
            = (distinctDistances P:ℝ)*(R*R*exp (0.000001*θ)) := by ring
          _ ≤ (distinctDistances P:ℝ)*√(L P.card) :=
            mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)
          _ ≤ exp (0.000001*θ)*P.card := ctx.count
          _ = P.card*exp (0.000001*θ) := by ring
      exact le_of_mul_le_mul_right h4 (exp_pos _)
    have hu := exp_frac ctx
    rw [sqrt_W ctx.Lpos] at hu
    linarith [hD, hh, hu]
  have hr : 0 < R := exp_pos _
  rw [Classes.lineCost,exp_neg,← div_eq_mul_inv,le_div_iff₀ hr]
  have ha : 192*(P.card:ℝ)^2 / lineLimit P.card * R ≤ 192*(P.card:ℝ)^2 := by
    have hc : R ≤ (lineLimit P.card:ℝ) := Nat.le_ceil _
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
      (div_mul_cancel₀ _ (hr.trans_le hc).ne').le
  have hz := mul_le_mul_of_nonneg_right (lineLimit_le hw)
    (show 0 ≤ (2*distinctDistances P+2:ℝ)*P.card*R by positivity)
  change (lineLimit P.card:ℝ)*_ ≤ 2*R*_ at hz
  linarith only [ha,hz,mul_le_mul_of_nonneg_right hb hp.le,mul_le_mul_of_nonneg_left hn hp.le]

theorem line_loss (ctx : Conditions P F θ) (hw : 0 ≤ W P.card)
    (hu : volume S₀ ≤ W P.card + 13) :
    ((Classes.lineBad P (lineLimit P.card)).card:ℝ) * cutoff S₀ ≤
      model 0.5 S₀ * P.card^2 * (201*exp (3-0.012*W P.card)) := by
  have hh := (Classes.lineBad_size (P:=P) (Subset.refl _) (lineLimit_pos _)).trans
    (line_cost ctx hw)
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  unfold model
  have he : exp (-(0.17*W P.card))*exp (-0.342*volume S₀) ≤
      exp (-(0.5*volume S₀))*exp (3-0.012*W P.card) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ))]


end Weighted

end Terminal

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

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

def usable (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K)) (D : Finset Segment) :=
  ((D.filter (Single F S₀)).filter fun s => ¬cutoff S₀ < value F 0.5 S₀ s) \
    Classes.lineBad P (lineLimit P.card)

theorem usable_spec (hd : D ⊆ P ×ˢ P) (hs : s ∈ usable P F S₀ D) :
    s ∈ D ∧ Single F S₀ s ∧ value F 0.5 S₀ s ≤ cutoff S₀ ∧
    s ∈ P.offDiag ∧ LineCap P (8*lineLimit P.card) s := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hs
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp (hd hx)
  have he : s ∈ P.offDiag := mem_offDiag.mpr ⟨ha,hb,fun he =>
    hn (mem_union_left _ (mem_diag.mpr ⟨ha,he⟩))⟩
  exact ⟨hx,ht,le_of_not_gt hv,he,by
    by_contra hg
    exact hn (mem_union_right _ (mem_filter.mpr ⟨he,hg⟩))⟩

theorem weight_off (hd : D ⊆ P ×ˢ P) : usable P F S₀ D ⊆ P.offDiag :=
  fun _ hs => (usable_spec hd hs).2.2.2.1

theorem usable_loss (hd : D ⊆ P ×ˢ P) :
    ∑ s ∈ D, value F 0.5 S₀ s ≤ (∑ s ∈ usable P F S₀ D, value F 0.5 S₀ s) +
      (∑ s ∈ P ×ˢ P with ¬Single F S₀ s, value F 0.5 S₀ s) +
      (∑ s ∈ P ×ˢ P with cutoff S₀ < value F 0.5 S₀ s, value F 0.5 S₀ s) +
      ((Classes.lineBad P (lineLimit P.card)).card:ℝ)*cutoff S₀ := by
  let v := value F 0.5 S₀
  let A := D.filter (Single F S₀)
  let B := A.filter fun s => ¬cutoff S₀ < v s
  let E := Classes.lineBad P (lineLimit P.card)
  have hv (s : Segment) : 0 ≤ v s := val_nonneg _ (by norm_num) _ _
  have h₁ := sum_filter_add_sum_filter_not D (Single F S₀) v
  have h₂ := sum_filter_add_sum_filter_not A (fun s => cutoff S₀ < v s) v
  have h₃ := sum_sdiff (f:=v) (inter_subset_left (s₁:=B) (s₂:=E))
  rw [show B \ (B ∩ E) = B \ E by ext; simp] at h₃
  have h₄ : ∑ s ∈ B ∩ E, v s ≤ (E.card:ℝ)*cutoff S₀ := by
    calc
      _ ≤ ∑ _ ∈ B ∩ E, cutoff S₀ := sum_le_sum fun _ h =>
        le_of_not_gt (mem_filter.mp (mem_inter.mp h).1).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
          (exp_pos _).le
  have h₅ := sum_le_sum_of_subset_of_nonneg (f:=v)
    (filter_subset_filter (fun s => ¬Single F S₀ s) hd) (fun s _ _ => hv s)
  have h₆ := sum_le_sum_of_subset_of_nonneg (f:=v)
    (filter_subset_filter (fun s => cutoff S₀ < v s) ((filter_subset (Single F S₀) D).trans hd))
      (fun s _ _ => hv s)
  change ∑ s ∈ D, v s ≤ (∑ s ∈ B \ E, v s) + _ + _ + _
  simp only [B,E,A,v] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]


end Weighted

end Terminal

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

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

theorem test_range (F : StableField) (P : Finset ℂ) (θ : ℝ) :
    Range (tests P F θ) (L P.card) (exp (1000*θ)) := swap_range _ _ _

theorem test_high (h : Abundant P F θ) : High (exp (3*θ)) (exp (1000*θ)) :=
  le_trans h.scale.high (exp_le_exp.mpr (by linarith [h.at_least]))

theorem test_size (ctx : Conditions P F θ) (h : Abundant P F θ) :
    999999990000*θ ≤ volume (tests P F θ) := by
  linarith [ctx.large,h.many,h.at_least]

structure LargeFamily (P : Finset ℂ) (θ : ℝ) (D : Finset Segment) : Prop where
  sub : D ⊆ P ×ˢ P
  tiled : Local.Tiled D (big 200 θ)
  area : exp (-(1000000*θ))*P.card^2 ≤ D.card

theorem error_budget :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t → Abundant P F t →
      big 200 t * exp (-exp (1000*t)/3) + exp (-exp (1000*t)/2) +
        2*exp (-0.000015*volume (tests P F t)) + 201*exp (3-0.012*W P.card) ≤
      0.4 * exp (-(1000000*t)) := by
  have hb : ∀ᶠ t : ℝ in atTop, 3*(exp (200*t) + 2000000*t) ≤ exp (1000*t) := by rate_bound
  filter_upwards [hb,eventually_ge_atTop 1] with t hb ht P F ctx h
  have he : big 200 t * exp (-exp (1000*t)/3) ≤ exp (-(2000000*t)) := by
    rw [big,← exp_add,exp_le_exp]
    linarith
  have he' : exp (-exp (1000*t)/2) ≤ exp (-(2000000*t)) :=
    exp_le_exp.mpr (by linarith [exp_pos (200*t)])
  have hl : exp (-0.000015*volume (tests P F t)) ≤ exp (-(2000000*t)) :=
    exp_le_exp.mpr (by linarith [test_size ctx h])
  have hl' : exp (3-0.012*W P.card) ≤ exp (-(2000000*t)) :=
    exp_le_exp.mpr (by linarith [ctx.large])
  have hm : 205*exp (-(2000000*t)) ≤ 0.4*exp (-(1000000*t)) := by
    rw [show -(1000000*t) = 1000000*t+-(2000000*t) by ring,exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1000000*t)]) (exp_pos _).le
  linarith

theorem weight_lower :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D →
      model 0.5 (tests P F t) * (exp (-(1000000*t)) * P.card^2) / 2 ≤
        ∑ s ∈ usable P F (tests P F t) D, value F 0.5 (tests P F t) s := by
  filter_upwards [error_budget,abundant] with t he ha P F D ctx hd
  have h := ha ctx
  have h₁ := double_loss ctx.room h.scale.ample (test_high h) (test_range F P t) (swap_paired _ _ _)
  have h₂ := tilt_loss ctx.room h.scale.ample (test_high h) (test_range F P t)
  have h₃ := line_loss ctx (by linarith [ctx.large,h.at_least]) h.upper
  have h₄ := (tiled_sieve ctx.room h.scale.ample (test_high h) (test_range F P t)
    (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num) hd.tiled hd.sub).lower
  have h₅ := usable_loss (F:=F) (S₀:=tests P F t) hd.sub
  have hp := model_pos 0.5 (tests P F t)
  linarith only [h₁,h₂,h₃,h₄,h₅,
    mul_le_mul_of_nonneg_left hd.area hp.le,
    mul_le_mul_of_nonneg_left (he ctx h) (by positivity :
      0 ≤ model 0.5 (tests P F t) * P.card^2),
    show 0 ≤ model 0.5 (tests P F t) * exp (-(1000000*t)) * P.card^2 by positivity]


end Weighted

end Terminal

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

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

theorem weighted_cs (hd : D ⊆ P.offDiag) (w : Segment → ℝ) :
    (∑ s ∈ D, w s)^2 ≤ distinctDistances P *
      ∑ c ∈ comparisons D lengthOf, w c.1*w c.2 := by
  have h : ∀ s ∈ D, lengthOf s ∈ distanceSet P :=
    fun _ hs => mem_image_of_mem lengthOf (hd hs)
  have h' : ∀ c ∈ comparisons D lengthOf, lengthOf c.1 ∈ distanceSet P :=
    fun c hc => h _ (mem_comparisons.mp hc).1
  have he := sum_mul_sq_le_sq_mul_sq (distanceSet P) (fun _ => (1:ℝ))
    (fun t => ∑ s ∈ D with lengthOf s = t, w s)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_fiberwise_of_maps_to h] at he
  refine he.trans (le_of_eq ?_)
  rw [← sum_fiberwise_of_maps_to (g:=fun c : Comparison => lengthOf c.1) h' (fun c : Comparison => w c.1*w c.2)]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [comparisons_fiber,sum_product,sq,sum_mul_sum]

def family (P : Finset ℂ) (F : StableField) (S₀ : Finset (Place F.K)) (D : Finset Segment) :=
  comparisons (usable P F S₀ D) lengthOf

theorem family_all (hd : D ⊆ P ×ˢ P) : family P F S₀ D ⊆ Motion.all P :=
  comparisons_mono (weight_off hd) _

def amount (F : StableField) (S₀ : Finset (Place F.K)) (c : Comparison) :=
  value F 0.5 S₀ c.1 * value F 0.5 S₀ c.2

theorem amount_nonneg (F : StableField) (S₀ : Finset (Place F.K)) (c : Comparison) :
    0 ≤ amount F S₀ c :=
  mul_nonneg (val_nonneg _ (by norm_num) _ _) (val_nonneg _ (by norm_num) _ _)

theorem scale_floor (ctx : Conditions P F θ) (h : Abundant P F θ) :
    model 1.5 (tests P F θ) * L P.card * exp (-(3000000*θ)) ≤
      (model 0.5 (tests P F θ) * exp (-(1000000*θ)))^2 * √(L P.card) / 4 := by
  rw [← sqrt_W ctx.Lpos,← exp_W ctx.Lpos,model,model,le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 4] : (4:ℝ) ≤ exp 4)
    (by positivity)).trans ?_
  simp only [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [h.many,h.at_least]

-- Local diagnostic fix (Claude, 2027-01-01): `scale_floor` with a factor exp (-(0.000001*θ)) to spare.
theorem scale_floor' (ctx : Conditions P F θ) (h : Abundant P F θ) :
    model 1.5 (tests P F θ) * L P.card * exp (-(3000000*θ)) ≤
      (model 0.5 (tests P F θ) * exp (-(1000000*θ)))^2 * √(L P.card) * exp (-(0.000001*θ)) / 4 := by
  rw [← sqrt_W ctx.Lpos,← exp_W ctx.Lpos,model,model,le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 4] : (4:ℝ) ≤ exp 4)
    (by positivity)).trans ?_
  simp only [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [h.many,h.at_least]

theorem energy_floor :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D →
      model 1.5 (tests P F t) * L P.card * exp (-(3000000*t)) * P.card^3 ≤
        ∑ c ∈ family P F (tests P F t) D, amount F (tests P F t) c := by
  filter_upwards [weight_lower,abundant] with t hw ha P F D ctx hd
  let S₀ := tests P F t
  have hh := (pow_le_pow_left₀ (by have := model_pos 0.5 S₀; unfold model; positivity)
    (hw ctx hd) 2).trans (weighted_cs (weight_off hd.sub) (value F 0.5 S₀))
  have hn : 0 ≤ ∑ c ∈ family P F S₀ D, amount F S₀ c :=
    sum_nonneg fun _ _ => amount_nonneg .. 
  refine (mul_le_mul_of_nonneg_right (scale_floor' ctx (ha ctx)) (by positivity)).trans ?_
  apply le_of_mul_le_mul_right _ ctx.npos
  have hc : (distinctDistances P:ℝ)*√(L P.card)*exp (-(0.000001*t)) ≤ P.card := by
    calc (distinctDistances P:ℝ)*√(L P.card)*exp (-(0.000001*t))
        ≤ exp (0.000001*t)*P.card*exp (-(0.000001*t)) :=
          mul_le_mul_of_nonneg_right ctx.count (exp_pos _).le
      _ = P.card := by
          rw [mul_comm (exp _),mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  unfold amount family at hn ⊢
  simp only [S₀] at hh hn
  linarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg (sqrt_nonneg (L P.card)) (exp_pos (-(0.000001*t))).le),
    mul_le_mul_of_nonneg_right hc hn]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

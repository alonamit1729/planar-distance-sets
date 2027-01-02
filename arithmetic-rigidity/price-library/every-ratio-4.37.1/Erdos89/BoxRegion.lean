module

public import Erdos89.ManyRectangles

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

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

theorem room_scale :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      2 ≤ big 150 t ∧ big 150 t ≤ P.card := by
  have h : ∀ᶠ t : ℝ in atTop, exp (150*t)+1 ≤ exp (1000000000000*t) := by rate_bound
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht P F ctx
  have hp := one_le_exp_iff.mpr (show 0 ≤ 150*t by positivity)
  refine ⟨by unfold big; linarith [add_one_le_exp (exp (150*t))],?_⟩
  have hh := exp_le_exp.mpr (h.trans ctx.space)
  rw [exp_add,exp_length (le_trans (by decide : 1 ≤ 2) ctx.many)] at hh
  unfold big
  nlinarith [add_one_le_exp 1,exp_pos (exp (150*t))]

theorem large_area (ht : 1 ≤ θ)
    (hh : (P.card:ℝ)^2 ≤ 2*exp (0.001*(100000000*θ))*exp (0.001*(100000000*θ))^2 * D.card) :
    exp (-(1000000*θ)) * (P.card:ℝ)^2 ≤ D.card := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_assoc,sq,← exp_add,← exp_add]
  refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]; linarith

theorem middle_margin (_hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      Local.scale P C / exp (0.7*(100000000*t)) + 128*C*P.card^3*log (big 150 t) ≤
        Tilted.base P * exp (-(60000000*t)) := by
  have h : ∀ᶠ t : ℝ in atTop, 2*C ≤ exp (10000000*t) := by rate_bound
  have h' : ∀ᶠ t : ℝ in atTop, 256*C*exp (150*t)*exp (60000000*t) ≤
      exp (1000000000000*t) := by rate_bound
  filter_upwards [h,h'] with t h h' P F ctx
  have hh : 2*C*exp (60000000*t) ≤ exp (0.7*(100000000*t)) := by
    apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  rw [Local.scale,Tilted.base,big,log_exp,exp_neg,← div_eq_mul_inv]
  have h₁ : 2 * (C * L P.card * P.card^3 / exp (0.7*(100000000*t))) ≤
      L P.card * P.card^3 / exp (60000000*t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg ctx.Lpos.le (pow_nonneg ctx.npos.le 3))]
  have h₂ : 2 * (128*C*P.card^3*exp (150*t)) ≤ L P.card * P.card^3 / exp (60000000*t) := by
    rw [le_div_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right (h'.trans ctx.space) (pow_nonneg ctx.npos.le 3)]
  linarith only [h₁,h₂]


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

variable {r₀ : ℂ} {pt : Finset ℂ}

open Tilted
variable {Γ₀ Γ₁ : Finset Motion}

theorem box_region (hC : SparseCount C) (hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      Region P C (big 150 t) (big 200 t) 0.000001 (100000000*t) := by
  filter_upwards [room_scale,middle_margin hc,rectangle_bound,eventually_ge_atTop (1:ℝ)]
    with t h hm hr ht P F ctx
  obtain ⟨hl,hu⟩ := h ctx
  have reg : Local.Regular P C (big 150 t) :=
    ⟨hC,by linarith,le_trans (by decide : 1 ≤ 2) ctx.many,hl⟩
  refine ⟨reg,hc,hu,?_,?_,?_⟩
  · unfold big; rw [exp_le_exp,exp_le_exp]; linarith
  · unfold big; rw [exp_le_exp,exp_le_exp]; linarith
  intro D hs hT hD
  exact Local.many_of_bound reg ((hm ctx).trans_lt (hr ctx ⟨hs,hT,large_area ht hD⟩))


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

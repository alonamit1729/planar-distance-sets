module

public import Erdos89.GridAllowance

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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}
variable {R : Finset Comparison}

def thick (P : Finset ℂ) (q : ℝ) (R : Finset Comparison) :=
  (P ×ˢ P).filter fun a => exp (850*q)*P.card*L P.card < ((R.filter (fun z => left z = a)).card:ℝ)

theorem thick_size (hr : Large n q C) (hC : SparseCount C) (ctx : Conditions P F θ) (hR : R ⊆ all P) :
    ((thick P q R).card:ℝ) ≤ (exp (-200*q)^2 * P.card)^2 := by
  let T := thick P q R
  have hb : T.card * (exp (850*q)*P.card*L P.card) ≤ (R.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum fun a ha => (mem_filter.mp (show a ∈ thick P q R from ha)).2.le)
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have hn : 0 < (P.card:ℝ) := ctx.npos
  have hL := ctx.Lpos
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hR)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (850*q)*P.card*L P.card)
  apply hb.trans
  apply (hu.trans (hC.energy_le hr.const.nonneg _)).trans
  have he : 16*C ≤ exp (-200*q)^4 * exp (850*q) := by
    rw [← exp_nat_mul,← exp_add]
    have hc := hr.const
    cap_bound
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (mul_nonneg (pow_nonneg hn.le 3) hL.le) using 1 <;> ring

theorem thick_count (hr : Large n q C) (hC : SparseCount C) (ctx : Conditions P F θ) (hR : R ⊆ all P)
    (hG : ∀ z ∈ R, Middle P (middle q) (ofPair z)) :
    ((R.filter (fun z => left z ∈ thick P q R)).card:ℝ) ≤ allowance P q := by
  let T := thick P q R
  have ht : T ⊆ P ×ˢ P := filter_subset .. 
  have hc : T.card ≤ P.card^2 := by simpa [sq] using card_le_card ht
  let U := R.filter fun z => left z ∈ T
  have hu : U ⊆ R := filter_subset .. 
  have hb := hC.marked hr.const.nonneg hr.middle_ge (hu.trans hR)
    (fun _ hz => hG _ (hu hz)) (I:={Unit.unit}) (fun _ => T)
    (fun _ _ => ht) (fun _ => ()) (fun _ hz => ⟨by simp,(mem_filter.mp hz).2⟩)
    (by simpa) hr.Hδ (exp_pos _).le (fun _ _ => thick_size hr hC ctx hR)
  apply hb.trans
  rw [allowance,Tilted.base]
  have he : 32 * exp (-200*q)*C ≤ exp (-(100*q)) := by
    have hc' := hr.const
    cap_bound
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (mul_nonneg ctx.Lpos.le (pow_nonneg ctx.npos.le 3)) using 1 <;> ring



end Obstruction

end Terminal

end Wide

end Signal
end Erdos89.Rotation

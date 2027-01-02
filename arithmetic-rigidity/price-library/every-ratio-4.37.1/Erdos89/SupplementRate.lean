module

public import Erdos89.Supplement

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

theorem moderate_threshold :
    ∀ᶠ X : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      delta F.K ≤ exp (0.8*X) → PrimeMass.threshold F (delta F.K) ≤ exp X := by
  have he : ∀ᶠ X : ℝ in atTop, exp (0.00001*X) * (exp (0.00001*X)+2+
      exp (0.00001*X)*(3*exp (0.8*X)+10)) ≤ exp (1*X) := by rate_bound
  filter_upwards [he] with X he F hd hh
  rw [one_mul] at he
  unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 3)) le_rfl) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) ?_
  exact le_trans (by gcongr) he

structure Medium (a₁ : WindowData P F X) (T₀ : Finset (Place F.K)) : Prop where
  test : ∀ p ∈ T₀, p ∉ a₁.exceptSet ∧ exp X < log (primeSize p) ∧ log (primeSize p) ≤ highMark X
  volume : Initial.volume T₀ ≤ (999999*X+13)/2

theorem medium_event :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {T₀ : Finset (Place F.K)}, Half F a₁.supplement T₀ →
      delta F.K ≤ exp (0.8*X) → Medium a₁ T₀ := by
  filter_upwards [moderate_threshold] with X hd P F a₁ T₀ ht hh
  have hr (p) (hp : p ∈ a₁.supplement) :
      p ∉ a₁.exceptSet ∧ exp X < log (primeSize p) ∧ log (primeSize p) ≤ highMark X := by
    obtain ⟨h₁,h₂,_⟩ := a₁.in_supplement.mp hp
    have h := a₁.ordinary_iff.mp h₁
    exact ⟨h.1,h₂,h.2⟩
  refine ⟨fun p hp => hr _ (ht.sub hp),?_⟩
  have h₁ := one_le_exp_iff.mpr a₁.pos
  have h₂ := exp_le_exp.mpr (show X ≤ 1000000*X by linarith [a₁.pos])
  have h₃ := vol_interval (hd _ a₁.dim hh) h₁ h₂ (S₀:=a₁.supplement)
    (fun _ h => ⟨(hr _ h).2.1.le,(hr _ h).2.2⟩)
  rw [ht.balance,← exp_sub,log_exp] at h₃
  linarith only [h₃]

theorem Medium.rate (h : Medium a₁ T₀) :
    1 ≤ factor X * passingRate T₀ := by
  rw [factor,passingRate,← exp_add,one_le_exp_iff]
  linarith only [a₁.large,h.volume]

theorem joint_data :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Half F a₁.supplement T₀ → Medium a₁ T₀ →
      approximate P (joint F S₀ T₀ P) (passingRate S₀*passingRate T₀) X →
        SieveData a₁ S₀ (joint F S₀ T₀ P) (passingRate S₀*passingRate T₀) := by
  filter_upwards [old_top.eventually abundant,extra_short,eventually_ge_atTop 200]
    with X ha hu hx P F a₁ S₀ T₀ hs ht hm he
  have h := (ha a₁.ctx).scale
  have hl : exp (100*old X) ≤ L P.card :=
    h.log_cap.trans (div_le_self a₁.ctx.Lpos.le (by norm_num))
  have h₁ := half_density (a₁.ctx.room.interval h.high (swap_range _ _ _)) hl hs
  rw [log_exp,old] at h₁
  refine ⟨inter_subset_left,mul_pos (omega_pos _) (omega_pos _),?_,?_,he,hu a₁ hs ht⟩
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right (omega_pos _).le hm.rate
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (omega_pos _).le)
  rw [passingRate,← exp_add,exp_le_exp]
  linarith only [hm.volume,hx]

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

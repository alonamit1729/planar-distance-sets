module

public import Erdos89.FrequentPlaces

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

abbrev primeCost (F : StableField) (X : ℝ) :=
  (12+8*log (highMark X+1))*F.degree

abbrev tailCost (F : StableField) (X : ℝ) :=
  exp (exp 1 * primeCost F X - expLen X)

theorem cover_uniform {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ C) :
    (A.card:ℝ) ≤ I.card*C := by
  simpa only [sum_const,nsmul_eq_mul] using cover_sum p h (fun _ => C) hc

namespace WindowData
variable (a₁ : WindowData P F X) {o : Fin a₁.r}

def axes := univ.filter fun i => big 0.05 X ≤ a₁.chart.M i

theorem axes_iff : o ∈ a₁.axes ↔ big 0.05 X ≤ a₁.chart.M o := by simp [axes]

theorem axes_le : (a₁.axes.card:ℝ) ≤ exp (0.00001*X) := by
  refine le_trans ?_ a₁.rank
  exact Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin _).le)

def outlier (o : Fin a₁.r) (v : ℂ) :=
  ∃ p ∈ a₁.exceptSet, lowMark X < log (prime p) ∧ Extra F (a₁.chart.β o) v p

theorem count_outliers (hu : Small.PairUpper P E w₁ (big 1100000 X)) (he : D ⊆ E)
    (ho : o ∈ a₁.axes) (hr : (amp 0.025 X:ℝ) ≤ big 1100000 X)
    (hh : ∀ s ∈ D, a₁.outlier o (vec s)) :
    (D.card:ℝ) ≤ toll w₁ X P.card * (big 0.002 X * dust 0.025 X) := by
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a₁.small_set
    (mul_nonneg (toll_nonneg hu.weight) (exp_pos _).le))
  refine cover_uniform (fun s p => lowMark X < log (prime p) ∧ Extra F (a₁.chart.β o) (vec s) p) hh ?_
  intro p hp B hb h
  by_cases ht : B.Nonempty
  · obtain ⟨s,hs⟩ := ht
    have hn : amp 0.025 X ≤ baseprod {p} := by
      simpa [baseprod] using amp_le (a:=0.025) (X:=X) (h s hs).1.le
    have hm := Nat.ceil_le.mpr ((big_mono a₁.pos (show (0.025:ℝ) ≤ 0.05 by norm_num)).trans
      (a₁.axes_iff.mp ho))
    have hpos : 0 < amp 0.025 X := Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans_le (amp_one _ _))
    refine (a₁.strict_pairs hu (T₀:={p}) (by unfold Distinct; rw [coe_singleton]; exact Set.injOn_singleton _ _) hn hm hpos hr
      (hb.trans he) (by simpa using (show ∀ s ∈ B, Extra F (a₁.chart.β o) (vec s) p from
        fun s hs => (h s hs).2))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (toll_nonneg hu.weight)
    rw [dust,exp_neg]
    exact (inv_le_inv₀ (Nat.cast_pos.mpr hpos) (exp_pos _)).mpr (Nat.le_ceil _)
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
  exact mul_nonneg (toll_nonneg hu.weight) (exp_pos _).le

def squared (v : ℂ) := ∃ p ∈ a₁.ordinary,
  exp (0.1*X) < log (primeSize p) ∧ 2 ≤ Descent.step F v p

theorem count_squared (hu : Small.PairUpper P E w₁ (big 1100000 X)) (he : D ⊆ E)
    (hr : 2*highMark X ≤ exp (1100000*X))
    (hh : ∀ s ∈ D, a₁.squared (vec s)) :
    (D.card:ℝ) ≤ toll w₁ X P.card * dust 0.1 X * primeCost F X := by
  have hs : ∑ p ∈ a₁.ordinary, (prime p:ℝ)⁻¹ ≤ primeCost F X :=
    Counting.prime_sum (exp_pos _).le (fun _ h => belowLog_iff.mp (mem_filter.mp h).1)
  have hw := toll_nonneg (X:=X) (n:=P.card) hu.weight
  have hw' := mul_nonneg hw (exp_pos (-exp (0.1*X))).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hw')
  rw [Finset.mul_sum]
  refine cover_sum (fun s p => exp (0.1*X) < log (primeSize p) ∧
    2 ≤ Descent.step F (vec s) p) hh _ ?_
  intro p hp B hb h
  by_cases ht : B.Nonempty
  · obtain ⟨s,hs⟩ := ht
    have h' := a₁.ordinary_iff.mp hp
    have hi : (2:ℕ)*price {p} ≤ exp (1100000*X) := by
      rw [singleton_price,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left h'.2 (by norm_num : (0:ℝ) ≤ 2)).trans hr
    refine (a₁.packet_pairs hu (by simpa using h'.1) hi (hb.trans he)
      (by simpa using (show ∀ s ∈ B, 2 ≤ Descent.step F (vec s) p from fun s hs =>
        (h s hs).2))).trans ?_
    rw [mul_assoc (toll _ _ _)]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [singleton_price,Nat.cast_ofNat,show -(2*log (primeSize p)) =
      -log (primeSize p) + -log (primeSize p) by ring,exp_add]
    apply mul_le_mul (exp_le_exp.mpr (neg_le_neg (h s hs).1.le)) _ (exp_pos _).le (exp_pos _).le
    rw [exp_neg, exp_log (primeSize_pos _)]
    exact (inv_le_inv₀ (primeSize_pos _) (rat_pos _)).mpr (rat_size _)
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
  exact mul_nonneg hw' (inv_pos.mpr (rat_pos _)).le

end WindowData

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

theorem old_top : Tendsto old atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id

theorem prime_estimates :
    ∀ᶠ X : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      tailCost F X ≤ dust 0.0036 X ∧
      primeCost F X * dust 0.1 X ≤ dust 0.0036 X := by
  apply uniform_field (by norm_num)
  intro F hf
  have hs : ∀ᶠ x : ℝ in atTop,
      ((12+8*(1000000*x+1))*(F x).degree) ≤ exp (0.001*x) := by
    with_reducible bounded_rate
  have hu : ∀ᶠ x : ℝ in atTop,
      exp 1 * exp (0.001*x) + exp (0.0036*x) + 1 ≤ exp (0.004*x) := by
    with_reducible bounded_rate
  have hm : ∀ᶠ x : ℝ in atTop,
      exp (0.001*x) * dust 0.1 x ≤ dust 0.0036 x := by tower_bound
  filter_upwards [hs,hu,hm,eventually_ge_atTop 0] with X hs hu hm hx
  have hl : log (highMark X+1) ≤ 1000000*X+1 := by
    unfold highMark
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    linarith only [one_le_exp_iff.mpr (show 0 ≤ 1000000*X by positivity),
      mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (1000000*X)).le]
  have hh : primeCost (F X) X ≤ exp (0.001*X) :=
    le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8))) (Nat.cast_nonneg _)) hs
  refine ⟨?_,(mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans hm⟩
  rw [tailCost,dust,exp_le_exp,expLen]
  linarith only [hu,mul_le_mul_of_nonneg_left hh (exp_pos 1).le,
    Nat.lt_floor_add_one (exp (0.004*X))]

structure Prices (F : StableField) (X : ℝ) : Prop where
  high : (expLen X:ℝ)*highMark X ≤ exp (1100000*X)
  low : (expLen X:ℝ)*lowMark X ≤ exp (0.05*X)
  two : 2*highMark X ≤ exp (1100000*X)
  amp : (Initial.amp 0.025 X:ℝ) ≤ big 1100000 X
  tail : tailCost F X ≤ dust 0.0036 X
  extremes : big 0.002 X * dust 0.025 X ≤ dust 0.0036 X
  squares : primeCost F X * dust 0.1 X ≤ dust 0.0036 X
  total : (2+2*exp (0.00001*X)) * (2*Orders.fee (old X)*volumeLoss X) * dust 0.0036 X ≤ dust 0.003 X

theorem prices_event :
    ∀ᶠ X : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) → Prices F X := by
  have h₁ : ∀ᶠ X : ℝ in atTop, exp (0.004*X)*highMark X ≤ exp (1100000*X) := by
    unfold highMark; with_reducible bounded_rate
  have h₂ : ∀ᶠ X : ℝ in atTop, exp (0.004*X)*lowMark X ≤ exp (0.05*X) := by
    unfold lowMark; with_reducible bounded_rate
  have h₃ : ∀ᶠ X : ℝ in atTop, 2*highMark X ≤ exp (1100000*X) := by
    unfold highMark; with_reducible bounded_rate
  have h₄ : ∀ᶠ X : ℝ in atTop, (amp 0.025 X:ℝ) ≤ big 1100000 X := by
    unfold amp; tower_bound
  have h₅ : ∀ᶠ X : ℝ in atTop, big 0.002 X * dust 0.025 X ≤ dust 0.0036 X := by tower_bound
  have h₆ : ∀ᶠ X : ℝ in atTop,
      (2+2*exp (0.00001*X)) * (2*Orders.fee (old X)*volumeLoss X) * dust 0.0036 X ≤ dust 0.003 X := by
    unfold Orders.fee old volumeLoss Initial.budget
    simp only [← mul_assoc (20:ℝ) 10000]
    tower_bound
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,prime_estimates] with X h₁ h₂ h₃ h₄ h₅ h₆ h F hF
  have he : (expLen X:ℝ) ≤ exp (0.004*X) := Nat.floor_le (exp_pos _).le
  exact ⟨(mul_le_mul_of_nonneg_right he (exp_pos _).le).trans h₁,
    (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans h₂,h₃,h₄,(h F hF).1,h₅,(h F hF).2,h₆⟩

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

def excessive (v : ℂ) (o : Fin a₁.r) :=
  F.degree*expLen X < (excesses F (lowMark X) (a₁.chart.β o) v).card

structure Light (v : ℂ) : Prop where
  few : (a₁.positive v).card ≤ F.degree * expLen X
  low : ∀ o ∈ a₁.axes, ¬a₁.outlier o v
  special : ∀ o ∈ a₁.axes, ¬a₁.excessive v o
  squarefree : ¬a₁.squared v

theorem failed (hv : ¬a₁.Light v) :
    (F.degree*expLen X < (a₁.positive v).card ∨ a₁.squared v) ∨
    (∃ o ∈ a₁.axes, a₁.outlier o v ∨ a₁.excessive v o) := by
  by_contra! h
  exact hv ⟨h.1.1,fun o ho => (h.2 o ho).1,fun o ho => (h.2 o ho).2,h.1.2⟩

theorem light_loss (hp : Prices F X) (hu : Small.PairUpper P E w₁ (big 1100000 X))
    (he : D ⊆ E) (hh : ∀ s ∈ D, ¬a₁.Light (vec s)) :
    (D.card:ℝ) ≤ (2 + 2*exp (0.00001*X)) * (toll w₁ X P.card * dust 0.0036 X) := by
  let C := toll w₁ X P.card * dust 0.0036 X
  have hw := toll_nonneg (X:=X) (n:=P.card) hu.weight
  have hc : 0 ≤ C := mul_nonneg hw (exp_pos _).le
  have hs : C + C + a₁.axes.card*(C+C) ≤ (2+2*exp (0.00001*X))*C := by
    refine (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right a₁.axes_le (add_nonneg hc hc))).trans_eq ?_
    ring
  refine le_trans ?_ hs
  refine either_count _ _ ?_ ?_ (fun s h => a₁.failed (hh s h))
  · intro B hb h
    refine either_count _ _ ?_ ?_ h
    · intro A ha h₀
      exact (a₁.many_positive hu (ha.trans (hb.trans he)) hp.high h₀).trans
        (mul_le_mul_of_nonneg_left hp.tail hw)
    intro A ha h₀
    refine (a₁.count_squared hu (ha.trans (hb.trans he)) hp.two h₀).trans ?_
    rw [mul_assoc,mul_comm (dust _ _)]
    exact mul_le_mul_of_nonneg_left hp.squares hw
  intro B hb h
  refine cover_uniform (fun s o => a₁.outlier o (vec s) ∨ a₁.excessive (vec s) o) h ?_
  intro o ho A ha h₀
  refine either_count _ _ ?_ ?_ h₀
  · intro V hv h₁
    exact (a₁.count_outliers hu (hv.trans (ha.trans (hb.trans he))) ho hp.amp h₁).trans
      (mul_le_mul_of_nonneg_left hp.extremes hw)
  intro V hv h₁
  exact (a₁.many_strict hu (hv.trans (ha.trans (hb.trans he))) (a₁.axes_iff.mp ho) hp.low h₁).trans
    (mul_le_mul_of_nonneg_left hp.tail hw)

abbrev passing (S₀ : Finset (Place F.K)) := Orders.clean a₁.ctx S₀

def safe (S₀ : Finset (Place F.K)) := (a₁.passing S₀).filter fun s => a₁.Light (vec s)

theorem in_safe : s ∈ a₁.safe S₀ ↔ s ∈ a₁.passing S₀ ∧ a₁.Light (vec s) := mem_filter

theorem safe_sub : a₁.safe S₀ ⊆ a₁.passing S₀ := filter_subset .. 

end WindowData

theorem light_discard :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ((a₁.passing S₀ \ a₁.safe S₀).card:ℝ) ≤ dust 0.003 X * passingRate S₀ * P.card^2 := by
  filter_upwards [prices_event,old_top.eventually Orders.raised_upper] with X hp hu P F a₁ S₀ hh
  have he := hu a₁.ctx hh
  have hh' : Orders.highCost (old X) = big 1100000 X := by
    unfold Orders.highCost big old
    rw [show (110:ℝ)*(10000*X) = 1100000*X by ring]
  change Small.PairUpper P (a₁.passing S₀) (Orders.fee (old X)*passingRate S₀)
    (Orders.highCost (old X)) at he
  rw [hh'] at he
  have hk := hp _ a₁.dim
  refine (a₁.light_loss hk he (sdiff_subset : a₁.passing S₀ \ a₁.safe S₀ ⊆ _) ?_).trans ?_
  · intro s hs
    exact fun h => (mem_sdiff.mp hs).2 (a₁.in_safe.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
  have hw : 0 ≤ passingRate S₀ := (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk.total hw) (sq_nonneg _))
  unfold toll old
  exact le_of_eq (by ring)

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

def freeze (x : ℂ) :=
  (a₁.chart.label x,a₁.chart.lowPart (exp (0.05*X)) x)

theorem freeze_diff {H : AddSubgroup ℂ}
    (h : ∀ i ∈ a₁.axes, a₁.chart.β i ∈ H)
    (hx : x ∈ P) (hy : y ∈ P) (he : a₁.freeze x = a₁.freeze y) :
    x-y ∈ H := by
  obtain ⟨hl,hu⟩ := Prod.mk.inj he
  have hd : x-y = form a₁.chart.β (a₁.chart.coeff x - a₁.chart.coeff y) := by
    rw [form_sub]
    exact (congrArg₂ (· - ·) (a₁.chart.value _ hx) (a₁.chart.value _ hy)).trans
      (by rw [hl,add_sub_add_left_eq_sub])
  rw [hd,form]
  apply H.sum_mem
  intro i _
  by_cases hi : i ∈ a₁.axes
  · rw [← zsmul_eq_mul]
    exact H.zsmul_mem (h _ hi) _
  have he : (a₁.chart.M i:ℝ) < big 0.05 X := lt_of_not_ge (mt a₁.axes_iff.mpr hi)
  have hh := congrFun hu i
  simp only [Chart.lowPart,← show big 0.05 X = exp (exp (0.05*X)) by rfl,he,if_true] at hh
  simp [hh]

def sameIce (s : Segment) := (a₁.freeze s.1,a₁.freeze s.2)

theorem frozen_le {q : Segment} (hs : s ∈ P ×ˢ P) (hq : q ∈ P ×ˢ P)
    (he : a₁.sameIce s = a₁.sameIce q)
    (h : ∀ i ∈ a₁.axes, ¬ Extra F (a₁.chart.β i) (vec s) p₀) :
    rates F (vec q) p₀ ≤ rates F (vec s) p₀ := by
  let H := localBall F p₀ (vec s)
  have hb : ∀ i ∈ a₁.axes, a₁.chart.β i ∈ H :=
    fun _ hi => ⟨a₁.field_axis _,le_of_not_gt (h _ hi)⟩
  obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hx := H.sub_mem (a₁.freeze_diff hb hs₂ hq₂ h₂) (a₁.freeze_diff hb hs₁ hq₁ h₁)
  have hy : vec s ∈ H := ⟨F.K.sub_mem (a₁.ctx.room.field hs₂) (a₁.ctx.room.field hs₁),le_rfl⟩
  have hz := H.sub_mem hy hx
  rw [show vec s - (s.2 - q.2 - (s.1 - q.1)) = vec q by unfold vec; ring] at hz
  exact hz.2

def iceCost := big 0.00001 X * (5 * big 0.05 X)^a₁.r

theorem ice_bound : ((P.image (a₁.freeze)).card:ℝ) ≤ a₁.iceCost := by
  have hh : P.image (a₁.freeze) ⊆ a₁.chart.A ×ˢ sides (a₁.chart.frozen (exp (0.05*X))) :=
    image_subset_iff.mpr fun x hx => mem_product.mpr ⟨a₁.chart.mem _ hx,a₁.chart.low_mem _ hx⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hs := a₁.chart.low_size (exp_pos (0.05*X)).le
  rw [Fintype.card_fin] at hs
  exact mul_le_mul a₁.cover hs (Nat.cast_nonneg _) (exp_pos _).le

end WindowData

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

def lowList (Z : ℝ) (v : ℂ) :=
  (a₁.positive v).filter fun p => log (primeSize p) ≤ Z

def highList (v : ℂ) :=
  (a₁.axes.biUnion fun i => excesses F (lowMark X) (a₁.chart.β i) v).filter
    fun p => log (primeSize p) ≤ highMark X

def listed (Z : ℝ) (v : ℂ) := a₁.lowList Z v ∪ a₁.highList v
def marks (Z : ℝ) (v : ℂ) := (a₁.listed Z v).image fun p => (p,Descent.step F v p)
def digits := (a₁.r+1) * (F.degree * quota X)

theorem listed_le (h : a₁.Light v) : (a₁.listed Z v).card ≤ a₁.digits := by
  have hw : a₁.axes.card ≤ a₁.r := by simpa using card_le_univ a₁.axes
  have hl : expLen X ≤ quota X := by
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (exp_pos _).le).trans
      ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num : (0.004:ℝ) ≤ 0.01)
        a₁.pos)).trans (Nat.le_ceil _)))
  unfold listed digits
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
  rw [add_mul,one_mul,add_comm (a₁.r * _)]
  refine (card_union_le ..).trans (Nat.add_le_add ((card_filter_le ..).trans h.few) ?_)
  refine (card_filter_le ..).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun _ hi => le_of_not_gt (h.special _ hi))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hw

theorem listed_log (hz : lowMark X ≤ Z) (hp : p₀ ∈ a₁.listed Z v) :
    log (prime p₀) ≤ Z ∧ log (primeSize p₀) ≤ highMark X := by
  rcases mem_union.mp hp with h|h
  · obtain ⟨ht,hl⟩ := mem_filter.mp h
    exact ⟨(Real.log_le_log (rat_pos _) (rat_size _)).trans hl,
      (a₁.ordinary_iff.mp (mem_filter.mp ht).1).2⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
  exact ⟨(mem_excesses.mp hi).1.trans hz,hp⟩

theorem listed_extra (h : a₁.Light v) (hp : p₀ ∈ a₁.exceptSet)
    (hu : log (primeSize p₀) ≤ highMark X) (he : p₀ ∉ a₁.listed Z v) :
    ∀ i ∈ a₁.axes, ¬ Extra F (a₁.chart.β i) v p₀ := by
  intro i hi ht
  have hz : log (prime p₀) ≤ lowMark X :=
    le_of_not_gt fun hh => h.low i hi ⟨p₀,hp,hh,ht⟩
  exact he (mem_union_right _ (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨i,hi,mem_excesses.mpr ⟨hz,ht⟩⟩,hu⟩))

theorem listed_ordinary (hv : v ∈ P-P) (hn : v ≠ 0) (hp : p₀ ∉ a₁.exceptSet)
    (hu : log (primeSize p₀) ≤ highMark X) (hz : log (primeSize p₀) ≤ Z)
    (he : p₀ ∉ a₁.listed Z v) : Descent.step F v p₀ = 0 := by
  have ht := a₁.natural hv hn hp
  by_contra hh
  exact he (mem_union_left _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨a₁.ordinary_iff.mpr ⟨hp,hu⟩,by omega⟩,hz⟩))

def record (Z : ℝ) (s : Segment) := (a₁.sameIce s,a₁.marks Z (vec s))

def Records (Z : ℝ) (p : Place F.K) := p ∈ a₁.exceptSet ∨ log (primeSize p) ≤ Z

theorem good (hs : s ∈ a₁.safe S₀) :
    Terminal.Good a₁.ctx.room (exp (10*old X)) (exp (100*old X)) (exp (111*old X)) s :=
  (chosen_iff.mp (a₁.safe_sub hs)).1

theorem light (hs : s ∈ a₁.safe S₀) : a₁.Light (vec s) := (a₁.in_safe.mp hs).2

theorem record_eq (hs : s ∈ a₁.safe S₀) (hq : s' ∈ a₁.safe S₀)
    (he : a₁.record Z s = a₁.record Z s') (hu : log (primeSize p₀) ≤ highMark X)
    (hp : a₁.Records Z p₀) :
    Descent.step F (vec s) p₀ = Descent.step F (vec s') p₀ := by
  obtain ⟨hi,hm⟩ := Prod.mk.inj he
  have hh {v w : ℂ} (h : a₁.marks Z v = a₁.marks Z w) (hp : p₀ ∈ a₁.listed Z v) :
      Descent.step F v p₀ = Descent.step F w p₀ := by
    have ht : (p₀,Descent.step F v p₀) ∈ a₁.marks Z v := mem_image.mpr ⟨_,hp,rfl⟩
    rw [h] at ht
    obtain ⟨t,_,he⟩ := mem_image.mp ht
    obtain ⟨rfl,hs⟩ := Prod.mk.inj he
    exact hs.symm
  by_cases h₁ : p₀ ∈ a₁.listed Z (vec s)
  · exact hh hm h₁
  by_cases h₂ : p₀ ∈ a₁.listed Z (vec s')
  · exact (hh hm.symm h₂).symm
  have hx := a₁.good hs
  have hy := a₁.good hq
  have hx' := vec_product hx.mem
  have hy' := vec_product hy.mem
  by_cases ht : p₀ ∈ a₁.exceptSet
  · rw [step_iff (a₁.diff_field hx') (a₁.diff_field hy') hx.ne hy.ne]
    exact le_antisymm (a₁.frozen_le hy.mem hx.mem hi.symm (a₁.listed_extra (a₁.light hq) ht hu h₂))
      (a₁.frozen_le hx.mem hy.mem hi (a₁.listed_extra (a₁.light hs) ht hu h₁))
  have hz := Or.resolve_left hp ht
  rw [a₁.listed_ordinary hx' hx.ne ht hu hz h₁,a₁.listed_ordinary hy' hy.ne ht hu hz h₂]

end WindowData

end Rebox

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

theorem limit_event :
    ∀ᶠ X : ℝ in atTop, ∀ F : StableField,
      4 * exp (3*old X)^2 + 2*exp (111*old X) ≤ orderLimit' F X := by
  have he : ∀ᶠ X : ℝ in atTop,
      4 * exp (3*old X)^2 + 2*exp (111*old X) ≤ big 0.00001 X := by
    unfold old
    simp only [← mul_assoc (3:ℝ) 10000,← mul_assoc (111:ℝ) 10000]
    tower_bound
  filter_upwards [he] with X he F
  refine he.trans ?_
  have hd : (1:ℝ) ≤ F.degree := by exact_mod_cast F.degree_pos
  have hl : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  unfold orderLimit'
  exact (le_add_of_nonneg_left hl).trans (le_mul_of_one_le_left
    (add_nonneg hl (big_pos' ..).le) (by linarith))

theorem high_eq (X : ℝ) : exp (100*old X) = highMark X := by
  rw [old,show (100:ℝ)*(10000*X)=1000000*X by ring]

namespace WindowData
variable (a₁ : WindowData P F X)

theorem height (h : s ∈ a₁.safe S₀) (hp : log (primeSize p₀) ≤ highMark X)
    (hl : 4*exp (3*old X)^2 + 2*exp (111*old X) ≤ orderLimit' F X) :
    |(Descent.step F (vec s) p₀:ℝ)| ≤ orderLimit' F X := by
  rw [← high_eq] at hp
  obtain ⟨h₁,h₂⟩ := Orders.order_bounds (a₁.good h) hp
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,hl,exp_pos (111*old X),sq_nonneg (exp (3*old X))]

theorem marks_sub (h : s ∈ a₁.safe S₀) (hz : lowMark X ≤ Z)
    (hl : 4*exp (3*old X)^2 + 2*exp (111*old X) ≤ orderLimit' F X) :
    a₁.marks Z (vec s) ∈ lists (Initial.codes F Z X) a₁.digits := by
  refine lists_mem (image_subset_iff.mpr fun p hp => mem_product.mpr
    ⟨belowLog_iff.mpr (a₁.listed_log hz hp).1,
      interval_of_abs (a₁.height h (a₁.listed_log hz hp).2 hl)⟩)
    (card_image_le.trans (a₁.listed_le (a₁.light h)))

theorem record_size (hd : D ⊆ a₁.safe S₀) (hz : lowMark X ≤ Z)
    (hl : 4*exp (3*old X)^2 + 2*exp (111*old X) ≤ orderLimit' F X) :
    ((D.image (a₁.record Z)).card:ℝ) ≤
      a₁.iceCost^2 * (((Initial.codes F Z X).card:ℝ)+1) ^ a₁.digits := by
  let R := P.image a₁.freeze
  have hh : D.image (a₁.record Z) ⊆ (R ×ˢ R) ×ˢ lists (Initial.codes F Z X) a₁.digits := by
    refine image_subset_iff.mpr fun p hp => ?_
    obtain ⟨hx,hy⟩ := mem_product.mp (a₁.good (hd hp)).mem
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,
      a₁.marks_sub (hd hp) hz hl⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← sq]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) a₁.ice_bound _)
    (by exact_mod_cast lists_card _ _) (Nat.cast_nonneg _) (sq_nonneg _)

end WindowData

theorem register_limit (ha : 0.025 ≤ a) (hc : 0.051 < d) (hd : a+0.012 < d) :
    ∀ᶠ X in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)} {D : Finset Segment}, D ⊆ a₁.safe S₀ →
      ((D.image (a₁.record (exp (a*X)))).card:ℝ) ≤ big d X := by
  have ht : ∀ᶠ X in atTop, big 0.051 X * big (a+0.012) X ≤ big d X :=
    by tower_bound
  filter_upwards [marks_price a ha,ice_price,ht,limit_event] with X hm hi he hl
  intro P F a₁ S₀ D hD
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha a₁.pos)
  refine (a₁.record_size hD h₁ (hl F)).trans ((mul_le_mul (hi a₁.r a₁.rank) ?_ (by positivity)
    (big_pos' ..).le).trans he)
  exact (pow_le_pow_left₀ (by positivity) (codes_bound ..) _).trans (hm F a₁.dim a₁.r a₁.rank)

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

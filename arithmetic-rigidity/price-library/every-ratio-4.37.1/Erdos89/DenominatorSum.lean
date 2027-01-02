module

public import Erdos89.DomainBound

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

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

def coefficient (S₀ : Finset (Place F.K)) (a b : ℝ) (p : Place F.K) :=
  if p ∈ S₀ then a * exp (b*chance p) else 1

def term (S₀ : Finset (Place F.K)) (a b : ℝ) (p : Place F.K) (i : ℕ) :=
  (if i = 0 then 1 else coefficient S₀ a b p) * exp (-log (primeSize p)) ^ i

def selected (S₀ : Finset (Place F.K)) (I : Ideal (𝓞 F.K)) :=
  S₀.filter fun p => ord p I ≠ 0

def weight (S₀ : Finset (Place F.K)) (a b : ℝ) (I : Ideal (𝓞 F.K)) :=
  a ^ (selected S₀ I).card * exp (b * volume (selected S₀ I)) * exp (-logN I)

def factor (S₀ : Finset (Place F.K)) (a b : ℝ) (p : Place F.K) :=
  coefficient S₀ a b p * Counting.debt 1 p

theorem marked_eq (hu : Angle F u) (S₀ : Finset (Place F.K)) :
    selected S₀ (denom F u).val = marked F S₀ u := by
  ext p
  rw [selected,marked,mem_filter,mem_filter,hu.denom_ord]
  exact and_congr_right fun _ => by omega

theorem coefficient_nn (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (p : Place F.K) :
    0 ≤ coefficient S₀ a b p := by unfold coefficient; split_ifs <;> positivity

theorem weight_nn (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (I : Ideal (𝓞 F.K)) :
    0 ≤ weight S₀ a b I := by unfold weight; positivity

theorem geo_sum (hx : 1 < X) (n : ℕ) :
    ∑ i ∈ range n, X⁻¹^(i+1) ≤ 1 / (X-1) := by
  have hx' : 0 < X := zero_lt_one.trans hx
  rw [le_div_iff₀ (sub_pos.mpr hx),Finset.sum_mul]
  have hh (i : ℕ) : X⁻¹^(i+1)*(X-1) = X⁻¹^i-X⁻¹^(i+1) := by
    rw [mul_sub,mul_one,pow_succ,mul_assoc,inv_mul_cancel₀ hx'.ne',mul_one]
  simp only [hh,sum_range_sub',pow_zero]
  exact sub_le_self _ (by positivity)

theorem factor_bound (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (p : Place F.K)
    (k : ℕ) : ∑ i ∈ range k, term S₀ a b p i ≤ exp (factor S₀ a b p) := by
  cases k with
  | zero => rw [range_zero,sum_empty]; positivity
  | succ k =>
    rw [sum_range_succ']
    simp only [term,Nat.succ_ne_zero,if_false,if_true,pow_zero,mul_one,
      exp_neg,exp_log (primeSize_pos _),← mul_sum]
    refine le_trans ?_ (add_one_le_exp _)
    rw [factor,Counting.debt,one_mul,exp_log (primeSize_pos _)]
    gcongr
    · exact coefficient_nn ha _ _ _
    exact geo_sum (one_lt_primeSize p) k


end Tilted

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

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

theorem product_rule (hi : Supported T₀ I) (hs : S₀ ⊆ T₀) (a b : ℝ) :
    weight S₀ a b I = ∏ p ∈ T₀, term S₀ a b p (ord p I) := by
  have hm : selected S₀ I ⊆ T₀ := (filter_subset _ _).trans hs
  have h₁ : ∏ p ∈ T₀, (if ord p I = 0 then 1 else coefficient S₀ a b p) =
      a ^ (selected S₀ I).card * exp (b * volume (selected S₀ I)) := by
    rw [volume,Finset.mul_sum,exp_sum,← prod_const,← prod_mul_distrib]
    symm
    refine prod_subset_one_on_sdiff hm ?_ ?_
    case refine_2 =>
      intro p hp
      have h := mem_filter.mp hp
      rw [if_neg h.2,coefficient,if_pos h.1]
    intro p hp
    have hn := (mem_sdiff.mp hp).2
    split_ifs with h
    · rfl
    rw [coefficient,if_neg (fun h' => hn (mem_filter.mpr ⟨h',h⟩))]
  simp only [term,prod_mul_distrib,h₁,weight,hi.cost,← sum_neg_distrib,exp_sum]
  congr 1
  exact prod_congr rfl fun p _ => by rw [← exp_nat_mul,mul_neg]

theorem weighted_euler (hi : ∀ I ∈ 𝒥, Supported T₀ I) (hs : S₀ ⊆ T₀) (ha : 0 ≤ a)
    (b : ℝ) :
    ∑ I ∈ 𝒥, weight S₀ a b I ≤ exp (∑ p ∈ T₀, factor S₀ a b p) := by
  rw [exp_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun I hI => product_rule (hi _ hI) hs a b)) ?_
  refine Counting.euler hi _ ?_ _ (fun p _ k => factor_bound ha _ _ _ k)
  intro p i
  unfold term
  refine mul_nonneg ?_ (by positivity)
  split_ifs
  · exact zero_le_one
  exact coefficient_nn ha _ _ _


end Tilted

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

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

theorem chance_half (p : Place F.K) : chance p ≤ 1/2 := by
  rw [chance,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (two_le_primeSize p)

theorem debt_upper (p : Place F.K) :
    Counting.debt 1 p ≤ chance p + 2*chance p ^ 2 := by
  have h := two_le_primeSize p
  rw [Counting.debt,one_mul,exp_log (primeSize_pos _),chance]
  have h' : 0 < primeSize p - 1 := by linarith
  field_simp
  nlinarith [primeSize_pos p]

theorem exp_linear (hx : 0 ≤ X) (hh : X ≤ 1/2) : exp X ≤ 1 + 2*X := by
  refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-X)]
  nlinarith

theorem tilted_factor (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (p : Place F.K)
    (hh : b*chance p ≤ 1/2) :
    factor S₀ a b p ≤ chance p - (if p ∈ S₀ then (1-a)*chance p else 0) +
        (2+4*b)*chance p^2 := by
  have hp := chance_pos p
  have hg := chance_half p
  have h₀ := Counting.debt_pos (L₀:=F.K) (by norm_num : (0:ℝ) < 1) p
  have h₁ : Counting.debt 1 p ≤ 2*chance p := (debt_upper _).trans (by nlinarith)
  unfold factor coefficient
  split_ifs
  · have he := exp_linear (mul_nonneg hb hp.le) hh
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) h₀.le
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*b*chance p by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (debt_upper p) ha
    have h₅ := mul_le_mul_of_nonneg_right ha' (by positivity :
      0 ≤ 2*(chance p)^2 + 2*b*chance p*Counting.debt 1 p)
    linarith only [h₂,h₃,h₄,h₅]
  linarith [debt_upper p,mul_nonneg hb (sq_nonneg (chance p))]

theorem factor_small (h : ∀ p ∈ T₀, log (primeSize p) ≤ Y) (hy : 0 ≤ Y)
    (hs : ∀ p ∈ S₀, Y < log (primeSize p)) :
    ∑ p ∈ T₀, factor S₀ a b p ≤ bonus F.K Y := by
  have hr : ∀ p ∈ T₀, log (prime p) ≤ Y :=
    fun p hp => (log_le_log (rat_pos p) (rat_size p)).trans (h p hp)
  calc
    _ ≤ ∑ p ∈ T₀, 2*(prime p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hn : p ∉ S₀ := fun h' => (hs _ h').not_ge (h _ hp)
      rw [factor,coefficient,if_neg hn,one_mul]
      exact debt_one p
    _ ≤ _ := by rw [← mul_sum,bonus]; linarith only [prime_sum hy hr]


end Tilted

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

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

theorem factor_large (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hi : Interval T₀ X Y) (hx : 0 ≤ X) (hsub : S₀ ⊆ T₀)
    (h₁ : b*exp (-Y) ≤ 1/2) (h₂ : (2+4*b)*exp (15-Y) ≤ 1) :
    ∑ p ∈ T₀, factor S₀ a b p ≤ volume T₀ - (1-a)*volume S₀ + 1 := by
  have he : T₀.filter (fun p => p ∈ S₀) = S₀ := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  calc
    _ ≤ ∑ p ∈ T₀, (chance p - (if p ∈ S₀ then (1-a)*chance p else 0) +
        (2+4*b)*chance p^2) := sum_le_sum fun p hp =>
      tilted_factor ha ha' hb p ((mul_le_mul_of_nonneg_left (p_cost
        (hi.range p hp).1.le) hb).trans h₁)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_filter,he,← mul_sum,← mul_sum]
      exact add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left (chance_square hi hx) (by positivity)).trans h₂)

theorem factor_all (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ)
    (h₁ : b*exp (-Y) ≤ 1/2) (h₂ : (2+4*b)*exp (15-Y) ≤ 1) :
    ∑ p ∈ below F.K (2*Λ), factor S₀ a b p ≤
      bonus F.K Y + log Λ + 16 - (1-a)*volume S₀ := by
  have hy := hi.start
  have h₀ : 0 < Λ := by linarith
  let f (p : Place F.K) := log (primeSize p) ≤ Y
  let B := below F.K (2*Λ)
  let T := B.filter fun p => ¬f p
  have ht : Interval T (2000000*Λ) Y := by
    refine ⟨hy,hi.good,fun p h => ⟨lt_of_not_ge (mem_filter.mp h).2,?_⟩⟩
    have hx : log (primeSize p) ≤ 2*Λ := below_iff.mp (mem_filter.mp h).1
    unfold limit; linarith
  have hsub : S₀ ⊆ T := by
    intro p hp
    obtain ⟨h₃,h₄⟩ := hi.range p hp
    unfold limit at h₄
    exact mem_filter.mpr ⟨below_iff.mpr (by linarith),not_le.mpr h₃⟩
  have hv : volume T ≤ log Λ + 14 := by
    have h := vol_interval (S₀:=T) hi.good (by linarith) (by linarith : Y ≤ 2*Λ)
      fun p hp => ⟨(ht.range p hp).1.le,below_iff.mp (mem_filter.mp hp).1⟩
    rw [log_div (by positivity) (by linarith),log_mul (by norm_num) h₀.ne'] at h
    linarith [log_nonneg (by linarith : 1 ≤ Y),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← sum_filter_add_sum_filter_not B f]
  have hc := factor_small (T₀:=B.filter f) (a:=a) (b:=b) (S₀:=S₀)
    (fun _ hp => (mem_filter.mp hp).2) (by linarith : 0 ≤ Y) (fun p h => (hi.range _ h).1)
  have hd := factor_large ha ha' hb ht (by positivity) hsub h₁ h₂
  change (∑ p ∈ B.filter f, factor S₀ a b p) + (∑ p ∈ T, factor S₀ a b p) ≤ _
  linarith


end Tilted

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

namespace Tilted
variable {𝒥 : Finset (Ideal (𝓞 F.K))} {Aₛ Bₛ : Finset (Place F.K)}

def parameter (t : ℝ) := 10+exp (10*t)

theorem denom_supported (hi : I ≠ 0) (hl : logN I ≤ X) : Supported (below F.K X) I := by
  refine ⟨hi,fun p hp => below_iff.mpr ?_⟩
  have he : 1 ≤ ord p I := (ord_ge p hi).mpr (by simpa only [pow_one] using hp)
  have ht : log (primeSize p) ≤ (ord p I:ℝ)*log (primeSize p) :=
    le_mul_of_one_le_left (by linarith [log_prime p]) (by exact_mod_cast he)
  exact ht.trans ((ord_log_le ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩ p).trans hl)

theorem sum_weights :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t → ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 →
      ∀ {𝒥 : Finset (Ideal (𝓞 F.K))}, (∀ I ∈ 𝒥, I ≠ 0 ∧ logN I ≤ 2*L P.card) →
      ∑ I ∈ 𝒥, weight (tests P F t) a (parameter t) I ≤
        big 1 t * L P.card * model (1-a) (tests P F t) := by
  have hm : ∀ᶠ t : ℝ in atTop, 100*(10+exp (10*t))+20 ≤ exp (1000*t) := by rate_bound
  have hn : ∀ᶠ t : ℝ in atTop, (24+16*(1000*t+1))*t^3+16 ≤ exp (1*t) := by rate_bound
  filter_upwards [hm,hn,abundant] with t hm hn ha P F ctx a h₁ h₂ 𝒥 hJ
  have ht := (ha ctx).at_least
  have hx : 0 ≤ parameter t := by unfold parameter; positivity
  have hh : parameter t * exp (-exp (1000*t)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    unfold parameter
    linarith [add_one_le_exp (exp (1000*t)),exp_pos (10*t)]
  have hq : (2+4*parameter t)*exp (15-exp (1000*t)) ≤ 1 := by
    rw [← neg_sub,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    unfold parameter
    linarith [add_one_le_exp (exp (1000*t)-15),exp_pos (10*t)]
  have hr := ctx.room.interval (test_high (ha ctx)) (test_range F P t)
  have h₃ : exp (1000*t) ≤ L P.card := (exp_le_exp.mpr (by linarith)).trans ctx.space
  have hsub : tests P F t ⊆ below F.K (2*L P.card) := by
    intro p hp
    have hl := (hr.range _ hp).2
    unfold limit at hl
    exact below_iff.mpr (by linarith [ctx.Lpos])
  have hs : ∀ I ∈ 𝒥, Supported (below F.K (2*L P.card)) I :=
    fun _ hi => denom_supported (hJ _ hi).1 (hJ _ hi).2
  have hc := factor_all h₁ h₂ hx hr h₃ hh hq
  have hb : bonus F.K (exp (1000*t)) ≤ (24+16*(1000*t+1))*t^3 :=
    mul_le_mul (by linarith [log_plus (by linarith : 0 ≤ 1000*t)]) ctx.deg
      (Nat.cast_nonneg _) (by linarith)
  refine (weighted_euler hs hsub h₁ (parameter t)).trans ((exp_le_exp.mpr hc).trans ?_)
  rw [big,model,← exp_log ctx.Lpos,← exp_add,← exp_add,log_exp,exp_le_exp]
  linarith


end Tilted

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

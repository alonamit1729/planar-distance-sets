module

public import Erdos89.ExceptionalDomains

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

theorem freq_count (o : Bool) (P : Finset ℂ) (g : Motion) : Spin.freq o P g ≤ P.card :=
  card_le_card (filter_subset _ _)

theorem freq_cap (hC : SparseCount C) (hc : 0 ≤ C) (hp : 1 ≤ P.card)
    (hh : ∀ g ∈ Γ, Live P F o g)
    (hz : 0 < Z) (hm : ∀ g ∈ Γ, L (Spin.freq o P g) ≤ Z) :
    ∑ g ∈ Γ, (Spin.freq o P g:ℝ)^2 ≤ 72*C*P.card^3*Z := by
  obtain rfl|⟨g,hg⟩ := Γ.eq_empty_or_nonempty
  · rw [sum_empty]; positivity
  have hn : 0 < (P.card:ℝ) := by exact_mod_cast hp
  let u := min (P.card:ℝ) (exp Z)
  have h₀ : ∀ g ∈ Γ, 2 ≤ Motion.pop (pairs o P) g ∧ Motion.pop (pairs o P) g ≤ u := by
    intro g hg
    have h := (hh g hg).freq
    rw [pairs_pop]
    refine ⟨by exact_mod_cast h,le_min (Nat.cast_le.mpr (freq_count ..)) ?_⟩
    have ht := exp_le_exp.mpr (hm _ hg)
    rw [exp_length (by omega : 0 < Spin.freq o P g)] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) (Spin.freq o P g)]
  have h₁ : 2 ≤ u := (h₀ _ hg).1.trans (h₀ _ hg).2
  have h₂ := (hC.band hc (pairs_sub o P) (fun g h => (hh _ h).angle.unit)
    (by norm_num : (2:ℝ) ≤ 2) h₁ h₀).1
  simp only [pairs_pop,pairs_card,Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _)] at h₂
  have h₃ : (Spin.pool o P).card ≤ 2*P.card := (card_union_le ..).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  have h₄ : u + (Spin.pool o P).card/2 + P.card ≤ 3*P.card := by
    have ht : ((Spin.pool o P).card:ℝ) ≤ 2*P.card := by exact_mod_cast h₃
    linarith [show u ≤ P.card from min_le_left ..]
  have hv : 1+log u-log 2 ≤ 3*Z := by
    have h := (log_le_iff_le_exp (by linarith : 0 < u)).mpr (show u ≤ exp Z from min_le_right ..)
    have h' := (hh g hg).freq
    have h'' : (1:ℝ) ≤ Spin.freq o P g := by exact_mod_cast (by omega : 1 ≤ Spin.freq o P g)
    linarith [log_two_gt_d9,(log_scale h'').trans (hm _ hg)]
  refine h₂.trans ?_
  rw [show 72*C*P.card^3*Z = 8*(C*(3*P.card)*(P.card:ℝ)^2)*(3*Z) by ring]
  exact mul_le_mul (by gcongr) hv
    (by linarith [log_le_log (by norm_num : (0:ℝ) < 2) h₁]) (by positivity)

def qPower (n k : ℕ) := exp (0.9375*(W n-W k))

theorem W_smaller (h : 1 ≤ k) (hl : k ≤ n) : W k ≤ W n :=
  log_le_log (L_pos h) (L_mono h hl)

theorem qPower_ge (h : 1 ≤ k) (hl : k ≤ n) : 1 ≤ qPower n k :=
  one_le_exp_iff.mpr (by linarith [W_smaller h hl])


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

theorem q_slice (hC : SparseCount C) (hc : 0 ≤ C) (hp : 1 ≤ P.card)
    (hh : ∀ g ∈ Γ, Live P F o g) (j : ℕ)
    (hj : ∀ g ∈ Γ, ⌊W P.card - W (Spin.freq o P g)⌋₊ = j) :
    ∑ g ∈ Γ, qPower P.card (Spin.freq o P g) * (Spin.freq o P g:ℝ)^2 ≤
      72*C*exp 1*Tilted.base P*exp (-(1/16))^j := by
  have hp' := L_pos hp
  have hz : 0 < L P.card * exp (-(j:ℝ)) := by positivity
  have hm : ∀ g ∈ Γ, L (Spin.freq o P g) ≤ L P.card * exp (-(j:ℝ)) := by
    intro g hg
    have hk := le_trans (by decide : 1 ≤ 2) (hh g hg).freq
    have h₁ := W_smaller hk (freq_count o P g)
    have h₂ : (j:ℝ) ≤ W P.card - W (Spin.freq o P g) := by
      rw [← hj g hg]; exact Nat.floor_le (by linarith)
    rw [← exp_W (L_pos hk),← exp_W hp',← exp_add,exp_le_exp]
    linarith
  have h₀ (g : Motion) (hg : g ∈ Γ) : qPower P.card (Spin.freq o P g) ≤ exp (1+0.9375*j) := by
    rw [qPower,exp_le_exp,← hj g hg]
    linarith [Nat.lt_floor_add_one (W P.card-W (Spin.freq o P g))]
  have he := freq_cap hC hc hp hh hz hm
  calc
    _ ≤ ∑ g ∈ Γ, exp (1+0.9375*j)*(Spin.freq o P g:ℝ)^2 :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (h₀ _ hg) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
      have ha : exp (1+0.9375*j)*exp (-(j:ℝ)) = exp 1*exp (-(1/16))^j := by
        rw [← exp_nat_mul,← exp_add,← exp_add]; congr 1; ring
      unfold Tilted.base
      linarith only [congrArg (fun x : ℝ => x*(72*C*P.card^3*L P.card)) ha]

def momentCost (C : ℝ) := 72*C*exp 1*exp 16

theorem q_moment (hC : SparseCount C) (hc : 0 ≤ C) (hp : 1 ≤ P.card)
    (hh : ∀ g ∈ Γ, Live P F o g) :
    ∑ g ∈ Γ, qPower P.card (Spin.freq o P g) * (Spin.freq o P g:ℝ)^2 ≤ momentCost C * Tilted.base P := by
  let f (g : Motion) := ⌊W P.card - W (Spin.freq o P g)⌋₊
  let m := Γ.sup f + 1
  have hf : ∀ g ∈ Γ, f g ∈ range m := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  rw [← sum_fiberwise_of_maps_to hf]
  have hb : 1/(exp (1/16)-1) ≤ 16 := by
    rw [div_le_iff₀ (by linarith [add_one_le_exp (1/16)] : 0 < exp (1/16)-1)]
    linarith [add_one_le_exp (1/16)]
  have hp' : 0 < Tilted.base P := by unfold Tilted.base; have := L_pos hp; positivity
  calc
    _ ≤ ∑ j ∈ range m, 72*C*exp 1*Tilted.base P*exp (-(1/16))^j :=
      sum_le_sum fun j _ => q_slice hC hc hp (fun _ hg => hh _ (mem_filter.mp hg).1)
        j (fun _ hg => (mem_filter.mp hg).2)
    _ ≤ _ := by
      rw [← mul_sum,momentCost,mul_right_comm _ (exp 16)]
      exact mul_le_mul_of_nonneg_left
        ((geo_bound (by norm_num : (0:ℝ) < 1/16) m).trans (exp_le_exp.mpr hb)) (by positivity)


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

theorem logSquares (j : ℕ) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hr : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y) :
    ∑ p ∈ S₀, log (primeSize p) * chance p ^ 2 ≤ exp (15-Y/2) := by
  induction j generalizing S₀ Y with
  | zero =>
    have he : S₀ = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,h₂⟩ := hr _ hp
      simp only [pow_zero,one_mul] at h₂
      exact h₁.not_ge h₂
    rw [he,sum_empty]; positivity
  | succ j ih =>
    let f (p : Place F.K) := log (primeSize p) ≤ 2*Y
    have hb : ∀ p ∈ S₀.filter f, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y :=
      fun p hp => ⟨(hr _ (mem_filter.mp hp).1).1.le,(mem_filter.mp hp).2⟩
    have bl : Block (S₀.filter f) Y :=
      ⟨hy,hb,vol_band le_rfl (by linarith) ht hb⟩
    have hd : ∀ p ∈ S₀.filter (fun p => ¬f p),
        2*Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*(2*Y) := by
      intro p hp
      rw [← mul_assoc,← pow_succ]
      exact ⟨lt_of_not_ge (mem_filter.mp hp).2,(hr _ (mem_filter.mp hp).1).2⟩
    rw [← sum_filter_add_sum_filter_not S₀ f]
    have he : exp (15-2*Y/2) ≤ exp (14-Y/2) := exp_le_exp.mpr (by linarith)
    have hlog : ∑ p ∈ S₀.filter f, log (primeSize p) * chance p ^ 2 ≤ exp (14-Y/2) := by
      have h₁ : 2*Y ≤ exp (Y/2) := by
        nlinarith [quadratic_le_exp_of_nonneg (show 0 ≤ Y/2 by linarith)]
      refine (sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_right ((hb p hp).2.trans h₁) (sq_nonneg (chance p))).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left bl.squares (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]; linarith
    refine (add_le_add hlog (ih (by linarith) (by linarith) hd)).trans ?_
    rw [show 15-Y/2 = 14-Y/2+1 by ring,exp_add]
    nlinarith [add_one_le_exp 1,exp_pos (14-Y/2)]

theorem log_square (hi : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∑ p ∈ S₀, log (primeSize p) * chance p ^ 2 ≤ exp (15-Y/2) := by
  obtain ⟨j,_,hj⟩ := hi.depth hl
  exact logSquares _ hi.start hi.good hj


theorem raised_model (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    model 0.75 (raiseTo S₀ Z) ≤ model 0.75 S₀ * exp 13 * Z := by
  have hy := hi.start
  have hl := low_end hi hz
  have hv : volume (lowEnd S₀ Z) + volume (raiseTo S₀ Z) = volume S₀ := by
    simpa only [volume,lowEnd,raiseTo,not_le] using
      sum_filter_add_sum_filter_not S₀ (fun p => log (primeSize p) ≤ Z) chance
  have h₁ := log_nonneg (show 1 ≤ Y by linarith)
  have h₂ := log_nonneg (show 1 ≤ Z by linarith)
  have hz' : 0 < Z := by linarith
  have he : -(0.75*volume (raiseTo S₀ Z)) ≤ -(0.75*volume S₀)+13+log Z := by linarith
  simpa only [model,exp_add,exp_log hz'] using exp_le_exp.mpr he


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

theorem last_one (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) (hp : p₀ ∈ S₀) :
    ∑ s ∈ P ×ˢ P with Double F s p₀, value F 0.75 (raiseTo S₀ (log (primeSize p₀))) s ≤
      model 0.75 S₀ * P.card^2 * exp (13+71*H^2) * (log (primeSize p₀) * chance p₀^2) := by
  let A := pair F p₀
  let B := raiseTo S₀ (log (primeSize p₀))
  have hb : B ⊆ S₀ := filter_subset _ _
  have hs : A ⊆ S₀ := pair_sub ht hp
  obtain ⟨he,he',hn⟩ := pair_value (ht.moved _ hp)
  have hi : logN (packet A 1).val ≤ L P.card/32 := by
    rw [packet_log,he]
    have h := (hr p₀ hp).2
    unfold limit at h
    have h' : 0 ≤ L P.card := le_trans (by positivity) hh
    linarith
  have hf : Free (packet A 1) B := by
    apply packet_free
    refine disjoint_left.mpr ?_
    intro q hq hh'
    have hl : log (primeSize p₀) < log (primeSize q) := (mem_filter.mp hh').2
    rcases mem_insert.mp hq with rfl|hj
    · rw [F.mirror.size] at hl; exact lt_irrefl _ hl
    rw [mem_singleton.mp hj] at hl; exact lt_irrefl _ hl
  have hu := value_test rm hh hy (hr.mono hb) (by norm_num : (0:ℝ) ≤ 0.75)
    (by norm_num) hi hf
  have hm := raised_model (rm.interval hy hr) (hr _ hp).1.le
  refine le_trans ?_ (hu.trans ?_)
  · rw [sum_filter]
    apply sum_le_sum
    intro s hs'
    split_ifs with hd
    · have h : rm.test (packet A 1) s = 1 := by
        apply if_pos
        apply Ideal.dvd_span_singleton.mp
        apply packet_iff.mpr
        intro q hq
        rw [pow_one]
        have h' : Hit F s q := by
          rcases mem_insert.mp hq with rfl|hj
          · exact hd.2
          rw [mem_singleton.mp hj]
          exact hd.1
        exact hit_dvd rm hy (hr _ (hs hq)).1 hs' h'
      rw [h,one_mul]
    exact mul_nonneg (rm.test_nonneg ..) (val_nonneg _ (by norm_num) _ _)
  rw [hn,exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (exp_pos _).le)
    (sq_nonneg _)).trans (le_of_eq (by ring))


/-- Pay for double hits by restricting the product to the primes strictly
above the largest double hit. The resulting loss is logarithmic in its norm. -/
def surcharge (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :=
  ∑ p ∈ S₀ with Double F s p, value F 0.75 (raiseTo S₀ (log (primeSize p))) s

theorem surcharge_nn (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :
    0 ≤ surcharge F S₀ s := sum_nonneg fun _ _ => val_nonneg _ (by norm_num) _ _

theorem surcharge_bound (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (ht : Paired F S₀) (hd : D ⊆ P ×ˢ P) :
    ∑ s ∈ D, surcharge F S₀ s ≤ model 0.75 S₀ * P.card^2 * exp (-Y/3) := by
  have hl : 0 ≤ L P.card := le_trans (by positivity) hh
  have hw := model_pos 0.75 S₀
  refine (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => surcharge_nn ..)).trans ?_
  unfold surcharge
  simp only [sum_filter]
  rw [sum_comm]
  have hs := sum_le_sum fun p hp => last_one rm hh hy hr ht hp
  simp only [sum_filter] at hs
  apply hs.trans
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (log_square (rm.interval hy hr) hl) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold High at hy
  nlinarith [rm.min,sq_nonneg (H^2-4)]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

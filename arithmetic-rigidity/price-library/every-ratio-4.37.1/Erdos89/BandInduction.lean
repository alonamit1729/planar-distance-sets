module

public import Erdos89.ChosenSide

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem logs_below (I : Finset (Place F.K)) (h : ∀ p ∈ I, log (prime p) ≤ Z) :
    ∑ p ∈ I, log (prime p) ≤ (F.degree:ℝ) * (log 4 * exp Z) := by
  let S := (⌊exp Z⌋₊).primesLE
  have ht : ∀ p ∈ I, prime p ∈ S := fun p hp => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor ((log_le_iff_le_exp (Counting.rat_pos _)).mp (h _ hp)),natPrime _⟩
  have hb := mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (exp_pos Z).le) (Nat.cast_nonneg (α := ℝ) F.degree)
  rw [Chebyshev.theta_eq_sum_primesLE,Finset.mul_sum] at hb
  refine le_trans ?_ hb
  rw [← sum_fiberwise_of_maps_to' ht (fun p : ℕ => log (p:ℝ))]
  refine sum_le_sum fun n hn => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Levels.multiplicity I n)
    (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hn).2.one_lt.le))

theorem one_band (I : Finset (Place F.K)) (hy : 0 ≤ Y)
    (h : ∀ p ∈ I, Y ≤ log (prime p) ∧ Z-1 ≤ log (prime p) ∧ log (prime p) ≤ Z) :
    ∑ p ∈ I, Y * chance p ≤ (F.degree:ℝ) * log 4 * exp 1 := by
  have ht := logs_below I (fun _ hp => (h _ hp).2.2)
  apply le_of_mul_le_mul_right _ (exp_pos (Z-1))
  rw [Finset.sum_mul,mul_assoc ((F.degree:ℝ)*log 4),← exp_add,add_sub_cancel,
    mul_assoc]
  refine le_trans (sum_le_sum ?_) ht
  intro p hp
  have hx := (exp_le_exp.mpr (h p hp).2.1).trans_eq (exp_log (Counting.rat_pos _))
  rw [mul_assoc,chance]
  refine le_trans (mul_le_of_le_one_right hy ?_) (h _ hp).1
  exact inv_mul_le_one_of_le₀ (hx.trans (Counting.rat_size p)) (primeSize_pos _).le

theorem narrow_interval (I : Finset (Place F.K)) (hy : 0 ≤ Y) (ht : 0 ≤ T)
    (h : ∀ p ∈ I, Y ≤ log (prime p) ∧ Z-T ≤ log (prime p) ∧ log (prime p) ≤ Z) :
    Y * volume I ≤ (T+1) * ((F.degree:ℝ)*log 4*exp 1) := by
  let idx := fun p : Place F.K => ⌊Z - log (prime p)⌋₊
  have hh : I.image idx ⊆ range (⌊T⌋₊+1) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(h p hp).2.1])))
  have ha : ((I.image idx).card:ℝ) ≤ T+1 := by
    refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le ht) le_rfl
  rw [volume,Finset.mul_sum]
  refine sum_group ha (by positivity) ?_
  intro j _ J hj he
  refine one_band J (Z := Z-j) hy ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := h _ (hj hp)
  rw [← he _ hp]
  unfold idx
  exact ⟨h₁,by linarith [Nat.lt_floor_add_one (Z - log (prime p))],
    by linarith [Nat.floor_le (sub_nonneg.mpr h₃)]⟩


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def frontier (b a X : ℝ) := exp (b*X) - exp (a*X)

def highEnd (sh : Scene P F b X) (p : Place F.K) :=
  Late sh p ∧ edge b X < log (prime p) ∧ (prime p:ℝ) ≤ cutoff 0.07 X P.card

def fringe (sh : Scene P F b X) :=
  (belowLog F.K (exp (b*X))).filter (highEnd sh)

theorem mem_fringe :
    p₀ ∈ fringe s₀ ↔ highEnd s₀ p₀ := by
  rw [fringe,mem_filter,belowLog_iff,and_iff_right_iff_imp]
  exact fun h => (log_le_log (Counting.rat_pos _) (h.2.2.trans (cutoff_le ..))).trans s₀.log_up

theorem fringe_range (sh : Scene P F b X) : RangeSet sh (fringe sh) :=
  ⟨fun _ hp => (mem_fringe.mp hp).1,fun _ hp => belowLog_iff.mp (mem_filter.mp hp).1⟩

theorem near_volume (ha : 0 ≤ a) (hl : a < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (J : Finset (Place F.K)), J ⊆ fringe sh →
      (∀ p ∈ J, frontier b a X ≤ log (prime p)) →
        volume J ≤ exp ((a-b+0.00005)*X) := by
  have ht : ∀ᶠ X : ℝ in atTop, 2 * exp (a*X) ≤ exp (b*X) := by
    with_reducible bounded_rate
    all_goals exact hl
  have hh : ∀ᶠ X : ℝ in atTop,
      4*log 4*exp 1 * exp (0.00001*X) ≤ exp (0.00005*X) := by with_reducible bounded_rate
  filter_upwards [ht,hh] with X ht hh P F sh J hj h
  have hx := sh.xp
  have hy : exp (b*X)/2 ≤ frontier b a X := by unfold frontier; linarith
  have hk := narrow_interval J (by positivity : 0 ≤ exp (b*X)/2) (exp_pos (a*X)).le
    (Z := exp (b*X)) (fun _ hp => ⟨hy.trans (h _ hp),h _ hp,(fringe_range sh).upper _ (hj hp)⟩)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < exp (b*X)/2)
  have hl : exp (b*X)/2 * exp ((a-b+0.00005)*X) = exp (a*X)*exp (0.00005*X)/2 := by
    rw [div_mul_eq_mul_div,← exp_add,← exp_add];ring_nf
  rw [hl]
  refine hk.trans ?_
  have hu : exp (a*X)+1 ≤ 2*exp (a*X) := by linarith [one_le_exp_iff.mpr (mul_nonneg ha hx)]
  have hd := mul_le_mul hu (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right sh.deg (by positivity : 0 ≤ log 4)) (exp_pos 1).le)
    (by positivity) (by positivity)
  exact hd.trans (by linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (a*X)).le])

def tally (F : StableField) (J : Finset (Place F.K)) (D : Finset Segment) :=
  ∑ s ∈ D, ((markedAt F J s).card:ℝ)

theorem tally_mono (h : D ⊆ E) : tally F I D ≤ tally F I E :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.cast_nonneg _)

theorem tally_split (F : StableField) (I : Finset (Place F.K)) (D : Finset Segment)
    (p : Place F.K → Prop) :
    tally F I D = tally F (I.filter p) D + tally F (I.filter (fun l => ¬p l)) D := by
  unfold tally markedAt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [filter_comm,filter_comm (fun l => ¬p l),← Nat.cast_add,card_filter_add_card_filter_not]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem RangeSet.union (h : RangeSet s₀ I) (g : RangeSet s₀ J) : RangeSet s₀ (I ∪ J) := by
  refine ⟨?_,?_⟩
  · intro p hp; exact (mem_union.mp hp).elim (h.late _) (g.late _)
  intro p hp; exact (mem_union.mp hp).elim (h.upper _) (g.upper _)

theorem mixed_samples (hd : 1 ≤ d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (I J : Finset (Place F.K)), Windowed sh I → J ⊆ fringe sh →
      (∀ p ∈ I, log (prime p) ≤ exp (d*X)) →
      (∀ p ∈ J, log (prime p) ≤ frontier b (d+0.0003) X) →
      Samples sh I (I ∪ J) (J.image fun p => {p}) := by
  have ht : ∀ᶠ X : ℝ in atTop, exp (0.0002*X)*exp (d*X) + log 2 +
      exp ((0.5+0.008)*X) ≤ exp ((d+0.0003)*X) := by
    with_reducible bounded_rate
    all_goals repeat' first | constructor | linarith
  filter_upwards [depth_bounds,ht] with X hx he P F b sh I J hi hj hu hv
  have hm : ∀ A ∈ J.image (fun p => ({p}:Finset (Place F.K))), ∃ p ∈ J, {p} = A := fun _ h => mem_image.mp h
  refine ⟨hi.range.union ((fringe_range sh).mono hj),subset_union_left,?_,?_,?_,?_⟩
  · intro A h
    obtain ⟨p,hp,rfl⟩ := hm _ h
    exact singleton_subset_iff.mpr (mem_union_right _ hp)
  · intro A h
    obtain ⟨p,_,rfl⟩ := hm _ h
    exact (card_singleton _).le
  · intro A h
    obtain ⟨p,hp,rfl⟩ := hm _ h
    exact disjoint_singleton_left.mpr fun hh =>
      (mem_fringe.mp (hj hp)).2.1.not_ge (hi.upper _ hh)
  intro A h B hb hn
  obtain ⟨p,hp,rfl⟩ := hm _ h
  have hs := (price_le sh (hi.mono hb).late (fun _ ht => hu _ (hb ht))).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans hx.2) (exp_pos _).le)
  have hl := hv _ hp
  unfold frontier at hl
  rw [price_prime (mem_fringe.mp (hj hp)).1.degree,← le_log_iff_exp_le (sh.cutoff_pos _),
    sh.cutoff_log]
  linarith only [hl,he,hs]

theorem mixed_error (b : ℝ) :
    ∀ᶠ X in atTop, dust 0.35 X + exp (0.00002*X)*dust 0.00007 X ≤ exp (-(b/2)*X) := by
  have he : ∀ᶠ X in atTop, exp (0.00002*X)*dust 0.00007 X ≤ dust 0.00006 X := by tower_bound
  filter_upwards [he,eventually_ge_atTop 0,
    relative_dust (a := 0.00006) (C := 1/2) (by norm_num) (b/2) (by norm_num)]
    with X h hx hh
  linarith only [h,hh,dust_anti hx (show 0.00006 ≤ (0.35:ℝ) by norm_num)]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem mixed_tally (b : ℝ) (hd : 1 ≤ d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I J : Finset (Place F.K)), Windowed sh I → J ⊆ fringe sh →
      (∀ p ∈ I, log (prime p) ≤ exp (d*X)) →
      (∀ p ∈ J, log (prime p) ≤ frontier b (d+0.0003) X) →
      tally F J (accepted F I P) ≤
        (volume J * passingRate I + exp (-(b/2)*X)) * (P.card:ℝ)^2 := by
  filter_upwards [mixed_error b,tiny_volume b,mixed_samples hd,sample_estimate b]
    with X he hv hs hm P F sh I J hi hj hu hw
  have ha := hm P F sh _ _ _ (hs P F b sh I J hi hj hu hw)
    P Subset.rfl P Subset.rfl 0 (by simp)
  rw [weighted_pass,main_single,sub_zero,one_mul] at ha
  have hc := hv P F sh J ((fringe_range sh).mono hj)
  have hl := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (dust_pos 0.00007 X).le)
    |>.trans he
  unfold tally accepted passingRate
  linarith only [(le_abs_self _).trans ha,mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card:ℝ))]

theorem end_tally (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, frontier b (0.4*b) X ≤ log (prime p)) →
      tally F J (accepted F I P) ≤ 2 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [near_volume (a := 0.4*b) (by linarith) (by linarith : 0.4*b < b),
    ready_screen (a := 0.07) le_rfl (by norm_num),eventually_ge_atTop 100,
    dust_linear (a := 0.07-0.01) (by norm_num) (b/2)]
    with X ht hs hx hd P F sh I J hm hi hj he
  have hh := (half_pass hm hi hx).1
  have hv : volume J ≤ passingRate I := (ht P F sh J hj he).trans
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)).trans hh)
  have hf : ∀ p ∈ J, highEnd sh p := fun _ h => mem_fringe.mp (hj h)
  have hg := observed_single (hs P F b sh)
    (fun _ h => (hf _ h).1.ready (by norm_num)) (fun _ h => (hf _ h).2.2)
  have hl : ∑ p ∈ J, (prime p:ℝ)⁻¹ = volume J :=
    sum_congr rfl (fun p hp => (hf p hp).1.chance_eq.symm)
  rw [hl] at hg
  have ho : accepted F I P ⊆ P ×ˢ P := filter_subset ..
  refine (sum_marks ho F J).trans (hg.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  linarith only [hv,hd,hh]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

theorem transfer_pass (h : Mild s₀) (hi : Half F (tests s₀) I)
    (hd : 1 ≤ d) (hu : d ≤ b) :
    passingRate (I.filter (fun p => log (prime p) ≤ exp (d*X))) ≤
      passingRate I * exp (((b-d)*X+13)/2) := by
  let K := I.filter (fun p => exp (d*X) < log (prime p))
  have ht := (tests_fit s₀).range
  have hc : K ∪ K.image F.mirror.act ⊆ tests s₀ := by
    rw [hi.full]
    exact union_subset_union (filter_subset ..) (image_mono _ (filter_subset ..))
  have hw := ht.mono hc
  have he : ∀ p ∈ K ∪ K.image F.mirror.act, exp (d*X) ≤ log (prime p) ∧
      log (prime p) ≤ exp (b*X) := by
    intro p hp
    refine ⟨?_,hw.upper _ hp⟩
    rcases mem_union.mp hp with hk|hk
    · exact (mem_filter.mp hk).2.le
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    rw [mirror_prime]; exact (mem_filter.mp hq).2.le
  have hl := h.interval hw.late hd hu he
  have hK : Half F (K ∪ K.image F.mirror.act) K :=
    ⟨hi.separate.mono (filter_subset ..) (image_mono _ (filter_subset ..)),rfl⟩
  rw [hK.balance] at hl
  have hg : volume (I.filter (fun p => log (prime p) ≤ exp (d*X))) + volume K = volume I := by
    simpa only [volume,K,not_le] using sum_filter_add_sum_filter_not I
      (fun p => log (prime p) ≤ exp (d*X)) chance
  rw [passingRate,passingRate,← exp_add,exp_le_exp]
  linarith only [hl,hg]

theorem shrink_price (ha : a ≤ b-0.001) (hx : 50000 ≤ X)
    (hm : volume J ≤ exp ((a-b+0.00005)*X))
    (hh : passingRate S₀ ≤ passingRate I * exp (((b-(a-0.0006))*X+13)/2)) :
    volume J * passingRate S₀ ≤ passingRate I := by
  refine (mul_le_mul hm hh (pass_pos _).le (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  apply mul_le_of_le_one_right (pass_pos _).le
  exact exp_le_one_iff.mpr (by linarith only [hx,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ X)])

theorem band_tally (ha : a ≤ b-0.001) (hd : 1 ≤ a-0.0006) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, frontier b a X ≤ log (prime p)) →
      (∀ p ∈ J, log (prime p) ≤ frontier b (a-0.0003) X) →
      tally F J (accepted F I P) ≤ 2 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [near_volume (a := a) (b := b) (by linarith) (by linarith),mixed_tally b hd,
    eventually_ge_atTop 50000] with X he hm hx P F sh I J h hi hj ht hu
  let K := I.filter fun p => log (prime p) ≤ exp ((a-0.0006)*X)
  have hk : K ⊆ I := filter_subset ..
  have hw := (tests_fit sh).mono (hk.trans hi.sub)
  have hl := hm P F sh K J hw hj (fun _ hp => (mem_filter.mp hp).2)
    (by rw [show a-0.0006+0.0003 = a-0.0003 by ring]; exact hu)
  have hs : accepted F I P ⊆ accepted F K P := by
    intro s hs
    obtain ⟨hs,hv⟩ := survives_iff.mp hs
    exact survives_iff.mpr ⟨hs,passes_mono hv hk⟩
  have hh := transfer_pass h hi hd (by linarith)
  have hy : volume J * passingRate K ≤ passingRate I :=
    shrink_price ha hx (he P F sh J hj ht) hh
  refine (tally_mono hs).trans (hl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  linarith only [hy,(half_pass h hi (by linarith)).1]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

def NearEstimate (a b C : ℝ) :=
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : Scene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, frontier b a X ≤ log (prime p)) →
      tally F J (accepted F I P) ≤ C * passingRate I * (P.card:ℝ)^2

theorem frontier_anti (hx : 0 ≤ X) (hd : d ≤ a) : frontier b a X ≤ frontier b d X :=
  sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hx)) _

theorem near_terms (hb : 1000 < b) (ha : a ≤ b-0.001) (hn : a ≤ n*0.0003) :
    ∃ C, NearEstimate a b C := by
  induction n generalizing a with
  | zero =>
    refine ⟨2,?_⟩
    unfold NearEstimate
    filter_upwards [end_tally hb] with X h P F sh I J hm ht hj he
    rw [Nat.cast_zero] at hn
    exact h P F sh I J hm ht hj (fun _ hp =>
      (frontier_anti sh.xp (by linarith : a ≤ 0.4*b)).trans (he _ hp))
  | succ n ih =>
    by_cases hs : a ≤ 0.4*b
    · refine ⟨2,?_⟩
      unfold NearEstimate
      filter_upwards [end_tally hb] with X h P F sh I J hm ht hj he
      exact h P F sh I J hm ht hj (fun _ hp => (frontier_anti sh.xp hs).trans (he _ hp))
    rw [Nat.cast_succ] at hn
    obtain ⟨C,hc⟩ := ih (a := a-0.0003) (by linarith) (by linarith)
    refine ⟨2+C,?_⟩
    unfold NearEstimate at *
    filter_upwards [hc,band_tally ha (by linarith)] with X h h' P F sh I J hm ht hj he
    let r := fun p : Place F.K => log (prime p) ≤ frontier b (a-0.0003) X
    have hu := h P F sh I (J.filter (fun p => ¬ r p)) hm ht ((filter_subset ..).trans hj)
      (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
    have hv := h' P F sh I (J.filter r) hm ht ((filter_subset ..).trans hj)
      (fun _ hp => he _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    rw [tally_split F J _ r,add_mul,add_mul]
    exact add_le_add hv hu

theorem close_tally (hb : 1000 < b) : ∃ C, NearEstimate (b-0.001) b C := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((b-0.001)/0.0003)
  exact near_terms hb le_rfl ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.0003)).mp hn)


end Initial

end Signal
end Erdos89.Rotation

end

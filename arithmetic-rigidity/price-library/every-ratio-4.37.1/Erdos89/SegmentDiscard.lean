module

public import Erdos89.ReadMask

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

theorem belowLog_card (L₀ : Type) [Field L₀] [NumberField L₀] (Z : ℝ) :
    ((belowLog L₀ Z).card:ℝ) ≤ Module.finrank ℚ L₀ * (exp Z + 1) := by
  let I := belowLog L₀ Z
  have hh : ∀ p ∈ I, prime p ∈ range (⌊exp Z⌋₊ + 1) := by
    intro p hp
    rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos _).le]
    exact (exp_log (Counting.rat_pos _)).symm.le.trans (exp_le_exp.mpr (mem_filter.mp hp).2)
  have ht := card_le_mul_card_image_of_maps_to hh (Module.finrank ℚ L₀)
    (fun n _ => Nat.cast_le (α := ℝ) |>.mp (Levels.multiplicity I n))
  rw [card_range] at ht
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (by gcongr; exact Nat.floor_le (exp_pos _).le) (by positivity)

def codeCost (F : StableField) (Z X : ℝ) :=
  F.degree * (exp Z + 1) * (2 * (⌈orderLimit' F X⌉₊ : ℝ) + 1) + 1

theorem codes_bound (F : StableField) (Z X : ℝ) :
    ((codes F Z X).card:ℝ) + 1 ≤ codeCost F Z X := by
  unfold codes codeCost
  rw [card_product,Nat.cast_mul,interval_count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (belowLog_card _ Z) (by positivity)) _

theorem quota_rate : Rate (fun x => (quota x:ℝ)) 0.01 := by
  intro a ha
  have ht := ((Rate.power 0.01).add (Rate.const 1)).le (show max 0.01 0 < a by exact max_lt ha (by linarith))
  filter_upwards [ht] with x hx
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans hx

theorem marks_price (a : ℝ) (ha : 0.025 ≤ a) :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      ∀ r : ℕ, (r:ℝ) ≤ exp (0.00001*X) →
        codeCost F (exp (a*X)) X ^ ((r+1)*(F.degree*quota X)) ≤ big (a+0.012) X := by
  apply uniform_field (by norm_num)
  intro F hF
  apply uniform_nat (by norm_num)
  intro r hr
  have hq := quota_rate
  have hu := ((hr.add (Rate.const 1)).mul (hF.mul hq))
  have ht : Rate (fun X => (((r X+1)*((F X).degree*quota X):ℕ):ℝ)) 0.01002 := by
    push_cast
    exact hu.mono (by norm_num)
  have hb : High (fun X => orderLimit' (F X) X) 0.00001 := by
    have hg := ((High.simple ((Rate.const 2).mul hF)).mul
      ((High.simple (Rate.const (log 2))).add (High.grow 0.00001)))
    unfold orderLimit'
    norm_num at hg ⊢
    exact hg
  have hp : High (fun X => codeCost (F X) (exp (a*X)) X) a := by
    have h1 := High.simple (Rate.const 1)
    have hg := (((High.simple hF).mul ((High.grow a).add h1)).mul
      (((High.simple (Rate.const 2)).mul hb.ceil).add h1)).add h1
    rw [max_eq_right (show (0:ℝ) ≤ a by linarith),
      max_eq_left (show (0:ℝ) ≤ a by linarith),max_eq_right (show (0:ℝ) ≤ a by linarith),
      max_eq_right (show (0:ℝ) ≤ 0.00001 by norm_num),max_eq_left (show (0:ℝ) ≤ 0.00001 by norm_num),
      max_eq_left (show (0.00001:ℝ) ≤ a by linarith),max_eq_left (show (0:ℝ) ≤ a by linarith)] at hg
    exact hg
  exact (hp.npow ht).le (max_lt (by linarith) (by linarith))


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

macro "tower_bound" : tactic =>
  `(tactic|
    (first | apply High.le | apply High.div_ceil | apply High.division | apply High.times
     with_reducible high_term
     all_goals (try norm_num)
     all_goals (try simp only [max_lt_iff,add_max,max_add])
     all_goals (try norm_num)
     all_goals (try (repeat' apply And.intro) <;> linarith)))

theorem ice_price :
    ∀ᶠ X in atTop, ∀ r : ℕ, (r:ℝ) ≤ exp (0.00001*X) →
      (big 0.00001 X * (5 * big 0.05 X)^r)^2 ≤ big 0.051 X := by
  apply uniform_nat (by norm_num)
  intro r hr
  tower_bound

theorem record_limit (ha : 0.025 ≤ a) (hu : a ≤ 1) (hc : 0.051 < d) (hd : a+0.012 < d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P ×ˢ P → (∀ t ∈ D, Clean sh (vec t)) →
      ((D.image (record sh (exp (a*X)))).card:ℝ) ≤ big d X := by
  have ht : ∀ᶠ X in atTop, big 0.051 X * big (a+0.012) X ≤ big d X :=
    by tower_bound
  filter_upwards [marks_price a ha,ice_price,ht] with X hm hi he
  intro P F b s D hD hf
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha s.xp)
  have h₂ := exp_le_exp.mpr (mul_le_of_le_one_left s.xp hu)
  refine (record_size hf hD h₁ h₂).trans ((mul_le_mul (hi s.r s.rank) ?_ (by positivity)
    (big_pos' ..).le).trans he)
  exact (pow_le_pow_left₀ (by positivity) (codes_bound ..) _).trans (hm F s.deg s.r s.rank)

theorem scene_costs :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      detCost F X ≤ big 0.001 X ∧ excludedCost F X ≤ big 0.001 X ∧
      orderLimit' F X ≤ big 0.001 X ∧
      frameCost F (F.degree*big 0.00001 X) ≤ big 0.001 X := by
  apply uniform_field (by norm_num)
  intro F hf
  unfold detCost frameLevel excludedCost frameCost orderLimit'
  simp only [eventually_and]
  refine ⟨?_,?_,?_,?_⟩ <;> tower_bound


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

theorem defect_loss (ha : a ≤ 10) (hd : d < a) (hc : d < 0.4) (hd' : 0.001 < d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (s : Scene P F b X)
      (A : Finset ℂ), A ⊆ P-P → (∀ v ∈ A, v ≠ 0 ∧ Trouble s (amp a X) v) →
      (A.card:ℝ) ≤ dust d X * P.card := by
  have h1 : ∀ᶠ X in atTop, (2*exp (0.00001*X)^2*budget X) / big 0.4 X ≤ dust d X := by
    unfold budget; tower_bound
  have h2 : ∀ᶠ X in atTop, (2*budget X*big 0.001 X) / amp a X ≤ dust d X := by
    unfold budget amp; tower_bound
  filter_upwards [h1,h2,scene_costs] with X h1 h2 h3
  intro P F b s A hA he
  have ht := Nat.ceil_le.mpr ((big_mono s.xp ha).trans s.long)
  refine (defect_bound s hA (Nat.cast_pos.mp (zero_lt_one.trans_le (amp_one ..))) ht he).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hb : 0 < budget X := exp_pos _
  have h₁ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) s.deg 2)
      (by norm_num : (0:ℝ) ≤ 2)) hb.le) (big_pos' ..).le).trans h1
  have h₂ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h3 F s.deg).1
    (by positivity : (0:ℝ) ≤ 2*budget X)) (Nat.cast_nonneg _)).trans h2
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem extreme_bound (s : Scene P F b X) (ha : A ⊆ P-P) {i : Fin s.r}
    (hi : i ∈ wide s) (he : ∀ x ∈ A, Extreme s i x) :
    (A.card:ℝ) ≤ budget X * P.card * (excluded s).card / amp 0.025 X := by
  have hh : amp 0.025 X ≤ s.chart.M i :=
    Nat.ceil_le.mpr ((big_mono s.xp (by norm_num : (0.025:ℝ) ≤ 0.05)).trans ((wide_iff s).mp hi))
  refine by_road s ha i (Nat.ceil_pos.mpr (big_pos' ..)) hh (Nat.cast_nonneg _) ?_
  intro w hw
  refine le_trans ?_ (mul_one ((excluded s).card:ℝ)).le
  refine cover_by (fun j p => amp 0.025 X ≤ prime p ∧ Extra F (s.chart.β i) (w-j*s.chart.β i) p) ?_ ?_
  · intro j hj
    obtain ⟨p,hp,hh,ht⟩ := he _ (mem_filter.mp hj).2
    exact ⟨p,hp,Nat.ceil_le.mpr ((exp_lt_exp.mpr hh).le.trans_eq (exp_log (Counting.rat_pos _))),ht⟩
  intro p hp J hJ hj
  rcases J.eq_empty_or_nonempty with he|⟨j,h⟩
  · simp [he]
  exact_mod_cast extra_one (in_K (whole_in (region_whole s hw))) (in_K (s.whole_gen _))
    (hj _ h).1 (hJ.trans (filter_subset ..)) (fun _ h => (hj _ h).2)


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

theorem prime_loss_cost :
    ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      ∀ Z, 0 ≤ Z → Z ≤ exp X →
      budget X * exp (exp 1*((12+8*log (Z+1))*F.degree) - quota X) ≤ dust 0.009 X := by
  apply uniform_field (by norm_num)
  intro F hf
  have hs : ∀ᶠ X in atTop, 33*exp (0.00001*X) +
      exp 1*((12+8*(X+1))*(F X).degree) + exp (0.009*X) ≤ exp (0.01*X) := by
    with_reducible bounded_rate
  filter_upwards [hs,eventually_ge_atTop 0] with X hx hx'
  intro Z hz hh
  have hl : log (Z+1) ≤ X+1 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    linarith only [hh,one_le_exp_iff.mpr hx',mul_le_mul_of_nonneg_left (add_one_le_exp 1)
      (exp_pos X).le]
  have hc := Nat.le_ceil (exp (0.01*X))
  rw [budget,dust,← exp_add,exp_le_exp]
  unfold quota
  linarith only [hx,hc,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
    (Nat.cast_nonneg (F X).degree)) (exp_pos 1).le]

theorem rare_orders :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (A : Finset ℂ), A ⊆ P-P →
      (∀ i ∈ wide sh, (∀ v ∈ A, Extreme sh i v) →
          (A.card:ℝ) ≤ dust 0.009 X * P.card) ∧
      (∀ i ∈ wide sh, (∀ v ∈ A,
        F.degree * quota X < (excesses F (exp (0.025*X)) (sh.chart.β i) v).card) →
          (A.card:ℝ) ≤ dust 0.009 X * P.card) ∧
      ((∀ v ∈ A, F.degree * quota X < (excesses F (exp X) sh.axis v).card) →
          (A.card:ℝ) ≤ dust 0.009 X * P.card) := by
  have he : ∀ᶠ X in atTop, budget X * big 0.001 X / amp 0.025 X ≤ dust 0.009 X := by
    unfold budget amp; tower_bound
  have hh := (quota_rate.mul (Rate.power 0.025)).le (b := 0.05) (by norm_num)
  have ht := (quota_rate.mul (Rate.power 1)).le (b := 10) (by norm_num)
  filter_upwards [scene_costs,prime_loss_cost,he,hh,ht] with X hs hp he hh ht
  intro P F b sh A hA
  have hu : exp (0.025*X) ≤ exp X :=
    exp_le_exp.mpr (mul_le_of_le_one_left sh.xp (by norm_num))
  have hl (Z : ℝ) (hz : 0 ≤ Z) (hh : Z ≤ exp X) (i : Fin sh.r)
      (hi : exp (quota X * Z) ≤ sh.chart.M i) (hf : ∀ v ∈ A,
        F.degree * quota X < (excesses F Z (sh.chart.β i) v).card) :
      (A.card:ℝ) ≤ dust 0.009 X * P.card := by
    refine (many_excesses sh hA hz hi hf).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hp F sh.deg _ hz hh) (Nat.cast_nonneg _)
  refine ⟨?_,fun i hi => hl _ (exp_pos _).le hu i ((exp_le_exp.mpr hh).trans
    ((wide_iff sh).mp hi)),hl _ (exp_pos _).le le_rfl sh.o ?_⟩
  · intro i hi h
    have hb := (excluded_card sh).trans (hs F sh.deg).2.1
    have hc := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ budget X from (exp_pos _).le)) (Nat.cast_nonneg _)).trans he
    exact (extreme_bound sh hA hi h).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
  · rw [one_mul] at ht
    exact (exp_le_exp.mpr ht).trans sh.long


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

theorem either_count {α : Type*} {D : Finset α} (p q : α → Prop)
    (hp : ∀ A ⊆ D, (∀ x ∈ A, p x) → (A.card:ℝ) ≤ C)
    (hq : ∀ A ⊆ D, (∀ x ∈ A, q x) → (A.card:ℝ) ≤ H)
    (he : ∀ x ∈ D, p x ∨ q x) : (D.card:ℝ) ≤ C+H := by
  have hh := card_filter_add_card_filter_not (s := D) p
  rw [← hh,Nat.cast_add]
  exact add_le_add (hp _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)
    (hq _ (filter_subset ..) fun _ h =>
      (he _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)

theorem not_clean (h : v ∈ P-P) (hn : v ≠ 0) (he : ¬ Clean s₀ v) :
    Trouble s₀ (amp 0.1 X) v ∨
    F.degree * quota X < (excesses F (exp X) s₀.axis v).card ∨
    ∃ i ∈ wide s₀, Extreme s₀ i v ∨
      F.degree * quota X < (excesses F (exp (0.025*X)) (s₀.chart.β i) v).card := by
  by_contra! hh
  exact he ⟨h,hn,hh.2.1,fun _ hi => (hh.2.2 _ hi).2,fun _ hi => (hh.2.2 _ hi).1,hh.1⟩

theorem clean_discard :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (A : Finset ℂ), A ⊆ P-P → (∀ v ∈ A, v ≠ 0 ∧ ¬ Clean sh v) →
        (A.card:ℝ) ≤ dust 0.008 X * P.card := by
  have ht : ∀ᶠ X in atTop, (2+2*exp (0.00001*X)) * dust 0.009 X ≤ dust 0.008 X := by tower_bound
  filter_upwards [rare_orders,ht,defect_loss (a := 0.1) (d := 0.009)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with X hr ht hd
  intro P F b sh A hA he
  let e := dust 0.009 X * P.card
  let Z (v : ℂ) := F.degree * quota X < (excesses F (exp X) sh.axis v).card
  let f (v : ℂ) (i : Fin sh.r) := F.degree * quota X <
    (excesses F (exp (0.025*X)) (sh.chart.β i) v).card
  have hw : ((wide sh).card:ℝ) ≤ exp (0.00001*X) :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (by rw [Fintype.card_fin]; exact sh.rank)
  have hw' : 0 ≤ e := mul_nonneg (dust_pos ..).le (Nat.cast_nonneg _)
  refine le_trans (b := e + (e + (wide sh).card*(e+e))) ?_ ?_
  · refine either_count (Trouble sh (amp 0.1 X))
      (fun v => Z v ∨ ∃ i ∈ wide sh, Extreme sh i v ∨ f v i)
      (fun B hb h => hd P F b sh _ (hb.trans hA) fun _ hi => ⟨(he _ (hb hi)).1,h _ hi⟩)
      ?_ (fun v hv => not_clean (hA hv) (he _ hv).1 (he _ hv).2)
    intro B hb hh
    refine either_count Z (fun v => ∃ i ∈ wide sh, Extreme sh i v ∨ f v i)
      (fun V hv h => (hr P F b sh _ (hv.trans (hb.trans hA))).2.2 h) ?_ hh
    intro V hv hf
    refine cover_by _ hf ?_
    intro i hi U hu hg
    have hs := hu.trans (hv.trans (hb.trans hA))
    exact either_count (Extreme sh i) (fun v => f v i)
      (fun C hc => (hr P F b sh _ (hc.trans hs)).1 i hi)
      (fun C hc => (hr P F b sh _ (hc.trans hs)).2.1 i hi) hg
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
    have hh := mul_le_mul_of_nonneg_right hw hw'
    unfold e at *
    linarith only [hh]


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

theorem vec_product (hs : s ∈ P ×ˢ P) : vec s ∈ P-P :=
  sub_mem_sub (mem_product.mp hs).2 (mem_product.mp hs).1

theorem general_off (hs : s ∈ P.offDiag) : s ∈ P ×ˢ P :=
  mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩

theorem product_off : P.offDiag ⊆ P ×ˢ P := fun _ h => general_off h

theorem vec_expr (s : Segment) : s.1 + vec s = s.2 := by rw [vec,add_sub_cancel]

theorem vec_mem' (hs : s ∈ P.offDiag) : vec s ∈ P-P := vec_product (general_off hs)

theorem vec_card (h : D ⊆ P ×ˢ P) (ha : ∀ s ∈ D, vec s ∈ A) :
    (D.card:ℝ) ≤ P.card * (A.card:ℝ) := by
  have hi : Set.InjOn (fun s : Segment => (s.1,vec s)) (D : Set Segment) := by
    intro s _ t _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext h₁ (by rw [← vec_expr s,← vec_expr t,h₁,h₂])
  have hm : Set.MapsTo (fun s : Segment => (s.1,vec s)) (D : Set Segment)
      (P ×ˢ A : Finset Segment) := fun s hs => mem_product.mpr ⟨(mem_product.mp (h hs)).1,ha _ hs⟩
  exact_mod_cast (card_le_card_of_injOn _ hm hi).trans_eq (card_product P A)

theorem transfer_vec (h : D ⊆ P.offDiag) (p : ℂ → Prop) (hp : ∀ s ∈ D, p (vec s))
    (hb : ∀ A ⊆ P-P, (∀ v ∈ A, v ≠ 0 ∧ p v) → (A.card:ℝ) ≤ C * P.card) :
    (D.card:ℝ) ≤ C * (P.card:ℝ)^2 := by
  have hs : D.image vec ⊆ P-P := image_subset_iff.mpr fun _ hs => vec_mem' (h hs)
  have hh := hb _ hs (by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact ⟨vec_ne_zero (h ht),hp _ ht⟩)
  exact ((vec_card (h.trans product_off) (fun _ ht => mem_image_of_mem vec ht)).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans_eq (by ring)

theorem clean_pairs :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P.offDiag → (∀ s ∈ D, ¬ Clean sh (vec s)) →
        (D.card:ℝ) ≤ dust 0.008 X * (P.card:ℝ)^2 := by
  filter_upwards [clean_discard] with X h
  exact fun P F b sh D hd he => transfer_vec hd _ he (h _ _ _ sh)

theorem defective_pairs :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : Scene P F b X)
      (D : Finset Segment), D ⊆ P.offDiag → (∀ s ∈ D, Trouble sh (amp 1 X) (vec s)) →
        (D.card:ℝ) ≤ dust 0.38 X * (P.card:ℝ)^2 := by
  filter_upwards [defect_loss (a := 1) (d := 0.38)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with X h
  exact fun P F b sh D hd he => transfer_vec hd _ he (h _ _ _ sh)


end Initial

end Signal
end Erdos89.Rotation

end

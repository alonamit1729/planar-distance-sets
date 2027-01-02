module

public import Erdos89.PowerSaving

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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

open Growth Counting
namespace Batch

def trials (H x : ℝ) := ⌈H / exp (0.78*x)⌉₊

theorem trials_spec {x : ℝ} (hx : 0 ≤ x) (hh : exp (0.8*x) ≤ H)
    (hd : (F.degree:ℝ) ≤ exp (0.001*x)) (hX : exp x ≤ X) :
    let n := trials H x
    0 < n ∧ (n:ℝ) ≤ H+1 ∧ F.degree*H ≤ n*X ∧ n*exp (0.78*x) ≤ 2*H := by
  have hp := (exp_pos _).trans_le hh
  have h := Nat.le_ceil (H/exp (0.78*x))
  have h' : (trials H x:ℝ) < H/exp (0.78*x)+1 := Nat.ceil_lt_add_one (by positivity)
  have he : exp (0.78*x) ≤ H := (exp_le_exp.mpr (by linarith)).trans hh
  have hf : 1 ≤ exp (0.78*x) := one_le_exp (by positivity)
  have ht := (div_le_iff₀ (exp_pos _)).mp h
  change H ≤ trials H x * _ at ht
  refine ⟨Nat.cast_pos (α := ℝ) |>.mp ((div_pos hp (exp_pos _)).trans_le h),?_,?_,?_⟩
  · exact h'.le.trans (add_le_add_left (div_le_self hp.le hf) 1)
  · have hu : exp (0.001*x)*exp (0.78*x) ≤ X := by
      rw [← exp_add]
      exact (exp_le_exp.mpr (by linarith)).trans hX
    linarith only [mul_le_mul hd ht hp.le (exp_pos _).le,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (trials H x))]
  · linarith only [he,(lt_div_iff₀ (exp_pos _)).mp (show (trials H x:ℝ)-1 < H/exp (0.78*x)
      by linarith only [h'])]

theorem trial_range : ∀ᶠ x : ℝ in atTop, ∀ n m : ℕ, (n:ℝ) ≤ big 0.01 x+1 →
    (m:ℝ) ≤ exp (0.005*x) → 4*n*m+1 ≤ exp (exp (0.03*x)) := by
  filter_upwards [big_bound (by norm_num : (0:ℝ)<0.01) 0.005,
    big_pow (by norm_num : (0.01:ℝ)<0.03) 3,big_ge (by norm_num : (0:ℝ)<0.01) 10]
    with x hm he hb n m hn hk
  have ht := hk.trans hm
  refine le_trans ?_ he
  have hu : 4*n*m ≤ 4*(big 0.01 x+1)*big 0.01 x := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (big 0.01 x))]

theorem debit_rate : ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
    ∀ m : ℕ, (m:ℝ) ≤ exp (0.005*x) →
      debit F m (exp (0.03*x)) (exp (0.55*x)) ≤ exp (0.6*x) := by
  apply uniform_field (by norm_num)
  intro F hf
  apply uniform_nat (by norm_num)
  intro m hm
  unfold debit perFactor
  bounded_rate

end Batch


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

open Growth Counting
namespace Batch

theorem bonus_rate : ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
    ∀ X : ℝ, 0 ≤ X → X ≤ big 0.02 x → Counting.bonus F.K X ≤ exp (0.1*x) := by
  have ht : ∀ᶠ x : ℝ in atTop, (24+16*(1+exp (0.02*x)))*exp (0.001*x) ≤ exp (0.1*x) :=
    by rate_bound
  filter_upwards [ht] with x he F hd X hx hx'
  have hh : log (X+1) ≤ 1+exp (0.02*x) := by
    rw [log_le_iff_le_exp (by positivity),exp_add]
    have hh := big_one 0.02 x
    unfold big at hx' hh
    nlinarith [add_one_le_exp 1]
  refine le_trans ?_ he
  unfold Counting.bonus deg
  change (24+16*log (X+1))*F.degree ≤ _
  gcongr

theorem overhead_rate : ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
    overhead F.K + F.degree * (4 + 2*F.degree + (1+exp (0.01*x))) +
      (F.degree^2 + (3+2*(1:ℝ))*F.degree) + F.degree ≤ exp (0.1*x) := by
  apply uniform_field (by norm_num)
  intro F hf
  change ∀ᶠ x : ℝ in atTop, 128*(exp 8192+2)*(F x).degree + _ + _ + _ ≤ _
  bounded_rate

theorem charge_rate : ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
    Nonreal F → delta F.K ≤ big 0.01 x → ∀ n : ℕ, 0 < n → charge F n ≤ n*exp (0.2*x) := by
  have ht : ∀ᶠ x : ℝ in atTop, 2*exp (0.1*x) ≤ exp (0.2*x) := by rate_bound
  have hbr : ∀ᶠ x : ℝ in atTop, (24+16*(1+exp (0.02*x)))*exp (0.001*x) ≤ exp (0.1*x) :=
    by rate_bound
  filter_upwards [ht,hbr,overhead_rate, big_bound (by norm_num : (0:ℝ) < 0.01) 0.001,
    big_pow (by norm_num : (0.01:ℝ) < 0.02) 2,
    big_ge (by norm_num : (0:ℝ)<0.01) 4] with x ht hbonus he hx hb hh F hd hF hH n hn
  have hp : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  have hg : log (delta F.K+1) ≤ 1+exp (0.01*x) := by
    rw [log_le_iff_le_exp (by positivity),exp_add]
    unfold big at hh hH
    nlinarith [add_one_le_exp 1]
  have hu : loss F/2 ≤ big 0.02 x := by nlinarith [(loss_bounds hF).2]
  have hv : deg (base F) ≤ exp (0.001*x) := by linarith [dim_base hF,deg_pos (base F)]
  have hl : 0 ≤ loss F/2 := div_nonneg (loss_bounds hF).1 (by norm_num)
  have hlog : log (loss F/2+1) ≤ 1+exp (0.02*x) := by
    rw [log_le_iff_le_exp (by positivity),exp_add]
    have ha := big_one 0.02 x
    unfold big at hu ha
    nlinarith [add_one_le_exp 1]
  have hc : bonus (base F) (loss F/2) ≤ (24+16*(1+exp (0.02*x)))*exp (0.001*x) := by
    unfold bonus
    gcongr
    exact (deg_pos _).le
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := he F hd
  have hs : 0 ≤ overhead F.K := by unfold overhead; exact mul_nonneg (by positivity) (deg_pos _).le
  have hs' := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) F.degree)
  unfold charge tagCost expense
  have h₂ : (24+16*(1+exp (0.02*x)))*exp (0.001*x) ≤ exp (0.1*x) := hbonus
  have h₃ : (2:ℝ)*F.degree ≤ exp (0.1*x) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F.degree)
      (show 0 ≤ 4+2*(F.degree:ℝ)+(1+exp (0.01*x)) by positivity),
      sq_nonneg (F.degree:ℝ),Nat.cast_nonneg (α := ℝ) F.degree]
  linarith only [h₁,hs',hc,h₂,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₀), mul_le_mul_of_nonneg_right h₀ (exp_pos (0.1*x)).le]

end Batch


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

open Growth
namespace Batch

theorem effective : ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
    Nonreal F → exp (0.8*x) ≤ delta F.K → delta F.K ≤ big 0.01 x →
    ∀ m : ℕ, (m:ℝ) ≤ exp (0.005*x) → ∀ X : ℝ, exp x ≤ X → X ≤ big 0.02 x →
    ∀ (U : Finset ℂ) (B₀ : Ideal (𝓞 F.K)) (R₀ : ℂ → Finset (Place F.K)),
      Batch B₀ U R₀ m X 1 → Aligned F U → (U.card:ℝ) ≤ exp (X-exp (0.55*x)) := by
  have hs : ∀ᶠ x : ℝ in atTop, 2*(exp (0.6*x)+exp (0.1*x)) ≤ exp (1*x) := by rate_bound
  have ht : ∀ᶠ x : ℝ in atTop, 10*(exp (0.6*x)+exp (0.2*x)) < exp (0.78*x) := by rate_bound
  filter_upwards [eventually_ge_atTop 0,trial_range,debit_rate,bonus_rate,charge_rate,hs,ht]
    with x hx hk hd hb hc hs ht F hf hn hlo hhi m hm X hX hX' U B R q ha
  let n := trials (delta F.K) x
  obtain ⟨hn₀,hnu,hxh,hnh⟩ := trials_spec hx hlo hf hX
  have hv := hd F hf m hm
  have hp := hb F hf X ((exp_pos _).le.trans hX) hX'
  have hr := hc F hf hn hhi n hn₀
  refine q.saving (Y := exp (0.03*x)) hn ha (exp_pos _).le hn₀
    (hk n m (hnu.trans (by gcongr)) hm) ?_ hxh ?_
  · rw [one_mul] at hs
    linarith only [hv,hp,hs,hX]
  have hnp : (0:ℝ) < n := by exact_mod_cast hn₀
  change (n:ℝ)*_ ≤ _ at hnh
  change (n:ℝ)*_ + charge F n < _
  linarith only [hnh,hr,mul_lt_mul_of_pos_left ht hnp,mul_le_mul_of_nonneg_left hv hnp.le]

end Batch


end Descent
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

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

variable {R₀ R₁ : ℂ → Finset (Place F.K)}

open Growth

theorem weighted : ∀ᶠ x : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.001*x) →
    Nonreal F → exp (0.8*x) ≤ delta F.K → delta F.K ≤ big 0.01 x →
    ∀ m : ℕ, (m:ℝ) ≤ exp (0.005*x) →
    ∀ (U : Finset ℂ) (B₀ : Ideal (𝓞 F.K)) (R₀ : ℂ → Finset (Place F.K)),
      Aligned F U → (∀ u ∈ U, Profile B₀ u (R₀ u)) → (∀ u ∈ U, (R₀ u).card ≤ m) →
      (∀ u ∈ U, exp x ≤ price (R₀ u) ∧ price (R₀ u) ≤ big 0.01 x) →
        ∑ u ∈ U, exp (-price (R₀ u)) ≤ exp (-exp (0.5*x)) := by
  have hrate : ∀ᶠ x : ℝ in atTop, exp (0.02*x) + 1 + exp (0.5*x) ≤ exp (0.55*x) :=
    by rate_bound
  filter_upwards [Batch.effective,hrate,big_ge (by norm_num : (0:ℝ)<0.01) 3,
    big_pow (by norm_num : (0.01:ℝ)<0.02) 2]
    with x he hr h₀ hp F hf hn hlo hhi m hm U B R ha hd hc hb
  let f (u : ℂ) := ⌈price (R u)⌉₊
  let I := range (⌈big 0.01 x⌉₊+1)
  have ht : (I.card:ℝ) ≤ big 0.02 x := by
    rw [show I = range _ from rfl,card_range,Nat.cast_add,Nat.cast_one]
    nlinarith [Nat.ceil_lt_add_one ((by norm_num : (0:ℝ) ≤ 3).trans h₀)]
  have hs : ∀ u ∈ U, f u ∈ I :=
    fun u hu => mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono (hb _ hu).2))
  refine (sum_fiber_bound hs (v := fun _ => exp (1-exp (0.55*x))) ?_).trans ?_
  swap
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
    rw [big,← exp_add,exp_le_exp]
    linarith
  intro j hj
  let V := U.filter (fun u => f u = j)
  rcases V.eq_empty_or_nonempty with hh|⟨v,hv⟩
  · change ∑ u ∈ V, _ ≤ _
    rw [hh,sum_empty]
    exact (exp_pos _).le
  have hl (u) (hu : u ∈ V) : (j:ℝ)-1 ≤ price (R u) ∧ price (R u) ≤ j := by
    have hf : ⌈price (R u)⌉₊ = j := (mem_filter.mp hu).2
    rw [← hf]
    exact ⟨by linarith [Nat.ceil_lt_add_one (price_nonneg (R u))],Nat.le_ceil _⟩
  have hvu : V ⊆ U := filter_subset _ _
  have hX := (hb v (hvu hv)).1.trans (hl v hv).2
  have hu : (j:ℝ) ≤ big 0.02 x := by
    refine le_trans ?_ ht
    exact Nat.cast_le.mpr ((mem_range.mp hj).le.trans_eq (card_range _).symm)
  have hcard := he F hf hn hlo hhi m hm j hX hu V B R
    ⟨fun u h => hd _ (hvu h),fun u h => hc _ (hvu h),hl,
      fun u h v h' => ha.close (hvu h) (hvu h')⟩ (fun u h v h' => ha _ (hvu h) _ (hvu h'))
  refine (sum_le_card_nsmul V _ (exp (1-j)) fun u hu => exp_le_exp.mpr
    (by linarith [(hl u hu).1])).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring


end Descent
end Erdos89.Rotation

end

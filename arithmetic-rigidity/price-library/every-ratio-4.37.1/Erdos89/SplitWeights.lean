module

public import Erdos89.EnergyFloor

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

theorem clear_frac (hx : x ∈ F.K) :
    ∃ v w : 𝓞 F.K, v ≠ 0 ∧ F.evalC w = x * F.evalC v := by
  obtain ⟨w,v,hv,he⟩ := IsFractionRing.div_surjective (𝓞 F.K) (pick F x)
  have hn := nonZeroDivisors.ne_zero hv
  refine ⟨v,w,hn,(div_eq_iff (eval_ne hn)).mp ?_⟩
  exact (congrArg F.K.subtype he).trans (pick_spec hx)

theorem step_conj (hx : x ∈ F.K) (hn : x ≠ 0) (p : Place F.K) :
    step F (conj x) p = step F x (F.mirror.act p) := by
  obtain ⟨v,w,hv,he⟩ := clear_frac hx
  have hw : w ≠ 0 := fun h => mul_ne_zero hn (eval_ne hv) (by rw [← he,h,map_zero])
  have hf : F.evalC (F.flip w) = conj x * F.evalC (F.flip v) := by
    rw [F.eval_flip,F.eval_flip,he,map_mul]
  rw [step_eq (F.stable x hx) ((map_ne_zero _).mpr hn) (flip_ne hv) hf,
    step_eq hx hn hv he,ord_flip hw,ord_flip hv]

def reflectPlace (F : StableField) (o : Bool) (p : Place F.K) := if o then F.mirror.act p else p

theorem reflect_inv (F : StableField) (o : Bool) :
    Function.Involutive (reflectPlace F o) := by
  intro p
  cases o
  · rfl
  exact F.mirror.inv _

theorem twist_mem (hx : x ∈ F.K) (o : Bool) : twist o x ∈ F.K := by
  cases o
  · exact hx
  exact F.stable _ hx

theorem twist_ne (hx : x ≠ 0) (o : Bool) : twist o x ≠ 0 := by
  cases o
  · exact hx
  exact (map_ne_zero (starRingEnd ℂ)).mpr hx

theorem step_twist (hx : x ∈ F.K) (hn : x ≠ 0) (o : Bool) (p : Place F.K) :
    step F (twist o x) p = step F x (reflectPlace F o p) := by
  cases o
  · rfl
  exact step_conj hx hn p

theorem move_mem (rm : Room P F H) (hc : c ∈ All P) (o : Bool) : (move o c).u ∈ F.K := by
  obtain ⟨h,h',_⟩ := mem_comparisons.mp hc
  have he : (move o c).u = vec c.2 / twist o (vec c.1) :=
    (eq_div_iff (twist_ne (vec_ne_zero h) o)).mpr (send_vec o hc).symm
  rw [he]
  exact F.K.div_mem (vec_in rm (off_sub _ h')) (twist_mem (vec_in rm (off_sub _ h)) _)

theorem step_move (rm : Room P F H) (hc : c ∈ All P) (o : Bool) (p : Place F.K) :
    step F (move o c).u p = step F (vec c.2) p - step F (vec c.1) (reflectPlace F o p) := by
  have h := (mem_comparisons.mp hc).1
  have hn := vec_ne_zero h
  have hm := vec_in rm (off_sub _ h)
  rw [send_vec o hc,step_mul (move_mem rm hc o) (twist_mem hm o) (nz_of_unit (unit_move o hc))
    (twist_ne hn o),step_twist hm hn,add_sub_cancel_right]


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

/-- The count at a prime of the denominator of a multiplier. -/
def debt (F : StableField) (u : ℂ) (p : Place F.K) : ℕ :=
  if step F u p < 0 then 1 else 0

def score (F : StableField) (s : Segment) (p : Place F.K) : ℕ :=
  if Hit F s p then 1 else 0

def marked (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :=
  S₀.filter fun p => step F u p < 0

def Zed (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :=
  (0.25:ℝ)^(marked F S₀ u).card

theorem zed_pos (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :
    0 < Zed F S₀ u := by unfold Zed; positivity

theorem zed_le (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :
    Zed F S₀ u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem reflect_sum {M : Type} [AddCommMonoid M] (hp : Paired F S₀) (o : Bool)
    (f : Place F.K → M) : ∑ p ∈ S₀, f (reflectPlace F o p) = ∑ p ∈ S₀, f p := by
  have hm : ∀ p ∈ S₀, reflectPlace F o p ∈ S₀ := by
    intro p h
    cases o
    · exact h
    exact hp.stable _ h
  exact sum_bij' (fun p _ => reflectPlace F o p) (fun p _ => reflectPlace F o p) hm hm
    (fun p _ => reflect_inv ..) (fun p _ => reflect_inv ..) (fun p _ => rfl)

theorem card_marked (hp : Paired F S₀) (o : Bool) (u : ℂ) :
    (marked F S₀ u).card = ∑ p ∈ S₀, debt F u (reflectPlace F o p) := by
  rw [reflect_sum hp,marked,card_filter]
  rfl

theorem score_step (hn : vec s ≠ 0) (p : Place F.K) :
    score F s p = if 1 ≤ step F (vec s) p then 1 else 0 := by
  simp [score,Hit,hn]

theorem score_balance {i j k l : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (he : i+j = k+l) (hs : ¬(1 ≤ i ∧ 1 ≤ j)) (ht : ¬(1 ≤ k ∧ 1 ≤ l)) :
    ((if 1 ≤ i then 1 else 0) : ℕ) =
      (if k-i < 0 then 1 else 0) + (if l-i < 0 then 1 else 0) ∧
    ((if 1 ≤ l then 1 else 0) : ℕ) =
      (if k-i < 0 then 1 else 0) + (if k-j < 0 then 1 else 0) := by
  split_ifs <;> omega

theorem score_pair (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Nonreal F) (hc : c ∈ All P) (hs : Single F S₀ c.1) (ht : Single F S₀ c.2)
    (hp : p₀ ∈ S₀) :
    score F c.1 p₀ =
      debt F (move false c).u p₀ + debt F (move true c).u (F.mirror.act p₀) ∧
    score F c.2 (F.mirror.act p₀) =
      debt F (move false c).u p₀ + debt F (move true c).u p₀ := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
  have h := (hr p₀ hp).1
  have h' : Y < log (primeSize (F.mirror.act p₀)) := by rwa [F.mirror.size]
  have h₃ := vec_ne_zero h₁
  have h₄ := vec_ne_zero h₂
  have ha := hs _ hp
  have hb := ht _ hp
  simp only [Double,Hit,h₃,h₄,false_or] at ha hb
  simp only [score_step h₃,score_step h₄,debt,step_move rm hc,reflectPlace,Bool.false_eq_true,
    if_false,if_true,F.mirror.inv _]
  exact score_balance (step_nonneg rm hy (off_sub _ h₁) h₃ h)
    (step_nonneg rm hy (off_sub _ h₁) h₃ h')
    (step_nonneg rm hy (off_sub _ h₂) h₄ h)
    (step_nonneg rm hy (off_sub _ h₂) h₄ h') (by_length rm hf hc _) ha hb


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

theorem charge_source (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Nonreal F) (hc : c ∈ All P) (hs : Single F S₀ c.1) (ht : Single F S₀ c.2)
    (hp : p₀ ∈ S₀) (o : Bool) :
    score F c.1 p₀ =
      debt F (move o c).u (reflectPlace F o p₀) + debt F (move (!o) c).u (reflectPlace F (!o) p₀) := by
  have he := (score_pair rm hy hr hf hc hs ht hp).1
  cases o
  · exact he
  rw [add_comm]; exact he

theorem count_hits (F : StableField) (S₀ : Finset (Place F.K)) (s : Segment) :
    (hitList F S₀ s).card = ∑ p ∈ S₀, score F s p := card_filter _ _

theorem allocation (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hp : Paired F S₀) (hf : Nonreal F) (hc : c ∈ All P)
    (hs : Single F S₀ c.1) (ht : Single F S₀ c.2) (o : Bool) :
    amount F S₀ c = Zed F S₀ (move o c).u * Zed F S₀ (move (!o) c).u := by
  have h₁ : (hitList F S₀ c.1).card =
      (marked F S₀ (move false c).u).card + (marked F S₀ (move true c).u).card := by
    rw [count_hits,card_marked hp false,card_marked hp true (move true c).u,← sum_add_distrib]
    exact sum_congr rfl fun _ h => (score_pair rm hy hr hf hc hs ht h).1
  have h₂ : (hitList F S₀ c.2).card =
      (marked F S₀ (move false c).u).card + (marked F S₀ (move true c).u).card := by
    rw [count_hits,← reflect_sum hp true,card_marked hp false,
      card_marked hp false (move true c).u,← sum_add_distrib]
    exact sum_congr rfl fun _ h => (score_pair rm hy hr hf hc hs ht h).2
  rw [amount,value_eq,value_eq,h₁,h₂,← mul_pow,show (1-0.5:ℝ)*(1-0.5) = 0.25 by norm_num,pow_add]
  cases o
  · rfl
  rw [mul_comm]
  rfl

theorem unpaid (rm : Room P F H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hp : Paired F S₀) (hf : Nonreal F) (hc : c ∈ All P)
    (hs : Single F S₀ c.1) (ht : Single F S₀ c.2) (o : Bool)
    (hb : T₀ ⊆ S₀) (hm : ∀ p ∈ T₀, step F (move o c).u (reflectPlace F o p) = 0) :
    Zed F S₀ (move (!o) c).u ≤ value F 0.75 T₀ c.1 := by
  rw [Zed,value_eq,show (1:ℝ)-0.75 = 0.25 by norm_num]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [count_hits,card_marked hp (!o)]
  refine (sum_le_sum (s:=T₀) (g:=fun p => debt F (move (!o) c).u (reflectPlace F (!o) p))
    ?_).trans (sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => Nat.zero_le _)
  intro p h
  rw [charge_source rm hy hr hf hc hs ht (hb h) o]
  have he : debt F (move o c).u (reflectPlace F o p) = 0 := by
    rw [debt,hm _ h,if_neg (lt_irrefl _)]
  rw [he,zero_add]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

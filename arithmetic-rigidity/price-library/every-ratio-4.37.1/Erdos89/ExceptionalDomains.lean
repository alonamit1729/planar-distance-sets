module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.DenominatorSum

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

theorem exp_degree_bound (F : StableField) (hx : 0 ≤ X) :
    (2*(X+1+3)+1)^F.degree * (2*exp 1+1)^F.degree ≤
      exp (20*(F.degree:ℝ)^2 + X/2) := by
  let d := (F.degree:ℝ)
  have hd : 1 ≤ d := dim_one F
  have hp : 0 < d := by linarith
  have ht : 0 ≤ X/(2*d) := by positivity
  have h₁ : 2*(X+1+3)+1 ≤ exp (10*d + X/(2*d)) := by
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (X/(2*d))) (exp_pos (10*d)).le
    have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp (10*d))
      (show 0 ≤ X/(2*d)+1 by positivity)
    rw [exp_add]
    have he : d*(X/(2*d)) = X/2 := by field_simp
    linarith
  have h₂ : 2*exp 1+1 ≤ exp (10*d) := by
    refine le_trans ?_ (exp_le_exp.mpr (by linarith : 1+2 ≤ 10*d))
    rw [exp_add]
    nlinarith [add_one_le_exp 2,add_one_le_exp 1,exp_pos 1]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ F.degree)
    (pow_le_pow_left₀ (by positivity) h₂ F.degree) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : d*(X/(2*d)) = X/2 := by field_simp
  change d * (10*d + X/(2*d)) + d*(10*d) ≤ 20*d^2+X/2
  linarith

theorem degree_slice (hu : ∀ u ∈ U, Angle F u)
    (hh : ∀ u ∈ U, ∀ v ∈ U, denom F u = denom F v) (k : ℕ)
    (hk : ∀ u ∈ U, ⌊expansion F u⌋₊ = k) :
    ∑ u ∈ U, exp (-expansion F u) ≤
      exp (20*(F.degree:ℝ)^2) * exp (-(1/2)) ^ k := by
  have hf : ∀ u ∈ U, ∀ σ, |logs F u σ - 0| ≤ k+1 := by
    intro u h σ
    rw [sub_zero,← hk _ h]
    exact ((hu _ h).logs_le σ).trans (Nat.lt_floor_add_one _).le
  have hc : (U.card:ℝ) ≤ exp (20*(F.degree:ℝ)^2 + k/2) := by
    refine le_trans ?_ (exp_degree_bound F (Nat.cast_nonneg k))
    refine count_by (fun u h => mem_image_of_mem (Rotation.flags F) h)
      (flags_card (by positivity) hf) (by positivity) ?_
    intro A ha he
    refine order_flag_size (fun _ h => ⟨(hu _ (ha h)).field,(hu _ (ha h)).ne⟩) ?_ he
    exact fun _ h _ h' => (hu _ (ha h)).rates (hu _ (ha h')) (hh _ (ha h) _ (ha h'))
  calc
    _ ≤ ∑ _u ∈ U, exp (-(k:ℝ)) := sum_le_sum fun u h => by
      rw [← hk _ h]; exact exp_le_exp.mpr (neg_le_neg (Nat.floor_le (expansion_nn ..)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      linarith

theorem angle_sum (hu : ∀ u ∈ U, Angle F u)
    (hh : ∀ u ∈ U, ∀ v ∈ U, denom F u = denom F v) :
    ∑ u ∈ U, exp (-expansion F u) ≤ exp (20*(F.degree:ℝ)^2+2) := by
  let f (u : ℂ) := ⌊expansion F u⌋₊
  let m := U.sup f + 1
  have hf : ∀ u ∈ U, f u ∈ range m := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  rw [← sum_fiberwise_of_maps_to hf]
  have hb : 1/(exp (1/2)-1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [add_one_le_exp (1/2)] : 0 < exp (1/2)-1)]
    linarith [add_one_le_exp (1/2)]
  calc
    _ ≤ ∑ j ∈ range m, exp (20*(F.degree:ℝ)^2) * exp (-(1/2)) ^ j :=
      sum_le_sum fun k _ => degree_slice (fun u h => hu _ (mem_filter.mp h).1)
        (fun u h v h' => hh _ (mem_filter.mp h).1 _ (mem_filter.mp h').1)
        k (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := by
      rw [← mul_sum,exp_add]
      exact mul_le_mul_of_nonneg_left
        ((geo_bound (by norm_num : (0:ℝ) < 1/2) m).trans (exp_le_exp.mpr hb)) (exp_pos _).le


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

def discount (S₀ : Finset (Place F.K)) (a : ℝ) (u : ℂ) :=
  a ^ (marked F S₀ u).card

def summand (S₀ : Finset (Place F.K)) (a b : ℝ) (u : ℂ) :=
  discount S₀ a u * exp (b * markedVol F S₀ u) * exp (-charge F u)

theorem summand_nn (ha : 0 ≤ a) (S₀ : Finset (Place F.K)) (b : ℝ) (u : ℂ) :
    0 ≤ summand S₀ a b u := by unfold summand discount; positivity

theorem summand_eq (hu : Angle F u) (S₀ : Finset (Place F.K)) (a b : ℝ) :
    summand S₀ a b u = weight S₀ a b (denom F u).val * exp (-expansion F u) := by
  rw [weight,marked_eq hu,summand,discount,markedVol,charge,neg_add,exp_add]
  ring

theorem sum_multipliers :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t → ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 →
      ∀ {U : Finset ℂ}, (∀ u ∈ U, Angle F u ∧ logN (denom F u).val ≤ 2*L P.card) →
      ∑ u ∈ U, summand (tests P F t) a (parameter t) u ≤
        big 2 t * L P.card * model (1-a) (tests P F t) := by
  have ht : ∀ᶠ t : ℝ in atTop, 20*(t^3)^2 + 2 + exp (1*t) ≤ exp (2*t) := by rate_bound
  filter_upwards [sum_weights,ht] with t he ht P F ctx a ha ha' U hu
  let f (u : ℂ) := (denom F u).val
  let S₀ := tests P F t
  have hs : ∀ I ∈ U.image f, I ≠ 0 ∧ logN I ≤ 2*L P.card := by
    intro I hi
    obtain ⟨u,h,rfl⟩ := mem_image.mp hi
    exact ⟨nz _,(hu _ h).2⟩
  have hh := he ctx ha ha' hs
  rw [← sum_fiberwise_of_maps_to (fun u h => mem_image_of_mem (s:=U) f h)]
  calc
    _ ≤ ∑ I ∈ U.image f, exp (20*(F.degree:ℝ)^2+2)*weight S₀ a (parameter t) I := by
      apply sum_le_sum
      intro I _
      let B := U.filter fun u => f u = I
      have h₁ : ∀ u ∈ B, Angle F u := fun _ h => (hu _ (mem_filter.mp h).1).1
      have h₂ : ∀ u ∈ B, f u = I := fun _ h => (mem_filter.mp h).2
      have hb := angle_sum h₁ (fun _ h _ h' => Subtype.ext ((h₂ _ h).trans (h₂ _ h').symm))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (weight_nn ha _ _ _))
      rw [Finset.sum_mul]
      exact le_of_eq (sum_congr rfl fun u h => by
        rw [summand_eq (h₁ _ h),mul_comm (exp (-expansion F u)),← h₂ u h])
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
      rw [← mul_assoc,← mul_assoc]
      have hl : exp (20*(F.degree:ℝ)^2+2) * big 1 t ≤ big 2 t := by
        rw [big,big,← exp_add,exp_le_exp]
        refine le_trans ?_ ht
        gcongr
        exact ctx.deg
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl ctx.Lpos.le)
        (model_pos ..).le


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

def pairs (o : Bool) (P : Finset ℂ) := P.image (twist o) ×ˢ P

theorem pairs_sub (o : Bool) (P : Finset ℂ) : pairs o P ⊆ pool o P ×ˢ pool o P :=
  fun _ hs => mem_product.mpr ⟨mem_union_right _ (mem_product.mp hs).1,
    mem_union_left _ (mem_product.mp hs).2⟩

theorem pairs_card (o : Bool) (P : Finset ℂ) : (pairs o P).card = P.card^2 := by
  rw [pairs,card_product,card_image_of_injective _ (twist_iso o).injective,sq]

theorem pairs_pop (o : Bool) (P : Finset ℂ) (g : Motion) :
    Motion.pop (pairs o P) g = Spin.freq o P g := by
  let f (x : ℂ) := (twist o x,send o g x)
  have hf : Function.Injective f := fun _ _ h => (twist_iso o).injective (congrArg Prod.fst h)
  have he : matchesOf (pairs o P) g = (dom o P g).image f := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      obtain ⟨h₁,h₂⟩ := mem_product.mp hs
      obtain ⟨x,hx,hx'⟩ := mem_image.mp h₁
      have ht : send o g x = s.2 := by rw [send,hx',he]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ht.symm ▸ h₂⟩,Prod.ext hx' ht⟩
    intro hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,hx'⟩,rfl⟩
  rw [Motion.pop,he,card_image_of_injective _ hf]
  rfl

theorem freq_sum (o : Bool) (P : Finset ℂ) (hh : ∀ g ∈ Γ, g.u = u) :
    ∑ g ∈ Γ, (Spin.freq o P g:ℝ) ≤ (P.card:ℝ)^2 := by
  simpa only [pairs_pop,pairs_card,Nat.cast_pow] using pop_first_moment (pairs o P) Γ u hh

theorem weighted_first (o : Bool) (P : Finset ℂ) (Γ : Finset Motion) {w : ℂ → ℝ}
    (hw : ∀ u, 0 ≤ w u) :
    ∑ g ∈ Γ, w g.u * (Spin.freq o P g:ℝ) ≤
      (∑ u ∈ Γ.image Motion.u, w u)*(P.card:ℝ)^2 := by
  rw [← sum_fiberwise_of_maps_to (fun g h => mem_image_of_mem (s:=Γ) Motion.u h),Finset.sum_mul]
  apply sum_le_sum
  intro u _
  let B := Γ.filter fun g => g.u = u
  have h : ∀ g ∈ B, g.u = u := fun _ h => (mem_filter.mp h).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (freq_sum o P h) (hw u))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun g hg => by rw [h _ hg])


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

structure Live (P : Finset ℂ) (F : StableField) (o : Bool) (g : Motion) : Prop where
  angle : Angle F g.u
  freq : 2 ≤ Spin.freq o P g

def Exceptional (P : Finset ℂ) (F : StableField) (θ : ℝ) (o : Bool) (g : Motion) :=
  exp (10*θ) < gap F P g.u (Spin.freq o P g) ∨ 1 < markedVol F (tests P F θ) g.u

theorem ordinary (h : ¬Exceptional P F θ o g) :
    EFactor F P θ g.u (Spin.freq o P g) ≤ exp 2 := by
  unfold Exceptional at h
  push Not at h
  rw [EFactor,exp_le_exp,excess,max_eq_left (sub_nonpos.mpr h.1)]
  linarith [h.2]

theorem suppression (d : ℝ) (hs : 0 ≤ X) (hb : 0 ≤ b)
    (h : d ≤ 0 ∨ (d ≤ exp (10*θ)/2 ∧ (exp (10*θ) < X ∨ 1 < b))) :
    d + 5*(excess θ X + 2*b) ≤ X + parameter θ*b := by
  have hh : 5*excess θ X ≤ X/2 := by
    unfold excess
    rcases le_total 0 (X-exp (10*θ)) with h|h
    · rw [max_eq_right h]; linarith [exp_pos (10*θ)]
    rw [max_eq_left h]; linarith
  unfold parameter
  rcases h with h|⟨h,h'|h'⟩ <;> nlinarith [exp_pos (10*θ)]

theorem damp (ctx : Conditions P F θ) (ha : 0 ≤ a) (hl : Live P F o g)
    (hd : d ≤ 0 ∨ (d ≤ exp (10*θ)/2 ∧ Exceptional P F θ o g)) :
    let S₀ := tests P F θ
    let k := Spin.freq o P g
    discount S₀ a g.u * (k:ℝ)^2 * EFactor F P θ g.u k ^ 5 ≤
      (P.card * exp (15*exp (3*θ)^2-d)) * (summand S₀ a (parameter θ) g.u * k) := by
  intro S₀ k
  have h₁ := suppression d (gap_nonneg F P g.u k) (marked_nn F S₀ g.u) hd
  have hb := freq_cost ctx.room hl.angle hl.freq
  have h₂ : (k:ℝ) * EFactor F P θ g.u k ^ 5 ≤ P.card *
      exp (15*exp (3*θ)^2-d) * exp (parameter θ * markedVol F S₀ g.u) * exp (-charge F g.u) := by
    refine (mul_le_mul_of_nonneg_right hb (by unfold EFactor; positivity)).trans ?_
    rw [EFactor,← exp_natCast_mul 5 _,mul_assoc,← exp_add,mul_assoc,mul_assoc,← exp_add,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    push_cast
    unfold S₀ k at *
    linarith only [h₁]
  have h₃ : 0 ≤ discount S₀ a g.u * (k:ℝ) := by unfold discount; positivity
  rw [summand]
  linarith only [mul_le_mul_of_nonneg_left h₂ h₃]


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

def base (P : Finset ℂ) := L P.card * P.card^3

theorem base_pos (ctx : Conditions P F θ) : 0 < base P :=
  mul_pos ctx.Lpos (pow_pos ctx.npos _)

def priceOf (P : Finset ℂ) (F : StableField) (θ a : ℝ) (o : Bool) (g : Motion) :=
  discount (tests P F θ) a g.u * (Spin.freq o P g:ℝ)^2 * EFactor F P θ g.u (Spin.freq o P g)^5

theorem all_domains :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a : ℝ}
      {o : Bool} {Γ : Finset Motion} {d : ℝ},
      Conditions P F t → 0 ≤ a → a ≤ 1 → (∀ g ∈ Γ, Live P F o g) →
      (∀ g ∈ Γ, d ≤ 0 ∨ (d ≤ exp (10*t)/2 ∧ Exceptional P F t o g)) →
      ∑ g ∈ Γ, priceOf P F t a o g ≤
        base P * model (1-a) (tests P F t) * exp (exp (8*t)-d) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 15*exp (3*t)^2 + exp (2*t) ≤ exp (8*t) := by rate_bound
  filter_upwards [h₁,abundant,sum_multipliers] with t h₁ h₂ h₃ P F a o Γ d ctx ha ha' hh hd
  have hl : ∀ u ∈ Γ.image Motion.u, Angle F u ∧ logN (denom F u).val ≤ 2*L P.card := by
    intro u h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    have hv := hh g hg
    exact ⟨hv.angle,denom_limit ctx.room (h₂ ctx).scale.ample hv.angle hv.freq⟩
  have h₄ := h₃ ctx ha ha' hl
  let S₀ := tests P F t
  let w := summand S₀ a (parameter t)
  have h₅ := (weighted_first o P Γ (w:=w) (summand_nn ha _ _)).trans
    (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))
  have hm := model_pos (1-a) S₀
  have hp := ctx.Lpos
  have hp' := ctx.npos
  calc
    _ ≤ ∑ g ∈ Γ, P.card*exp (15*exp (3*t)^2-d)*(w g.u*Spin.freq o P g) :=
      sum_le_sum fun g hg => damp ctx ha (hh _ hg) (hd _ hg)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans ?_
      have he : exp (15*exp (3*t)^2-d)*big 2 t ≤ exp (exp (8*t)-d) := by
        rw [big,← exp_add,exp_le_exp]; linarith
      unfold base
      unfold S₀ at hm
      linarith only [mul_le_mul_of_nonneg_right he
        (by positivity : 0 ≤ L P.card * P.card^3 * model (1-a) (tests P F t))]

theorem exceptional_domains :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a : ℝ}
      {o : Bool} {Γ : Finset Motion},
      Conditions P F t → 0 ≤ a → a ≤ 1 → (∀ g ∈ Γ, Live P F o g) →
      (∑ g ∈ Γ, priceOf P F t a o g ≤ base P * model (1-a) (tests P F t) * big 8 t) ∧
      (∑ g ∈ Γ with Exceptional P F t o g, priceOf P F t a o g ≤
        base P * model (1-a) (tests P F t) * dust 9 t) := by
  have ht : ∀ᶠ t : ℝ in atTop, 2*(exp (8*t)+exp (9*t)) ≤ exp (10*t) := by rate_bound
  filter_upwards [ht,all_domains] with t ht h P F a o Γ ctx ha ha' hl
  constructor
  · simpa only [sub_zero,big] using h ctx ha ha' hl (d:=0) (fun _ _ => Or.inl le_rfl)
  have he := h ctx ha ha' (o:=o) (Γ:=Γ.filter (Exceptional P F t o))
    (fun _ hg => hl _ (mem_filter.mp hg).1)
    (d:=exp (10*t)/2) (fun _ hg => Or.inr ⟨le_rfl,(mem_filter.mp hg).2⟩)
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_pos (base_pos ctx) (model_pos ..)).le)


end Tilted

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

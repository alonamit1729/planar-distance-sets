module

public import Erdos89.BoxRegion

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

theorem patch_cross (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (σ : F.K →+* ℂ) (i : Key) :
    let U := patch P (embAt σ) (width P F H X) i
    ((cross U P).card:ℝ) ≤
      16*C*L P.card*P.card^2*exp (-X/4)*U.card := by
  intro U
  have hx : √((U.card:ℝ)*P.card) ≤ P.card*exp (-X/4) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h₁ : (U.card:ℝ) ≤ P.card * exp (-X/4 + -X/4) :=
      (thin_patch rm hp hl σ i).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))
    rw [exp_add] at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  have hL : 0 ≤ L P.card := by nlinarith
  refine (hC.cross_bound hc (show U ⊆ P from filter_subset _ _) (Subset.refl P)).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)

theorem close_pairs_at (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (σ : F.K →+* ℂ) (hs : S ⊆ all P) (hd : ∀ c ∈ S, ‖embAt σ (vec c.1)‖ ≤ width P F H X) :
    (S.card:ℝ) ≤ 144*C*Tilted.base P*exp (-X/4) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  have hh : ∀ c ∈ S, ∃ i ∈ I, c ∈ cross (U i) P := by
    intro c h
    obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp (hs h)
    have hx := hd _ h
    obtain ⟨hx₁,hx₂,hn⟩ := mem_offDiag.mp h₁
    rw [vec,embAt_sub _ (rm.field hx₂) (rm.field hx₁),norm_sub_rev] at hx
    obtain ⟨i,hi,hu⟩ := patch_cover (width_pos ..) (off_sub _ h₁) hx
    exact ⟨i,hi,mem_cross.mpr ⟨mem_offDiag.mpr ⟨(mem_product.mp hu).1,
      (mem_product.mp hu).2,hn⟩,h₂,h₃⟩⟩
  let m := 16*C*L P.card*P.card^2*exp (-X/4)
  have hL : 0 ≤ L P.card := by nlinarith
  have hm : 0 ≤ m := by unfold m; positivity
  refine (cover_sum (fun c i => c ∈ cross (U i) P) hh (fun i => m*(U i).card)
    (fun i _ _ _ h => (Nat.cast_le.mpr (card_le_card (fun _ ha => h _ ha))).trans
      (patch_cross hC hc rm hp hl hX σ i))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (patch_sum ..) hm).trans_eq ?_
  unfold m Tilted.base; ring


end Obstruction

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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

theorem close_pairs (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (hs : S ⊆ all P) (hd : ∀ c ∈ S, Close F H X P c.1) :
    (S.card:ℝ) ≤ F.degree*(144*C*Tilted.base P*exp (-X/4)) := by
  have he : ∀ c ∈ S, ∃ σ ∈ (univ : Finset (F.K →+* ℂ)),
      ‖embAt σ (vec c.1)‖ ≤ width P F H X := by
    intro c h
    obtain ⟨σ,hσ⟩ := hd _ h
    exact ⟨σ,mem_univ _,hσ⟩
  refine (cover_sum _ he (fun _ => 144*C*Tilted.base P*exp (-X/4))
    (fun σ _ _ h hh => close_pairs_at hC hc rm hp hl hX σ (h.trans hs) hh)).trans_eq ?_
  rw [sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  rfl

structure Calibrated (n : ℕ) (θ q C : ℝ) : Prop extends Large n q C where
  lower : 1000000*θ ≤ q
  upper : q ≤ 2000000*θ

theorem ceiling_scale (ht : 1 ≤ θ) (hn : n = ⌈big 100000000 θ⌉₊) :
    1000000*θ ≤ W n/100 ∧ W n/100 ≤ 2000000*θ := by
  have h₁ : big 100000000 θ ≤ n := hn.symm ▸ (Nat.le_ceil _)
  have h₂ : (n:ℝ) ≤ big 100000000 θ + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one (exp_pos _).le).le
  have h₃ : 1 ≤ big 100000000 θ := one_le_exp_iff.mpr (exp_pos _).le
  have hp : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hl : 0 < L n := Real.log_pos (by linarith)
  have he : big 100000000 θ ≤ exp (exp (W n)) := by
    rw [exp_W hl,exp_length hp]
    linarith
  have he' : exp (exp (W n)) ≤ big 200000000 θ := by
    rw [exp_W hl,exp_length hp]
    have ha : (2:ℝ) ≤ exp (100000000*θ) := by linarith [add_one_le_exp (100000000*θ)]
    have hb : 4 ≤ big 100000000 θ := by
      unfold big
      linarith [add_one_le_exp (exp (100000000*θ)),add_one_le_exp (100000000*θ)]
    have hh : big 100000000 θ * big 100000000 θ ≤ big 200000000 θ := by
      rw [big,big,← exp_add,exp_le_exp,show 200000000*θ = 100000000*θ+100000000*θ by ring,exp_add]
      nlinarith
    nlinarith
  unfold big at he he'
  simp only [exp_le_exp] at he he'
  constructor <;> linarith

theorem calibrate (hc : 0 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∃ n q, Calibrated n t q C ∧ GapAt ℝ q ∧ GapAt ℂ q := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (eventually_large C hc)
  obtain ⟨K,hk⟩ := eventually_atTop.1 ((gap_eventually ℝ).and (gap_eventually ℂ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop K,
    big_ge (by norm_num : (0:ℝ) < 100000000) (m:ℝ)] with t ht hk' hm'
  let n := ⌈big 100000000 t⌉₊
  obtain ⟨hl,hu⟩ := ceiling_scale ht (show n = _ from rfl)
  exact ⟨n,W n/100,⟨hm n (Nat.cast_le (α:=ℝ) |>.mp (hm'.trans (Nat.le_ceil _))),
    hl,hu⟩,hk _ (by linarith)⟩


end Obstruction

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

namespace Obstruction
open Erdos89.Scale Weighted
variable {q : ℝ}

def allowance (P : Finset ℂ) (q : ℝ) := Tilted.base P * exp (-(100*q))

theorem allowance_pos (ctx : Conditions P F θ) (q : ℝ) : 0 < allowance P q :=
  mul_pos (Tilted.base_pos ctx) (exp_pos _)

theorem short_allowance :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q C : ℝ},
      Conditions P F t → Calibrated n t q C →
      F.degree*(144*C*Tilted.base P*exp (-exp (10*t)/4)) ≤ allowance P q := by
  have h : ∀ᶠ t : ℝ in atTop, 4*(144*t^3+202000000*t) ≤ exp (10*t) := by rate_bound
  filter_upwards [h] with t h P F n q C ctx H
  have hb := Tilted.base_pos ctx
  have he : (F.degree:ℝ)*144*C*exp (-exp (10*t)/4) ≤ exp (-(100*q)) := by
    have hl : (F.degree:ℝ)*144 ≤ exp (144*t^3) := by
      linarith [ctx.deg,add_one_le_exp (144*t^3)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hl H.const.le H.const.nonneg
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [H.upper]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hb.le]

theorem middle_allowance (ctx : Conditions P F θ) (H : Calibrated n θ q C) :
    64*C*P.card^3*log (middle q) ≤ allowance P q := by
  have he : 64*C*exp (8*q) ≤ L P.card * exp (-(100*q)) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    refine le_trans ?_ ctx.space
    have hh := H.const
    cap_bound
    linarith [H.upper,H.size]
  rw [middle,log_exp,allowance,Tilted.base]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg ctx.npos.le 3)]

theorem plenty (ctx : Conditions P F θ) (H : Calibrated n θ q C) :
    10*allowance P q ≤ Tilted.base P * exp (-(60000000*θ)) := by
  have hh : 10 * exp (-(100*q)) ≤ exp (-(60000000*θ)) := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 10] : 10 ≤ exp 10) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [H.lower,H.size]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hh (Tilted.base_pos ctx).le]

theorem all_energy :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q C : ℝ},
      Conditions P F t → Calibrated n t q C → 10*allowance P q < (all P).card := by
  filter_upwards [rectangle_bound,eventually_ge_atTop (0:ℝ)] with t h ht P F n q C ctx H
  have hd : LargeFamily P t (P ×ˢ P) := by
    refine ⟨Subset.refl _,(Local.Tiled.rect _ _).mono (one_le_exp_iff.mpr (exp_pos _).le),?_⟩
    rw [card_product,Nat.cast_mul,← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by linarith))
  exact ((plenty ctx H).trans_lt (h ctx hd)).trans_le
    (Nat.cast_le.mpr (card_le_card (raw_sub _ _)))


end Obstruction

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

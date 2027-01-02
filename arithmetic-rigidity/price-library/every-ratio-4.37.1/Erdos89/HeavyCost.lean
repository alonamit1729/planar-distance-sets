module

public import Erdos89.MotionBill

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

theorem large_q (hn₀ : 0 < n) (hk : 2 ≤ k) (h : √(n:ℝ) ≤ k) : qFactor n k ≤ exp 2 := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < L k := Real.log_pos (by linarith)
  have he : L n ≤ 2*L k := by
    apply exp_le_exp.mp
    rw [two_mul,exp_add,exp_length (by omega : 0 < k)]
    rw [exp_length hn₀]
    nlinarith [sq_sqrt (Nat.cast_nonneg n),sqrt_nonneg (n:ℝ)]
  have hw : W n ≤ 2 + W k := by
    apply exp_le_exp.mp
    rw [W,W,exp_add,exp_log hl]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [exp_log (show 0 < L n from Real.log_pos (by linarith))]
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2]) hl.le)
  exact exp_le_exp.mpr (by linarith)

theorem tax_quarter :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D → Scarce P D t → ∀ o : Bool,
      ∑ g ∈ motions P D o, tax P F D t 0.25 o g ≤
        Tilted.base P * model 0.75 (tests P F t) * exp (-(6000000*t)) := by
  filter_upwards [tax_sum,single_orientation,eventually_ge_atTop (1:ℝ)]
    with t h hs ht P F D ctx hd hlow o
  have hh := h ctx (a:=0.25) (by norm_num) (by norm_num)
    (fun g hg => motions_live (D:=D) (o:=o) ctx hg) D
  rw [show (1:ℝ)-0.25 = 0.75 by norm_num] at hh
  have he := count_motions P D o (fun g => discount (tests P F t) 0.25 g.u)
  apply hh.trans
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (he.le.trans (hs ctx hd hlow o))
    (exp_pos _).le) _).trans ?_
  have hd' : exp 10 * exp (-(7000000*t)) + exp (-(100000000*t)) ≤ exp (-(6000000*t)) := by
    rw [← exp_add,show -(6000000*t) = -(6000000*t)-1+1 by ring,exp_add _ 1]
    nlinarith only [exp_pos (-(6000000*t)-1), add_one_le_exp 1,
      exp_le_exp.mpr (show 10 + -(7000000*t) ≤ -(6000000*t)-1 by linarith),
      exp_le_exp.mpr (show -(100000000*t) ≤ -(6000000*t)-1 by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hd'
    (mul_pos (base_pos ctx) (model_pos 0.75 (tests P F t))).le]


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

def Heavy (P : Finset ℂ) (o : Bool) (c : Comparison) :=
  √(P.card:ℝ) ≤ Spin.freq o P (move o c)

theorem family_fibers (hd : D ⊆ P ×ˢ P) (o : Bool) (w : Comparison → ℝ) :
    ∑ c ∈ family P F S₀ D with Heavy P o c, w c =
      ∑ g ∈ motions P D o, ∑ c ∈ fiber o (family P F S₀ D) g with Heavy P o c, w c := by
  simp only [sum_filter]
  symm
  exact sum_fiberwise_of_maps_to (fun c hc => mem_image_of_mem (move o) (family_sub hd hc)) _

theorem heavy_fiber (ctx : Conditions P F θ) (ha : Abundant P F θ) (hd : D ⊆ P ×ˢ P)
    (hl : Live P F o g)
    (h : crossTotal P F (tests P F θ) D o g ≤
        model 0.75 (tests P F θ) * exp 23 *
          (qFactor P.card (Spin.freq o P g) * EFactor F P θ g.u (Spin.freq o P g) *
            demand P D θ o g)) :
    ∑ c ∈ fiber o (family P F (tests P F θ) D) g with Heavy P o c, amount F (tests P F θ) c ≤
      model 0.75 (tests P F θ) * exp 25 * tax P F D θ 0.25 o g := by
  let S₀ := tests P F θ
  let A := family P F S₀ D
  let k := Spin.freq o P g
  have hm := model_pos 0.75 S₀
  have hz : 0 < discount S₀ 0.25 g.u := zed_pos ..
  have he : 0 < EFactor F P θ g.u k := exp_pos _
  have hn := demand_nn P D θ o g
  by_cases hk : √(P.card:ℝ) ≤ k
  · have heq : ∑ c ∈ fiber o A g with Heavy P o c, amount F S₀ c =
        discount S₀ 0.25 g.u * crossTotal P F S₀ D o g := by
      rw [crossTotal,mul_sum,sum_filter]
      apply sum_congr rfl
      intro c hc
      obtain ⟨hc,hg⟩ := mem_fiber.mp hc
      obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
      have hh : Heavy P o c := by unfold Heavy; rw [hg]; exact hk
      rw [if_pos hh,allocation ctx.room (test_high ha) (test_range F P θ) (test_paired ..)
        ctx.nonreal (family_all hd hc) (usable_spec hd h₁).2.1 (usable_spec hd h₂).2.1 o,hg]
      rfl
    refine heq.le.trans ((mul_le_mul_of_nonneg_left h hz.le).trans ?_)
    have hq := large_q (le_trans (by decide) ctx.many : 0 < P.card) hl.freq hk
    have h₁ : EFactor F P θ g.u k ≤ EFactor F P θ g.u k ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ (E_ge F P θ g.u k) (by decide : 1 ≤ 5)
    have hh := mul_le_mul hq h₁ he.le (exp_pos _).le
    rw [show (25:ℝ) = 23+2 by norm_num,exp_add]
    unfold tax
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ discount S₀ 0.25 g.u * model 0.75 S₀ * exp 23 * demand P D θ o g by positivity)]
  have heq : (fiber o A g).filter (Heavy P o) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hc,hh⟩ := mem_filter.mp hc
    unfold Heavy at hh
    rw [(mem_fiber.mp hc).2] at hh
    exact hk hh
  rw [heq,sum_empty]
  exact mul_nonneg (mul_nonneg hm.le (exp_pos _).le)
    (mul_nonneg (mul_nonneg hz.le (pow_nonneg he.le _)) hn)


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

theorem heavy_cost :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D → Scarce P D t → ∀ o : Bool,
      ∑ c ∈ family P F (tests P F t) D with Heavy P o c, amount F (tests P F t) c ≤
        Tilted.base P * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
  filter_upwards [tax_quarter,abundant,domain_bound,eventually_ge_atTop (1:ℝ)]
    with t h ha hd ht P F D ctx hh hlow o
  have hb := base_pos ctx
  have hm := model_pos 0.75 (tests P F t)
  rw [family_fibers hh.sub]
  refine (sum_le_sum fun g hg => heavy_fiber ctx (ha ctx) hh.sub (motions_live ctx hg)
    (hd ctx hh (motions_live ctx hg).angle (motions_live ctx hg).freq)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h ctx hh hlow o) (by positivity)).trans ?_
  have he : exp 25 * exp (-(6000000*t)) ≤ exp (-(5000000*t)) := by
    rw [← exp_add,exp_le_exp]; linarith
  have he' : model 1.5 (tests P F t) = model 0.75 (tests P F t)^2 := by
    rw [model,model,sq,← exp_add]; congr 1; ring
  rw [he']
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ Tilted.base P * model 0.75 (tests P F t)^2 by positivity)]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

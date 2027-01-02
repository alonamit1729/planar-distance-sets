module

public import Erdos89.RawBound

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

def motions (P : Finset ℂ) (D : Finset Segment) (o : Bool) := (raw P D).image (move o)

theorem motions_live (ctx : Conditions P F θ) (hg : g ∈ motions P D o) :
    Live P F o g := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hg
  have h := raw_sub _ _ hc
  exact ⟨angle_of_move ctx.room ctx.nonreal h o,freq_two o h⟩

theorem occ_le (P : Finset ℂ) (D : Finset Segment) (o : Bool) (g : Motion) :
    occurrences P D o g ≤ (Spin.freq o P g : ℝ)^2 := by
  have hs : (fiber o (raw P D) g).image Prod.fst ⊆ dom o P g ×ˢ dom o P g := by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨hca,rfl⟩ := mem_fiber.mp hc
    exact drawn_sub (show D ∩ P.offDiag ⊆ P ×ˢ P from
      inter_subset_right.trans (off_sub _))
      (raw_drawn (P:=P) (D:=D ∩ P.offDiag) (by simpa [raw] using hca) _)
  have h := card_le_card hs
  rw [card_image_of_injOn (source_inj (raw_sub _ _) _ _),card_product,← sq] at h
  unfold occurrences Spin.freq
  exact_mod_cast h

theorem sum_motions (P : Finset ℂ) (D : Finset Segment) (o : Bool) (w : Comparison → ℝ) :
    ∑ g ∈ motions P D o, ∑ c ∈ fiber o (raw P D) g, w c = ∑ c ∈ raw P D, w c :=
  sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem (move o) hc) w

theorem count_motions (P : Finset ℂ) (D : Finset Segment) (o : Bool) (v : Motion → ℝ) :
    ∑ g ∈ motions P D o, v g * occurrences P D o g = ∑ c ∈ raw P D, v (move o c) := by
  refine Eq.trans ?_ (sum_motions P D o (fun c => v (move o c)))
  apply sum_congr rfl
  intro g hg
  rw [sum_congr rfl (show ∀ c ∈ fiber o (raw P D) g, v (move o c) = v g from
    fun c hc => congrArg v (mem_fiber.mp hc).2),sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem sum_occ (P : Finset ℂ) (D : Finset Segment) (o : Bool) :
    ∑ g ∈ motions P D o, occurrences P D o g = (raw P D).card := by
  simpa using count_motions P D o (fun _ => (1:ℝ))

def demand (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) (o : Bool) (g : Motion) :=
  occurrences P D o g + dust 999 θ * (Spin.freq o P g : ℝ)^2

theorem demand_nn (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) (o : Bool) (g : Motion) :
    0 ≤ demand P D θ o g :=
  add_nonneg (occ_nn ..) (mul_nonneg (exp_pos _).le (sq_nonneg _))

theorem demand_le (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) (o : Bool) (g : Motion) :
    demand P D θ o g ≤ 2*(Spin.freq o P g : ℝ)^2 := by
  rw [demand,two_mul]
  exact add_le_add (occ_le ..) (mul_le_of_le_one_left (sq_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)))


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

def tax (P : Finset ℂ) (F : StableField) (D : Finset Segment) (θ a : ℝ) (o : Bool)
    (g : Motion) :=
  discount (tests P F θ) a g.u * EFactor F P θ g.u (Spin.freq o P g)^5 * demand P D θ o g

theorem tax_bound (ha : 0 ≤ a) (D : Finset Segment) (P : Finset ℂ)
    (F : StableField) (θ : ℝ) (o : Bool) (g : Motion) :
    tax P F D θ a o g ≤ exp 10 * (discount (tests P F θ) a g.u * occurrences P D o g) +
      (if Exceptional P F θ o g then priceOf P F θ a o g else 0) +
      dust 999 θ * priceOf P F θ a o g := by
  let A := discount (tests P F θ) a g.u
  let B := EFactor F P θ g.u (Spin.freq o P g)
  have ha' : 0 ≤ A := pow_nonneg ha _
  have hb : 0 < B := exp_pos _
  have ho := occ_nn P D o g
  have he : tax P F D θ a o g = A*B^5*occurrences P D o g +
      dust 999 θ * priceOf P F θ a o g := by
    unfold tax demand priceOf A B
    ring
  rw [he]
  apply add_le_add_left
  split_ifs with h
  · refine le_add_of_nonneg_of_le (by change 0 ≤ exp 10 * (A * _); positivity) ?_
    refine (mul_le_mul_of_nonneg_left (occ_le ..) (by positivity : 0 ≤ A*B^5)).trans_eq ?_
    unfold A B priceOf; ring
  rw [add_zero]
  have he' : B ^ 5 ≤ exp 10 := by
    refine (pow_le_pow_left₀ hb.le (Tilted.ordinary h) 5).trans ?_
    rw [← exp_nat_mul,exp_le_exp]; norm_num
  change _ ≤ exp 10 * (A * _)
  linarith only [mul_le_mul_of_nonneg_right he' (mul_nonneg ha' ho)]

theorem tax_sum :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a : ℝ}
      {o : Bool} {Γ : Finset Motion},
      Conditions P F t → 0 ≤ a → a ≤ 1 → (∀ g ∈ Γ, Live P F o g) → ∀ D : Finset Segment,
      ∑ g ∈ Γ, tax P F D t a o g ≤
        exp 10 * (∑ g ∈ Γ, discount (tests P F t) a g.u * occurrences P D o g) +
        Tilted.base P * model (1-a) (tests P F t) * exp (-(100000000*t)) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 100000000*t + 1 ≤ exp (9*t) := by rate_bound
  have h₂ : ∀ᶠ t : ℝ in atTop, 100000000*t + exp (8*t)+1 ≤ exp (999*t) := by rate_bound
  filter_upwards [h₁,h₂,exceptional_domains] with t h₁ h₂ h P F a o Γ ctx ha ha' hl D
  obtain ⟨hs,he⟩ := h ctx ha ha' hl
  have hw := model_pos (1-a) (tests P F t)
  have hb := base_pos ctx
  have hh : dust 9 t + dust 999 t * big 8 t ≤ exp (-(100000000*t)) := by
    unfold dust big
    rw [← exp_add]
    have h₃ : exp (-(100000000*t)) = exp (-(100000000*t)-1)*exp 1 := by
      rw [← exp_add,sub_add_cancel]
    rw [h₃]
    nlinarith only [exp_pos (-(100000000*t)-1), add_one_le_exp 1,
      exp_le_exp.mpr (show -exp (9*t) ≤ -(100000000*t)-1 by linarith),
      exp_le_exp.mpr (show -exp (999*t)+exp (8*t) ≤ -(100000000*t)-1 by linarith)]
  refine (sum_le_sum fun g _ => tax_bound ha D P F t o g).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,add_assoc]
  apply add_le_add_right
  linarith only [he,mul_le_mul_of_nonneg_left hs (by exact (exp_pos _).le : 0 ≤ dust 999 t),
    mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le hw.le)]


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

theorem young_factor {e m : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m) (hk : m ≤ 2*(k:ℝ)^2)
    (X : ℝ) (n : ℕ) :
    qFactor n k * e * m ≤
      2*exp (-X) * (qPower n k*(k:ℝ)^2) + exp (4*X) * (e^5 * m) := by
  have hq := qFactor_pos n k
  have hp : 0 < qPower n k := exp_pos _
  rcases le_total e (exp (-X+0.1875*(W n-W k))) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hh : qFactor n k * exp (-X+0.1875*(W n-W k)) = exp (-X) * qPower n k := by
      rw [qPower,qFactor,← exp_add,← exp_add]; congr 1; ring
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h hq.le) hk hm (by positivity)).trans_eq ?_
    rw [hh]; ring
  apply le_add_of_nonneg_of_le (by positivity)
  have hh : qFactor n k ≤ exp (4*X) * e^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h 4)
      (exp_pos _).le)
    rw [qFactor,← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast; linarith
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg he hm)]

def Scarce (P : Finset ℂ) (D : Finset Segment) (θ : ℝ) :=
  ((raw P D).card:ℝ) ≤ Tilted.base P * exp (-(60000000*θ))

theorem tax_one :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → Scarce P D t → ∀ o : Bool,
      ∑ g ∈ motions P D o,
        EFactor F P t g.u (Spin.freq o P g)^5 * demand P D t o g ≤
        Tilted.base P * exp (-(59000000*t)) := by
  filter_upwards [tax_sum,eventually_ge_atTop (1:ℝ)] with t h ht P F D ctx hd o
  have hh := h ctx (by norm_num : (0:ℝ) ≤ 1) le_rfl
    (fun g hg => motions_live (D:=D) (o:=o) ctx hg) D
  simp only [tax,discount,one_pow,one_mul,sum_occ,sub_self,model,zero_mul,neg_zero,
    exp_zero,mul_one] at hh
  apply hh.trans
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hd (exp_pos _).le) _).trans ?_
  have hb := base_pos ctx
  have he : exp 10*exp (-(60000000*t)) + exp (-(100000000*t)) ≤ exp (-(59000000*t)) := by
    rw [← exp_add,show -(59000000*t) = -(59000000*t)-1+1 by ring,exp_add _ 1]
    nlinarith only [exp_pos (-(59000000*t)-1), add_one_le_exp 1,
      exp_le_exp.mpr (show 10 + -(60000000*t) ≤ -(59000000*t)-1 by linarith),
      exp_le_exp.mpr (show -(100000000*t) ≤ -(59000000*t)-1 by linarith)]
  linarith only [mul_le_mul_of_nonneg_left he hb.le]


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

theorem sum_cost {C : ℝ} :
    ∀ᶠ t : ℝ in atTop, 2 * exp (-(9000000*t)) * C +
      exp (4*(9000000*t)) * exp (-(59000000*t)) ≤ exp (-(8000000*t)) := by
  have h : ∀ᶠ t : ℝ in atTop, 2*C + 1 ≤ exp (1000000*t) := by rate_bound
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht
  have he : exp (4*(9000000*t)) * exp (-(59000000*t)) ≤ exp (-(9000000*t)) := by
    rw [← exp_add,exp_le_exp]; linarith
  rw [show -(8000000*t) = 1000000*t + -(9000000*t) by ring,exp_add]
  linarith only [he,mul_le_mul_of_nonneg_right h (exp_pos (-(9000000*t))).le]

theorem motion_bill :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → Scarce P D t → ∀ o : Bool,
      ∑ g ∈ motions P D o,
        qFactor P.card (Spin.freq o P g) * EFactor F P t g.u (Spin.freq o P g) *
          demand P D t o g ≤ Tilted.base P * exp (-(8000000*t)) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [tax_one,sum_cost (C:=momentCost C)] with t h hs P F D ctx hd o
  have hh := h ctx hd o
  have hq := q_moment hC (by linarith) (le_trans (by decide) ctx.many)
    (fun g hg => motions_live (D:=D) (o:=o) ctx hg)
  have hb := base_pos ctx
  refine (sum_le_sum fun g _ => young_factor (e:=EFactor F P t g.u (Spin.freq o P g))
    (exp_pos _).le (demand_nn P D t o g) (demand_le ..) (9000000*t) P.card).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_left hh (exp_pos _).le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs hb.le]

theorem single_orientation :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D → Scarce P D t → ∀ o : Bool,
      ∑ c ∈ raw P D, crossWeight F (tests P F t) o c ≤
        Tilted.base P * model 0.75 (tests P F t) * exp (-(7000000*t)) := by
  filter_upwards [motion_bill,raw_bound,eventually_ge_atTop (1:ℝ)] with t hm hr ht P F D ctx hd hs o
  have hb := base_pos ctx
  have hw := model_pos 0.75 (tests P F t)
  have hh := hm ctx hs (!o)
  have hx : ∑ g ∈ motions P D (!o), rawTotal P F (tests P F t) D (!o) g =
      ∑ c ∈ raw P D, crossWeight F (tests P F t) o c := by
    simp only [rawTotal,Bool.not_not,sum_motions]
  rw [← hx]
  refine (sum_le_sum fun g hg => hr ctx hd (motions_live ctx hg).angle
    (motions_live ctx hg).freq).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  have he : exp 24 * exp (-(8000000*t)) ≤ exp (-(7000000*t)) := by
    rw [← exp_add,exp_le_exp]; linarith
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hb hw).le]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

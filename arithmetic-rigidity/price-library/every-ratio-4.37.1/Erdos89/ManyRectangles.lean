module

public import Erdos89.HeavyCost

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

theorem two_radii (rm : Room P F H) (hp : 0 < P.card) (hu : U ⊆ P)
    (hs : σ ≠ τ) (he : 2*X ≤ L P.card)
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ ι : F.K →+* ℂ, ι = σ ∨ ι = τ →
      ‖embAt ι x - embAt ι y‖ ≤ 2*width P F H X) :
    (U.card:ℝ) ≤ P.card*exp (10*H^2 - 2*X) := by
  let f : (F.K →+* ℂ) → ℝ :=
    fun ι => H+stretch F (L P.card)+2 - (if ι = σ then X else 0) - (if ι = τ then X else 0)
  have hf : Fits F f U := by
    intro x hx y hy ι
    by_cases hi : ι = σ ∨ ι = τ
    · refine (h x hx y hy ι hi).trans ?_
      have he' : f ι = H+stretch F (L P.card)+2-X := by
        rcases hi with rfl|rfl <;> simp [f,hs,Ne.symm hs]
      rw [he',width,← mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 2) (exp_pos _).le
    simp only [f,if_neg (not_or.mp hi).1,if_neg (not_or.mp hi).2,sub_zero]
    exact (diff_bound rm (hu hx) (hu hy) ι).trans (radius_weight P F H 2)
  have hsum : ∑ ι, f ι ≤ L P.card+3*H^2-2*X := by
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
      sum_ite_eq_of_mem' _ τ (fun _ => X) (mem_univ _),
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  apply (occupancy rm hf hu hsum (by nlinarith)).trans
  calc
    _ ≤ exp (L P.card) * exp (10*H^2-2*X-1) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]

def physical (F : StableField) := F.K.subtype
def conjugated (F : StableField) := F.K.subtype.comp F.conjHom

theorem physical_ne (hf : Nonreal F) : physical F ≠ conjugated F := by
  intro he
  apply hf
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun he x).symm

theorem physical_norm (hx : x ∈ F.K) (hy : y ∈ F.K) (h : σ = physical F ∨ σ = conjugated F) :
    ‖embAt σ x - embAt σ y‖ = ‖x-y‖ := by
  let a : F.K := ⟨x,hx⟩
  let b : F.K := ⟨y,hy⟩
  rw [embAt,embAt,pick_coe a,pick_coe b]
  rcases h with rfl|rfl
  · rfl
  change ‖conj x - conj y‖ = _
  rw [← map_sub,Complex.norm_conj]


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

theorem disk_radius (rm : Room P F H) (hp : 0 < P.card) (hf : Nonreal F)
    (hu : (√(P.card:ℝ))⁻¹ ≤ a) (hU : U ⊆ P)
    (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ 2*radius F H (L P.card)*a) :
    (U.card:ℝ) ≤ P.card*exp (10*H^2) * a^2 := by
  have hp' : (0:ℝ) < P.card := by exact_mod_cast hp
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hu
  have he : 2*(-log a) ≤ L P.card := by
    have h := Real.log_le_log (by positivity) hu
    rw [Real.log_inv,Real.log_sqrt hp'.le] at h
    unfold L
    linarith [Real.log_le_log hp' (show (P.card:ℝ) ≤ 2*P.card by linarith)]
  have hx := two_radii rm hp hU (physical_ne hf) he
  rw [sub_eq_add_neg,mul_neg,neg_neg,exp_add _ (2*_),
    two_mul (log a),exp_add,exp_log ha,← sq,← mul_assoc] at hx
  apply hx
  intro x hx y hy ι hi
  rw [physical_norm (rm.field (hU hx)) (rm.field (hU hy)) hi,width,neg_neg,exp_log ha,
    ← mul_assoc]
  exact hd x hx y hy

theorem disk_spread (rm : Room P F H) (hp : 0 < P.card) (hf : Nonreal F)
    (hd : ‖x‖ = (radius F H (L P.card))⁻¹) (hb : exp (10*H^2) ≤ b) :
    Spread (P.image (direct x 0)) (P.card*b) (√(P.card:ℝ))⁻¹ 1.05 := by
  have hr : 0 < radius F H (L P.card) := exp_pos _
  have hp' : (0:ℝ) < P.card := by exact_mod_cast hp
  have hb' : 1 ≤ b := le_trans (one_le_exp_iff.mpr (by positivity)) hb
  intro z a ha
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  let U := P.filter fun y => ‖direct x 0 y - z‖ ≤ a
  have he : disk (P.image (direct x 0)) z a = U.image (direct x 0) := by
    rw [disk,filter_image]
  rw [he]
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rcases le_total 1 a with h|h
  · apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    rw [mul_assoc]
    exact le_mul_of_one_le_right hp'.le (one_le_mul_of_one_le_of_one_le hb'
      (Real.one_le_rpow h (by norm_num)))
  have hh : ∀ y ∈ U, ∀ w ∈ U, ‖y-w‖ ≤ 2*radius F H (L P.card)*a := by
    intro y hy w hw
    have hy' : ‖direct x 0 y-z‖ ≤ a := (mem_filter.mp hy).2
    have hw' : ‖direct x 0 w-z‖ ≤ a := (mem_filter.mp hw).2
    have h₁ := (norm_sub_le (direct x 0 y-z) (direct x 0 w-z)).trans (add_le_add hy' hw')
    rw [sub_sub_sub_cancel_right,direct,direct,add_zero,add_zero,← mul_sub,norm_mul,hd,
      inv_mul_le_iff₀ hr] at h₁
    linarith only [h₁]
  refine (disk_radius rm hp hf ha (filter_subset _ _) hh).trans ?_
  have hpow : a^2 ≤ a^(1.05:ℝ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge ha' h (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb hp'.le) hpow (sq_nonneg _) (by positivity)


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

/-- Lift a uniform estimate at large log-log sizes to the variable parameter. -/
theorem along_W {q : ℝ → Prop} (hq : ∀ᶠ w in atTop, q w) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t → q (W P.card) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hq
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop m] with t ht hm' P F ctx
  exact hm _ (by linarith [ctx.large])

theorem cheap_scale :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t →
      LowScale (√(P.card:ℝ)) (big 0.002 (W P.card)) P.card ∧
      exp (10 * exp (3*t)^2) ≤ big 0.002 (W P.card) := by
  have h₁ : ∀ᶠ w : ℝ in atTop, w + 100 ≤ exp (0.002*w) := by rate_bound
  have h₂ : ∀ᶠ w : ℝ in atTop, 800 * exp (0.002*w) + 1 ≤ exp (1*w) := by rate_bound
  have h₃ : ∀ᶠ t : ℝ in atTop, 10 * exp (3*t)^2 ≤ exp (10*t) := by rate_bound
  filter_upwards [along_W h₁,along_W h₂,h₃,eventually_ge_atTop (0:ℝ)]
    with t h₁ h₂ h₃ ht P F ctx
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hw := ctx.large
  have ha := h₁ ctx
  have hb := h₂ ctx
  rw [one_mul,exp_W ctx.Lpos] at hb
  refine ⟨⟨?_,?_,(sq_sqrt (Nat.cast_nonneg _)).le,?_⟩,exp_le_exp.mpr (h₃.trans
    (exp_le_exp.mpr (by linarith)))⟩
  · unfold big
    linarith [add_one_le_exp (exp (0.002*W P.card))]
  · apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,big,← exp_nat_mul]
    have he := exp_le_exp.mpr hb
    rw [exp_add,exp_length hp] at he
    norm_num
    nlinarith [add_one_le_exp 1,exp_pos (800 * exp (0.002*W P.card))]
  · calc
      L P.card = exp (W P.card) := (exp_W ctx.Lpos).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)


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

def Rare (P : Finset ℂ) (c : Comparison) : Prop := ∀ o, ¬Heavy P o c

theorem rare_count (hM : LowCost M₀) (ctx : Conditions P F θ) {B : ℕ}
    (h : LowScale (√(P.card:ℝ)) b P.card)
    (hb : exp (10*exp (3*θ)^2) ≤ b)
    (hs : S ⊆ All P) (hc : ∀ c ∈ S, LineCap P B c.1) (hr : ∀ c ∈ S, Rare P c) :
    (S.card:ℝ) ≤ M₀*(B+1)*(1+log b)*P.card^3 := by
  let R := radius F (exp (3*θ)) (L P.card)
  let x : ℂ := R⁻¹
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hR : 0 < R := exp_pos _
  have hn : ‖x‖ = R⁻¹ := by simp [x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ (inv_pos.mpr hR).ne')
  let f := direct x 0
  have hf : Function.Injective f := direct_injective hx _
  have hi : Function.Injective (carry x 0) := (hf.prodMap hf).prodMap (hf.prodMap hf)
  have hu (z : ℂ) (hz : z ∈ P.image f) : ‖z‖ ≤ 1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [show f y = x*y+0 from rfl,add_zero,norm_mul,hn,inv_mul_le_iff₀ hR,mul_one]
    obtain ⟨z,hz,he⟩ := ctx.room.cap _ hy
    rw [← hz]
    exact he (physical F)
  rw [← card_image_of_injective S hi]
  apply hM h card_image_le hu (disk_spread ctx.room hp ctx.nonreal hn hb)
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    exact carry_mem hx _ (hs hc)
  · intro u hu
    obtain ⟨c,hg,rfl⟩ := mem_image.mp hu
    exact push_cap hx _ (hc c hg)
  intro u hu i
  obtain ⟨c,hg,rfl⟩ := mem_image.mp hu
  refine (Nat.cast_le.mpr (carry_freq hx _ (hs hg) i)).trans ?_
  have h₁ : (Spin.freq i P (move i c) : ℝ) < √(P.card:ℝ) := lt_of_not_ge (hr _ hg i)
  exact h₁.le.trans (le_mul_of_one_le_right (sqrt_nonneg _)
    (one_le_pow₀ (by linarith [h.big])))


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

theorem rare_coefficient (hM : 1 ≤ M₀) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      Conditions P F t → Abundant P F t →
      M₀ * (↑(8*lineLimit P.card)+1) * (1+log (big 0.002 (W P.card))) *
          cutoff (tests P F t)^2 ≤
        L P.card * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
  have h : ∀ᶠ w : ℝ in atTop,
      M₀*(8*(2*exp (0.17*w))+1)*(1+exp (0.002*w)) ≤ exp (0.175*w) := by rate_bound
  filter_upwards [along_W h] with t h P F ctx ha
  have hw := ctx.large
  have ht := ha.at_least
  have hm : 0 ≤ M₀ := by linarith
  push_cast
  rw [big,log_exp]
  have he := lineLimit_le (show 0 ≤ W P.card by linarith)
  have hh := h ctx
  refine (mul_le_mul_of_nonneg_right (le_trans ?_ hh) (sq_nonneg _)).trans ?_
  · gcongr
  calc
    _ ≤ exp (W P.card) * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
      rw [cutoff,sq,model,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith [ha.upper]
    _ = _ := by rw [exp_W ctx.Lpos]

theorem rare_cost :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D →
      ∑ c ∈ family P F (tests P F t) D with Rare P c, amount F (tests P F t) c ≤
        Tilted.base P * model 1.5 (tests P F t) * exp (-(5000000*t)) := by
  obtain ⟨M,hM,h⟩ := low_cost
  filter_upwards [abundant,cheap_scale,rare_coefficient hM] with t ha hsc hcf P F D ctx hd
  let S₀ := tests P F t
  let A := (family P F S₀ D).filter (Rare P)
  have hs : A ⊆ All P := (filter_subset ..).trans (family_all hd.sub)
  have hc : ∀ c ∈ A, LineCap P (8*lineLimit P.card) c.1 := by
    intro c h
    exact (usable_spec hd.sub (mem_comparisons.mp (mem_filter.mp h).1).1).2.2.2.2
  have hr := rare_count h ctx (hsc ctx).1 (hsc ctx).2 hs hc (fun _ h => (mem_filter.mp h).2)
  have hb : ∀ c ∈ A, amount F S₀ c ≤ cutoff S₀^2 := by
    intro c h
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (mem_filter.mp h).1
    rw [amount,sq]
    exact mul_le_mul (usable_spec hd.sub h₁).2.2.1 (usable_spec hd.sub h₂).2.2.1
      (val_nonneg _ (by norm_num) _ _) (exp_pos _).le
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans ?_
  unfold Tilted.base
  linarith only [mul_le_mul_of_nonneg_right (hcf ctx (ha ctx))
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) 3)]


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

theorem cost_cases (P : Finset ℂ) (S : Finset Comparison) (F : StableField)
    (S₀ : Finset (Place F.K)) :
    ∑ c ∈ S, amount F S₀ c ≤
      (∑ c ∈ S with Heavy P false c, amount F S₀ c) +
      (∑ c ∈ S with Heavy P true c, amount F S₀ c) +
      (∑ c ∈ S with Rare P c, amount F S₀ c) := by
  simp only [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have hh : Rare P c ↔ ¬Heavy P false c ∧ ¬Heavy P true c := by simp [Rare,Bool.forall_bool]
  have ha := amount_nonneg F S₀ c
  split_ifs <;> first | linarith | tauto

/-- The comparison lower bound for unions of disjoint rectangles. -/
theorem rectangle_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D →
      Tilted.base P * exp (-(60000000*t)) < (raw P D).card := by
  filter_upwards [energy_floor,heavy_cost,rare_cost,eventually_ge_atTop (1:ℝ)]
    with t hf hh hr ht P F D ctx hd
  by_contra! hw
  have he := (hf ctx hd).trans ((cost_cases ..).trans
    (add_le_add (add_le_add (hh ctx hd hw false) (hh ctx hd hw true)) (hr ctx hd)))
  have hg : 3*exp (-(5000000*t)) < exp (-(3000000*t)) := by
    rw [show -(3000000*t) = 2000000*t + -(5000000*t) by ring,exp_add]
    exact mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (2000000*t)]) (exp_pos _)
  have hj := mul_lt_mul_of_pos_left hg (mul_pos (base_pos ctx) (model_pos 1.5 (tests P F t)))
  unfold Tilted.base at he hj
  linarith only [he,hj]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

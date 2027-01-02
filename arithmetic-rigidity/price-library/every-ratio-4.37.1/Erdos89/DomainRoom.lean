module

public import Erdos89.BalanceDomain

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

theorem Balanced.clear (ha : Balanced F H u r₀) (hu : Angle F u)
    (hx : x ∈ integral F) (hy : u*x ∈ integral F) : r₀*x ∈ integral F := by
  by_cases hn : x = 0
  · rw [hn,mul_zero]; exact AddSubgroup.zero_mem _
  have hm : x ∈ F.K := by
    obtain ⟨v,rfl⟩ := hx
    exact (v:F.K).property
  apply integral_of_orders (F.K.mul_mem ha.field hm) (mul_ne_zero ha.ne hn)
  obtain ⟨B,_,hp⟩ := ha.places
  intro p
  rw [step_mul ha.field hm ha.ne hn]
  have h := step_ge hy (mul_ne_zero hu.ne hn) p
  rw [step_mul hu.field hm hu.ne hn] at h
  have h' := hp p
  rw [hu.denom_ord] at h'
  have := step_ge hx hn p
  omega

theorem Balanced.unramified (ha : Balanced F H u r₀) (hu : Angle F u)
    (hp : 3*H < log (primeSize p₀)) (hi : step F u p₀ = 0) : step F r₀ p₀ = 0 := by
  obtain ⟨B,hb,he⟩ := ha.places
  have hh := he p₀
  rw [hu.denom_ord,hi] at hh
  have h : ord p₀ B.val = 0 := by
    by_contra! ht
    have h₁ : (1:ℝ) ≤ ord p₀ B.val := by exact_mod_cast (Nat.pos_of_ne_zero ht)
    have h₂ := ord_log_le B p₀
    change _ ≤ logN B.val at h₂
    have h₃ : 0 ≤ log (primeSize p₀) := by linarith [logN_nonneg (nz B)]
    exact hp.not_ge ((le_mul_of_one_le_left h₃ h₁).trans (h₂.trans hb))
  omega

theorem test_integral (hx : x ∈ integral F) : IsIntegral ℤ x := by
  obtain ⟨v,rfl⟩ := hx
  exact IsIntegral.map F.K.subtype.toIntAlgHom v.property

theorem integral_twist (hx : x ∈ integral F) (o : Bool) : twist o x ∈ integral F := by
  cases o
  · exact hx
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_,F.eval_flip v⟩

theorem integral_scale (hx : x ∈ integral F) (m : ℕ) : (m:ℂ)*x ∈ integral F := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨(m:𝓞 F.K)*v,by rw [map_mul,map_natCast]⟩

def recenter (o : Bool) (r z x : ℂ) := r * twist o (x-z)

theorem recenter_inj (o : Bool) (hr : r₀ ≠ 0) (z : ℂ) :
    Function.Injective (recenter o r₀ z) :=
  fun _ _ he => sub_left_inj.mp ((twist_iso o).injective (mul_left_cancel₀ hr he))

theorem recenter_clear (rm : Room P F H) (ha : Balanced F H g.u r₀)
    (hu : Angle F g.u) (hz : z ∈ dom o P g) (hx : x ∈ dom o P g) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*H) ∧ IsIntegral ℤ ((m:ℂ)*recenter o r₀ z x) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hx
  have hs : (z,x) ∈ P ×ˢ P := mem_product.mpr ⟨h₁,h₃⟩
  have ht : (send o g z,send o g x) ∈ P ×ˢ P := mem_product.mpr ⟨h₂,h₄⟩
  let a := rm.common (z,x)
  let b := rm.common (send o g z,send o g x)
  refine ⟨a*b,Nat.mul_pos (rm.common_pos hs) (rm.common_pos ht),?_,?_⟩
  · rw [Nat.cast_mul,show 4*H = 2*H+2*H by ring,exp_add]
    exact mul_le_mul (rm.common_le hs) (rm.common_le ht) (by positivity) (by positivity)
  have ha' : twist o ((a:ℂ)*(x-z)) ∈ integral F :=
    integral_twist (whole_in (whole_vec rm hs)) _
  have hb' : (b:ℂ)*(send o g x-send o g z) ∈ integral F := whole_in (whole_vec rm ht)
  rw [twist_prod,show twist o (a:ℂ) = a by cases o <;> simp [twist]] at ha'
  rw [send_sub] at hb'
  rw [recenter,Nat.cast_mul,mul_left_comm]
  apply test_integral
  apply ha.clear hu
  · convert integral_scale ha' b using 1
    ring
  convert integral_scale hb' a using 1
  ring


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

theorem cap_twist (h : Capped F x R) (o : Bool) : Capped F (twist o x) R := by
  cases o
  · exact h
  change Capped F (conj x) R
  refine ⟨pick F _,pick_spec (F.stable x h.mem),fun σ => ?_⟩
  rw [pick_conj h.mem]
  exact picked h (σ.comp F.conjHom)

theorem Balanced.cap (ha : Balanced F H u r₀) (hu : Angle F u)
    (hx : Capped F x (exp X)) (hy : Capped F (u*x) (exp X)) :
    Capped F (r₀*x) (exp (X + slope F H u)) := by
  by_cases hn : x = 0
  · rw [hn,mul_zero]
    exact ⟨0,rfl,by simp [(exp_pos _).le]⟩
  have hm := hx.mem
  refine ⟨pick F _,pick_spec (F.K.mul_mem ha.field hm),fun σ => ?_⟩
  have hlog {y : ℂ} (he : Capped F y (exp X)) (hn : y ≠ 0) : Rotation.logs F y σ ≤ X :=
    (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero _).mpr (pick_ne he.mem hn)))).mpr
      (picked he σ)
  have h₁ := hlog hx hn
  have h₂ := hlog hy (mul_ne_zero hu.ne hn)
  rw [log_mul_coord hu.field hm hu.ne hn] at h₂
  have h₃ := ha.logs σ
  unfold growthAt at h₃
  apply (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero _).mpr
    (pick_ne (F.K.mul_mem ha.field hm) (mul_ne_zero ha.ne hn))))).mp
  change Rotation.logs F (r₀*x) σ ≤ _
  rw [log_mul_coord ha.field hm ha.ne hn]
  rcases le_total 0 (Rotation.logs F u σ) with h|h
  · rw [max_eq_right h] at h₃; linarith
  rw [max_eq_left h] at h₃; linarith

def localRadius (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) :=
  radius F (5*H) (L P.card - charge F u)

theorem recenter_cap (rm : Room P F H) (ha : Balanced F H g.u r₀)
    (hu : Angle F g.u) (hz : z ∈ dom o P g) (hx : x ∈ dom o P g) :
    Capped F (recenter o r₀ z x) (localRadius F P H g.u) := by
  have h (s : Segment) (hs : s ∈ P ×ˢ P) :
      Capped F (vec s) (exp (2*H + stretch F (L P.card))) := by
    refine (vec_bound rm hs).mono ?_
    rw [radius,show 2*H+stretch F (L P.card) = H+(H+stretch F (L P.card)) by ring,
      exp_add H (H+_)]
    exact mul_le_mul_of_nonneg_right (by linarith [rm.min,add_one_le_exp H]) (exp_pos _).le
  have h₁ := h (z,x) (mem_product.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hx).1⟩)
  have h₂ := h (send o g z,send o g x) (mem_product.mpr
    ⟨(mem_filter.mp hz).2,(mem_filter.mp hx).2⟩)
  change Capped F (send o g x-send o g z) _ at h₂
  rw [send_sub] at h₂
  refine (ha.cap hu (cap_twist h₁ _) h₂).mono ?_
  rw [localRadius,radius,exp_le_exp]
  apply le_of_mul_le_mul_right _ (by linarith [dim_one F] : 0 < (F.degree:ℝ))
  have h₃ := slope_eq F H g.u
  nlinarith [rm.min,dim_one F,stretch_dim F (L P.card),stretch_dim F (L P.card - charge F g.u)]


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

structure DomainBox (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) (U : Finset ℂ) : Prop where
  clear : ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*H) ∧ IsIntegral ℤ ((m:ℂ)*x)
  cap : ∀ x ∈ U, Capped F x (localRadius F P H u)
  size : 2 ≤ U.card

theorem recenter_box (rm : Room P F H) (ha : Balanced F H g.u r₀) (hu : Angle F g.u)
    (hz : z ∈ dom o P g) (hf : 2 ≤ Spin.freq o P g) :
    DomainBox F P H g.u ((dom o P g).image (recenter o r₀ z)) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact recenter_clear rm ha hu hz hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact recenter_cap rm ha hu hz hy
  rw [card_image_of_injective _ (recenter_inj _ ha.ne _)]
  exact hf

def boxWidth (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) :=
  exp (4*H) * localRadius F P H u

theorem boxWidth_eq (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) :
    boxWidth F P H u = exp (9*H+stretch F (L P.card - charge F u)) := by
  rw [boxWidth,localRadius,radius,← exp_add]
  congr 1
  ring

theorem DomainBox.to_cube (b : DomainBox F P H u U) (hx : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*H) ∧ (m:ℂ)*x ∈ cube F (boxWidth F P H u) := by
  obtain ⟨m,hm,hl,hi⟩ := b.clear _ hx
  exact ⟨m,hm,hl,mem_cube.mpr ⟨hi,((b.cap _ hx).scale _).mono
    (mul_le_mul_of_nonneg_right hl (exp_pos _).le)⟩⟩

theorem DomainBox.lower (b : DomainBox F P H u U) : 1 ≤ boxWidth F P H u := by
  obtain ⟨x,hx,hz⟩ : ∃ x ∈ U, x ≠ 0 := by
    by_contra! h
    have hh := card_le_one.mpr fun x hx y hy => (h x hx).trans (h y hy).symm
    have := b.size
    omega
  obtain ⟨m,hm,_,hc⟩ := b.to_cube hx
  have h := carrier_bound (mem_cube.mp hc) (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hz)
  have ha : 0 ≤ log (sizeI (carrierI F ((m:ℂ)*x))) := logN_nonneg (nz _)
  have hb : 0 ≤ log (boxWidth F P H u) :=
    nonneg_of_mul_nonneg_right (ha.trans h) (by linarith [dim_one F] : 0 < (F.degree:ℝ))
  rw [boxWidth_eq,log_exp] at hb
  rw [boxWidth_eq,one_le_exp_iff]
  exact hb

theorem DomainBox.card (b : DomainBox F P H u U) :
    (U.card:ℝ) ≤ exp (4*H) * (2*boxWidth F P H u+1)^F.degree := by
  let A := Icc 1 ⌊exp (4*H)⌋₊
  let B := cube F (boxWidth F P H u)
  have hs : U ⊆ (A ×ˢ B).image (fun z => z.2 / (z.1:ℂ)) := by
    intro x hx
    obtain ⟨m,hm,he,hv⟩ := b.to_cube hx
    exact mem_image.mpr ⟨(m,(m:ℂ)*x),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor he⟩,hv⟩,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul (by simpa [A] using Nat.floor_le (exp_pos (4*H)).le)
    (cube_card F (zero_le_one.trans b.lower)) (Nat.cast_nonneg _) (exp_pos _).le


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

/-- The logarithmic cost of sparsity in a scaled box. -/
def gap (F : StableField) (P : Finset ℂ) (u : ℂ) (k : ℕ) :=
  max 0 (L P.card - charge F u - L k)

theorem gap_nonneg (F : StableField) (P : Finset ℂ) (u : ℂ) (k : ℕ) :
    0 ≤ gap F P u k := le_max_left ..

theorem DomainBox.log_bound (b : DomainBox F P H u U) (rm : Room P F H) :
    L U.card ≤ L P.card - charge F u + 15*H^2 := by
  have hm := rm.min
  have hh : 2*boxWidth F P H u + 1 ≤ exp (10*H+stretch F (L P.card-charge F u)) := by
    rw [show 10*H+stretch F (L P.card-charge F u) =
      H+(9*H+stretch F (L P.card-charge F u)) by ring,exp_add,← boxWidth_eq]
    nlinarith [b.lower,add_one_le_exp H]
  apply exp_le_exp.mp
  rw [exp_length (lt_of_lt_of_le (by decide : 0 < 2) b.size)]
  calc
    _ ≤ exp H * (exp (4*H) * exp (10*H+stretch F (L P.card-charge F u))^F.degree) := by
      refine mul_le_mul (by linarith [add_one_le_exp H]) (b.card.trans ?_) (by positivity) (exp_pos _).le
      have hp := b.lower
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      nlinarith [rm.dim,stretch_dim F (L P.card-charge F u)]

theorem dom_nonempty (hf : 2 ≤ Spin.freq o P g) : (dom o P g).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hf)

theorem freq_log (rm : Room P F H) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g) :
    L (Spin.freq o P g) ≤ L P.card - charge F g.u + 15*H^2 := by
  obtain ⟨z,hz⟩ := dom_nonempty hf
  obtain ⟨r,ha⟩ := balance_domain rm g.u
  have h := (recenter_box rm ha hu hz hf).log_bound rm
  rw [card_image_of_injective _ (recenter_inj _ ha.ne _)] at h
  exact h

theorem denom_limit (rm : Room P F H) (hh : Ample P H)
    (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g) :
    logN (denom F g.u).val ≤ 2*L P.card := by
  have hl := freq_log rm hu hf
  unfold charge at hl
  linarith [L_pos (show 1 ≤ Spin.freq o P g by omega),
    expansion_nn F g.u,sq_nonneg H,(rm.span hh).covered]

theorem freq_cost (rm : Room P F H) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g) :
    (Spin.freq o P g:ℝ) ≤ P.card * exp (15*H^2 - charge F g.u - gap F P g.u (Spin.freq o P g)) := by
  have hp : 0 < P.card := lt_of_lt_of_le (by decide : 0 < 2)
    (hf.trans (card_le_card (filter_subset _ _)))
  have hh : L (Spin.freq o P g) ≤ L P.card +
      (15*H^2 - charge F g.u - gap F P g.u (Spin.freq o P g)) := by
    rw [gap]
    rcases le_total (L P.card - charge F g.u - L (Spin.freq o P g)) 0 with h|h
    · rw [max_eq_left h]; linarith [freq_log rm hu hf]
    rw [max_eq_right h]; nlinarith
  have he := exp_le_exp.mpr hh
  rw [exp_length (lt_of_lt_of_le (by decide : 0 < 2) hf),exp_add,exp_length hp,mul_assoc] at he
  exact le_of_mul_le_mul_left he (by norm_num)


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

theorem to_room (h : 100 ≤ H) (hd : (F.degree:ℝ) ≤ H) (hc : delta F.K ≤ H)
    (hcap : ∀ x ∈ U, Capped F x (radius F H (L U.card)))
    (hden : ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) :
    Nonempty (Room U F H) := by
  choose! m hm he hi using hden
  exact ⟨⟨h,hd,hc,m,hm,he,hi,hcap⟩⟩

theorem DomainBox.room (b : DomainBox F P H u U) (rm : Room P F H) :
    Nonempty (Room U F (5*H + gap F P u U.card)) := by
  have hm := rm.min
  have hn := gap_nonneg F P u U.card
  apply to_room (by linarith) (by linarith [rm.dim]) (by linarith [rm.disc])
  · intro x hx
    apply (b.cap x hx).mono
    rw [localRadius,radius,radius,exp_le_exp]
    apply le_of_mul_le_mul_right _ (by linarith [dim_one F] : 0 < (F.degree:ℝ))
    have he := le_mul_of_one_le_right hn (dim_one F)
    have hf : L P.card - charge F u - L U.card ≤ gap F P u U.card := le_max_right ..
    linarith [stretch_dim F (L P.card-charge F u),stretch_dim F (L U.card)]
  intro x hx
  obtain ⟨m,h₁,h₂,h₃⟩ := b.clear _ hx
  exact ⟨m,h₁,h₂.trans (exp_le_exp.mpr (by linarith)),h₃⟩

theorem recenter_vec (o : Bool) (r z : ℂ) (s : Segment) :
    vec (Prod.map (recenter o r z) (recenter o r z) s) = r * twist o (vec s) := by
  simp only [vec,Prod.map,recenter,twist_sub]
  ring

theorem recenter_step (ha : Balanced F H g.u r₀) (hu : Angle F g.u)
    (ho : vec s ∈ F.K) (hn : vec s ≠ 0)
    (hp : 3*H < log (primeSize p₀)) (hi : step F g.u p₀ = 0) (z : ℂ) (o : Bool) :
    step F (vec (Prod.map (recenter o r₀ z) (recenter o r₀ z) s)) p₀ =
      step F (vec s) (reflectPlace F o p₀) := by
  rw [recenter_vec,step_mul ha.field (twist_mem ho _) ha.ne (twist_ne hn _),
    ha.unramified hu hp hi,zero_add,step_twist ho hn]


end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end

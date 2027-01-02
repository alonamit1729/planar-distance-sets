module

public import Erdos89.FirstBox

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

/-! Rounding with a short rational basis in a principal subideal. -/
theorem floor_error (q : ℚ) : ‖(q:ℂ) - ↑⌊q⌋‖ ≤ 1 := by
  rw [show (q:ℂ) - ↑⌊q⌋ = ↑(q - ↑⌊q⌋ : ℚ) by push_cast; rfl, Complex.norm_ratCast]
  exact_mod_cast (abs_le.mpr ⟨by linarith [Int.floor_le q],
    by linarith [Int.lt_floor_add_one q]⟩ : |q - ↑⌊q⌋| ≤ 1)

theorem rounded (B₁ : Frame F a) (hv : v₀ ≠ 0) (hb : v₀ ∈ Lattice.box F.K H)
    (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (F.degree * exp a * H), v₀ ∣ x₀ - y₀ := by
  let q := B₁.basis.repr ((x₀:F.K) / (v₀:F.K))
  let y := ∑ i : Idx F, (⌊q i⌋ : 𝓞 F.K) * B₁.v i
  refine ⟨x₀ - v₀ * y, mem_box.mpr fun σ => ?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
  have hn : (v₀:F.K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hv
  have hq : ∑ i, (q i:ℂ) * emb σ (B₁.v i) = emb σ x₀ / emb σ v₀ := by
    have hr (x : ℚ) : σ (algebraMap ℚ F.K x) = ↑x := by
      simpa only [Rat.cast_id, RingHom.comp_apply] using map_ratCast (σ.comp (algebraMap ℚ F.K)) x
    have h := congrArg σ (B₁.basis.sum_repr ((x₀:F.K) / (v₀:F.K)))
    simp only [map_sum, Algebra.smul_def, map_mul, map_div₀, ← B₁.agrees, hr] at h
    exact h
  have hy : emb σ (x₀ - v₀*y) =
      (∑ i, ((q i:ℂ) - ↑⌊q i⌋) * emb σ (B₁.v i)) * emb σ v₀ := by
    simp only [y,map_sub,map_mul,map_sum,map_intCast,sub_mul,sum_sub_distrib,hq]
    rw [div_mul_cancel₀ _ (show emb σ v₀ ≠ 0 from (map_ne_zero σ).mpr hn)]
    ring
  rw [hy,norm_mul]
  refine mul_le_mul ?_ (mem_box.mp hb σ) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ : Idx F, exp a)
  · apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact (mul_le_mul (floor_error _) (mem_box.mp (B₁.size i) σ)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le
  · simp [Idx]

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

structure Span (F : StableField) (M₀ Λ : ℝ) : Prop where
  min : 100 ≤ M₀
  disc : delta F.K ≤ M₀
  dim : (F.degree:ℝ) ≤ M₀
  wide : 10000*M₀^4 ≤ Λ

def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
def reach (F : StableField) (Λ : ℝ) := exp (stretch F Λ / 4)

theorem dim_one (F : StableField) : 1 ≤ (F.degree:ℝ) := by
  exact_mod_cast (show 1 ≤ F.degree from F.degree_pos)

theorem stretch_dim (F : StableField) (Λ : ℝ) : stretch F Λ * F.degree = Λ :=
  div_mul_cancel₀ Λ (Nat.cast_ne_zero.mpr F.degree_pos.ne')

namespace Span

variable (env : Span F M₀ Λ)
include env

theorem pos : 0 < M₀ := by linarith [env.min]

theorem long : 10000*M₀^3 ≤ stretch F Λ := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr F.degree_pos)).mpr
  exact (mul_le_mul_of_nonneg_left env.dim (by have := env.pos; positivity :
    0 ≤ 10000*M₀^3)).trans (by linarith only [env.wide])

theorem square : 10000*M₀^2 ≤ stretch F Λ := by
  nlinarith [mul_nonneg (sq_nonneg M₀) (show 0 ≤ M₀-1 by linarith [env.min]),env.long]

theorem enough : 10000*M₀ ≤ stretch F Λ := by nlinarith [env.square,env.min]

theorem covered : 10000*M₀^2 ≤ Λ := by
  nlinarith [env.square,stretch_dim F Λ,dim_one F,env.enough,env.pos]

theorem large : 1000000 ≤ Λ := by nlinarith [env.covered,env.min]

theorem small_reps (hi : I ≠ 0) (hl : logN I ≤ Λ/8) (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (reach F Λ), x₀ - y₀ ∈ I := by
  let r := stretch F Λ
  have ds : deg F.K = (F.degree:ℝ) := rfl
  have hs : logN I + delta F.K/2 + 2*deg F.K ≤
      ∑ w : InfinitePlace F.K, (w.mult:ℝ)*(r/6) := by
    rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
    change _ ≤ deg F.K*(stretch F Λ/6)
    rw [ds]
    nlinarith [env.dim, env.disc, env.covered, env.min, stretch_dim F Λ]
  obtain ⟨v,hv,hv',h⟩ := small_point hi _ hs
  obtain ⟨B⟩ := PrimeMass.frame env.disc
  obtain ⟨y,hy,hd⟩ := rounded B hv' ((mem_box (R := exp (r/6))).mpr
    (fun σ => h (InfinitePlace.mk σ))) x₀
  refine ⟨y,mem_box.mpr fun σ => (mem_box.mp hy σ).trans ?_, Ideal.mem_of_dvd _ hd hv⟩
  calc
    _ ≤ exp M₀ * exp (PrimeMass.height F M₀) * exp (r/6) := by
      gcongr
      linarith [env.dim, add_one_le_exp M₀]
    _ ≤ reach F Λ := by
      rw [← exp_add,← exp_add,reach,exp_le_exp]
      unfold r PrimeMass.height
      nlinarith [env.min,env.dim,env.square]

end Span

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

/-- We identify characters of different quotients on the whole integer ring. -/
abbrev Frequency (F : StableField) := AddChar (𝓞 F.K) ℂ

def periodic (I : Ideal (𝓞 F.K)) (χ : Frequency F) : Prop := ∀ x ∈ I, χ x = 1

def extend (I₀ : NZ F.K) (χ : AddChar (Residues I₀) ℂ) : Frequency F :=
  χ.compAddMonoidHom (Ideal.Quotient.mk I₀.val).toAddMonoidHom

def spectrum (I₀ : NZ F.K) : Finset (Frequency F) :=
  univ.image (extend I₀)

def wave (χ : Frequency F) (z : ℂ) := χ (reprZ F z)

theorem nz (I₀ : NZ F.K) : I₀.val ≠ 0 := nonZeroDivisors.ne_zero I₀.property

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

theorem periodic.mono (h : periodic I χ) (hk : J ≤ I) : periodic J χ :=
  fun x hx => h x (hk hx)

theorem periodic.sup (h : periodic I χ) (h' : periodic J χ) : periodic (I ⊔ J) χ := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [AddChar.map_add_eq_mul,h a ha,h' b hb,one_mul]

theorem periodic.eq (h : periodic I χ) (hv : v₀ - w₀ ∈ I) : χ v₀ = χ w₀ := by
  calc
    _ = χ (v₀ - w₀ + w₀) := by rw [sub_add_cancel]
    _ = _ := by rw [AddChar.map_add_eq_mul,h _ hv,one_mul]

theorem ext_apply (I₀ : NZ F.K) (f : AddChar (Residues I₀) ℂ) (v : 𝓞 F.K) :
    extend I₀ f v = f (Ideal.Quotient.mk I₀.val v) := rfl

theorem ext_inj (I₀ : NZ F.K) : Function.Injective (extend I₀) := by
  intro f g h
  apply AddChar.ext
  intro x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun t : Frequency F => t v) h

theorem mem_spectrum : χ ∈ spectrum I₀ ↔ periodic I₀.val χ := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    intro x hx
    rw [ext_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]
  · intro h
    let ρ := Ideal.Quotient.mk I₀.val
    let s := Function.invFun ρ
    have hs (x : Residues I₀) : ρ (s x) = x :=
      Function.rightInverse_invFun Ideal.Quotient.mk_surjective x
    have e (v : 𝓞 F.K) : χ (s (ρ v)) = χ v :=
      h.eq (Ideal.Quotient.eq.mp (hs _))
    let f : AddChar (Residues I₀) ℂ :=
      { toFun := fun z => χ (s z)
        map_zero_eq_one' := by rw [← map_zero ρ,e,AddChar.map_zero_eq_one]
        map_add_eq_mul' := by
          intro a b
          conv_lhs => rw [← hs a,← hs b,← map_add,e,AddChar.map_add_eq_mul] }
    exact mem_image.mpr ⟨f,mem_univ _,AddChar.ext _ _ e⟩

theorem spectrum_size (I₀ : NZ F.K) : ((spectrum I₀).card:ℝ) = sizeI I₀ := by
  rw [spectrum,card_image_of_injective _ (ext_inj _),card_univ,
    AddChar.card_eq,residues_card]; rfl

theorem spectrum_phase (h : χ ∈ spectrum I₀) : Phase (integral F) (wave χ) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact (admits_residue I₀).phase f

theorem fourier (I₀ : NZ F.K) (v w : 𝓞 F.K) :
    ∑ χ ∈ spectrum I₀, χ v * conj (χ w) =
      if v - w ∈ I₀.val then (sizeI I₀:ℂ) else 0 := by
  rw [spectrum,sum_image (ext_inj _).injOn]
  simp only [ext_apply]
  rw [full_orth,res_q,Ideal.Quotient.eq]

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

def Short (Λ : ℝ) (χ : Frequency F) : Prop :=
  ∃ I₀ : NZ F.K, logN I₀.val ≤ Λ/16 ∧ χ ∈ spectrum I₀

theorem Short.phase (h : Short Λ χ) : Phase (integral F) (wave χ) := by
  obtain ⟨_,_,hm⟩ := h
  exact spectrum_phase hm

theorem periodic.div (h : periodic I χ) (h' : periodic J ψ) :
    periodic (I*J) (χ/ψ) := by
  intro x hx
  rw [AddChar.div_apply,h _ (Ideal.mul_le_left hx),
    h' _ (J.neg_mem (Ideal.mul_le_right hx)),mul_one]

theorem periodic.mul (h : periodic I χ) (h' : periodic J ψ) :
    periodic (I*J) (χ*ψ) := by
  intro x hx
  rw [AddChar.mul_apply,h _ (Ideal.mul_le_left hx),
    h' _ (Ideal.mul_le_right hx),mul_one]

theorem at_eval (χ : Frequency F) (x : 𝓞 F.K) : wave χ (F.evalC x) = χ x := by
  rw [wave,rep_eval]

theorem eval_in (F : StableField) (x : 𝓞 F.K) : F.evalC x ∈ integral F := ⟨x,rfl⟩

theorem sub_wave (h : Phase (integral F) (wave ψ)) (χ : Frequency F) (x : ℂ) :
    wave (χ/ψ) x = wave χ x * conj (wave ψ x) := by
  have hm := h.neg (eval_in F (reprZ F x))
  rw [← map_neg, at_eval, at_eval] at hm
  exact congrArg (fun z => χ (reprZ F x)*z) hm

theorem far {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {f : AddChar Γ ℂ} (hf : f ≠ 1) :
    ∃ x, 1 ≤ ‖f x - 1‖ := by
  by_contra! h
  have hh := (norm_sum_le (univ : Finset Γ) (fun x => f x - 1)).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x))
  simpa [sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one hf] using hh

theorem Short.apart (env : Span F M₀ Λ) (h : Short Λ χ) (h' : Short Λ ψ) (hne : χ ≠ ψ) :
    Phase (integral F) (wave (χ/ψ)) ∧
    ∃ z ∈ Lattice.box F.K (reach F Λ), 1 ≤ ‖wave (χ/ψ) (F.evalC z) - 1‖ := by
  obtain ⟨I,hi,hm⟩ := h
  obtain ⟨J,hj,hn⟩ := h'
  have hc : χ/ψ ∈ spectrum (I*J) :=
    mem_spectrum.mpr ((mem_spectrum.mp hm).div (mem_spectrum.mp hn))
  refine ⟨spectrum_phase hc,?_⟩
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  have hfn : f ≠ 1 := by
    intro h
    apply hne
    apply div_eq_one.mp
    rw [← hf,h]
    exact AddChar.ext _ _ (fun x => rfl)
  obtain ⟨x,hx⟩ := far hfn
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs : logN (I*J).val ≤ Λ/8 := by
    change logN (I.val*J.val) ≤ _
    rw [logN_mul (nz I) (nz J)]
    linarith
  obtain ⟨z,hz,hz'⟩ := env.small_reps (nz (I*J)) hs v
  refine ⟨z,hz,?_⟩
  rw [at_eval,← (mem_spectrum.mp hc).eq hz',← hf,ext_apply]
  exact hx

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

def cube (F : StableField) (H : ℝ) := (Lattice.box F.K H).image F.evalC

theorem mem_cube : x ∈ cube F H ↔ Whole F x H := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨(show IsIntegral ℤ (v:F.K) from v.property).map F.K.subtype.toIntAlgHom, v,rfl, mem_box.mp hv⟩
  · intro h
    exact mem_image.mpr ⟨_,reprZ_box h,eval_rep (whole_in h)⟩

theorem cube_zero (F : StableField) (h : 0 ≤ H) : 0 ∈ cube F H := by
  exact mem_image.mpr ⟨0,mem_box.mpr (by simpa),map_zero _⟩

theorem cube_in : ∀ x ∈ cube F H, x ∈ integral F :=
  fun _ hx => whole_in (mem_cube.mp hx)

theorem cube_card (F : StableField) (h : 0 ≤ H) :
    ((cube F H).card:ℝ) ≤ (2*H+1)^F.degree := by
  rw [cube,card_image_of_injective _ F.evalC_injective]
  exact card_box _ h

theorem in_cube {J : ℝ} (h : U ⊆ cube F H) (hn : (n:ℝ) * H ≤ J) :
    n • U ⊆ cube F J :=
  fun _ hx => mem_cube.mpr ((Whole.nsmul (fun _ hu => mem_cube.mp (h hu)) hx).mono hn)

namespace Span

def bill (M₀ Λ : ℝ) := exp (Λ + 2*M₀^2)

variable (env : Span F M₀ Λ)
include env

theorem rpos : 1000000 ≤ stretch F Λ := by linarith [env.enough,env.min]

theorem basis_card (h : P ⊆ cube F (radius F M₀ Λ)) :
    (P.card:ℝ) ≤ bill M₀ Λ := by
  have hh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  apply (cube_card F hh).trans
  have hc : 2*radius F M₀ Λ + 1 ≤ exp (2*M₀+stretch F Λ) := by
    rw [radius,show 2*M₀+stretch F Λ = M₀ + (M₀+stretch F Λ) by ring, exp_add M₀ (M₀+stretch F Λ)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp M₀,env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,bill,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]

theorem shift_card (h : P ⊆ cube F (radius F M₀ Λ)) (hb : B ⊆ cube F (exp (stretch F Λ))) :
    ((P - (16*F.degree) • B).card:ℝ) ≤ exp (Λ+3*M₀^2) := by
  let r := stretch F Λ
  have eh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  have eb : exp r * (16 * (F.degree:ℝ)) ≤ radius F M₀ Λ := by
    rw [radius,add_comm,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hh := add_one_le_exp (M₀/2)
    rw [show M₀ = M₀/2 + M₀/2 by ring,exp_add]
    nlinarith [env.min,env.dim]
  have hi : P - (16*F.degree) • B ⊆ cube F (2*radius F M₀ Λ) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    apply mem_cube.mpr
    refine ((mem_cube.mp (h hy)).sub (Whole.nsmul (fun _ hx => mem_cube.mp (hb hx)) hz)).mono ?_
    push_cast
    change _ + 16 * (F.degree:ℝ) * exp r ≤ _
    linarith
  apply (Nat.cast_le.mpr (card_le_card hi)).trans
  apply (cube_card F (show 0 ≤ 2*radius F M₀ Λ by positivity)).trans
  have hc : 2*(2*radius F M₀ Λ)+1 ≤ exp (3*M₀+stretch F Λ) := by
    rw [radius,show 3*M₀+stretch F Λ = 2*M₀ + (M₀+stretch F Λ) by ring,exp_add (2*M₀)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp (2*M₀),env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]

end Span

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

/-! Choosing a smoothing set by slow growth of a sequence of sumsets. -/
theorem slow_step {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/4)
    (h : ((n • U).card:ℝ) < exp (n*a)) :
    ∃ k < n, 2*(((k • U+U).card:ℝ) - (k • U).card) ≤ 4*a*(k • U).card := by
  have e : exp a ≤ 1+2*a := (exp_bound_div_one_sub_of_interval ha.le
    (by linarith)).trans ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr (by nlinarith))
  by_contra! hn
  suffices hh : ∀ i ≤ n, exp (i*a) ≤ ((i • U).card:ℝ) from (not_le.mpr h) (hh n le_rfl)
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := hi
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_smul,one_smul]
    refine (mul_le_mul (ih hi'.le) e (exp_pos _).le (Nat.cast_nonneg _)).trans ?_
    linarith [hn i hi']

namespace Span

variable (env : Span F M₀ Λ)
include env

theorem cushion :
    ∃ B ⊆ cube F (exp (stretch F Λ)), B.Nonempty ∧
      2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card := by
  let r := stretch F Λ
  let U := cube F (reach F Λ)
  let n := ⌈16*Λ * exp (r/8)⌉₊
  let a := exp (-(r/8))/4
  have hr : 1000000 ≤ r := env.rpos
  have hr' : 10000*(F.degree:ℝ) ≤ r := by unfold r; linarith [env.enough,env.dim]
  have hr2 : r*F.degree = Λ := stretch_dim F Λ
  have hn : (n:ℝ) * reach F Λ ≤ exp r := by
    have hl : 0 < Λ := by linarith [env.large]
    have h1 : (n:ℝ) ≤ (16*Λ+1)*exp (r/8) := by
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*Λ * exp (r/8))).le.trans
        (by linarith [add_one_le_exp (r/8)])
    have h2 : 16*Λ+1 ≤ exp (r/2) := by
      rw [show r/2 = r/4 + r/4 by ring,exp_add]
      nlinarith [add_one_le_exp (r/4)]
    unfold reach
    change (n:ℝ) * exp (r/4) ≤ _
    refine (mul_le_mul_of_nonneg_right (h1.trans
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  have small (k : ℕ) (h : k ≤ n) : k • U ⊆ cube F (exp r) :=
    in_cube (Subset.refl _) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (exp_pos _).le).trans hn)
  have hh : (n:ℝ)*a ≥ 4*Λ := by
    calc
      _ ≥ (16*Λ * exp (r/8))*a :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold a; positivity)
      _ = 4*Λ := by rw [show a = (exp (r/8))⁻¹/4 by unfold a; rw [exp_neg]]; field_simp; ring
  have hw : ((n • U).card:ℝ) < exp (n*a) := by
    have sub : n • U ⊆ cube F (radius F M₀ Λ) := fun x hx => mem_cube.mpr
      ((mem_cube.mp (small n le_rfl hx)).mono (exp_le_exp.mpr (by unfold r; linarith [env.min])))
    apply (env.basis_card sub).trans_lt
    rw [bill,exp_lt_exp]
    linarith [env.covered,env.large]
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/4 := by
    unfold a
    gcongr
    exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨k,hk,h⟩ := slow_step ha hb hw
  exact ⟨k • U, small k hk.le,
    ⟨0,Finset.zero_mem_nsmul (cube_zero F (exp_pos _).le)⟩,
    by rw [show exp (-(stretch F Λ/8)) = 4*a by unfold a r; ring]; exact h⟩

end Span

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

namespace Span
variable (env : Span F M₀ Λ)
include env

theorem decorrelate (hb : B ⊆ cube F (exp (stretch F Λ))) (hn : B.Nonempty)
    (hm : 2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card)
    (h : Short Λ χ) (h' : Short Λ ψ) (he : χ ≠ ψ) :
    (‖corr B (wave χ) (wave ψ)‖ / B.card)^(16*F.degree) ≤ exp (-2*Λ) := by
  obtain ⟨ha,z,hz,hf⟩ := h.apart env h' he
  have ht := phase_move ha (fun x hx => cube_in x (hb hx))
    (cube_zero F (exp_pos _).le) (mem_image_of_mem F.evalC hz) (eval_in F z)
  have hc : corr B (wave χ) (wave ψ) = ∑ x ∈ B, wave (χ/ψ) x :=
    sum_congr rfl (fun x _ => (sub_wave h'.phase χ x).symm)
  rw [hc]
  have hd : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hn.card_pos
  have hl := (div_le_iff₀ hd).mpr ((le_mul_of_one_le_left (norm_nonneg _)
    hf).trans (ht.trans hm))
  apply (pow_le_pow_left₀ (by positivity) hl _).trans
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [stretch_dim F Λ]

theorem test_box (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))) := by
  obtain ⟨B,hb,hn,hm⟩ := env.cushion
  have h : Tested B 𝒳 (fun _ => 1) wave (16*F.degree) (1+𝒳.card*exp (-2*Λ)) := by
    intro χ hχ
    apply le_trans (b := ∑ ψ ∈ 𝒳, ((if χ = ψ then (1:ℝ) else 0) + exp (-2*Λ)))
    · apply sum_le_sum
      intro ψ hψ
      rw [one_mul]
      split
      · exact (pow_le_one₀ (overlap_nonneg B _ _)
          (overlap_le (hs χ hχ).phase (hs ψ hψ).phase B)).trans
            (le_add_of_nonneg_right (exp_pos _).le)
      · rename_i he
        rw [zero_add]
        exact env.decorrelate hb hn hm (hs χ hχ) (hs ψ hψ) he
    · rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,sum_const,nsmul_eq_mul]
  intro f
  apply (h.lift (fun _ _ => zero_le_one) (fun χ hχ => (hs χ hχ).phase)
    hn (fun x hx => cube_in x (hb hx)) cube_in f).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (env.shift_card (Subset.refl _) hb) (by positivity))
    (Energy.nonneg (fun _ _ => zero_le_one) _)

theorem synthesis (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+4*M₀^2)) := by
  have h := env.test_box hs
  have h0 := h.dual (fun _ _ => zero_le_one) (by positivity)
    (singleton_subset_iff.mpr (cube_zero F (exp_pos _).le)) (fun _ => 1)
  have h1 : ∀ χ ∈ 𝒳, wave χ 0 = 1 := fun χ hχ => (hs χ hχ).phase.zero
  simp only [sum_singleton, one_mul, norm_one,one_pow,mul_one] at h0
  have hc : (𝒳.card:ℝ) ≤ exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) := by
    have h' : ∑ χ ∈ 𝒳, ‖wave χ 0‖ ^ 2 = ∑ _ ∈ 𝒳, (1:ℝ) :=
      sum_congr rfl (fun χ hχ => by rw [h1 χ hχ,norm_one,one_pow])
    rw [h'] at h0
    simpa using h0
  have hl : exp (Λ+3*M₀^2) * exp (-2*Λ) ≤ 1/2 := by
    rw [← exp_add, show Λ+3*M₀^2 + -2*Λ = -(Λ-3*M₀^2) by ring,exp_neg]
    rw [inv_eq_one_div]
    gcongr
    linarith [env.large,env.covered,add_one_le_exp (Λ-3*M₀^2)]
  have he : exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) ≤ exp (Λ+4*M₀^2) := by
    apply le_trans (b := exp (Λ+3*M₀^2)*2)
    · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) 𝒳.card)]
    · rw [show Λ+4*M₀^2 = (Λ+3*M₀^2)+M₀^2 by ring,exp_add (Λ+3*M₀^2)]
      gcongr
      nlinarith [add_one_le_exp (M₀^2),env.min]
  exact fun f => (h f).trans (mul_le_mul_of_nonneg_right he
    (Energy.nonneg (fun _ _ => zero_le_one) _))

theorem spectrum_bound (hs : ∀ χ ∈ 𝒳, Short Λ χ) (hu : U ⊆ cube F (radius F M₀ Λ))
    (d : ℂ → ℂ) :
    ∑ χ ∈ 𝒳, ‖∑ x ∈ U, d x * wave χ x‖ ^ 2 ≤ exp (Λ+4*M₀^2) * ∑ x ∈ U, ‖d x‖ ^ 2 := by
  simpa only [one_mul] using
    (env.synthesis hs).dual (fun _ _ => zero_le_one) (exp_pos _).le hu d
end Span

end Wide

end Signal
end Erdos89.Rotation

end

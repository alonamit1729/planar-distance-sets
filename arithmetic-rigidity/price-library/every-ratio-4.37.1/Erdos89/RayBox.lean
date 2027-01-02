module

public import Erdos89.LargeElement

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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Steps
variable (s₀ : Steps F β M Z) {o : ι}

theorem bound {x : 𝓞 F.K} (hx : s₀.Fits x)
    {y : ι → 𝓞 F.K} (hy : y ∈ sized F M a) (σ : F.K →+* ℂ) :
    ‖emb σ (s₀.eval y)‖ ≤ exp (2*(Fintype.card ι:ℝ)+a) * ‖emb σ x‖ := by
  rw [eval, map_sum]
  calc
    _ ≤ ∑ _ : ι, exp a * (2 * ‖emb σ x‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i _
      rw [map_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_sized.mp hy i σ) (norm_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hx i σ) (exp_pos _).le)
    _ = 2*(Fintype.card ι:ℝ) * exp a * ‖emb σ x‖ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [exp_add]
      gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

def radius (x : 𝓞 F.K) (a : ℝ) (σ : F.K →+* ℂ) := exp a * ‖emb σ x‖

theorem radius_pos {x : 𝓞 F.K} (hx : x ≠ 0) (a : ℝ) (σ : F.K →+* ℂ) :
    0 < radius x a σ := by
  have hn : emb σ x ≠ 0 := by
    intro he
    have h := σ.injective (show σ (x:F.K) = σ 0 by rw [map_zero]; exact he)
    exact hx (Subtype.ext h)
  exact mul_pos (exp_pos _) (norm_pos_iff.mpr hn)

theorem radius_conj (x : 𝓞 F.K) (a : ℝ)
    (h : ∀ z, τ z = conj (σ z)) : radius x a σ = radius x a τ := by
  simp [radius, emb, h]

theorem radius_prod (x : 𝓞 F.K) (a : ℝ) :
    ∏ σ, radius x a σ = exp (F.degree * a) * (Ideal.absNorm (principal x):ℝ) := by
  simp only [radius, prod_mul_distrib, prod_const, card_univ, Embeddings.card, ← exp_nat_mul,
    StableField.degree, integral_norm]


end Steps

end Project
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

def IntegralHold (F : StableField) (I : Ideal (𝓞 F.K)) (T : ℝ)
    (R₀ : (F.K →+* ℂ) → ℝ) (v : ℂ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ ∃ x ∈ I,
    inc F x = m*v ∧ ∀ σ, ‖emb σ x‖ ≤ R₀ σ

variable {I₀ : Ideal (𝓞 F.K)} {R₀ : (F.K →+* ℂ) → ℝ}

theorem IntegralHold.mem (h : IntegralHold F I₀ T R₀ v) : v ∈ F.K := by
  obtain ⟨m,hm,_,x,_,hx,_⟩ := h
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show v = inc F x / m by rw [hx]; exact (mul_div_cancel_left₀ v hn).symm]
  exact F.K.div_mem (show inc F x ∈ F.K from (x:F.K).property) (natCast_mem F.K m)

theorem IntegralHold.bound (h : IntegralHold F I₀ T R₀ v) (hv : v ∈ F.K) (σ : F.K →+* ℂ) :
    ‖σ ⟨v,hv⟩‖ ≤ R₀ σ := by
  obtain ⟨m,hm,_,x,_,hx,hb⟩ := h
  have he : (x:F.K) = m*(⟨v,hv⟩:F.K) := by
    apply Subtype.ext
    simp; exact hx
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  specialize hb σ
  change ‖σ (x:F.K)‖ ≤ _ at hb
  rw [he, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans hb

theorem IntegralHold.clear (h : IntegralHold F I₀ T R₀ v) (hv : v ∈ F.K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ) ≤ exp T ∧
      m*(⟨v,hv⟩:F.K) ∈ (I₀ : FractionalIdeal (𝓞 F.K)⁰ F.K) := by
  obtain ⟨m,hm,hu,x,hi,hx,_⟩ := h
  refine ⟨m,hm,hu,(FractionalIdeal.mem_coeIdeal _).mpr ⟨x,hi,?_⟩⟩
  apply Subtype.ext
  simp; exact hx

theorem integral_box (hn : I₀ ≠ ⊥) (hp : ∀ σ, 0 < R₀ σ)
    (hr : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R₀ σ = R₀ τ)
    (hd : log |(NumberField.discr F.K:ℝ)| ≤ T)
    (hv : ∏ σ, R₀ σ ≤ (P.card:ℝ) * exp T * Ideal.absNorm I₀)
    (hu : u ≠ 0) (h : ∀ z ∈ P, IntegralHold F I₀ T R₀ (u*(z-t))) :
    Nonempty (BoxData P F T) := by
  have hx : ∀ z ∈ P, IntegralHold F I₀ T R₀ (u*z + -(u*t)) := by
    intro z hz; rw [← sub_eq_add_neg, ← mul_sub]; exact h z hz
  refine ⟨⟨⟨u, -(u*t), hu, fun z hz => (hx z hz).mem⟩, I₀, FractionalIdeal.coeIdeal_ne_zero.mpr hn,
    R₀, hp, hr, hd, ?_, fun z hz => (hx z hz).bound _, fun z hz => (hx z hz).clear _⟩⟩
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  exact hv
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

/-- A displacement with a bounded lift whose short-coordinate projection vanishes. -/
def Good (x : ℂ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧
    ∃ y ∈ sized F M a, value F β y = m*x ∧ p₀.project (cast F y) = 0

theorem to_long (hy : p₀.project (cast F x₀) = 0) :
    Long M Z (p₀.liftInt x₀) := by
  rw [← long_cast F, lift_cast]
  exact hy

theorem value_lift (y : ι → 𝓞 F.K) :
    value F β (p₀.liftInt y) = (p₀.factor:ℂ) * value F β y := by
  unfold value
  rw [lift_cast, move]
  rfl

def amp (s₀ : Steps F β M Z) := s₀.u * (p₀.factor:ℂ)

theorem amp_ne (s₀ : Steps F β M Z) : p₀.amp s₀ ≠ 0 :=
  mul_ne_zero s₀.nz (fun h => p₀.nonzero (Subtype.ext h))

theorem good_hold (s₀ : Steps F β M Z)
    {δ₀ : 𝓞 F.K} (hf : s₀.Fits δ₀) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hT : a ≤ T) (h : p₀.Good x) :
    IntegralHold F (lattice F β M Z s₀.u) T
      (Steps.radius δ₀ (2*(Fintype.card ι:ℝ)+reducedPrice (Fintype.card ι) a Z))
      (p₀.amp s₀*x) := by
  obtain ⟨m,hm,hu,y,hy,hv,hp⟩ := h
  have hl := p₀.to_long hp
  refine ⟨m,hm,hu.trans (exp_le_exp.mpr hT),_,s₀.eval_mem hl,?_,
    s₀.bound hf (p₀.lift_bound ha hZ hy)⟩
  rw [s₀.eval_inc hl, value_lift, hv, amp]
  ring


end Pivot

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

def rayInput (F : StableField) (r : ℕ) (H a Z : ℝ) :=
  rounding F r (F.degree * H) (reducedPrice r a Z)

def rayPrice (F : StableField) (r k : ℕ) (H b a Z : ℝ) :=
  F.degree * (2*r+reducedPrice r a Z) + volumePrice F r k H b (rayInput F r H a Z)

theorem ray_volume {o : ι} (p : Chart P ι) (p₀ : Project.Model F p.β p.M a Z)
    (s₀ : Steps F p.β p.M Z) (h : Ray F p.β p.M a Z o) (ho : o ∉ short p.M Z)
    (hs : Source P U F H b) (hp : Additive.Small P k)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (ht : (Fintype.card ι:ℝ)*F.degree+1 ≤ exp (reducedPrice (Fintype.card ι) a Z)) :
    ∃ x : 𝓞 F.K, s₀.Fits x ∧ x ≠ 0 ∧ lattice F p.β p.M Z s₀.u ≠ ⊥ ∧
      ∏ σ, Steps.radius x (2*(Fintype.card ι:ℝ)+reducedPrice (Fintype.card ι) a Z) σ ≤
        exp (rayPrice F (Fintype.card ι) k H b a Z) * P.card *
          Ideal.absNorm (lattice F p.β p.M Z s₀.u) := by
  obtain ⟨x,hx,hl,hf⟩ := s₀.choose_large ht
  have hn := hf.nz ho (p.proper.positive o) (p.proper.nonzero o)
  refine ⟨_,hf,hn,lattice_ne (s₀.eval_mem hl) hn,?_⟩
  obtain ⟨B₀,_⟩ := hs.generates.frame hs.unit hs.height
  have hi := p₀.index h hl (s₀.eval_inc hl) hn ha hZ hx B₀
  have hi' : (Ideal.absNorm (principal (s₀.eval x)):ℝ) ≤
      (Ideal.absNorm (lattice F p.β p.M Z s₀.u):ℝ) *
        (values F p.β p.M (rayInput F (Fintype.card ι) H a Z)).card := by
    unfold rayInput; exact_mod_cast hi
  have hn' : 0 ≤ rayInput F (Fintype.card ι) H a Z := by
    unfold rayInput rounding reducedPrice pivotPrice
    positivity
  rw [Steps.radius_prod, rayPrice, exp_add]
  refine (mul_le_mul_of_nonneg_left (hi'.trans
    (mul_le_mul_of_nonneg_left (hs.value_count p hp hH hb hn') (by positivity))) (exp_pos _).le).trans ?_
  exact le_of_eq (by ring)


end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

/-- The one-direction alternative supplies the required box via an ideal index. -/
theorem ray_box {o : ι} (p : Chart P ι) (p₀ : Project.Model F p.β p.M a Z)
    (h : Ray F p.β p.M a Z o) (ho : o ∉ short p.M Z)
    (hs : Source P U F H b) (hp : Additive.Small P k)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (ht : (Fintype.card ι:ℝ)*F.degree+1 ≤ exp (reducedPrice (Fintype.card ι) a Z))
    (hd : frameCost F (F.degree*H) ≤ T) (hT : a ≤ T)
    (hq : exp (rayPrice F (Fintype.card ι) k H b a Z) * P.card ≤ Q.card * exp T)
    (hg : ∀ z ∈ Q, p₀.Good (z-t)) :
    Nonempty (BoxData Q F T) := by
  obtain ⟨s₀⟩ := h.steps (p.proper.nonzero o)
  obtain ⟨x,hf,hx,hn,hv⟩ := ray_volume p p₀ s₀ h ho hs hp hH hb ha hZ ht
  exact integral_box hn (Steps.radius_pos hx _) (fun _ _ => Steps.radius_conj x _)
    (hs.discr.trans hd) (hv.trans (mul_le_mul_of_nonneg_right hq (by positivity)))
    (p₀.amp_ne s₀) (fun z hz => p₀.good_hold s₀ hf ha hZ hT (hg z hz))

#print axioms ray_box


end Project
end Erdos89.Rotation

end

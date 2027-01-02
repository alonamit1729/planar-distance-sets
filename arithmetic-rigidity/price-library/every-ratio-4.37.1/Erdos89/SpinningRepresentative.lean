module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.ScaleWeight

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

theorem dim_base (h : Nonreal F) : deg (base F) * 2 = (F.degree:ℝ) := by
  have ht := Module.finrank_mul_finrank ℚ (base F) F.K
  rw [dim h] at ht
  unfold deg StableField.degree
  exact_mod_cast ht

theorem log_principal (x : 𝓞 L₀) :
    log (↑|(Algebra.norm ℚ) (x:L₀)|:ℝ) = logN (principal x) := by
  rw [← Algebra.coe_norm_int,logN,Lattice.principal,Ideal.absNorm_span_singleton]
  simp

theorem norm_flip (z : 𝓞 F.K) :
    logN (principal (F.flip z)) = logN (principal z) := by
  have h : principal (F.flip z) = Ideal.map (F.flip : 𝓞 F.K →+* 𝓞 F.K) (principal z) := by
    simp only [Lattice.principal,Ideal.map_span,Set.image_singleton,RingHom.coe_coe]
  rw [h,logN,map_size]; rfl

theorem log_principal_mul {x y : 𝓞 L₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    logN (principal (x*y)) = logN (principal x) + logN (principal y) := by
  rw [← logN_mul (principal_ne.mpr hx) (principal_ne.mpr hy)]
  simp only [Lattice.principal,Ideal.span_singleton_mul_span_singleton]

theorem flip_ne (hz : v₀ ≠ 0) : F.flip v₀ ≠ 0 := F.flip.map_ne_zero_iff.mpr hz

theorem up_fixed (y : Lower F) : F.flip (up F y) = up F y := by
  apply RingOfIntegers.ext
  change F.conjHom (up F y:F.K) = _
  rw [up_cast]
  exact (mem_base F _).mp (y:base F).property

theorem up_nz {y : Lower F} (hy : y ≠ 0) : up F y ≠ 0 :=
  fun e => hy (FaithfulSMul.algebraMap_injective _ _ (e.trans (map_zero (up F)).symm))

def drift (σ : F.K →+* ℂ) (z : 𝓞 F.K) :=
  (ell σ z + ell σ (F.flip z)) * F.degree / 2 - logN (principal z)

theorem drift_mul {x y : 𝓞 F.K} (hx : x ≠ 0) (hy : y ≠ 0) (σ : F.K →+* ℂ) :
    drift σ (x*y) = drift σ x + drift σ y := by
  unfold drift
  rw [ell_mul σ hx hy,map_mul,ell_mul σ (flip_ne hx) (flip_ne hy),log_principal_mul hx hy]
  ring

theorem drift_sum (hz : v₀ ≠ 0) : ∑ σ, drift σ v₀ = 0 := by
  unfold drift
  rw [sum_sub_distrib,← sum_div, ← sum_mul,sum_add_distrib,ell_sum hz,
    ell_sum (flip_ne hz),norm_flip,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,
    ← StableField.degree]
  ring

theorem drift_nat (F : StableField) (hn : n ≠ 0) (σ : F.K →+* ℂ) :
    drift σ n = 0 := by
  have hh : (n:𝓞 F.K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [drift, map_natCast, ← ell_sum hh]
  simp only [ell,map_natCast,Complex.norm_natCast,sum_const,card_univ,Embeddings.card,
    nsmul_eq_mul, StableField.degree]
  ring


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

theorem logN_above (h : Nonreal F) {A₀ : Ideal (Lower F)} (ha : A₀ ≠ 0) :
    logN (above A₀) = 2*logN A₀ := by
  rw [logN,above,up,map_norm h,Nat.cast_pow,log_pow]
  norm_num [logN]

theorem logN_up (h : Nonreal F) {y : Lower F} (hy : y ≠ 0) :
    logN (principal (up F y)) = 2*logN (principal y) := by
  rw [← logN_above h (principal_ne.mpr hy)]
  simp only [above,Lattice.principal,Ideal.map_span,Set.image_singleton]

theorem norm_base (h : Nonreal F) (z : 𝓞 F.K) :
    rise F (Algebra.norm (base F) (z:F.K)) = (z:F.K) * (F.flip z:F.K) := by
  let : Algebra.IsQuadraticExtension (base F) F.K := ⟨dim h⟩
  rw [rise,Algebra.norm_eq_prod_automorphisms,(autos h).1,prod_pair (autos h).2]
  rfl

def lowerEmb (σ : F.K →+* ℂ) := σ.comp (rise F)

theorem log_rel (h : Nonreal F) (hz : v₀ ≠ 0) (σ : F.K →+* ℂ) :
    log ‖lowerEmb σ (Algebra.norm (base F) (v₀:F.K))‖ =
      ell σ v₀ + ell σ (F.flip v₀) := by
  rw [lowerEmb,RingHom.comp_apply, norm_base h,map_mul,norm_mul]
  exact log_mul (ell_pos σ hz).ne' (ell_pos σ (flip_ne hz)).ne'

theorem log_lift (σ : F.K →+* ℂ) (y : Lower F) :
    ell (lowerEmb σ) y = ell σ (up F y) := by
  change log ‖σ (rise F (y:base F))‖ = log ‖σ (up F y:F.K)‖
  rw [up_cast]

theorem choose_scale (h : Nonreal F) (hz : v₀ ≠ 0) {B₀ : Ideal (Lower F)} (hb : B₀ ≠ 0) :
    ∃ y : Lower F, y ≠ 0 ∧ ∃ A₀ : Ideal (Lower F), A₀ ≠ 0 ∧ principal y = B₀*A₀ ∧
      ∀ σ, drift σ v₀ + drift σ (up F y) + 2*logN A₀ ≤ delta (base F) + 2*F.degree := by
  have hn : (v₀:F.K) ≠ 0 := fun he => hz (RingOfIntegers.ext he)
  have hnn := (Algebra.norm_ne_zero_iff (R := base F)).mpr hn
  obtain ⟨y,hy,hy₀,hs⟩ := scale_weight hb _ hnn (X := logN (principal v₀))
    (by rw [Algebra.norm_norm, log_principal])
  obtain ⟨A₀,ha⟩ := Ideal.dvd_span_singleton.mpr hy
  change principal y = B₀*A₀ at ha
  have ha₀ := right_ne_zero_of_mul (ha ▸ principal_ne.mpr hy₀ : B₀*A₀ ≠ 0)
  refine ⟨y,hy₀,A₀,ha₀,ha,fun σ => ?_⟩
  specialize hs (lowerEmb σ)
  rw [log_lift,log_rel h hz] at hs
  unfold drift
  rw [up_fixed,logN_up h hy₀,ha, logN_mul hb ha₀, ← dim_base h]
  linarith only [hs]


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

def pad (J : Ideal (𝓞 L₀)) := Classical.choose (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))

theorem pad_mul (J : Ideal (𝓞 L₀)) : J * pad J = principal (Ideal.absNorm J:𝓞 L₀) :=
  (Classical.choose_spec (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))).symm

theorem pad_ne {J : Ideal (𝓞 L₀)} (hj : J ≠ 0) : pad J ≠ 0 :=
  right_ne_zero_of_mul (show J * pad J ≠ 0 by
    rw [pad_mul]; exact principal_ne.mpr (Nat.cast_ne_zero.mpr (norm_nonzero hj)))

def Spins (z : 𝓞 F.K) (u : ℂ) : Prop := F.evalC z = u * F.evalC (F.flip z)

theorem Spins.adjust {w : 𝓞 F.K} {y : Lower F} (h : Spins v₀ u) (hn : n ≠ 0)
    (hw : (n:𝓞 F.K)*w = v₀*up F y*m) : Spins w u := by
  unfold Spins at *
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0)
  rw [← map_natCast F.evalC, ← map_mul,hw,mul_left_comm,← map_mul,← map_natCast F.flip n,
    ← map_mul F.flip,hw,map_mul F.flip,map_mul F.flip,up_fixed,map_natCast]
  simp only [map_mul,h,mul_assoc]

theorem lower_principal {A₀ : Ideal (Lower F)} :
    above A₀ * above (pad A₀) = principal (Ideal.absNorm A₀:𝓞 F.K) := by
  rw [above,above,← Ideal.map_mul,pad_mul,Lattice.principal,Ideal.map_span,
    Set.image_singleton,map_natCast]
  rfl

theorem adjust_equation {y : Lower F} {A₀ : Ideal (Lower F)} {J M₀ : Ideal (𝓞 F.K)}
    (hJ : overlap v₀ * J = above (below (overlap v₀)))
    (hy : principal y = pad (below (overlap v₀))*A₀)
    (hv : principal v₀ = overlap v₀*M₀) :
    principal (v₀ * up F y * (Ideal.absNorm J:𝓞 F.K)) =
      principal (Ideal.absNorm (below (overlap v₀)):𝓞 F.K) * (M₀ * above A₀ * pad J) := by
  have hu : principal (up F y) = above (principal y) := by
    simp only [above,Lattice.principal,Ideal.map_span,Set.image_singleton]
  have hp (x y : 𝓞 F.K) : principal (x*y) = principal x * principal y :=
    (Ideal.span_singleton_mul_span_singleton _ _).symm
  rw [hp,hp,hv,hu,hy,← pad_mul,← lower_principal,← hJ]
  rw [above,Ideal.map_mul]
  unfold above
  ac_rfl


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

theorem extract {v : 𝓞 L₀} {I : Ideal (𝓞 L₀)} (hn : n ≠ 0) (hv : v ≠ 0)
    (he : principal v = principal (n:𝓞 L₀)*I) :
    ∃ w : 𝓞 L₀, w ≠ 0 ∧ (n:𝓞 L₀) * w = v ∧ principal w = I := by
  have h : (n:𝓞 L₀) ∣ v := Ideal.mem_span_singleton.mp (Ideal.dvd_span_singleton.mp ⟨I,he⟩)
  obtain ⟨w,rfl⟩ := h
  refine ⟨w,right_ne_zero_of_mul hv,rfl,?_⟩
  apply mul_left_cancel₀ (principal_ne.mpr (Nat.cast_ne_zero.mpr hn) : principal (n:𝓞 L₀) ≠ 0)
  rw [← he,Lattice.principal,Lattice.principal,Ideal.span_singleton_mul_span_singleton]
  rfl

def loss (F : StableField) := delta (base F) + 2*F.degree

theorem loss_bounds (h : Nonreal F) :
    0 ≤ loss F ∧ loss F ≤ delta F.K/2 + 2*F.degree := by
  have he : delta F.K = logN (exceptional F) + 2*delta (base F) := by
    apply exp_injective
    rw [exp_delta, exp_add,exp_logN (exceptional_ne F),two_mul,exp_add,exp_delta,← sq]
    have ht := congrArg (Nat.cast (R := ℝ)) (disc h)
    simpa [exceptional] using ht
  unfold loss
  exact ⟨add_nonneg (PrimeMass.discr_log_nonneg _) (by positivity),
    by linarith only [he,logN_nonneg (exceptional_ne F)]⟩

theorem down (h : Nonreal F) (hz : v₀ ≠ 0) (hs : Spins v₀ u)
    (hm : principal v₀ = overlap v₀ * I₀) :
    ∃ (J : Ideal (𝓞 F.K)) (A₀ : Ideal (Lower F)) (w : 𝓞 F.K),
      J ∣ exceptional F ∧ A₀ ≠ 0 ∧ w ≠ 0 ∧ Spins w u ∧
      principal w = I₀ * above A₀ * pad J ∧
      ∀ σ, drift σ w + 2*logN A₀ ≤ loss F := by
  obtain ⟨J,hJ,he⟩ := factor_overlap h hz
  have hn := norm_nonzero (below_ne (overlap_ne hz))
  have hn' : (Ideal.absNorm (below (overlap v₀)):𝓞 F.K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ht := norm_nonzero (ne_zero_of_dvd_ne_zero (exceptional_ne F) hJ)
  have ht' : (Ideal.absNorm J:𝓞 F.K) ≠ 0 := Nat.cast_ne_zero.mpr ht
  obtain ⟨y,hy,A₀,ha,hy',hb⟩ := choose_scale h hz (pad_ne (below_ne (overlap_ne hz)))
  have huv := mul_ne_zero hz (up_nz hy)
  obtain ⟨w,hw,hw',hwI⟩ := extract hn (mul_ne_zero huv ht') (adjust_equation he hy' hm)
  refine ⟨J,A₀,w,hJ,ha,hw,hs.adjust hn hw',hwI,fun σ => ?_⟩
  have hp := congrArg (drift σ) hw'
  rw [drift_mul hn' hw, drift_nat _ hn, drift_mul huv ht',drift_mul hz (up_nz hy),
    drift_nat _ ht,zero_add,add_zero] at hp
  rw [hp]
  exact hb σ


end Descent
end Erdos89.Rotation

end

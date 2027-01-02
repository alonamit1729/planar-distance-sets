module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.UniformMertens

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

variable (F)

def bar : F.K ≃ₐ[ℚ] F.K :=
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv

def Nonreal := bar F ≠ 1

theorem bar_mul : bar F * bar F = 1 := by apply AlgEquiv.ext; intro x; exact F.conjHom_inv x

def group : Subgroup (F.K ≃ₐ[ℚ] F.K) where
  carrier := {1,bar F}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [bar_mul]
  inv_mem' := by
    intro a ha
    have h : (bar F)⁻¹ = bar F := inv_eq_of_mul_eq_one_right (bar_mul F)
    rcases (show a = 1 ∨ a = bar F from ha) with rfl|rfl <;> simp [h]

abbrev base := IntermediateField.fixedField (group F)

theorem mem_base (z : F.K) : z ∈ base F ↔ F.conjHom z = z := by
  rw [base,IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    exact h (bar F) (by change bar F ∈ ({1,bar F} : Set _); simp)
  intro h f hf
  rcases (show f = 1 ∨ f = bar F from hf) with rfl|rfl
  · rfl
  exact h

variable {F}

theorem dim (h : Nonreal F) : Module.finrank (base F) F.K = 2 := by
  rw [base,IntermediateField.finrank_fixedField_eq_card,Nat.card_eq_two_iff]
  refine ⟨⟨bar F,show bar F = 1 ∨ bar F = bar F from Or.inr rfl⟩,1,
    fun he => h (congrArg Subtype.val he),Set.eq_univ_of_forall ?_⟩
  intro f
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Subtype.ext_iff]
  exact (show f.val = 1 ∨ f.val = bar F from f.property).symm

theorem disc (h : Nonreal F) :
    (NumberField.discr F.K).natAbs =
      Ideal.absNorm (differentIdeal (𝓞 (base F)) (𝓞 F.K)) *
        (NumberField.discr (base F)).natAbs ^ 2 := by
  rw [← dim h]
  exact natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow _ _ _ _

theorem map_norm (h : Nonreal F) (I : Ideal (𝓞 (base F))) :
    Ideal.absNorm (I.map (algebraMap (𝓞 (base F)) (𝓞 F.K))) = Ideal.absNorm I ^ 2 := by
  rw [Ideal.absNorm_algebraMap,
    ← IsFractionRing.finrank_eq (𝓞 (base F)) (base F) _ F.K, dim h]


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

abbrev Lower (F : StableField) := 𝓞 (base F)
abbrev up (F : StableField) := algebraMap (Lower F) (𝓞 F.K)
abbrev rise (F : StableField) := algebraMap (base F) F.K

def reflection (F : StableField) : F.K ≃ₐ[base F] F.K :=
  AlgEquiv.ofCommutes (bar F).toRingEquiv fun z => (mem_base F _).mp z.property

theorem autos (h : Nonreal F) :
    (univ : Finset (F.K ≃ₐ[base F] F.K)) = {1,reflection F} ∧
      (1 : F.K ≃ₐ[base F] F.K) ≠ reflection F := by
  have hn : (1 : F.K ≃ₐ[base F] F.K) ≠ reflection F := by
    intro he
    apply h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun he.symm x
  let : Algebra.IsQuadraticExtension (base F) F.K := ⟨dim h⟩
  refine ⟨(Finset.eq_of_subset_of_card_le (subset_univ _) ?_).symm, hn⟩
  rw [card_univ, ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,dim h]
  simp [hn]

theorem trace (h : Nonreal F) (x : F.K) :
    rise F (Algebra.trace (base F) F.K x) = x + F.conjHom x := by
  let : Algebra.IsQuadraticExtension (base F) F.K := ⟨dim h⟩
  rw [rise,trace_eq_sum_automorphisms, (autos h).1,sum_pair (autos h).2]
  rfl

theorem up_cast (x : Lower F) : (up F x:F.K) = rise F (x:base F) := by
  change algebraMap (𝓞 F.K) F.K (up F x) = rise F (algebraMap (Lower F) (base F) x)
  rw [up,rise,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

theorem trace_int (h : Nonreal F) (x : 𝓞 F.K) :
    up F (Algebra.intTrace (Lower F) (𝓞 F.K) x) = x + F.flip x := by
  apply RingOfIntegers.ext
  rw [up_cast]
  change rise F (algebraMap (Lower F) (base F) _) = _
  rw [Algebra.algebraMap_intTrace (L := F.K),trace h]
  rfl

def below (I : Ideal (𝓞 F.K)) := I.comap (up F)
abbrev above (A : Ideal (Lower F)) := A.map (up F)

theorem below_ne (hi : I₀ ≠ 0) : below I₀ ≠ 0 := by
  have hn : Ideal.absNorm I₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hm : (Ideal.absNorm I₀:Lower F) ∈ below I₀ := by
    rw [below,Ideal.mem_comap,map_natCast]
    exact Ideal.absNorm_mem _
  intro he
  rw [he,Ideal.zero_eq_bot,Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.mpr hn) hm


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

section Tower

variable {k₀ L : Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L]
    [Algebra k₀ L] {c : 𝓞 k₀} {v₁ w₁ : 𝓞 L}

local notation "φ" => algebraMap (𝓞 k₀) (𝓞 L)
local notation "ψ" => algebraMap k₀ L
local notation "tr" => Algebra.intTrace (𝓞 k₀) (𝓞 L)

theorem int_cast (c : 𝓞 k₀) : (φ c:L) = ψ (c:k₀) := by
  change algebraMap (𝓞 L) L (φ c) = ψ (algebraMap (𝓞 k₀) k₀ c)
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

theorem tau_dual (hc : c ≠ 0) (h : ∀ y : 𝓞 L, c ∣ tr (v₁*y)) :
    (v₁:L)/ψ (c:k₀) ∈ Submodule.traceDual (𝓞 k₀) k₀ (1 : Submodule (𝓞 L) L) := by
  rw [Submodule.mem_traceDual]
  intro z hz
  obtain ⟨y,rfl⟩ := Submodule.mem_one.mp hz
  obtain ⟨w,hw⟩ := h y
  refine ⟨w,?_⟩
  have hn : (c:k₀) ≠ 0 := fun he => hc (RingOfIntegers.ext he)
  rw [Algebra.traceForm_apply,div_mul_eq_mul_div,div_eq_inv_mul,← map_inv₀,
    ← Algebra.smul_def,map_smul,smul_eq_mul,← div_eq_inv_mul,eq_div_iff hn,mul_comm]
  change _ = Algebra.trace k₀ L (algebraMap (𝓞 L) L v₁ * algebraMap (𝓞 L) L y)
  rw [← map_mul (algebraMap (𝓞 L) L),← Algebra.algebraMap_intTrace (A := 𝓞 k₀),hw]
  <;> rfl

theorem trace_divisibility (hc : c ≠ 0) (h : ∀ y : 𝓞 L, c ∣ tr (v₁*y))
    (he : w₁ ∈ differentIdeal (𝓞 k₀) (𝓞 L)) : φ c ∣ w₁ * v₁ := by
  have ht : (w₁:L) ∈ IsLocalization.coeSubmodule L (differentIdeal (𝓞 k₀) (𝓞 L)) :=
    (IsLocalization.mem_coeSubmodule _ _).mpr ⟨w₁,he,rfl⟩
  rw [coeSubmodule_differentIdeal _ k₀,Submodule.mem_div_iff_forall_mul_mem] at ht
  obtain ⟨z,hz⟩ := Submodule.mem_one.mp (ht _ (tau_dual hc h))
  refine ⟨z,RingOfIntegers.ext ?_⟩
  have hn : (c:k₀) ≠ 0 := fun he => hc (RingOfIntegers.ext he)
  rw [← mul_div_assoc,eq_div_iff ((map_ne_zero ψ).mpr hn),mul_comm] at hz
  change algebraMap (𝓞 L) L (w₁*v₁) = algebraMap (𝓞 L) L (φ c*z)
  rw [map_mul,map_mul]
  exact hz.symm.trans (congrArg (fun u => u * algebraMap (𝓞 L) L z) (int_cast c).symm)


end Tower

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

section Tower

variable {k₀ L : Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L]
    [Algebra k₀ L] {c : 𝓞 k₀} {v₁ w₁ : 𝓞 L}

local notation "φ" => algebraMap (𝓞 k₀) (𝓞 L)
local notation "ψ" => algebraMap k₀ L
local notation "tr" => Algebra.intTrace (𝓞 k₀) (𝓞 L)

theorem span_cancel {A₀ : Ideal (𝓞 k₀)} (ha : A₀ ≠ 0) :
    ∃ c : 𝓞 k₀, c ≠ 0 ∧ ∃ B₀ : Ideal (𝓞 k₀), B₀ ≠ 0 ∧ A₀ * B₀ = principal c := by
  have hc : (Ideal.absNorm A₀:𝓞 k₀) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha)
  obtain ⟨B₀,hB⟩ := Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem A₀)
  exact ⟨_,hc,B₀,right_ne_zero_of_mul (show A₀*B₀ ≠ 0 by rw [← hB]; exact principal_ne.mpr hc),hB.symm⟩

theorem above_mul {I J : Ideal (𝓞 L)} {B₀ : Ideal (𝓞 k₀)}
    (h : ∀ b ∈ B₀, ∀ y ∈ I, φ b * y ∈ J) : B₀.map φ * I ≤ J := by
  have ht : B₀.map φ ≤ J.colon (I : Set (𝓞 L)) :=
    Ideal.map_le_iff_le_comap.mpr fun b hb => Submodule.mem_colon.mpr (h _ hb)
  exact Ideal.mul_le.mpr fun x hx y hy => Submodule.mem_colon.mp (ht hx) y hy

theorem different_le {I : Ideal (𝓞 L)} {A₀ : Ideal (𝓞 k₀)} (ha : A₀ ≠ 0)
    (ht : ∀ x ∈ I, tr x ∈ A₀) :
    A₀.map φ ∣ differentIdeal (𝓞 k₀) (𝓞 L) * I := by
  obtain ⟨c,hc,B₀,hb,he⟩ := span_cancel ha
  have hb' : B₀.map φ ≠ 0 := mt
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hb
  rw [← mul_dvd_mul_iff_left hb', ← Ideal.map_mul, mul_comm B₀ A₀, he,
    Lattice.principal, Ideal.map_span,Set.image_singleton,Ideal.dvd_iff_le,← mul_assoc,
    mul_comm (Ideal.map _ _),mul_assoc]
  apply Ideal.mul_le.mpr
  intro w hw
  have h : B₀.map φ * I ≤ (Ideal.span {φ c}).colon {w} := by
    apply above_mul
    intro b hb x hx
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,Ideal.mem_span_singleton]
    refine trace_divisibility hc ?_ hw
    intro y
    rw [mul_assoc, ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    rw [← Ideal.mem_span_singleton, ← show A₀*B₀ = Ideal.span {c} from he]
    exact Ideal.mul_mem_mul (ht _ (Ideal.mul_mem_right _ _ hx)) hb
  intro y hy
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (h hy)


end Tower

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

def overlap (z : 𝓞 F.K) := principal z ⊔ principal (F.flip z)
def exceptional (F : StableField) := differentIdeal (Lower F) (𝓞 F.K)

theorem exceptional_ne (F : StableField) : exceptional F ≠ 0 := differentIdeal_ne_bot

theorem norm_nonzero {I : Ideal (𝓞 L₀)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp h

theorem above_ne {A₀ : Ideal (Lower F)} (ha : A₀ ≠ 0) : above A₀ ≠ 0 :=
  mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp ha

theorem overlap_ne (hv : v₀ ≠ 0) : overlap v₀ ≠ 0 := by
  intro h
  apply principal_ne.mpr hv
  exact le_bot_iff.mp ((le_sup_left : principal v₀ ≤ overlap v₀).trans_eq h)

theorem overlap_fixed (v₀ : 𝓞 F.K) :
    Ideal.map (F.flip : 𝓞 F.K →+* 𝓞 F.K) (overlap v₀) = overlap v₀ := by
  simp only [overlap,Ideal.map_sup,Lattice.principal,Ideal.map_span,Set.image_singleton,
    RingHom.coe_coe,F.flip_inv v₀,sup_comm]

theorem factor_overlap (h : Nonreal F) (hv : v₀ ≠ 0) :
    ∃ J : Ideal (𝓞 F.K), J ∣ exceptional F ∧ overlap v₀ * J = above (below (overlap v₀)) := by
  have hi := overlap_ne hv
  have hd : above (below (overlap v₀)) ∣ exceptional F * overlap v₀ := by
    apply different_le (below_ne hi)
    intro x hx
    rw [below,Ideal.mem_comap,trace_int h]
    apply Ideal.add_mem _ hx
    exact (overlap_fixed v₀) ▸ Ideal.mem_map_of_mem (F.flip : 𝓞 F.K →+* 𝓞 F.K) hx
  have hd' : overlap v₀ ∣ above (below (overlap v₀)) :=
    Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr le_rfl)
  obtain ⟨J,hJ⟩ := hd'
  rw [hJ,mul_comm (exceptional F),mul_dvd_mul_iff_left hi] at hd
  exact ⟨J,hd,hJ.symm⟩


end Descent
end Erdos89.Rotation

end

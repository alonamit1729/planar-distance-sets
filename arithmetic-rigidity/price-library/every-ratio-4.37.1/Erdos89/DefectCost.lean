module

public import Erdos89.ScreenError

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def Separates (F : StableField) (z : ℂ) :=
  Function.Injective fun σ : F.K →+* ℂ => σ (pick F z)

theorem pick_integer (F : StableField) (v : 𝓞 F.K) :
    pick F (F.evalC v) = (v:F.K) := by
  apply Subtype.ext
  exact pick_spec (show F.evalC v ∈ F.K from (v:F.K).property)

theorem power_indep (hs : Separates F (F.evalC v₀)) :
    LinearIndependent ℚ (fun i : Idx F => (v₀:F.K) ^ i.val) := by
  let e : Idx F ≃ (F.K →+* ℂ) :=
    Fintype.equivOfCardEq (by rw [Embeddings.card]; exact Fintype.card_fin _)
  let z i := e i (v₀:F.K)
  have hz : Function.Injective z := by
    intro i j he
    apply e.injective
    apply hs
    rw [pick_integer]
    exact he
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have he : (Matrix.vandermonde z).mulVec (fun j => (g j:ℂ)) = 0 := by
    ext j : 1
    have hh := congrArg (e j) hg
    simp only [map_sum,Rat.smul_def,map_mul,map_ratCast,map_pow,map_zero] at hh
    simp only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,z,Pi.zero_apply]
    simpa only [mul_comm] using hh
  have hh := Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hz) he
  exact Rat.cast_eq_zero.mp (show (g i:ℂ) = 0 from congrFun hh i)

theorem power_frame (ha : 0 ≤ a) (hs : Separates F (F.evalC v₀))
    (hv : v₀ ∈ Lattice.box F.K (exp a)) :
    ∃ B : Frame F (F.degree*a), ∀ i, B.v i = v₀ ^ (i:ℕ) := by
  have : NeZero F.degree := ⟨F.degree_pos.ne'⟩
  have hh : Fintype.card (Idx F) = Module.finrank ℚ F.K := Fintype.card_fin _
  let B := basisOfLinearIndependentOfCardEqFinrank (power_indep hs) hh
  refine ⟨⟨fun i => v₀ ^ (i:ℕ),B,?_,?_⟩,fun _ => rfl⟩
  · intro i
    unfold B
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    simp
  intro i
  apply Lattice.mem_box.mpr
  intro τ
  rw [map_pow,norm_pow,exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Lattice.mem_box.mp hv τ) _).trans
    (pow_le_pow_right₀ (one_le_exp_iff.mpr ha) i.isLt.le)

theorem integral_expansion (B : Frame F a) (z : 𝓞 F.K) :
    (B.mat.det:𝓞 F.K)*z = ∑ i, (B.rep z i:𝓞 F.K)*B.v i := by
  apply inc_inj F
  simp only [map_mul,map_intCast,map_sum]
  exact B.expansion z


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

abbrev proj (p : Place L₀) := Ideal.Quotient.mk p.asIdeal

theorem int_mem_iff (p : Place L₀) (k : ℤ) :
    (k:𝓞 L₀) ∈ p.asIdeal ↔ (prime p:ℤ) ∣ k := by
  rw [← Ideal.mem_span_singleton,(lives p).over,Ideal.mem_under,algebraMap_int_eq]
  rfl

theorem int_zero_iff (p : Place L₀) (k : ℤ) :
    proj p (k:𝓞 L₀) = 0 ↔ (prime p:ℤ) ∣ k := by
  rw [proj,Ideal.Quotient.eq_zero_iff_mem,int_mem_iff]

theorem int_reduction (p : Place L₀) (k : ℤ) :
    ∃ i ∈ range (prime p), proj p (k:𝓞 L₀) = proj p (i:𝓞 L₀) := by
  have hp : (0:ℤ) < prime p := by exact_mod_cast (natPrime p).pos
  have hz := Int.emod_nonneg k hp.ne'
  have hl := Int.emod_lt_of_pos k hp
  refine ⟨(k % (prime p:ℤ)).toNat,mem_range.mpr (by omega),?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hz,proj,Ideal.Quotient.eq,
    ← Int.cast_sub,int_mem_iff,Int.dvd_iff_emod_eq_zero,Int.sub_emod]
  simp

theorem scalar_size (p : Place L₀) {k : ℤ} (hk : ¬ (prime p:ℤ) ∣ k)
    (hs : ∀ v : 𝓞 L₀, ∃ i : ℤ, proj p ((k:𝓞 L₀)*v) = proj p (i:𝓞 L₀)) :
    Ideal.absNorm p.asIdeal = prime p := by
  apply Nat.le_antisymm _ (Levels.prime_le_norm _)
  let : Fintype ((𝓞 L₀) ⧸ p.asIdeal) := resFintype (primeNZ p)
  let f (x : (𝓞 L₀) ⧸ p.asIdeal) := proj p (k:𝓞 L₀) * x
  let g (i : ℕ) := proj p (i:𝓞 L₀)
  have hn : proj p (k:𝓞 L₀) ≠ 0 := mt (int_zero_iff _ _).mp hk
  have hi : Function.Injective f := fun _ _ e => mul_left_cancel₀ hn e
  have he : univ.image f ⊆ (range (prime p)).image g := by
    refine image_subset_iff.mpr fun y _ => ?_
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective (I := p.asIdeal) y
    obtain ⟨k',hk'⟩ := hs v
    obtain ⟨j,hj,he⟩ := int_reduction p k'
    rw [map_mul] at hk'
    exact mem_image.mpr ⟨j,hj,(hk'.trans he).symm⟩
  have ht := (card_le_card he).trans card_image_le
  rw [card_image_of_injective _ hi,card_range,card_univ] at ht
  exact (residues_card (primeNZ p)).symm.le.trans ht

theorem scalar_unique {p q : Place L₀} {k : ℤ} (hk : ¬ (prime p:ℤ) ∣ k)
    (he : prime p = prime q)
    (hs : ∀ v : 𝓞 L₀, ∃ i : ℤ, proj p ((k:𝓞 L₀)*v) = proj p (i:𝓞 L₀) ∧
      proj q ((k:𝓞 L₀)*v) = proj q (i:𝓞 L₀)) : p = q := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext v
  obtain ⟨i,hp,hq⟩ := hs v
  have hn : proj p (k:𝓞 L₀) ≠ 0 := mt (int_zero_iff _ _).mp hk
  have hn' : proj q (k:𝓞 L₀) ≠ 0 := mt (int_zero_iff _ _).mp (by rwa [← he])
  have hf : proj p ((k:𝓞 L₀)*v) = 0 ↔ proj q ((k:𝓞 L₀)*v) = 0 := by
    rw [hp,hq,int_zero_iff,int_zero_iff,he]
  rw [map_mul,map_mul,mul_eq_zero,mul_eq_zero,or_iff_right hn,or_iff_right hn',
    proj,proj,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem] at hf
  exact hf


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def Defect (F : StableField) (v : ℂ) (p : Place F.K) : Prop :=
  p ∈ supp F v ∧ (Ideal.absNorm p.asIdeal ≠ prime p ∨
    ∃ q ∈ supp F v, prime p = prime q ∧ p ≠ q)

theorem frame_scalar (B : Frame F a) (hv : ∀ i, B.v i = v₀ ^ (i:ℕ))
    {t : ℤ} (he : proj p₀ v₀ = proj p₀ (t : 𝓞 F.K)) (w : 𝓞 F.K) :
    proj p₀ ((B.mat.det:𝓞 F.K)*w) =
      proj p₀ ((∑ i, B.rep w i * t ^ (i:ℕ) : ℤ) : 𝓞 F.K) := by
  rw [integral_expansion]
  simp only [hv,map_sum,map_pow,map_mul,Int.cast_sum,Int.cast_mul,Int.cast_pow,he]

theorem det_dvd (B : Frame F a) (hv : ∀ i, B.v i = v₀ ^ (i:ℕ))
    (hd : Defect F v p₀) {t : ℤ}
    (he : ∀ p ∈ supp F v, proj p v₀ = proj p (t:𝓞 F.K)) :
    (prime p₀ : ℤ) ∣ B.mat.det := by
  by_contra hn
  obtain ⟨hp,hp'⟩ := hd
  rcases hp' with h|⟨q,hq,hq',hn'⟩
  · exact h (scalar_size p₀ hn fun w => ⟨_,frame_scalar B hv (he _ hp) w⟩)
  exact hn' (scalar_unique hn hq' fun w =>
    ⟨_,frame_scalar B hv (he _ hp) w,frame_scalar B hv (he _ hq) w⟩)

theorem proj_zero (hx : x ∈ integral F) (hn : x ≠ 0) (hp : p₀ ∈ supp F x) :
    proj p₀ (reprZ F x) = 0 := by
  have hh := (mem_supp hx hn).mp hp
  rw [reprZ_ord hx hn] at hh
  have ho := (ord_ge p₀ (m := 1) (principal_ne (reprZ_ne hx hn))).mp (by omega)
  rw [pow_one,Ideal.dvd_iff_le,Lattice.principal,Ideal.span_singleton_le_iff_mem] at ho
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ho

theorem reprZ_nat (F : StableField) (n : ℕ) : reprZ F (n:ℂ) = n := by
  rw [← map_natCast F.evalC,rep_eval]

theorem reprZ_shift (hv : v ∈ integral F) (hz : z ∈ integral F) (n : ℕ) :
    reprZ F (v+n*z) = reprZ F v + (n:𝓞 F.K)*reprZ F z := by
  have hn : (n:ℂ) ∈ integral F := whole_in (whole_const F n)
  have hm : n*z ∈ integral F := F.evalC.range.mul_mem hn hz
  rw [reprZ_add hv hm,reprZ_mul hn hz,reprZ_nat]

theorem shift_scalar (hv : v ∈ integral F) (hn : v ≠ 0)
    (hz' : z ≠ 0) (hw : m*z⁻¹ ∈ integral F)
    (hp : p₀ ∈ supp F v) (n : ℕ) :
    proj p₀ (reprZ F ((v+n*z)*(m*z⁻¹))) = proj p₀ (((n:ℤ)*m:ℤ):𝓞 F.K) := by
  have he : (v+n*z)*(m*z⁻¹) = v*(m*z⁻¹) + ((n:ℕ)*m:ℕ) := by push_cast; field_simp
  rw [he,reprZ_add (show v*(m*z⁻¹) ∈ integral F from F.evalC.range.mul_mem hv hw)
    (whole_in (whole_const F _)),reprZ_mul hv hw,reprZ_nat,map_add,map_mul,
    proj_zero hv hn hp,zero_mul,zero_add]
  push_cast; rfl


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def road (A : Finset ℂ) (z w : ℂ) (n : ℕ) :=
  (range n).filter fun i : ℕ => w-(i:ℂ)*z ∈ A

theorem road_bound (hs : ∀ x ∈ A, ∀ i < n, x+(i:ℂ)*z ∈ B)
    (hc : ∀ w ∈ B, ((road A z w n).card:ℝ) ≤ C) :
    (A.card:ℝ) * n ≤ B.card * C := by
  have he : (A.card:ℝ)*n = ∑ i ∈ range n, ((B.filter fun w => w - (i:ℂ)*z ∈ A).card:ℝ) := by
    rw [mul_comm,← nsmul_eq_mul,← card_range n,← sum_const,card_range]
    apply sum_congr rfl
    intro i hi
    have ht : B.filter (fun w => w - (i:ℂ)*z ∈ A) = A.image (fun x => x + (i:ℂ)*z) := by
      ext w
      rw [mem_filter,mem_image]
      exact ⟨fun h => ⟨_,h.2,sub_add_cancel ..⟩,by
        rintro ⟨x,hx,rfl⟩; exact ⟨hs _ hx _ (mem_range.mp hi), by simpa using hx⟩⟩
    rw [ht,card_image_of_injective _ (add_left_injective _)]
  rw [he,← nsmul_eq_mul,← sum_const]
  simp_rw [← sum_boole (fun w => w - (_:ℂ)*z ∈ A) B]
  rw [sum_comm]
  simp_rw [sum_boole]
  exact sum_le_sum hc

def region (s₀ : Scene P F b X) := P-P+s₀.chart.U

theorem region_card (s : Scene P F b X) :
    ((region s).card:ℝ) ≤ budget X * P.card := by
  refine (Nat.cast_le.mpr (card_le_card (add_subset_add_left (s := P-P)
    s.chart.inside))).trans ?_
  rw [sub_add_eq_add_sub,← add_sub_assoc,sub_sub,← succ_nsmul',← succ_nsmul]
  exact growth_limit s.small s.doubling (by decide)

theorem in_region (s : Scene P F b X) (hu : v ∈ P-P) (i : Fin s.r) (hn : n ≤ s.chart.M i) :
    v + (n:ℂ)*s.chart.β i ∈ region s := by
  apply Finset.add_mem_add hu
  rw [← s.chart.proper.image]
  refine mem_image.mpr ⟨Pi.single i (n:ℤ),mem_sides.mpr fun j => ?_, by simp [form_single]⟩
  rw [interval,mem_Icc,Pi.single_apply]
  split <;> subst_vars <;> omega

theorem by_road (s : Scene P F b X) (hA : A ⊆ P-P) (i : Fin s.r)
    (hn : 0 < n) (hm : n ≤ s.chart.M i) (hC : 0 ≤ C)
    (hc : ∀ w ∈ region s, ((road A (s.chart.β i) w n).card:ℝ) ≤ C) :
    (A.card:ℝ) ≤ budget X * P.card * C / n := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
  exact (road_bound (fun _ hx _ hi => in_region s (hA hx) _ (hi.le.trans hm)) hc).trans
    (mul_le_mul_of_nonneg_right (region_card s) hC)

theorem region_whole (s : Scene P F b X) (hw : w ∈ region s) :
    Whole F w (10 * exp (big 0.00001 X)) := by
  obtain ⟨v,hv,x,hx,rfl⟩ := mem_add.mp hw
  exact ((s.segment_whole hv).add (s.chart.whole s.whole hx)).mono (le_of_eq (by unfold big; ring))


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def coord (F : StableField) (σ : F.K →+* ℂ) (z x : ℂ) := σ (pick F (x/z))

theorem Scene.whole_gen (s : Scene P F b X) (i : Fin s.r) : s.chart.β i ∈ integral F :=
  whole_in (s.chart.coeff_whole s.whole _)

theorem Scene.distinguish (s : Scene P F b X) (hh : σ ≠ τ) :
    ∃ i : Fin s.r, big 0.4 X ≤ s.chart.M i ∧
      coord F σ s.axis (s.chart.β i) ≠ coord F τ s.axis (s.chart.β i) := by
  by_contra! h
  have hc := s.generate ((σ.eqLocusField τ).map F.K.subtype) (by
    intro i hi
    have hu := F.K.div_mem (in_K (s.whole_gen i)) (in_K s.axis_in)
    exact Subfield.mem_map.mpr ⟨_,RingHom.mem_eqLocusField.mpr (h i hi),pick_spec hu⟩)
  apply hh
  ext x
  obtain ⟨y,hy,he⟩ := Subfield.mem_map.mp (hc x.property)
  have ht : y = x := Subtype.ext he
  exact ht ▸ RingHom.mem_eqLocusField.mp hy

theorem pick_nat (F : StableField) (n : ℕ) : pick F (n:ℂ) = n := by
  apply Subtype.ext
  rw [pick_spec (in_K (whole_in (whole_const F _)))]
  simp

theorem coord_shift (σ : F.K →+* ℂ) (hz : z ∈ F.K) (hw : w ∈ F.K) (hv : v ∈ F.K)
    (n : ℕ) :
    coord F σ z (w - n*v) = coord F σ z w - n * coord F σ z v := by
  unfold coord
  rw [sub_div,mul_div_assoc,pick_sub (F.K.div_mem hw hz)
    (F.K.mul_mem (in_K (whole_in (whole_const F _))) (F.K.div_mem hv hz)),
    pick_mul (in_K (whole_in (whole_const F _))) (F.K.div_mem hv hz),pick_nat,map_sub,map_mul,map_natCast]

theorem separates_one (s : Scene P F b X) (hw : w ∈ region s)
    (he : ∀ x ∈ A, coord F σ s.axis x = coord F τ s.axis x)
    {i : Fin s.r} (hd : coord F σ s.axis (s.chart.β i) ≠ coord F τ s.axis (s.chart.β i)) :
    (road A (s.chart.β i) w n).card ≤ 1 := by
  have hr (j : ℕ) (hj : j ∈ road A (s.chart.β i) w n) :
      (j:ℂ)*(coord F σ s.axis (s.chart.β i) - coord F τ s.axis (s.chart.β i)) =
        coord F σ s.axis w - coord F τ s.axis w := by
    have hb := he _ (mem_filter.mp hj).2
    simp only [coord_shift _ (in_K s.axis_in) (in_K (whole_in (region_whole s hw)))
      (in_K (s.whole_gen _))] at hb
    rw [mul_sub]
    linear_combination -hb
  apply card_le_one.mpr
  intro j hj k hk
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (sub_ne_zero.mpr hd)
    ((hr _ hj).trans (hr _ hk).symm))


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

theorem cover_sum {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (f : β → ℝ)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ f i) :
    (A.card:ℝ) ≤ ∑ i ∈ I, f i := by
  let B i := A.filter fun x => p x i
  have he : A ⊆ I.biUnion B := by
    intro x hx
    obtain ⟨i,hi,hp⟩ := h _ hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hp⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun i hi => hc i hi (B i) (filter_subset ..) fun _ hx => (mem_filter.mp hx).2

theorem cover_by {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ C) :
    (A.card:ℝ) ≤ I.card*C := by
  simpa only [sum_const,nsmul_eq_mul] using cover_sum p h (fun _ => C) hc

theorem separation_count (s : Scene P F b X) (hA : A ⊆ P-P)
    (he : ∀ x ∈ A, ¬ Separates F (x / s.axis)) :
    (A.card:ℝ) ≤ (F.degree:ℝ)^2 * (budget X * P.card / big 0.4 X) := by
  let R : Finset ((F.K →+* ℂ) × (F.K →+* ℂ)) := univ
  have hr : (R.card:ℝ) = (F.degree:ℝ)^2 := by
    rw [show R = univ from rfl,card_univ,Fintype.card_prod,Embeddings.card]
    simp [StableField.degree,sq]
  rw [← hr]
  refine cover_by (I := R) (fun x u => u.1 ≠ u.2 ∧ coord F u.1 s.axis x = coord F u.2 s.axis x)
    ?_ ?_
  · intro x hx
    have hh := he x hx
    unfold Separates Function.Injective at hh
    push Not at hh
    obtain ⟨σ,τ,hh,hn⟩ := hh
    exact ⟨(σ,τ),mem_univ _,hn,hh⟩
  rintro ⟨σ,τ⟩ _ A' hh hf
  have hb : 0 < budget X := exp_pos _
  have hp := big_pos' 0.4 X
  rcases A'.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨i,hi,hd⟩ := s.distinguish (hf _ hz).1
  have hn := Nat.cast_pos.mp (hp.trans_le hi)
  refine (by_road s (hh.trans hA) i hn le_rfl (by norm_num : (0:ℝ) ≤ 1) ?_).trans ?_
  · intro w hw
    exact_mod_cast separates_one s hw (fun _ h => (hf _ h).2) hd
  rw [mul_one]
  exact div_le_div_of_nonneg_left (by positivity) hp hi


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def Extra (F : StableField) (z v : ℂ) (p : Place F.K) : Prop := rates F v p < rates F z p

theorem extra_iff (hz : z ∈ F.K) (hv : v ∈ F.K) (hz' : z ≠ 0) (hv' : v ≠ 0) :
    Extra F z v p₀ ↔ step F z p₀ < step F v p₀ := by
  rw [Extra,Descent.step,Descent.step,neg_lt_neg_iff,
    WithZero.log_lt_log (rates_ne hv hv' _) (rates_ne hz hz' _)]

theorem int_lt (p : Place L₀) (t : ℤ) :
    val p (t:L₀) < 1 ↔ (prime p:ℤ) ∣ t := by
  rw [← int_mem_iff,← p.valuation_lt_one_iff_mem (K := L₀)]
  change _ ↔ val p (algebraMap (𝓞 L₀) L₀ (t:𝓞 L₀)) < 1
  rw [map_intCast (algebraMap (𝓞 L₀) L₀)]

theorem extra_congr (hw : w ∈ F.K) (hz : z ∈ F.K)
    (hi : Extra F z (w-i*z) p₀) (hj : Extra F z (w-j*z) p₀) :
    i ≡ j [MOD prime p₀] := by
  have hh (t : ℕ) : pick F (w-t*z) = pick F w - (t:F.K)*pick F z := by
    have hn := in_K (whole_in (whole_const F t))
    rw [pick_sub hw (F.K.mul_mem hn hz), pick_mul hn hz,pick_nat]
  have he := ((val p₀).map_sub (pick F (w-i*z)) (pick F (w-j*z))).trans_lt (max_lt hi hj)
  rw [hh,hh,sub_sub_sub_cancel_left,← sub_mul,map_mul] at he
  rw [Nat.modEq_iff_dvd,← int_lt,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  by_contra! ht
  exact he.not_ge (le_mul_of_one_le_left zero_le ht)

theorem extra_one (hw : w ∈ F.K) (hz : z ∈ F.K) (hn : n ≤ prime p₀)
    {J : Finset ℕ} (hj : J ⊆ range n) (h : ∀ i ∈ J, Extra F z (w-i*z) p₀) :
    J.card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj' => (extra_congr hw hz (h i hi) (h j hj')).eq_of_lt_of_lt
    ((mem_range.mp (hj hi)).trans_le hn) ((mem_range.mp (hj hj')).trans_le hn)

theorem many_dvd (p : Place L₀) {k : ℤ} (hk : k ≠ 0) :
    p ∈ PrimeCount.pool L₀ k.natAbs ↔ (prime p : ℤ) ∣ k := by
  rw [PrimeCount.pool_mem (Int.natAbs_pos.mpr hk),PrimeCount.val_dvd,Ideal.dvd_iff_le,
    Lattice.principal,Ideal.span_singleton_le_iff_mem,natural_mem,Int.ofNat_dvd_left]

theorem pool_bound (K : Type) [Field K] [NumberField K] {k : ℤ} (hk : k ≠ 0)
    (hb : |(k:ℝ)| ≤ exp a) :
    ((PrimeCount.pool K k.natAbs).card:ℝ) ≤ 2*Module.finrank ℚ K * a := by
  refine (PrimeCount.pool_size K (Int.natAbs_pos.mpr hk)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) hb).trans_eq (Real.log_exp _)


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

theorem scale_separates (hz : z ∈ F.K) (hz' : z ≠ 0)
    (hw : w ∈ F.K) (hm : 0 < m) (i : ℕ)
    (hs : Separates F ((w-i*z)/z)) : Separates F (w*(m*z⁻¹)) := by
  intro σ τ he
  change σ (pick F (w*(m*z⁻¹))) = τ (pick F (w*(m*z⁻¹))) at he
  rw [show w*(m*z⁻¹) = (m:ℂ) * (w/z) by rw [div_eq_mul_inv]; ring,
    pick_mul (in_K (whole_in (whole_const F _))) (F.K.div_mem hw hz),pick_nat,map_mul,map_mul,
    map_natCast,map_natCast] at he
  have hn := mul_left_cancel₀ (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne') he
  apply hs
  change coord F σ z _ = coord F τ z _
  rw [coord_shift _ hz hw hz,coord_shift _ hz hw hz]
  unfold coord
  rw [hn,div_self hz',show pick F 1 = 1 by simpa using pick_nat F 1,map_one,map_one]

def frameLevel (F : StableField) (X : ℝ) :=
  (F.degree+1) * (10 + big 0.00001 X)
def detCost (F : StableField) (X : ℝ) := 2*F.degree * frameCost F (F.degree * frameLevel F X)

theorem frameLevel_pos (F : StableField) (X : ℝ) : 0 < frameLevel F X := by
  unfold frameLevel; have := big_pos' 0.00001 X; positivity

theorem detCost_pos (F : StableField) (X : ℝ) : 0 ≤ detCost F X := by
  have := frameLevel_pos F X
  unfold detCost frameCost; positivity

theorem shift_root (s : Scene P F b X) (hw : w ∈ region s) :
    ∃ m : ℕ, 0 < m ∧ (m:ℂ)*s.axis⁻¹ ∈ integral F ∧
      Whole F (w*(m*s.axis⁻¹)) (exp (frameLevel F X)) := by
  let H := exp (10 + big 0.00001 X)
  have hb : 10*exp (big 0.00001 X) ≤ H := by
    unfold H
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10]) (exp_pos _).le
  have ha : Whole F s.axis H := by
    refine (s.chart.coeff_whole s.whole s.o).mono (le_trans ?_ hb)
    change 8*exp (big 0.00001 X) ≤ _
    exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
  have hp : 1 ≤ H := by unfold H; apply one_le_exp_iff.mpr; have := big_pos' 0.00001 X; positivity
  obtain ⟨m,hm,_,hi⟩ := whole_inverse ha s.axis_ne hp
  refine ⟨m,hm,whole_in hi,((region_whole s hw).mono hb |>.mul hi).mono ?_⟩
  rw [frameLevel,add_mul,one_mul,exp_add,exp_nat_mul,mul_comm]


end Initial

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

open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
set_option maxHeartbeats 1200000

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : Scene P F b X}

def Trouble (s : Scene P F b X) (n : ℕ) (v : ℂ) :=
  ∃ p : Place F.K, n ≤ prime p ∧ Extra F s.axis v p ∧ Defect F v p

theorem defect_road (s : Scene P F b X) (hw : w ∈ region s) (ha : A ⊆ P-P)
    (he : ∀ v ∈ A, v ≠ 0 ∧ Trouble s n v ∧ Separates F (v/s.axis)) :
    ((road A s.axis w n).card:ℝ) ≤ detCost F X := by
  have hw' := in_K (whole_in (region_whole s hw))
  have hz := in_K s.axis_in
  obtain ⟨m,hm,ht,hr⟩ := shift_root s hw
  let Z := road A s.axis w n
  rcases Z.eq_empty_or_nonempty with hn|⟨i,hi⟩
  · rw [show road A s.axis w n = ∅ from hn,card_empty,Nat.cast_zero]
    exact detCost_pos _ _
  have hs := scale_separates hz s.axis_ne hw' hm i (he _ (mem_filter.mp hi).2).2.2
  rw [← eval_rep (whole_in hr)] at hs
  obtain ⟨B,hb⟩ := power_frame (frameLevel_pos F X).le hs (reprZ_box hr)
  let I := PrimeCount.pool F.K B.mat.det.natAbs
  have hk : (I.card:ℝ) ≤ detCost F X := pool_bound F.K B.mat_ne B.det_bound
  have hl : ∀ j ∈ Z, ∃ p ∈ I, n ≤ prime p ∧ Extra F s.axis (w-j*s.axis) p := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    obtain ⟨hn,⟨p,hp,he',hd⟩,_⟩ := he _ hh
    refine ⟨p,(many_dvd _ B.mat_ne).mpr ?_,hp,he'⟩
    apply det_dvd B hb hd (t := (j:ℤ)*m)
    intro q hq
    simpa only [sub_add_cancel] using shift_scalar (whole_in (s.segment_whole (ha hh))) hn
      s.axis_ne ht hq j
  refine (cover_by _ hl (C := 1) ?_).trans (by rw [mul_one]; exact hk)
  intro p hp J hj hi
  rcases J.eq_empty_or_nonempty with hn|⟨j,hj'⟩
  · simp [hn]
  exact_mod_cast extra_one hw' hz (hi _ hj').1 (hj.trans (filter_subset ..))
    (fun _ h => (hi _ h).2)

theorem defect_bound (s : Scene P F b X) (ha : A ⊆ P-P) (hn : 0 < n) (hl : n ≤ s.chart.M s.o)
    (he : ∀ v ∈ A, v ≠ 0 ∧ Trouble s n v) :
    (A.card:ℝ) ≤ ((F.degree:ℝ)^2 * budget X / big 0.4 X +
      budget X * detCost F X / n) * P.card := by
  let f v := Separates F (v/s.axis)
  have hu := separation_count s ((filter_subset (fun v => ¬ f v) A).trans ha)
    (fun _ h => (mem_filter.mp h).2)
  have ht := by_road s ((filter_subset f A).trans ha) s.o hn hl (detCost_pos _ _)
    (fun _ hw => defect_road s hw ((filter_subset f A).trans ha)
      (fun v hv => ⟨(he _ (mem_filter.mp hv).1).1,(he _ (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩))
  have h₀ := card_filter_add_card_filter_not (s := A) f
  rw [← h₀,Nat.cast_add]
  exact (add_le_add ht hu).trans_eq (by ring)


end Initial

end Signal
end Erdos89.Rotation

end

module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.RelationBounds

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

theorem Frame.round (B₀ : Frame F a) (x : F.K) :
    ∃ y : 𝓞 F.K, ∀ σ : F.K →+* ℂ, ‖σ (x-y)‖ ≤ F.degree*exp a := by
  let q := fun i => B₀.basis.repr x i
  let n := fun i => ⌊q i⌋
  let y := ∑ i, (n i:𝓞 F.K)*B₀.v i
  refine ⟨y,fun σ => ?_⟩
  have he : x = ∑ i, (q i:F.K) * B₀.basis i := by
    simpa [Algebra.smul_def,q] using (B₀.basis.sum_repr x).symm
  have hy : (y:F.K) = ∑ i, (n i:F.K) * B₀.basis i := by
    change (algebraMap (𝓞 F.K) F.K) (∑ i, (n i:𝓞 F.K)*B₀.v i) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_intCast,← B₀.agrees]
  have hd (i) : ‖(q i:ℂ)-(n i:ℂ)‖ ≤ 1 := by
    rw [← Rat.cast_intCast,← Rat.cast_sub,Complex.norm_ratCast]
    have h₁ : (n i:ℝ) ≤ q i := by exact_mod_cast Int.floor_le (q i)
    have h₂ : (q i:ℝ) < (n i:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one (q i)
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [hy,he,← sum_sub_distrib,map_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b := ∑ _ : Idx F, exp a)
  · apply sum_le_sum
    intro i _
    rw [← sub_mul,map_mul,map_sub,map_ratCast,map_intCast,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hd i)).trans
    rw [← B₀.agrees]
    exact mem_box.mp (B₀.size i) σ
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem span_terms {K : Type} [Field K] {S : Set (ι → K)} {x : ι → K}
    (h : x ∈ Submodule.span K S) :
    ∃ (τ : Type) (_ : Fintype τ), Fintype.card τ ≤ Fintype.card ι ∧
      ∃ (v : τ → ι → K) (c : τ → K), (∀ j, v j ∈ S) ∧ ∑ j, c j • v j = x := by
  obtain ⟨s,hs,_,hl,hi⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty K (id : (ι → K) → _)) (Set.empty_subset S)
  have hh : LinearIndependent K (Subtype.val : s → ι → K) := hi
  let := hh.finite
  let := Fintype.ofFinite s
  have ht : x ∈ Submodule.span K (Set.range (Subtype.val : s → ι → K)) := by
    rw [Subtype.range_val]
    exact (Submodule.span_le.mpr hl) h
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ht
  exact ⟨s,inferInstance,by simpa using hh.fintype_card_le_finrank,Subtype.val,c,
    fun j => hs j.property,he⟩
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

def rounding (F : StableField) (r : ℕ) (a b : ℝ) := r + (F.degree+a) + b

theorem frame_round (B₀ : Frame F a) {D : Set (ι → 𝓞 F.K)} {x : ι → 𝓞 F.K}
    (hs : ∀ z ∈ D, z ∈ sized F M b)
    (hx : cast F x ∈ Submodule.span F.K (cast F '' D)) :
    ∃ y ∈ sized F M (rounding F (Fintype.card ι) a b), x-y ∈ Submodule.span (𝓞 F.K) D := by
  obtain ⟨τ,fτ,hτ,v,c,hv,he⟩ := span_terms hx
  choose w hw hw' using hv
  choose m hm using fun j => B₀.round (c j)
  let y := x - ∑ j, m j • w j
  refine ⟨y,?_,?_⟩
  · have hl (i) : (y i:F.K) = ∑ j, (c j-m j) * (w j i:F.K) := by
      have hu := congrFun he i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hw'] at hu
      change (algebraMap (𝓞 F.K) F.K) (x i - (∑ j, m j • w j) i) = _
      simp only [Finset.sum_apply,map_sub,map_sum,Pi.smul_apply,smul_eq_mul,map_mul,
        sub_mul,sum_sub_distrib]
      exact congrArg (· - ∑ j, (m j:F.K)*(w j i:F.K)) hu.symm
    apply mem_sized.mpr
    intro i σ
    change ‖σ (y i:F.K)‖ ≤ _
    rw [hl,map_sum]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _ : τ, (F.degree*exp a)*(exp b*M i) := by
        apply sum_le_sum
        intro j _
        rw [map_mul,norm_mul]
        exact mul_le_mul (hm j σ) (mem_sized.mp (hs _ (hw j)) i σ) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc,← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hr := basic_cap (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hτ)
        have hd := basic_cap (Nat.cast_nonneg (α:=ℝ) F.degree) le_rfl
        unfold rounding
        cap_bound
        linarith
  · unfold y
    rw [sub_sub_cancel]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hw i))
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

def Long (M : ι → ℕ) (Z : ℝ) (x : ι → 𝕜) := mask 𝕜 (short M Z) x = 0

def single (F : StableField) (i : ι) : ι → F.K := Pi.single i 1

@[simp] theorem lin_single (F : StableField) (β : ι → ℂ) (i : ι) :
    lin F β (single F i) = β i := by
  change ∑ j, ((single F i j):ℂ)*β j = β i
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [single]
  intro j _ h
  simp [single,Pi.single_eq_of_ne h]

theorem single_long {i : ι} (F : StableField) (hi : i ∉ short M Z) :
    Long M Z (single F i) := by
  apply (mask_zero _).mpr
  intro j hj
  exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _

theorem long_cast (F : StableField) (x : ι → 𝓞 F.K) :
    Long M Z (cast F x) ↔ Long M Z x := by
  simp only [Long,mask_zero,cast]
  exact forall_congr' fun _ => forall_congr' fun _ => ⟨fun h => Subtype.ext h,fun h => by rw [h];rfl⟩

theorem long_span {x : ι → F.K} (hx : Long M Z x) {W : Submodule F.K (ι → F.K)}
    (h : ∀ i, i ∉ short M Z → single F i ∈ W) : x ∈ W := by
  rw [← (Pi.basisFun F.K ι).sum_repr x]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Pi.basisFun_repr,Pi.basisFun_apply]
  by_cases hi : i ∈ short M Z
  · rw [(mask_zero x).mp hx i hi,zero_smul]
    exact W.zero_mem
  exact W.smul_mem _ (h _ hi)

def Ray (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a Z : ℝ) (i : ι) :=
  ∀ j, j ∉ short M Z →
    single F j ∈ space F β M a ⊔ Submodule.span F.K {single F i}

variable {o : ι}

theorem Ray.write (h : Ray F β M a Z o) {x : ι → F.K} (hx : Long M Z x) :
    ∃ c : F.K, x - c • single F o ∈ space F β M a := by
  obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp (long_span hx h)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c,by rwa [← he,add_sub_cancel_right]⟩

theorem Ray.ratio (h : Ray F β M a Z o) (hn : β o ≠ 0) (i : ι) (hi : i ∉ short M Z) :
    β i / β o ∈ F.K := by
  obtain ⟨c,hc⟩ := h.write (single_long F hi)
  have he := space_le F β M a hc
  rw [LinearMap.mem_ker,map_sub,map_smul,lin_single,lin_single,sub_eq_zero] at he
  change β i = (c:ℂ)*β o at he
  rw [he,mul_div_cancel_right₀ _ hn]
  exact c.property

theorem Ray.span (h : Ray F β M a Z o) {v x : ι → F.K} (hv : Long M Z v)
    (hn : lin F β v ≠ 0) (hx : Long M Z x) :
    ∃ t : F.K, x - t • v ∈ space F β M a := by
  obtain ⟨c,hc⟩ := h.write hx
  obtain ⟨d,hd⟩ := h.write hv
  have hd' : d ≠ 0 := by
    intro he
    rw [he,zero_smul,sub_zero] at hd
    exact hn (space_le F β M a hd)
  refine ⟨c/d,?_⟩
  have ht := (space F β M a).sub_mem hc ((space F β M a).smul_mem (c/d) hd)
  rwa [smul_sub,smul_smul,div_mul_cancel₀ _ hd',sub_sub_sub_cancel_right] at ht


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

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

def stock (v : ι → 𝓞 F.K) :=
  insert v (p₀.liftInt '' rels F β M a)

theorem stock_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hv : x₀ ∈ sized F M (reducedPrice (Fintype.card ι) a Z)) :
    ∀ v ∈ p₀.stock x₀, v ∈ sized F M (reducedPrice (Fintype.card ι) a Z) := by
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact hv
  exact p₀.lift_bound ha hZ hw.1

theorem lift_long_rel {x : ι → 𝓞 F.K} (h : x ∈ rels F β M a) :
    Long M Z (p₀.liftInt x) ∧ value F β (p₀.liftInt x) = 0 := by
  rw [← long_cast F,value,p₀.lift_cast]
  exact ⟨p₀.vanish (rels_mem h),space_le F β M a (p₀.maps (rels_mem h))⟩

theorem reduce_span (v : ι → 𝓞 F.K) :
    Project.space F β M a ≤ (Submodule.span F.K (cast F '' p₀.stock v)).comap p₀.reduce := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change p₀.reduce (cast F x) ∈ Submodule.span F.K (cast F '' p₀.stock v)
  rw [← p₀.lift_cast]
  exact Submodule.subset_span (Set.mem_image_of_mem _ (Or.inr ⟨x,hx,rfl⟩))

theorem cover {o : ι} (h : Ray F β M a Z o) {v x : ι → 𝓞 F.K} (hv : Long M Z v)
    (hn : value F β v ≠ 0) (hx : Long M Z x) :
    cast F x ∈ Submodule.span F.K (cast F '' p₀.stock v) := by
  let W := Submodule.span F.K (cast F '' p₀.stock v)
  have hv' := (long_cast F _).mpr hv
  have hx' := (long_cast F _).mpr hx
  obtain ⟨t,ht⟩ := h.span hv' hn hx'
  have hr : p₀.reduce (cast F x - t • cast F v) ∈ W := p₀.reduce_span v ht
  rw [map_sub,map_smul,p₀.long hx',p₀.long hv'] at hr
  have h₀ : cast F v ∈ W := Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_insert ..))
  have he := W.smul_mem p₀.factor⁻¹
    (W.add_mem hr (W.smul_mem t (W.smul_mem p₀.factor h₀)))
  rwa [sub_add_cancel,inv_smul_smul₀ p₀.nonzero] at he

theorem round {o : ι} (h : Ray F β M a Z o) {v x : ι → 𝓞 F.K} (hv : Long M Z v)
    (hn : value F β v ≠ 0) (hx : Long M Z x) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hs : v ∈ sized F M (reducedPrice (Fintype.card ι) a Z))
    (B₀ : Frame F b) :
    ∃ y ∈ sized F M (rounding F (Fintype.card ι) b (reducedPrice (Fintype.card ι) a Z)),
      x-y ∈ Submodule.span (𝓞 F.K) (p₀.stock v) :=
  frame_round B₀ (p₀.stock_bound ha hZ hs) (p₀.cover h hv hn hx)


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

theorem index_bound {J I : Ideal (𝓞 L₀)} (hI : I ≠ ⊥)
    {α : Type} (A : Finset α) (rep : α → 𝓞 L₀)
    (h : ∀ x ∈ I, ∃ y ∈ A, x - rep y ∈ J) :
    Ideal.absNorm J ≤ Ideal.absNorm I * A.card := by
  let := Ideal.finiteQuotientOfFreeOfNeBot I hI
  choose f hf using (Ideal.Quotient.mk_surjective (I := I))
  let g : ((𝓞 L₀ ⧸ I) × A) → (𝓞 L₀ ⧸ J) := fun p => Ideal.Quotient.mk J (f p.1 + rep p.2)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    let t := Ideal.Quotient.mk I x
    obtain ⟨y,hy,he⟩ := h _ (Ideal.Quotient.eq.mp ((hf t).symm))
    exact ⟨(t,⟨y,hy⟩),(Ideal.Quotient.eq.mpr (by rwa [← sub_sub])).symm⟩
  have hh := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥A),Fintype.card_coe] at hh
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact hh

theorem value_add (F : StableField) (β : ι → ℂ) (x y : ι → 𝓞 F.K) :
    value F β (x+y) = value F β x + value F β y := by
  simp [value_eq,add_mul,sum_add_distrib]

theorem value_sub (F : StableField) (β : ι → ℂ) (x y : ι → 𝓞 F.K) :
    value F β (x-y) = value F β x - value F β y := by
  simp [value_eq,sub_mul,sum_sub_distrib]

theorem value_mul (F : StableField) (β : ι → ℂ) (c : 𝓞 F.K) (x : ι → 𝓞 F.K) :
    value F β (c • x) = inc F c * value F β x := by
  simp [value_eq,mul_sum,mul_assoc]

theorem value_zero (F : StableField) (β : ι → ℂ) : value F β 0 = 0 := by simp [value_eq]

def residueModule (β : ι → ℂ) (u : ℂ) (J : Ideal (𝓞 F.K)) :
    Submodule (𝓞 F.K) (ι → 𝓞 F.K) where
  carrier := {x | ∃ z ∈ J, inc F z = u * value F β x}
  zero_mem' := ⟨0,J.zero_mem,by rw [map_zero,value_zero,mul_zero]⟩
  add_mem' := by
    rintro x y ⟨z,hz,he⟩ ⟨w,hw,hf⟩
    exact ⟨z+w,J.add_mem hz hw,by rw [map_add,he,hf,value_add,mul_add]⟩
  smul_mem' := by
    rintro c x ⟨z,hz,he⟩
    exact ⟨c*z,J.mul_mem_left c hz,by rw [map_mul,he,value_mul,mul_left_comm]⟩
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

def lattice (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (Z : ℝ) (u : ℂ) :
    Ideal (𝓞 F.K) where
  carrier := {z | ∃ x : ι → 𝓞 F.K, Long M Z x ∧ inc F z = u*value F β x}
  zero_mem' := ⟨0,map_zero _,by rw [map_zero,value_zero,mul_zero]⟩
  add_mem' := by
    rintro z w ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,by unfold Long at *; rw [map_add,hx,hy,zero_add],
      by rw [map_add,he,hf,value_add,mul_add]⟩
  smul_mem' := by
    rintro c z ⟨x,hx,he⟩
    exact ⟨c • x,by unfold Long at *; rw [map_smul,hx,smul_zero],
      by rw [smul_eq_mul,map_mul,he,value_mul,mul_left_comm]⟩

theorem lattice_mem {v : ι → 𝓞 F.K} (hv : Long M Z v) {x : 𝓞 F.K}
    (he : inc F x = u*value F β v) : x ∈ lattice F β M Z u := ⟨v,hv,he⟩

theorem lattice_ne {x : 𝓞 F.K} (h : x ∈ lattice F β M Z u) (hx : x ≠ 0) :
    lattice F β M Z u ≠ ⊥ := by
  exact fun he => hx (by rwa [he,Submodule.mem_bot] at h)

namespace Pivot
variable (p₀ : Project.Model F β M a Z)

theorem stock_kernel {v : ι → 𝓞 F.K} {x : 𝓞 F.K} (he : inc F x = u*value F β v) :
    Submodule.span (𝓞 F.K) (p₀.stock v) ≤ residueModule β u (F := F) (principal x) := by
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨y,hy,rfl⟩)
  · exact ⟨x,Ideal.subset_span (by simp),he⟩
  exact ⟨0,Ideal.zero_mem _,by rw [map_zero,(p₀.lift_long_rel hy).2,mul_zero]⟩

include p₀ in
theorem index {o : ι} (h : Ray F β M a Z o) {v : ι → 𝓞 F.K} (hv : Long M Z v)
    {x : 𝓞 F.K} (he : inc F x = u*value F β v) (hn : x ≠ 0) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hs : v ∈ sized F M (reducedPrice (Fintype.card ι) a Z)) (B₀ : Frame F b) :
    Ideal.absNorm (principal x) ≤ Ideal.absNorm (lattice F β M Z u) *
      (values F β M (rounding F (Fintype.card ι) b (reducedPrice (Fintype.card ι) a Z))).card := by
  let f := Function.invFun (inc F)
  have hz : value F β v ≠ 0 := by
    intro h
    rw [h,mul_zero,← map_zero (inc F)] at he
    exact hn (inc_inj F he)
  refine index_bound (lattice_ne (lattice_mem hv he) hn) _ (fun y => f (u*y)) ?_
  rintro z ⟨s,ht,hu⟩
  obtain ⟨y,hy,hk⟩ := p₀.round h hv hz ht ha hZ hs B₀
  obtain ⟨w,hw,he'⟩ := p₀.stock_kernel he hk
  refine ⟨value F β y,mem_image_of_mem _ hy,?_⟩
  rw [value_sub,mul_sub,← hu] at he'
  have h₁ : u * value F β y = inc F (z-w) := by rw [map_sub,he',sub_sub_cancel]
  rw [h₁,show f (inc F (z-w)) = z-w from Function.leftInverse_invFun (inc_inj F) _,sub_sub_cancel]
  exact hw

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

structure Steps (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (Z : ℝ) where
  u : ℂ
  nz : u ≠ 0
  coeff : ι → 𝓞 F.K
  value : ∀ i, i ∉ short M Z → inc F (coeff i) = u * β i
  zero : ∀ i, i ∈ short M Z → coeff i = 0

theorem Ray.steps {o : ι} (h : Ray F β M a Z o) (hn : β o ≠ 0) :
    Nonempty (Steps F β M Z) := by
  let c := fun i => if i ∈ short M Z then (0:F.K) else pick F (β i / β o)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 F.K)⁰ c
  choose y hy using hb
  have hb' : b.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  have ht : inc F b.val ≠ 0 := fun h => hb' (inc_inj F (h.trans (map_zero _).symm))
  have he (i) : inc F (y i) = inc F b.val * (c i:ℂ) := by
    have hx := hy i
    rw [Algebra.smul_def] at hx
    exact congrArg F.K.subtype hx
  refine ⟨inc F b.val / β o,div_ne_zero ht hn,y,?_,?_⟩
  · intro i hi
    rw [he,show c i = _ from if_neg hi,pick_spec (h.ratio hn i hi)]
    ring
  · intro i hi
    apply inc_inj F
    simp [he,c,hi]

namespace Steps
variable (s₀ : Steps F β M Z)

def eval (x : ι → 𝓞 F.K) := ∑ i, x i * s₀.coeff i

theorem eval_inc {x : ι → 𝓞 F.K} (h : Long M Z x) : inc F (s₀.eval x) = s₀.u * Rotation.value F β x := by
  rw [value_eq,eval,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ short M Z
  · simp [(mask_zero x).mp h i hi]
  rw [map_mul,s₀.value i hi,mul_left_comm]

theorem eval_mem {x : ι → 𝓞 F.K} (h : Long M Z x) : s₀.eval x ∈ lattice F β M Z s₀.u :=
  lattice_mem h (s₀.eval_inc h)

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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

theorem slice_card {s : Finset (ι → Fin n)} (i : ι)
    (h : ∀ x ∈ s, ∀ y ∈ s, (∀ j, j ≠ i → x j = y j) → x = y) :
    s.card * n ≤ Fintype.card (ι → Fin n) := by
  let f := fun p : (ι → Fin n) × Fin n => Function.update p.1 i p.2
  have hi : Set.InjOn f (↑(s ×ˢ (univ : Finset (Fin n))) : Set ((ι → Fin n) × Fin n)) := by
    intro p hp q hq he
    apply Prod.ext
    · apply h p.1 (mem_product.mp hp).1 q.1 (mem_product.mp hq).1
      intro j hj
      simpa [f,hj] using congrFun he j
    · simpa [f] using congrFun he i
  simpa using (card_image_iff.mpr hi).symm.le.trans (card_le_univ _)

theorem avoid_digits (bad : κ → (ι → Fin n) → Prop) (hn : Fintype.card κ < n)
    (h : ∀ k, ∃ i : ι, ∀ x, bad k x → ∀ y, bad k y →
      (∀ j, j ≠ i → x j = y j) → x = y) :
    ∃ x, ∀ k, ¬bad k x := by
  classical
  by_contra! hn'
  let S := fun k => univ.filter (bad k)
  have he : (univ : Finset (ι → Fin n)) ⊆ univ.biUnion S := by
    intro x _
    obtain ⟨k,hk⟩ := hn' x
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hp : 0 < n := Nat.zero_lt_of_lt hn
  let : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  have hq := Nat.mul_le_mul_right n ((card_le_card he).trans card_biUnion_le)
  rw [card_univ,sum_mul] at hq
  have ht : ∑ k, (S k).card*n ≤ ∑ _ : κ, Fintype.card (ι → Fin n) := by
    apply sum_le_sum
    intro k _
    obtain ⟨i,hi⟩ := h k
    exact slice_card i (fun x hx y hy => hi x (mem_filter.mp hx).2 y (mem_filter.mp hy).2)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at ht
  exact (Nat.mul_lt_mul_of_pos_left hn Fintype.card_pos).not_ge (hq.trans ht)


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

def digitSum (c : ι → κ → ℂ) (f : ι → Fin n) (j : κ) :=
  ∑ i, (↑(f i).val:ℂ)*c i j

theorem digit_sep {i : ι} (c : ι → κ → ℂ) {f g : ι → Fin n}
    (h : ∀ j, j ≠ i → f j = g j) (hh : f i ≠ g i) (j : κ) :
    ‖c i j‖ ≤ ‖digitSum c f j - digitSum c g j‖ := by
  rw [digitSum,digitSum,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · rw [← sub_mul,norm_mul,← Int.cast_natCast (f i).val,← Int.cast_natCast (g i).val,← Int.cast_sub,Complex.norm_intCast]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    have hn : (↑(f i).val:ℤ) - (g i).val ≠ 0 := sub_ne_zero.mpr
      fun he => hh (Fin.ext (Int.natCast_inj.mp he))
    exact_mod_cast Int.natAbs_pos.mpr hn
  intro l _ hl
  rw [h _ hl,sub_self]

theorem strong_digits (c : ι → κ → ℂ) (hn : Fintype.card ι * Fintype.card κ < n) :
    ∃ f : ι → Fin n, ∀ i j, ‖c i j‖ ≤ 2*‖digitSum c f j‖ := by
  let bad := fun t : ι × κ => fun f : ι → Fin n => 2*‖digitSum c f t.2‖ < ‖c t.1 t.2‖
  have h (t) : ∃ i : ι, ∀ x, bad t x → ∀ y, bad t y →
      (∀ j, j ≠ i → x j = y j) → x = y := by
    refine ⟨t.1,?_⟩
    intro x hx y hy he
    ext l
    by_cases hl : l = t.1
    · subst l
      suffices hh : x t.1 = y t.1 by rw [hh]
      by_contra hn'
      have ht := (digit_sep c he hn' t.2).trans (norm_sub_le _ _)
      unfold bad at hx hy
      linarith
    · rw [he _ hl]
  obtain ⟨f,hf⟩ := avoid_digits bad (by rwa [Fintype.card_prod]) h
  exact ⟨f,fun i j => le_of_not_gt (hf (i,j))⟩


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

namespace Steps
variable (s₀ : Steps F β M Z) {o : ι}

def candidate (F : StableField) (M : ι → ℕ) (Z : ℝ) (f : ι → Fin n) (i : ι) : 𝓞 F.K :=
  if i ∈ short M Z then 0 else (f i).val * (M i:𝓞 F.K)

theorem candidate_long (f : ι → Fin n) : Long M Z (candidate F M Z f) :=
  (mask_zero _).mpr fun _ h => if_pos h

theorem candidate_size (f : ι → Fin n) (ht : (n:ℝ) ≤ exp a) :
    candidate F M Z f ∈ sized F M a := by
  apply mem_sized.mpr
  intro i σ
  unfold candidate
  split
  · rw [map_zero,norm_zero];positivity
  rw [map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (f i).isLt.le).trans ht) (Nat.cast_nonneg _)

def samples (i : ι) (σ : F.K →+* ℂ) : ℂ := M i * emb σ (s₀.coeff i)

theorem candidate_emb (f : ι → Fin n) (σ : F.K →+* ℂ) :
    emb σ (s₀.eval (candidate F M Z f)) = digitSum s₀.samples f σ := by
  rw [eval,map_sum,digitSum]
  apply sum_congr rfl
  intro i _
  rw [samples,map_mul,candidate]
  split
  · next hi => simp [s₀.zero i hi]
  · rw [map_mul,map_natCast,map_natCast,mul_assoc]

def Fits (x : 𝓞 F.K) := ∀ i σ, (M i:ℝ) * ‖emb σ (s₀.coeff i)‖ ≤ 2 * ‖emb σ x‖

theorem Fits.nz {s₀ : Steps F β M Z} {x : 𝓞 F.K} (h : s₀.Fits x)
    (ho : o ∉ short M Z) (hp : 0 < M o) (hn : β o ≠ 0) : x ≠ 0 := by
  have ht := h o F.K.subtype
  change M o * ‖inc F (s₀.coeff o)‖ ≤ 2 * ‖inc F x‖ at ht
  intro he
  rw [s₀.value o ho,he,map_zero,norm_zero,mul_zero] at ht
  exact (mul_pos (by positivity) (norm_pos_iff.mpr (mul_ne_zero s₀.nz hn))).not_ge ht

theorem choose_large (ht : ((Fintype.card ι:ℝ)*F.degree+1) ≤ exp a) :
    ∃ v ∈ sized F M a, Long M Z v ∧ s₀.Fits (s₀.eval v) := by
  let n := Fintype.card ι * F.degree + 1
  obtain ⟨f,hf⟩ := strong_digits s₀.samples (n:=n) (by
    rw [Embeddings.card]; exact Nat.lt_succ_self _)
  refine ⟨candidate F M Z f,candidate_size f (by unfold n; push_cast;exact ht),candidate_long _,?_⟩
  intro i σ
  simpa only [candidate_emb,samples,norm_mul,Complex.norm_natCast] using hf i σ


end Steps

end Project
end Erdos89.Rotation

end

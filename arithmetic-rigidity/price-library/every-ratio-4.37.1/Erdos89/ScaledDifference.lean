module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.SpinningRepresentative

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

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

def generated (S₀ : Finset M₀) := Submodule.span ℤ (S₀ : Set M₀)

def toGenerated (S₀ : Finset M₀) (x : S₀) : generated S₀ :=
  ⟨x.val,Submodule.subset_span x.property⟩

theorem spans (S₀ : Finset M₀) :
    Submodule.span ℤ (Set.range (toGenerated S₀)) = ⊤ := by
  apply Submodule.map_injective_of_injective (generated S₀).subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span,← Set.range_comp]
  change Submodule.span ℤ (Set.range (Subtype.val : S₀ → M₀)) = _
  rw [Subtype.range_val]
  rfl

theorem exists_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → S₀, b₀.det (fun i => (v i).val) ≠ 0 := by
  by_contra! h
  let N := generated S₀
  have he : Module.finrank ℤ N = Fintype.card ι := hg.trans (Module.finrank_eq_card_basis b₀)
  let bN := (Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
  let c := b₀.det.toMultilinearMap.compLinearMap (M₁ := fun _ => N) (fun _ => N.subtype)
  have hz : c = 0 := MultilinearMap.ext_of_span_eq_top
    (γ := fun _ : ι => S₀) (g := fun {_} => toGenerated S₀) (fun _ => spans S₀) h
  have hf := congrArg (fun f : MultilinearMap (RingHom.id ℤ) (fun _ : ι => N) ℤ => f bN) hz
  change b₀.det (Subtype.val ∘ bN) = 0 at hf
  let := N.finiteQuotientOfFreeOfRankEq hg
  have hn : 0 < Nat.card (M₀ ⧸ N) := Nat.card_pos
  rw [← Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
  exact (lt_irrefl _ hn)

theorem max_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧ b₀.det v ≠ 0 ∧
      ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v| := by
  obtain ⟨v,hv⟩ := exists_tuple b₀ hg
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (ι → S₀))
    (fun v => |b₀.det (fun i => (v i).val)|) ⟨v,mem_univ _⟩
  refine ⟨fun i => (w i).val,fun i => (w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
  · exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
  have he : Function.update (fun i => (w i).val) i x =
      fun j => (Function.update w i ⟨x,hx⟩ j).val := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [he]
  exact hw _ (mem_univ _)


end Packing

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

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

theorem coord (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) (a : ι → ℤ) (i : ι) :
    b₀.det (Function.update v i (∑ j, a j • v j)) = a i * b₀.det v := by
  rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
    AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
  intro j _ h
  rw [AlternatingMap.map_update_smul,
    b₀.det.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [h]) h,smul_zero]

theorem independent (hb : b₀.det v₀ ≠ 0) : LinearIndependent ℤ v₀ := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  have he := coord b₀ v₀ a i
  rw [ha,AlternatingMap.map_update_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hb

def triple (v : ι → M₀) (i : ι) := (3:ℤ) • v i

theorem triple_det (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) :
    b₀.det (triple v) = 3^Fintype.card ι * b₀.det v := by
  unfold triple
  rw [AlternatingMap.map_smul_univ _ (fun _ => (3:ℤ)),
    prod_const,card_univ,smul_eq_mul]

theorem separated (hb : b₀.det v₀ ≠ 0)
    (h : ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
    (hx : x₀ ∈ S₀) (hy : y₀ ∈ S₀)
    (hd : x₀-y₀ ∈ Submodule.span ℤ (Set.range (triple v₀))) :
    x₀ = y₀ := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
  simp only [triple,smul_smul] at hc
  have hz (i : ι) : c i = 0 := by
    have he := coord b₀ v₀ (fun j => c j*3) i
    rw [hc,AlternatingMap.map_update_sub] at he
    have hu := (abs_sub _ _).trans (add_le_add (h i x₀ hx) (h i y₀ hy))
    rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3)] at hu
    by_contra hn
    nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
  apply sub_eq_zero.mp
  simpa [hz] using hc.symm


end Packing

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

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

theorem count_rel {N : Submodule ℤ M₀} (hl : N ≤ A₀) (hn : N.toAddSubgroup.index ≠ 0)
    (ha : ∀ x ∈ S₀, x ∈ A₀) (he : ∀ x ∈ S₀, ∀ y ∈ S₀, x-y ∈ N → x = y) :
    S₀.card * A₀.toAddSubgroup.index ≤ N.toAddSubgroup.index := by
  let K := A₀.toAddSubgroup
  let H := N.toAddSubgroup
  have eq := AddSubgroup.relIndex_mul_index (show H ≤ K from hl)
  have ht : H.relIndex K ≠ 0 := left_ne_zero_of_mul (eq.symm ▸ hn : H.relIndex K * K.index ≠ 0)
  let := Nat.finite_of_card_ne_zero (α := K ⧸ H.addSubgroupOf K) ht
  let f (x : S₀) : K := ⟨x.val,ha _ x.property⟩
  have hi : Function.Injective (fun x : S₀ => (↑(f x) : K ⧸ H.addSubgroupOf K)) := by
    intro x y hh
    exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
  have hu : S₀.card ≤ H.relIndex K := by
    have H₁ := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at H₁
    exact H₁
  exact (Nat.mul_le_mul_right _ hu).trans_eq eq

theorem index_value (h : b₀.det v₀ ≠ 0) :
    (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index = (b₀.det v₀).natAbs := by
  have he := Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (independent h))
  have hh : Subtype.val ∘ (Module.Basis.span (independent h)) = v₀ := by
    funext i
    rw [Function.comp_apply,Module.Basis.span_apply]
  rw [hh] at he
  exact he.symm

theorem pack_full (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧
      S₀.card * A₀.toAddSubgroup.index ≤ 3^Fintype.card ι * (b₀.det v).natAbs := by
  obtain ⟨v,hv,hb,h⟩ := max_tuple b₀ hg
  have : b₀.det (triple v) ≠ 0 := by rw [triple_det]; exact mul_ne_zero (by positivity) hb
  have hn : Submodule.span ℤ (Set.range (triple v)) ≤ A₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A₀.smul_mem _ (ha _ (hv i))
  have hi := index_value this
  have he := count_rel hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
    (fun _ hx _ hy => separated hb h hx hy)
  rw [hi,triple_det,Int.natAbs_mul,Int.natAbs_pow] at he
  exact ⟨v,hv,he⟩


end Packing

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

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

theorem pack_thin (hm : 1 ≤ m) (hg : Module.finrank ℤ (generated S₀) < Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀)
    (he : ∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z ∈ A₀, x-y = m • z → x = y) :
    S₀.card ≤ m^(Module.finrank ℤ M₀-1) := by
  let H := generated S₀
  have hl : H ≤ A₀ := Submodule.span_le.mpr (fun x hx => ha _ hx)
  let K : AddSubgroup H := (nsmulAddMonoidHom m).range
  have hk : K.index = m ^ Module.finrank ℤ H := AddSubgroup.index_range_nsmul _ _
  have hn : K.index ≠ 0 := hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
  let := Nat.finite_of_card_ne_zero (α := H ⧸ K) hn
  have hi : Function.Injective (fun x : S₀ => (↑(toGenerated S₀ x) : H ⧸ K)) := by
    intro x y h
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    apply Subtype.ext
    apply he _ x.property _ y.property z.val (hl z.property)
    exact congrArg Subtype.val hz.symm
  have he' := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at he'
  exact (show S₀.card ≤ K.index from he').trans (hk.le.trans
    (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))


end Packing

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

namespace Packing

abbrev Id (K : Type) [Field K] := K →+* ℂ

def fullBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Id K) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),
      RingOfIntegers.rank,Embeddings.card]))

def cols (v : Id L₀ → 𝓞 L₀) : Matrix (Id L₀) (Id L₀) ℂ :=
  Matrix.of fun i σ => emb σ (v i)

theorem discr_cast (v : ι → 𝓞 L₀) :
    (Algebra.discr ℤ v:ℚ) = Algebra.discr ℚ (fun i => (v i:L₀)) := by
  have he : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i => (v i:L₀)) := by
    ext i j
    change (Algebra.trace ℤ (𝓞 L₀) (v i * v j):ℚ) = _
    rw [trace_cast,Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rfl
  rw [Algebra.discr,Algebra.discr,← he,← RingHom.map_det]
  rfl

theorem det_eq (v : Id L₀ → 𝓞 L₀) :
    ‖(cols v).det‖ = ((fullBasis L₀).det v).natAbs * exp (delta L₀/2) := by
  have ht := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i => (v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
  have hc := Algebra.discr_of_matrix_vecMul (fullBasis L₀) ((fullBasis L₀).toMatrix v)
  rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,← Module.Basis.det_apply] at hc
  rw [← discr_cast,hc] at ht
  have hh : (cols v).det^2 = (((fullBasis L₀).det v:ℂ)^2 * (NumberField.discr L₀:ℂ)) := by
    simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
    exact ht.symm
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← norm_pow,hh,
    norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
    mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,exp_delta]
  simp

end Packing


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

namespace Packing
variable {S₀ : Finset (𝓞 L₀)} {I : Ideal (𝓞 L₀)} {f : Id L₀ → ℝ}

theorem det_bound {v : Id L₀ → 𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
    ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ, f σ) := by
  rw [Matrix.det_apply',exp_add,exp_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Id L₀), ∏ σ, exp (f σ) := by
      refine sum_le_sum fun σ _ => ?_
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Embeddings.card]
      gcongr
      refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
      rw [Nat.cast_pow]
      have hp : deg L₀ ≤ exp (deg L₀) := by linarith [add_one_le_exp (deg L₀)]
      exact (pow_le_pow_left₀ (deg_pos L₀).le hp _).trans_eq (by rw [← exp_nat_mul,sq]; rfl)

def Contained (I : Ideal (𝓞 L₀)) (S₀ : Finset (𝓞 L₀)) (f : Id L₀ → ℝ) :=
  ∀ x ∈ S₀, x ∈ I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)

theorem box_full (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (h : Module.finrank ℤ (generated S₀) = Module.finrank ℤ (𝓞 L₀)) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  obtain ⟨v,hv,hc⟩ := pack_full (fullBasis L₀) h (A₀ := I.restrictScalars ℤ)
    (fun x hx => (hs _ hx).1)
  rw [Embeddings.card] at hc
  have hp : (S₀.card:ℝ) * Ideal.absNorm I ≤
      3^Module.finrank ℚ L₀ * ((fullBasis L₀).det v).natAbs := by
    rw [Ideal.absNorm_apply]
    exact_mod_cast hc
  have hb := det_bound (v := v) (fun i σ => (hs _ (hv i)).2 σ)
  have h3 : (3:ℝ)^Module.finrank ℚ L₀ ≤ exp (2*deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ exp 2 by
      linarith [add_one_le_exp 2]) _).trans_eq ?_
    rw [← exp_nat_mul,mul_comm]; rfl
  apply le_of_mul_le_mul_right _ (exp_pos (logN I))
  apply le_of_mul_le_mul_right _ (exp_pos (delta L₀/2))
  calc
    _ ≤ 3^Module.finrank ℚ L₀ * ‖(cols v).det‖ := by
      rw [det_eq,← mul_assoc,exp_logN hi]
      exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ ≤ exp (2*deg L₀) * exp (deg L₀^2 + ∑ σ, f σ) :=
      mul_le_mul h3 hb (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by simp only [← exp_add,exp_le_exp]; linarith


end Packing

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

namespace Packing
variable {S₀ : Finset (𝓞 L₀)} {I : Ideal (𝓞 L₀)} {f : Id L₀ → ℝ}

theorem norm_ideal {v : 𝓞 L₀} (hv : v ≠ 0) (hi : v ∈ I) :
    (Ideal.absNorm I:ℝ) ≤ ∏ σ : Id L₀, ‖emb σ v‖ := by
  rw [← integral_norm]
  apply Nat.cast_le.mpr
  exact Nat.le_of_dvd (Rotation.norm_pos hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))

theorem scaled_diff (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hm : 3*exp (X/deg L₀) ≤ m) (x : 𝓞 L₀) (h₁ : x ∈ S₀) (y : 𝓞 L₀) (h₂ : y ∈ S₀)
    (z : 𝓞 L₀) (hz : z ∈ I) (he : x-y = m • z) : x = y := by
  by_contra hne
  have hz' : z ≠ 0 := by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
  have hu (σ : Id L₀) : exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ) := by
    have ht := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
    rw [← map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
  have ht := prod_lt_prod_of_nonempty₀ (s := univ)
    (fun σ _ => mul_pos (exp_pos (X/deg L₀)) (ell_pos σ hz')) (fun σ _ => hu σ) univ_nonempty
  rw [prod_mul_distrib, prod_const,card_univ,Embeddings.card,← exp_nat_mul,← exp_sum,
    show (Module.finrank ℚ L₀:ℝ) = deg L₀ from rfl,mul_div_cancel₀ _ (deg_pos L₀).ne'] at ht
  have hh := ht.trans_le (exp_le_exp.mpr hx)
  rw [exp_add,exp_logN hi,mul_comm _ (exp X)] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left (norm_ideal hz' hz) (exp_pos _).le)

theorem box_bound (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hl : deg L₀*delta L₀/2 ≤ X) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  rcases (generated S₀).finrank_le.eq_or_lt with hh|hh
  · exact box_full hi hs hx hh
  have hd := deg_pos L₀
  have hd' : 1 ≤ Module.finrank ℚ L₀ := Module.finrank_pos
  have hx' : delta L₀/2 ≤ X/deg L₀ := (le_div_iff₀ hd).mpr (by linarith)
  have he := one_le_exp (le_trans (div_nonneg (PrimeMass.discr_log_nonneg L₀) (by norm_num)) hx')
  let m := ⌈3*exp (X/deg L₀)⌉₊
  have hm : 3*exp (X/deg L₀) ≤ m := Nat.le_ceil _
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hk : (m:ℝ) ≤ exp (2+X/deg L₀) := by
    have hu : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]; nlinarith [add_one_le_exp 1]
    rw [exp_add]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*exp (X/deg L₀))).le.trans
      (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (X/deg L₀)).le])
  have hb := pack_thin hm' hh (A₀ := I.restrictScalars ℤ) (fun x hx => (hs _ hx).1)
    (scaled_diff hi hs hx hm)
  rw [RingOfIntegers.rank] at hb
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  rw [← exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
  change (deg L₀-1)*(2+X/deg L₀) ≤ _
  linarith only [mul_div_cancel₀ X hd.ne',hx',sq_nonneg (deg L₀)]


end Packing

end Descent
end Erdos89.Rotation

end

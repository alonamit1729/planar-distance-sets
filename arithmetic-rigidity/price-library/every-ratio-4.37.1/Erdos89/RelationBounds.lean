module

public import Erdos89.ValueCount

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

/-- Choose a basis from a spanning family, first spanning the preferred subset. -/
theorem select {K : Type} [Field K] (T : Set (ι → K)) :
    ∃ v : ι → ι → K, LinearIndependent K v ∧
      (∀ i, v i ∈ T ∨ ∃ j, v i = Pi.single j 1) ∧
      T ⊆ (Submodule.span K (Set.range v ∩ T) : Set (ι → K)) := by
  obtain ⟨s,hs,_,hl,hi⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty K (id : (ι → K) → _)) (Set.empty_subset T)
  let b := Pi.basisFun K ι
  let t := T ∪ Set.range b
  have ht : s ⊆ t := hs.trans Set.subset_union_left
  have hu : ⊤ ≤ Submodule.span K t := b.span_eq.ge.trans (Submodule.span_mono Set.subset_union_right)
  let c := Module.Basis.extendLe hi ht hu
  let := FiniteDimensional.fintypeBasisIndex c
  let e := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis c).symm.trans (Module.finrank_pi K))
  refine ⟨c.reindex e,(c.reindex e).linearIndependent,?_,?_⟩
  · intro i
    rw [Module.Basis.reindex_apply]
    rcases Module.Basis.extendLe_subset hi ht hu (Set.mem_range_self (e.symm i)) with h | ⟨j,hj⟩
    · exact Or.inl h
    exact Or.inr ⟨j,hj.symm.trans (Pi.basisFun_apply ..)⟩
  intro x hx
  refine (Submodule.span_mono (s := s) ?_ : Submodule.span K s ≤ _) (hl hx)
  intro y hy
  obtain ⟨j,rfl⟩ := Module.Basis.subset_extendLe hi ht hu hy
  exact ⟨⟨e j,by rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]⟩,hs hy⟩

def mask (𝕜 : Type) [CommRing 𝕜] (I : Finset ι) : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) where
  toFun x i := if i ∈ I then x i else 0
  map_add' x y := by ext i; simp; split <;> simp_all
  map_smul' c x := by ext i; simp

@[simp] theorem mask_apply (x : ι → 𝕜) (i : ι) :
    mask 𝕜 I x i = if i ∈ I then x i else 0 := rfl

@[simp] theorem mask_twice (x : ι → 𝕜) : mask 𝕜 I (mask 𝕜 I x) = mask 𝕜 I x := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

theorem mask_zero (x : ι → 𝕜) : mask 𝕜 I x = 0 ↔ ∀ i ∈ I, x i = 0 := by
  simp [funext_iff]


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

def subtractor (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜) :
    (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) :=
  ∑ i, ((LinearMap.proj i).comp A.cramer).smulRight (r i)

theorem subtractor_apply (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜) (x : ι → 𝕜) :
    subtractor A r x = ∑ i, (A.cramer x i) • (r i) := by
  simp [subtractor,LinearMap.sum_apply]

theorem subtractor_column (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜) (i : ι) :
    subtractor A r (A.col i) = A.det • r i := by
  rw [subtractor_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.cramer_apply,show A.col i = fun j => A j i from rfl,Matrix.updateCol_eq_self]
  intro j _ h
  rw [Matrix.cramer_apply,show A.col i = fun j => A j i from rfl,Matrix.det_updateCol_eq_zero h.symm,zero_smul]

def lift (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜) (I : Finset ι) :
    (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) :=
  A.det • LinearMap.id - (subtractor A r).comp (mask 𝕜 I)

theorem lift_eq (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜) (I : Finset ι) (x : ι → 𝕜) :
    lift A r I x = A.det • x - subtractor A r (mask 𝕜 I x) := by
  simp [lift]

theorem lift_long (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜) {x : ι → 𝕜} (hx : mask 𝕜 I x = 0) :
    lift A r I x = A.det • x := by rw [lift_eq,hx,map_zero,sub_zero]

theorem map_lift (f : 𝕜 →+* 𝕃) (A : Matrix ι ι 𝕜) (r : ι → ι → 𝕜)
    (I : Finset ι) (x : ι → 𝕜) :
    f ∘ lift A r I x = lift (A.map f) (fun i => f ∘ r i) I (f ∘ x) := by
  have ht : f ∘ mask 𝕜 I x = mask 𝕃 I (f ∘ x) := by
    ext i; by_cases hi : i ∈ I <;> simp [hi]
  have he (j) : f (A.cramer (mask 𝕜 I x) j) = (A.map f).cramer (mask 𝕃 I (f ∘ x)) j := by
    rw [Matrix.cramer_apply,Matrix.cramer_apply,f.map_det,← ht]
    exact congrArg Matrix.det (Matrix.map_updateCol f)
  funext i
  simp only [lift_eq,subtractor_apply,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,map_sub,map_sum,smul_eq_mul,map_mul,he]
  rw [f.map_det]
  rfl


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

variable {D₁ : Set (ι → 𝓞 F.K)}

def matrix (F : StableField) (A : Matrix ι ι (𝓞 F.K)) : Matrix ι ι F.K :=
  A.map (algebraMap (𝓞 F.K) F.K)

def colset (F : StableField) (I : Finset ι) (D : Set (ι → 𝓞 F.K)) :=
  (fun v => mask F.K I (cast F v)) '' D

theorem clip_cast (F : StableField) (I : Finset ι) (x : ι → 𝓞 F.K) :
    cast F (mask (𝓞 F.K) I x) = mask F.K I (cast F x) := by
  funext i
  by_cases hi : i ∈ I <;> simp [cast,hi]

structure Pivot (F : StableField) (I : Finset ι) (D : Set (ι → 𝓞 F.K)) where
  A : Matrix ι ι (𝓞 F.K)
  r : ι → ι → 𝓞 F.K
  nz : A.det ≠ 0
  inside : ∀ i, r i ∈ D
  shape : ∀ i, A.col i = mask (𝓞 F.K) I (r i) ∨ ∃ j, A.col i = Pi.single j 1
  span : colset F I D ⊆ (Submodule.span F.K (Set.range (matrix F A).col ∩ colset F I D) :
    Set (ι → F.K))
  match_col : ∀ i, (matrix F A).col i ∈ colset F I D →
    (matrix F A).col i = mask F.K I (cast F (r i))

theorem pivot (I : Finset ι) (h₀ : 0 ∈ D₁) : Nonempty (Pivot F I D₁) := by
  obtain ⟨v,hi,hv,hs⟩ := select (colset F I D₁)
  have he (i) : ∃ r ∈ D₁, ∃ z : ι → 𝓞 F.K, cast F z = v i ∧
      (z = mask (𝓞 F.K) I r ∨ ∃ j, z = Pi.single j 1) ∧
      (v i ∈ colset F I D₁ → v i = mask F.K I (cast F r)) := by
    by_cases h : v i ∈ colset F I D₁
    · obtain ⟨r,hr,hv'⟩ := h
      exact ⟨r,hr,_,(clip_cast ..).trans hv',Or.inl rfl,fun _ => hv'.symm⟩
    obtain ⟨j,hj⟩ := (hv i).resolve_left h
    refine ⟨0,h₀,Pi.single j 1,?_,Or.inr ⟨j,rfl⟩,fun h' => (h h').elim⟩
    rw [hj]
    funext l
    by_cases hl : l = j <;> simp [cast,Pi.single_apply,hl]
  choose r hr z hz hx hm using he
  let A : Matrix ι ι (𝓞 F.K) := Matrix.of fun i j => z j i
  have ha : (matrix F A).col = v := funext hz
  have hn : A.det ≠ 0 := by
    rw [← ha] at hi
    have ht := ((matrix F A).isUnit_iff_isUnit_det.mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hi)).ne_zero
    have hh : (algebraMap (𝓞 F.K) F.K) A.det ≠ 0 := by rw [RingHom.map_det]; exact ht
    exact fun h => hh (by rw [h,map_zero])
  exact ⟨A,r,hn,hr,hx,by rwa [ha],by rw [ha];exact hm⟩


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

variable {D₁ : Set (ι → 𝓞 F.K)} {z₀ x₀ y₁ : ι → F.K} 
namespace Pivot
variable (p₀ : Pivot F I D₁)

def space (F : StableField) (D : Set (ι → 𝓞 F.K)) :=
  Submodule.span F.K (cast F '' D)

def factor := (p₀.A.det:F.K)

def reduce := lift (matrix F p₀.A) (fun i => cast F (p₀.r i)) I

def project := (mask F.K I).comp p₀.reduce

def liftInt := lift p₀.A p₀.r I

theorem det_eq : (matrix F p₀.A).det = p₀.factor :=
  (RingHom.map_det (algebraMap (𝓞 F.K) F.K) p₀.A).symm

theorem nonzero : p₀.factor ≠ 0 := fun h => p₀.nz (Subtype.ext h)

theorem lift_cast (x : ι → 𝓞 F.K) : cast F (p₀.liftInt x) = p₀.reduce (cast F x) :=
  map_lift (algebraMap (𝓞 F.K) F.K) _ _ _ _

theorem long (h : mask F.K I x₀ = 0) : p₀.reduce x₀ = p₀.factor • x₀ :=
  (lift_long _ _ h).trans (by rw [p₀.det_eq])

theorem project_long (h : mask F.K I x₀ = 0) : p₀.project x₀ = 0 := by
  rw [project,LinearMap.comp_apply,p₀.long h,map_smul,h,smul_zero]

theorem project_mask (x : ι → F.K) :
    p₀.project (mask F.K I x) = p₀.project x := by
  simp only [project,reduce,LinearMap.comp_apply,lift_eq,mask_twice,map_sub,map_smul]

theorem project_col (i) (h : (matrix F p₀.A).col i ∈ colset F I D₁) :
    p₀.project ((matrix F p₀.A).col i) = 0 := by
  rw [p₀.match_col i h,p₀.project_mask,project,LinearMap.comp_apply,reduce,lift_eq,
    ← p₀.match_col i h,subtractor_column,sub_self,map_zero]

theorem vanish : space F D₁ ≤ LinearMap.ker p₀.project := by
  have ht : Submodule.span F.K (Set.range (matrix F p₀.A).col ∩ colset F I D₁) ≤
      LinearMap.ker p₀.project := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨i,rfl⟩,h⟩
    exact p₀.project_col i h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,← p₀.project_mask]
  exact ht (p₀.span (Set.mem_image_of_mem _ hx))

theorem same (x : ι → F.K) : p₀.factor • x - p₀.reduce x ∈ space F D₁ := by
  rw [reduce,lift_eq,p₀.det_eq,sub_sub_cancel,subtractor_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (p₀.inside i)))

theorem maps (hx : x₀ ∈ space F D₁) : p₀.reduce x₀ ∈ space F D₁ := by
  have h := (space F D₁).sub_mem ((space F D₁).smul_mem p₀.factor hx) (p₀.same x₀)
  rwa [sub_sub_cancel] at h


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

def short (M : ι → ℕ) (Z : ℝ) := univ.filter fun i => (M i:ℝ) < exp Z

theorem mem_short {i : ι} : i ∈ short M Z ↔ (M i:ℝ) < exp Z := by simp [short]

def rels (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) :=
  {x : ι → 𝓞 F.K | x ∈ sized F M a ∧ value F β x = 0}

abbrev Model (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a Z : ℝ) :=
  Pivot F (short M Z) (rels F β M a)

def space (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) :=
  Pivot.space F (rels F β M a)

theorem model (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a Z : ℝ) :
    Nonempty (Model F β M a Z) := by
  apply pivot
  refine ⟨mem_sized.mpr ?_,?_⟩
  · intro i σ
    simp only [Pi.zero_apply,map_zero,norm_zero]
    positivity
  rw [value_eq]
  simp

theorem rels_mem {x : ι → 𝓞 F.K} (hx : x ∈ rels F β M a) : cast F x ∈ space F β M a :=
  Submodule.subset_span (Set.mem_image_of_mem _ hx)

theorem space_le (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) :
    space F β M a ≤ LinearMap.ker (lin F β) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

def pivotPrice (r : ℕ) (a Z : ℝ) := r*((r:ℝ)+(a+Z))

def reducedPrice (r : ℕ) (a Z : ℝ) := pivotPrice r a Z + a + (r+1)

theorem short_bound {x : ι → 𝓞 F.K} (hx : x ∈ sized F M a) (σ : F.K →+* ℂ) (i : ι) :
    ‖emb σ (mask (𝓞 F.K) (short M Z) x i)‖ ≤ exp (a+Z) := by
  rw [mask_apply,exp_add]
  split
  next h =>
    exact (mem_sized.mp hx _ _).trans
      (mul_le_mul_of_nonneg_left (mem_short.mp h).le (exp_pos _).le)
  · rw [map_zero,norm_zero];positivity

theorem det_upper {A : Matrix ι ι (𝓞 F.K)} (h : ∀ i j, ‖emb σ (A i j)‖ ≤ exp (a+Z)) :
    ‖emb σ A.det‖ ≤ exp (pivotPrice (Fintype.card ι) a Z) := by
  rw [RingHom.map_det]
  refine (Elim.det_bound _ h (exp_pos _).le).trans ?_
  have hc := basic_cap (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) le_rfl
  unfold pivotPrice
  cap_bound
  exact le_rfl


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

theorem mat_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z) (σ : F.K →+* ℂ) (i j : ι) :
    ‖emb σ (p₀.A i j)‖ ≤ exp (a+Z) := by
  rw [← Matrix.col_apply p₀.A j i]
  rcases p₀.shape j with he | ⟨l,he⟩
  · rw [he]
    exact short_bound (p₀.inside j).1 _ _
  rw [he,Pi.single_apply]
  split
  · rw [map_one,norm_one]
    exact one_le_exp_iff.mpr (by positivity)
  · rw [map_zero,norm_zero];positivity

theorem det_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z) :
    p₀.A.det ∈ Lattice.box F.K (exp (pivotPrice (Fintype.card ι) a Z)) :=
  mem_box.mpr fun σ => det_upper (p₀.mat_bound ha hZ σ)

theorem cramer_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hx : x₀ ∈ sized F M a)
    (σ : F.K →+* ℂ) (i : ι) :
    ‖emb σ (p₀.A.cramer (mask (𝓞 F.K) (short M Z) x₀) i)‖ ≤
      exp (pivotPrice (Fintype.card ι) a Z) := by
  rw [Matrix.cramer_apply]
  apply det_upper
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · exact short_bound hx _ _
  exact p₀.mat_bound ha hZ _ _ _

theorem lift_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hx : x₀ ∈ sized F M a) :
    p₀.liftInt x₀ ∈ sized F M (reducedPrice (Fintype.card ι) a Z) := by
  apply mem_sized.mpr
  intro i σ
  let r := Fintype.card ι
  let K := exp (pivotPrice r a Z)*(exp a*M i)
  have ht : ‖emb σ p₀.A.det * emb σ (x₀ i)‖ ≤ K := by
    rw [norm_mul]
    exact mul_le_mul (mem_box.mp (p₀.det_bound ha hZ) σ) (mem_sized.mp hx i σ)
      (norm_nonneg _) (exp_pos _).le
  let c := p₀.A.cramer (mask (𝓞 F.K) (short M Z) x₀)
  have hs : ‖∑ j, emb σ (c j) * emb σ (p₀.r j i)‖ ≤ r*K := by
    apply (norm_sum_le ..).trans
    apply le_trans (b := ∑ _ : ι, K)
    · apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (p₀.cramer_bound ha hZ hx σ j) (mem_sized.mp (p₀.inside j).1 i σ)
        (norm_nonneg _) (exp_pos _).le
    · rw [sum_const,nsmul_eq_mul,card_univ]
  simp only [liftInt,lift_eq,subtractor_apply,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,map_sub,map_sum,map_mul]
  refine (norm_sub_le_of_le ht hs).trans ?_
  rw [reducedPrice,exp_add,exp_add]
  have hp : 1 + (r:ℝ) ≤ exp (r+1) := by linarith [add_one_le_exp (r+1)]
  exact (le_of_eq (show K+r*K=(1+r)*K by ring)).trans
    ((mul_le_mul_of_nonneg_right hp (by unfold K;positivity)).trans_eq (by unfold K r;ring))

theorem move (x : ι → F.K) :
    lin F β (p₀.reduce x) = p₀.factor • lin F β x := by
  have h := (space_le F β M a) (p₀.same x)
  rwa [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero,eq_comm] at h


end Pivot

end Project
end Erdos89.Rotation

end

module

public import Erdos89.OrderEstimate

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

theorem stable_inverse (M : Submodule ℚ L₀) (x : L₀) (h : ∀ y ∈ M, x*y ∈ M) :
    ∀ y ∈ M, x⁻¹*y ∈ M := by
  by_cases hz : x = 0
  · simp [hz]
  let f : M →ₗ[ℚ] M := (LinearMap.mulLeft ℚ x).restrict h
  have hi : Function.Injective f := by
    intro z w he
    exact Subtype.ext (mul_left_cancel₀ hz (congrArg Subtype.val he))
  intro y hy
  obtain ⟨z,hz'⟩ := LinearMap.surjective_of_injective hi ⟨y,hy⟩
  have hh : x*z.val = y := congrArg Subtype.val hz'
  rw [← hh,inv_mul_cancel_left₀ hz]
  exact z.property

def scalars (M : Submodule ℚ L₀) : Subfield L₀ where
  carrier := {x | ∀ y ∈ M, x*y ∈ M}
  add_mem' {x y} hx hy := fun z hz => by rw [add_mul]; exact M.add_mem (hx z hz) (hy z hz)
  mul_mem' {x y} hx hy := fun z hz => by rw [mul_assoc]; exact hx _ (hy z hz)
  neg_mem' {x} hx := fun z hz => by rw [neg_mul]; exact M.neg_mem (hx z hz)
  inv_mem' {x} hx := stable_inverse M x hx
  zero_mem' := by simp
  one_mem' := by simp

theorem plateau {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : ℕ → Submodule K V) (h : ∀ n, S n ≤ S (n+1)) :
    ∃ n ≤ Module.finrank K V, S n = S (n+1) := by
  by_contra! hn
  have hh : ∀ n ≤ Module.finrank K V + 1, n ≤ Module.finrank K (S n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro ht
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (h n) (hn n (by omega)))))
  exact (Nat.lt_succ_self _).not_ge ((hh _ le_rfl).trans (Submodule.finrank_le _))

def block (F : StableField) (U : Finset ℂ) (n : ℕ) : Submodule ℚ F.K :=
  Submodule.span ℚ {z : F.K | (z:ℂ) ∈ U^n}

theorem block_mono (F : StableField) (h₁ : 1 ∈ U) (h : n ≤ m) :
    block F U n ≤ block F U m :=
  Submodule.span_mono fun _ hz => pow_subset_pow (Subset.refl _) h₁ h hz

theorem block_scalar (h : block F U n = block F U (n+1))
    {z : F.K} (hz : (z:ℂ) ∈ U) : z ∈ scalars (block F U n) := by
  change ∀ x ∈ block F U n, z*x ∈ block F U n
  have ht : block F U n ≤ (block F U (n+1)).comap (LinearMap.mulLeft ℚ z) := by
    apply Submodule.span_le.mpr
    intro y hy
    apply Submodule.subset_span
    change ↑z * (y:ℂ) ∈ U^(n+1)
    rw [pow_succ']
    exact mem_mul.mpr ⟨_,hz,_,hy,rfl⟩
  exact fun _ hy => h.symm ▸ (show z*_ ∈ block F U (n+1) from ht hy)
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

def Generates (F : StableField) (U : Finset ℂ) : Prop :=
  (∀ u ∈ U, u ∈ F.K) ∧ ∀ E : Subfield ℂ, (∀ u ∈ U, u ∈ E) → F.K ≤ E

theorem Generates.full (h : Generates F U) (h₁ : 1 ∈ U) : ⊤ ≤ block F U F.degree := by
  obtain ⟨n,hn,he⟩ := plateau (block F U) fun n => block_mono _ h₁ (Nat.le_succ n)
  have hs : F.K ≤ (scalars (block F U n)).map F.K.subtype := by
    apply h.2
    intro u hu
    exact Subfield.mem_map.mpr ⟨⟨_,h.1 _ hu⟩,block_scalar he hu,rfl⟩
  have hi : (1:F.K) ∈ block F U n := by
    apply Submodule.subset_span
    change (1:ℂ) ∈ U^n
    exact pow_subset_pow (Subset.refl _) h₁ (Nat.zero_le n) (by simp)
  intro x _
  obtain ⟨y,hy,hy'⟩ := Subfield.mem_map.mp (hs x.property)
  have hx : y = x := Subtype.ext hy'
  subst y
  have h₀ : x*1 ∈ block F U n := hy 1 hi
  rw [mul_one] at h₀
  exact block_mono _ h₁ hn h₀

theorem Generates.basis (h : Generates F U) (h₁ : 1 ∈ U) :
    ∃ B : Module.Basis (Fin F.degree) ℚ F.K, ∀ i, (B i:ℂ) ∈ U^F.degree := by
  let e := Module.Basis.ofSpan (h.full h₁)
  let := FiniteDimensional.fintypeBasisIndex e
  let t := Fintype.equivFinOfCardEq (show _ = F.degree from (Module.finrank_eq_card_basis e).symm)
  refine ⟨e.reindex t,fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset (h.full h₁) ⟨_,rfl⟩

theorem powers_limited (h : ∀ u ∈ U, Limited F u b) (hu : u ∈ U^n) :
    Limited F u (n*b) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hu
    rw [hu,Nat.cast_zero,zero_mul]
    exact Limited.one
  | succ n ih =>
    rw [pow_succ] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hu
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih hv).mul (h _ hw)

abbrev Idx (F : StableField) := Fin F.degree

structure Frame (F : StableField) (a : ℝ) where
  v : Idx F → 𝓞 F.K
  basis : Module.Basis (Idx F) ℚ F.K
  agrees : ∀ i, (v i:F.K) = basis i
  size : ∀ i, v i ∈ Lattice.box F.K (exp a)

theorem Generates.frame (h : Generates F U) (h₁ : 1 ∈ U) (ht : ∀ u ∈ U, Limited F u a) :
    ∃ (B : Frame F (F.degree*a)) (m : Idx F → ℕ), ∀ i, 0 < m i ∧ (m i:ℝ) ≤ exp (F.degree*a) ∧
      ∃ u ∈ U^F.degree, inc F (B.v i) = (m i:ℂ)*u := by
  obtain ⟨B,hB⟩ := h.basis h₁
  choose m hm hm' hv using fun i => powers_limited ht (hB i)
  choose v hv he using fun i => (whole_box ..).mp (hv i)
  have hi (i) : IsUnit (m i:ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm _).ne')
  have hn (i) : (v i:F.K) = B.isUnitSMul hi i := by
    rw [Module.Basis.isUnitSMul,Module.Basis.unitsSMul_apply]
    apply Subtype.ext
    change inc F (v i) = ↑((m i:ℚ) • B i)
    rw [he,Algebra.smul_def]
    simp
  exact ⟨⟨v,B.isUnitSMul hi,hn,hv⟩,m,fun i => ⟨hm i,hm' i,_,hB i,he i⟩⟩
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

theorem update_det_bound {D : Matrix ι ι ℂ} (h : ∀ i j, ‖D i j‖ ≤ H)
    (hH : 0 ≤ H) (ht : 0 < T) {x : ι → ℂ} (hx : ∀ i, ‖x i‖ ≤ T*H) (j : ι) :
    ‖(D.updateCol j x).det‖ ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι := by
  let b : ι → ℂ := fun i => x i / (T:ℂ)
  have he : x = (T:ℂ) • b := by
    funext i
    exact (mul_div_cancel₀ _ (by exact_mod_cast ht.ne' : (T:ℂ) ≠ 0)).symm
  rw [he,Matrix.det_updateCol_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ ht.le
  refine Elim.det_bound _ ?_ hH
  intro i l
  rw [Matrix.updateCol_apply]
  split
  · unfold b
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht,mul_comm]
    exact hx i
  · exact h _ _

theorem int_det_eq (D : Matrix ι ι ℤ) : (D.det:ℂ) = ((Int.castRingHom ℂ).mapMatrix D).det :=
  RingHom.map_det (Int.castRingHom ℂ) D

theorem int_det {D : Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H) (hH : 0 ≤ H) :
    |(D.det:ℝ)| ≤ ((Fintype.card ι:ℝ)*H)^Fintype.card ι := by
  rw [← Complex.norm_intCast,int_det_eq]
  refine Elim.det_bound _ (fun i j => ?_) hH
  simpa using h i j

theorem int_det_update {D : Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H)
    (hH : 0 ≤ H) (ht : 0 < T) {x : ι → ℤ} (hx : ∀ i, |(x i:ℝ)| ≤ T*H) (j : ι) :
    |((D.updateCol j x).det:ℝ)| ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι := by
  rw [← Complex.norm_intCast,int_det_eq]
  have he : (Int.castRingHom ℂ).mapMatrix (D.updateCol j x) =
      ((Int.castRingHom ℂ).mapMatrix D).updateCol j (fun i => (x i:ℂ)) := by
    ext i l
    by_cases hl : l = j <;> simp [Matrix.updateCol_apply,hl]
  rw [he]
  exact update_det_bound (fun i l => by simpa using h i l) hH ht
    (fun i => by simpa using hx i) j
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

theorem trace_cast (x : 𝓞 L₀) : (Algebra.trace ℤ (𝓞 L₀) x:ℚ) = Algebra.trace ℚ L₀ (x:L₀) :=
  (Algebra.trace_localization (Rₘ := ℚ) (Sₘ := L₀) ℤ ℤ⁰ x).symm

theorem trace_bound {x : 𝓞 L₀} (hx : ∀ σ, ‖emb σ x‖ ≤ H) :
    |(Algebra.trace ℤ (𝓞 L₀) x:ℝ)| ≤ Module.finrank ℚ L₀ * H := by
  have he : (Algebra.trace ℤ (𝓞 L₀) x:ℂ) = ∑ σ : L₀ →ₐ[ℚ] ℂ, σ (x:L₀) := by
    rw [← trace_eq_sum_embeddings,← trace_cast]
    simp
  rw [← Complex.norm_intCast,he]
  refine (norm_sum_le _ _).trans ?_
  simpa [AlgHom.card] using (sum_le_sum (s := univ) (f := fun σ : L₀ →ₐ[ℚ] ℂ => ‖σ (x:L₀)‖)
    (g := fun _ => H) (fun σ _ => hx σ.toRingHom))

theorem trace_mul {x y : 𝓞 L₀} (hx : x ∈ Lattice.box L₀ H) (hy : y ∈ Lattice.box L₀ T) :
    |(Algebra.trace ℤ (𝓞 L₀) (x*y):ℝ)| ≤ Module.finrank ℚ L₀ * (H*T) := by
  apply trace_bound
  intro σ
  rw [map_mul,norm_mul]
  exact mul_le_mul (mem_box.mp hx σ) (mem_box.mp hy σ) (norm_nonneg _)
    ((norm_nonneg _).trans (mem_box.mp hx σ))

namespace Frame
variable (B₀ : Frame F a)

def mat := Algebra.traceMatrix ℤ B₀.v

theorem mat_eq (i j : Idx F) : B₀.mat i j = Algebra.trace ℤ (𝓞 F.K) (B₀.v i * B₀.v j) := rfl

theorem mat_rat : (Int.castRingHom ℚ).mapMatrix B₀.mat = Algebra.traceMatrix ℚ B₀.basis := by
  ext i j
  change ((B₀.mat i j):ℚ) = _
  rw [B₀.mat_eq,trace_cast,Algebra.traceMatrix_apply,Algebra.traceForm_apply,← B₀.agrees,← B₀.agrees]
  rfl

theorem mat_ne : B₀.mat.det ≠ 0 := by
  have ht := Algebra.discr_not_zero_of_basis ℚ B₀.basis
  rw [Algebra.discr,← B₀.mat_rat,← RingHom.map_det] at ht
  exact fun h => ht (by rw [h,map_zero])

theorem divides : NumberField.discr F.K ∣ B₀.mat.det := by
  let b := (RingOfIntegers.basis F.K).reindex (Fintype.equivOfCardEq
    (show _ = Fintype.card (Idx F) by
      rw [Fintype.card_fin]
      exact (Module.finrank_eq_card_basis (NumberField.integralBasis F.K)).symm))
  have he := Algebra.discr_of_matrix_vecMul b (b.toMatrix B₀.v)
  rw [b.toMatrix_map_vecMul,NumberField.discr_eq_discr] at he
  change _ ∣ Algebra.discr ℤ B₀.v
  rw [he]
  exact dvd_mul_left _ _

end Frame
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

namespace Frame
variable (B₀ : Frame F a)

def dual (x : 𝓞 F.K) (i : Idx F) := Algebra.trace ℤ (𝓞 F.K) (B₀.v i * x)

def rep (x : 𝓞 F.K) (i : Idx F) : ℤ := (B₀.mat.updateCol i (B₀.dual x)).det

theorem dual_eq (x : 𝓞 F.K) (j : Idx F) :
    (B₀.dual x j:ℚ) = ∑ i, B₀.basis.repr (x:F.K) i • Algebra.traceMatrix ℚ B₀.basis j i := by
  simp only [dual,trace_cast,Algebra.traceMatrix_apply,← map_smul,← map_sum,Module.Basis.sum_repr]
  rw [Algebra.traceForm_apply,← B₀.agrees]
  rfl

theorem rep_eq (x : 𝓞 F.K) (i : Idx F) :
    (B₀.rep x i:ℚ) = B₀.basis.repr (x:F.K) i * B₀.mat.det := by
  have ht (A : Matrix (Idx F) (Idx F) ℤ) :
      (A.det:ℚ) = ((Int.castRingHom ℚ).mapMatrix A).det := RingHom.map_det (Int.castRingHom ℚ) A
  have he : (Int.castRingHom ℚ).mapMatrix (B₀.mat.updateCol i (B₀.dual x)) =
      (Algebra.traceMatrix ℚ B₀.basis).updateCol i
        (fun j => ∑ l, B₀.basis.repr (x:F.K) l • Algebra.traceMatrix ℚ B₀.basis j l) := by
    rw [← B₀.mat_rat]
    change (B₀.mat.updateCol i (B₀.dual x)).map (Int.castRingHom ℚ) = _
    rw [Matrix.map_updateCol,B₀.mat_rat]
    congr 1
    · exact B₀.mat_rat
    exact funext (B₀.dual_eq x)
  rw [rep,ht,ht,he,B₀.mat_rat,Matrix.det_updateCol_sum,smul_eq_mul]

theorem expansion (x : 𝓞 F.K) :
    (B₀.mat.det:ℂ) * inc F x = ∑ i, (B₀.rep x i:ℂ) * inc F (B₀.v i) := by
  have he : ((B₀.mat.det:ℚ) • (x:F.K)) =
      ∑ i, (B₀.rep x i:ℚ) • (B₀.v i:F.K) := by
    simp_rw [B₀.rep_eq,B₀.agrees,mul_comm _ (B₀.mat.det:ℚ),mul_smul,← Finset.smul_sum,
      Module.Basis.sum_repr]
  have hh := congrArg F.K.subtype he
  simp only [Algebra.smul_def,map_sum,map_mul,map_intCast] at hh
  simpa using! hh

end Frame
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

def frameCost (F : StableField) (a : ℝ) := 2*F.degree*(F.degree+a)

namespace Frame
variable (B₀ : Frame F a)

theorem mat_bound (i j : Idx F) :
    |(B₀.mat i j:ℝ)| ≤ F.degree * (exp a * exp a) :=
  trace_mul (B₀.size i) (B₀.size j)

theorem det_price (F : StableField) (a : ℝ) :
    ((Fintype.card (Idx F):ℝ)*(F.degree * (exp a * exp a))) ^ Fintype.card (Idx F)
      ≤ exp (frameCost F a) := by
  rw [Fintype.card_fin]
  have hc : Cap (F.degree:ℝ) F.degree := basic_cap (by positivity) le_rfl
  unfold frameCost
  cap_bound
  exact le_of_eq (by ring)

theorem det_bound : |(B₀.mat.det:ℝ)| ≤ exp (frameCost F a) :=
  (int_det B₀.mat_bound (by positivity)).trans (det_price F a)

include B₀ in
theorem discr_abs : |(NumberField.discr F.K:ℝ)| ≤ exp (frameCost F a) := by
  apply le_trans _ B₀.det_bound
  rw [← Int.cast_abs,← Int.cast_abs]
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr B₀.mat_ne) (by simpa [abs_dvd,dvd_abs] using B₀.divides)

include B₀ in
theorem discr_bound : log |(NumberField.discr F.K:ℝ)| ≤ frameCost F a := by
  have hn := NumberField.discr_ne_zero F.K
  simpa using log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) B₀.discr_abs

theorem rep_bound (ha : 0 ≤ a) (hH : 0 < H) {x : 𝓞 F.K}
    (hx : x ∈ Lattice.box F.K H) (j : Idx F) :
    |(B₀.rep x j:ℝ)| ≤ H * exp (frameCost F a) := by
  have hv (i) : |(B₀.dual x i:ℝ)| ≤ H * (F.degree * (exp a * exp a)) := by
    apply (trace_mul (B₀.size i) hx).trans
    change F.degree * (exp a * H) ≤ _
    rw [mul_comm (exp a) H,← mul_assoc,mul_comm (F.degree:ℝ) H,mul_assoc]
    gcongr
    exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr ha)
  exact (int_det_update B₀.mat_bound (by positivity) hH hv j).trans
    (mul_le_mul_of_nonneg_left (det_price F a) hH.le)
end Frame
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

theorem degree_le (h : G.K ≤ F.K) : G.degree ≤ F.degree := by
  let f : G.K →ₗ[ℚ] F.K := (Subfield.inclusion h).toRatAlgHom.toLinearMap
  have hi : Function.Injective f := (Subfield.inclusion h).injective
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem generate (hh : ∀ u ∈ U, u ∈ F.K) (h : ∀ u ∈ U, ‖u‖ = 1) :
    ∃ G : StableField, G.K ≤ F.K ∧ G.degree ≤ F.degree ∧ Generates G U := by
  let E := Subfield.closure (U : Set ℂ)
  have hs : E ≤ F.K := Subfield.closure_le.mpr fun _ hu => hh _ hu
  let f : E →ₗ[ℚ] F.K := (Subfield.inclusion hs).toRatAlgHom.toLinearMap
  have hi : Function.Injective f := (Subfield.inclusion hs).injective
  let : FiniteDimensional ℚ E := FiniteDimensional.of_injective f hi
  let : NumberField E := {}
  let G : StableField := ⟨E,stable_of_unit h⟩
  exact ⟨G,hs,degree_le (G:=G) hs,fun _ hu => Subfield.subset_closure hu,
    fun _ ht => Subfield.closure_le.mpr fun _ hu => ht _ hu⟩

theorem cap_down (h : G.K ≤ F.K) (hx : x ∈ G.K) (hc : Capped F x H) : Capped G x H := by
  let : Algebra G.K F.K := (Subfield.inclusion h).toAlgebra
  let : Algebra.IsAlgebraic G.K F.K := Algebra.IsAlgebraic.tower_top (K := ℚ) G.K
  refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
  obtain ⟨τ,hτ⟩ := extend_to_complex (L := F.K) σ
  rw [← hτ]
  exact hc.bound (h hx) τ

theorem limited_down (h : G.K ≤ F.K) (hx : x ∈ G.K) (hc : Limited F x a) : Limited G x a := by
  obtain ⟨m,hm,hb,hi,ht⟩ := hc
  exact ⟨m,hm,hb,hi,cap_down h (G.K.mul_mem (by simp) hx) ht⟩

theorem cap_up (h : G.K ≤ F.K) (hc : Capped G x H) : Capped F x H := by
  obtain ⟨z,rfl,hz⟩ := hc
  exact ⟨Subfield.inclusion h z,rfl,fun σ => hz (σ.comp (Subfield.inclusion h))⟩

theorem whole_limited (h : Whole F x (exp a)) (ha : 0 ≤ a) : Limited F x a :=
  ⟨1,one_pos,by simpa using one_le_exp_iff.mpr ha,by simpa⟩

theorem prepared_discr (p : Prepared P F Y) :
    log |(NumberField.discr F.K:ℝ)| ≤ frameCost F (F.degree*exp Y) := by
  have hh : ∀ x ∈ insert 1 P, Limited F x (exp Y) := by
    intro x hx
    obtain rfl|hx := mem_insert.mp hx
    · exact Limited.one.mono (exp_pos _).le
    exact whole_limited (p.whole _ hx) (exp_pos _).le
  have hg : Generates F (insert 1 P) := by
    refine ⟨fun _ hx => (hh _ hx).mem,fun E he => p.minimal E ⟨1,0,one_ne_zero,fun x hx => ?_⟩⟩
    simpa using he x (mem_insert_of_mem hx)
  obtain ⟨B,_,_⟩ := hg.frame (mem_insert_self ..) hh
  exact B.discr_bound
end Erdos89.Rotation

end

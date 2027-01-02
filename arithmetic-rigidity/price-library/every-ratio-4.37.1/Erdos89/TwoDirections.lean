module

public import Erdos89.ClassOverlap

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

/-- A functional on the space of formal displacement classes that detects a long generator. -/
structure Detector (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a Z : ℝ) where
  f : (ι → F.K) →ₗ[F.K] F.K
  kill : space F β M a ≤ LinearMap.ker f
  sees : ∃ i, i ∉ short M Z ∧ f (single F i) ≠ 0

theorem single_not (F : StableField) {o : ι} (hn : β o ≠ 0) :
    single F o ∉ space F β M a := by
  intro h
  apply hn
  have he := LinearMap.mem_ker.mp (space_le _ _ _ _ h)
  simpa [lin,single,Pi.single_apply,apply_ite,ite_mul] using he

theorem separate {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (w : ι → F.K) :
    ∃ D : Detector F β M a Z, D.f w = 0 := by
  let S := space F β M a
  let T := S ⊔ Submodule.span F.K {w}
  have hex : ∃ i, i ∉ short M Z ∧ single F i ∉ T := by
    by_contra! hh
    apply hr
    obtain ⟨s,hs,y,hy,he⟩ := Submodule.mem_sup.mp (hh o ho)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at he
      exact single_not F hn (he ▸ hs : single F o ∈ S)
    let W := S ⊔ Submodule.span F.K {single F o}
    have hs' : s ∈ W := (show S ≤ W from le_sup_left) hs
    have hw : w ∈ W := by
      rw [← W.smul_mem_iff hc, eq_sub_of_add_eq' he]
      exact W.sub_mem ((show Submodule.span F.K {single F o} ≤ W from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton _))) hs'
    have ht : T ≤ W := sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    exact fun i hi => ht (hh i hi)
  obtain ⟨i,hi,hi'⟩ := hex
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hi'
  exact ⟨⟨f,le_trans le_sup_left hk, i, hi, hf⟩,
    LinearMap.mem_ker.mp ((le_trans le_sup_right hk) (Submodule.subset_span (Set.mem_singleton w)))⟩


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

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

def gens := (fun i => D₁.f (single F i)) '' {i | i ∉ short M Z}
def grid := Submodule.span (𝓞 F.K) D₁.gens

theorem basic {i : ι} (h : i ∉ short M Z) : D₁.f (single F i) ∈ D₁.grid :=
  Submodule.subset_span ⟨i,h,rfl⟩

theorem fg : D₁.grid.FG :=
  Submodule.fg_span ((Set.toFinite _).image _)

theorem nz : D₁.grid ≠ ⊥ := by
  intro he
  obtain ⟨i,hi,h⟩ := D₁.sees
  exact h (by simpa [he] using D₁.basic hi)

theorem integral (h : ∀ i ∉ short M Z, c * D₁.f (single F i) ∈ D₁.grid) :
    ∃ r : 𝓞 F.K, (r:F.K) = c := by
  apply (IsIntegrallyClosed.isIntegral_iff (R := 𝓞 F.K)).mp
  apply isIntegral_of_smul_mem_submodule D₁.grid D₁.nz D₁.fg c
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact h i hi
  | zero => rw [smul_zero]; exact D₁.grid.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact D₁.grid.add_mem hx hy
  | smul r x _ hx =>
    rw [smul_comm]
    exact D₁.grid.smul_mem r hx

theorem f_long {x : ι → 𝓞 F.K} (hx : Long M Z x) : D₁.f (cast F x) ∈ D₁.grid := by
  rw [← (Pi.basisFun F.K ι).sum_repr (cast F x), map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Pi.basisFun_repr,Pi.basisFun_apply,map_smul]
  by_cases hi : i ∈ short M Z
  · rw [(mask_zero _).mp ((long_cast F _).mpr hx) i hi,zero_smul]
    exact D₁.grid.zero_mem
  exact D₁.grid.smul_mem (x i) (D₁.basic hi)

theorem f_int {x : ι → ℤ} (hx : Long M Z x) : D₁.f (ints F x) ∈ D₁.grid := by
  rw [← cast_integer]
  apply D₁.f_long
  apply (mask_zero _).mpr
  intro i hi
  simp [integer,(mask_zero _).mp hx i hi]


end Detector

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

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

abbrev Input (M : ι → ℕ) (Z : ℝ) := LinearMap.ker (mask ℤ (short M Z))

def action (c : F.K) : Input M Z →+ (F.K ⧸ D₁.grid) where
  toFun x := D₁.grid.mkQ (c * D₁.f (ints F x.val))
  map_zero' := by
    change D₁.grid.mkQ (c * D₁.f (ints F (0:ι → ℤ))) = 0
    simp [show ints F (0:ι → ℤ) = 0 by ext i; simp [ints]]
  map_add' x y := by
    change D₁.grid.mkQ (c * D₁.f (ints F (x.val+y.val))) = _
    rw [ints_add, map_add, mul_add, map_add]

theorem zero_iff {x : Input M Z} :
    D₁.action c x = 0 ↔ c * D₁.f (ints F x.val) ∈ D₁.grid :=
  Submodule.Quotient.mk_eq_zero _

theorem period_iff :
    (∀ x : Input M Z, n • D₁.action c x = 0) ↔
      ∃ r : 𝓞 F.K, (r:F.K) = n*c := by
  have he : ∀ x : Input M Z, n • D₁.action c x =
      D₁.grid.mkQ (n*c*D₁.f (ints F x.val)) := by
    intro x
    change n • D₁.grid.mkQ (c * D₁.f (ints F x.val)) = _
    rw [← map_nsmul,nsmul_eq_mul,mul_assoc]
  simp only [he, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    apply D₁.integral
    intro i hi
    have hz : Long M Z (Pi.single i (1:ℤ)) := by
      apply (mask_zero _).mpr
      intro j hj
      simp [show j ≠ i by rintro rfl; contradiction]
    have hh := h ⟨Pi.single i 1,hz⟩
    have hi' : ints F (Pi.single i 1) = single F i := by
      ext j
      simp [ints, single, Pi.single_apply, apply_ite]
    simpa only [hi'] using hh
  · rintro ⟨r,hr⟩ x
    rw [← hr]
    exact D₁.grid.smul_mem r (D₁.f_int x.property)


end Detector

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

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

theorem cyclic_run {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂)
    (hm : 0 < m) (h : ∀ x, m • f x = 0)
    (hh : ∀ n : ℕ, 0 < n → (∀ x, n • f x = 0) → l ≤ n) :
    ∃ x, Function.Injective (fun i : Fin l => i.val • f x) := by
  have he : AddMonoid.ExponentExists f.range := by
    refine ⟨m,hm,?_⟩
    rintro ⟨y,x,rfl⟩
    exact Subtype.ext (h x)
  obtain ⟨y,hy⟩ := AddMonoid.exists_addOrderOf_eq_exponent he
  obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
  have hn := he.addOrderOf_pos (f.rangeRestrict x)
  have hk := hh _ hn (by
    intro z
    rw [hy]
    have hz := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
      (dvd_refl (AddMonoid.exponent f.range)) (f.rangeRestrict z)
    exact congrArg (fun a : f.range => a.val) hz)
  refine ⟨x,?_⟩
  intro i j hij
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x := f.rangeRestrict x)
    (lt_of_lt_of_le i.isLt hk) (lt_of_lt_of_le j.isLt hk) (Subtype.ext hij))

def ClearsScalar (c : F.K) (m : ℕ) := ∃ r : 𝓞 F.K, (r:F.K) = m*c

theorem sequence (hm : 0 < m) (hc : ClearsScalar c m)
    (hh : ∀ n, 0 < n → ClearsScalar c n → l ≤ n) :
    ∃ x, Function.Injective (fun i : Fin l => i.val • D₁.action c x) :=
  cyclic_run (D₁.action c) hm (D₁.period_iff.mpr hc)
    fun n hn h => hh n hn (D₁.period_iff.mp h)

theorem double_sequence {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (hm : 0 < m) (hc : ClearsScalar c m)
    (hh : ∀ n, 0 < n → ClearsScalar c n → l ≤ n) :
    ∃ v : Fin l × Fin l → Input M Z, ∀ i j,
      (∀ D : Detector F β M a Z, D.action c (v i) = D.action c (v j)) → i = j := by
  obtain ⟨D,_⟩ := separate ho hn hr 0
  obtain ⟨x,hx⟩ := D.sequence hm hc hh
  obtain ⟨E,he⟩ := separate ho hn hr (ints F x.val)
  obtain ⟨y,hy⟩ := E.sequence hm hc hh
  have hz : E.action c x = 0 := E.zero_iff.mpr (by rw [he,mul_zero]; exact E.grid.zero_mem)
  refine ⟨fun i => i.1.val • x + i.2.val • y,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h1 := h E
  simp only [map_add,map_nsmul,hz,smul_zero,zero_add] at h1
  have hj := hy h1
  subst l
  have h2 := h D
  simp only [map_add,map_nsmul,add_left_inj] at h2
  exact Prod.ext (hx h2) rfl


end Detector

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

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

theorem residue (x : Input M Z) (hm : 0 < m)
    (hw : ∀ i ∉ short M Z, m ≤ M i) :
    ∃ y : Input M Z, y.val ∈ rect M 1 ∧ ∃ z : Input M Z, x = y + m • z := by
  let r : ι → ℤ := fun i => x.val i % m
  let d : ι → ℤ := fun i => x.val i / m
  have hr : r ∈ Input M Z := by
    apply (mask_zero _).mpr
    intro i hi
    simp [r,(mask_zero _).mp x.property i hi]
  have hd : d ∈ Input M Z := by
    apply (mask_zero _).mpr
    intro i hi
    simp [d,(mask_zero _).mp x.property i hi]
  refine ⟨⟨r,hr⟩,?_,⟨d,hd⟩,?_⟩
  · apply rect_mem.mpr
    intro i
    change |(r i:ℝ)| ≤ _
    rw [Nat.cast_one, one_mul]
    by_cases hi : i ∈ short M Z
    · simp [(mask_zero _).mp hr i hi]
    rw [← Int.cast_abs]
    exact_mod_cast (show |r i| ≤ (M i:ℤ) by
      rw [abs_of_nonneg (Int.emod_nonneg _ (by omega : (m:ℤ) ≠ 0))]
      exact (Int.emod_lt_of_pos _ (by omega : (0:ℤ) < m)).le.trans (by exact_mod_cast hw i hi))
  · apply Subtype.ext
    change x.val = r + m • d
    ext i
    simp only [Pi.add_apply, nsmul_eq_mul, r, d]
    exact (Int.emod_add_mul_ediv _ _).symm

theorem shifts {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (hm : 0 < m) (hc : ClearsScalar c m)
    (hw : ∀ i ∉ short M Z, m ≤ M i) (hh : ∀ n, 0 < n → ClearsScalar c n → l ≤ n) :
    ∃ v : Fin l × Fin l → Input M Z, (∀ i, (v i).val ∈ rect M 1) ∧
      ∀ i j, (∀ D : Detector F β M a Z, D.action c (v i) = D.action c (v j)) → i = j := by
  obtain ⟨w,hw'⟩ := double_sequence ho hn hr hm hc hh
  choose v hv z hz using fun i => residue (w i) hm hw
  have he (D : Detector F β M a Z) (i) : D.action c (w i) = D.action c (v i) := by
    rw [hz i,map_add,map_nsmul,D.period_iff.mpr hc,add_zero]
  exact ⟨v,hv,fun i j h => hw' i j (fun D => by rw [he,he,h D])⟩


end Detector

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

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

theorem lift_relation (p₀ : Model F β M a Z)
    {x : Input M Z} {y : ι → 𝓞 F.K}
    (h : cast F y - pick F u • ints F x.val ∈ space F β M a) :
    D₁.action (p₀.factor * pick F u) x = 0 := by
  have hp : p₀.project (ints F x.val) = 0 := by
    apply p₀.project_long
    apply (mask_zero _).mpr
    intro i hi
    simp [ints,(mask_zero _).mp x.property i hi]
  have hy := LinearMap.mem_ker.mp (p₀.vanish h)
  rw [map_sub,map_smul,hp,smul_zero,sub_zero] at hy
  have hf := D₁.f_long (p₀.to_long hy)
  have he := LinearMap.mem_ker.mp (D₁.kill h)
  rw [map_sub,map_smul,sub_eq_zero] at he
  have hl := LinearMap.mem_ker.mp (D₁.kill (p₀.same (cast F y)))
  rw [map_sub,map_smul,he,sub_eq_zero,smul_eq_mul,smul_eq_mul,← mul_assoc] at hl
  rw [D₁.zero_iff, hl]
  rwa [Pivot.lift_cast] at hf

theorem blocked (p₀ : Model F β M a Z) (hu : Limited F u H) (ha : H+9 ≤ a)
    {x : Input M Z} {y : ι → ℤ} (hx : x.val ∈ rect M 8) (hy : y ∈ rect M 8)
    (he : form β y = u * form β x.val) :
    D₁.action (p₀.factor * pick F u) x = 0 := by
  have ht : ((8:ℕ):ℝ) ≤ exp 8 := by norm_num; linarith [add_one_le_exp 8]
  have hh := lift_equation (β := β) hu (integer_size (rect_mem.mp hx) ht)
    (integer_size (rect_mem.mp hy) ht) (show H+8+1 ≤ a by linarith)
    (by rw [integer_value,integer_value,he])
  rw [cast_integer F x.val] at hh
  exact D₁.lift_relation p₀ hh

theorem same (p₀ : Model F β M a Z) (hu : Limited F u H) (ha : H+9 ≤ a)
    {x y : Input M Z} (hx : x₁ ∈ rect M 4) (hy : y₁ ∈ rect M 4)
    (hx' : Rep β M t (u*(z+form β x₁))) (hy' : Rep β M t (u*(z+form β y₁)))
    (he : x₁ + x.val = y₁ + y.val) :
    D₁.action (p₀.factor * pick F u) x = D₁.action (p₀.factor * pick F u) y := by
  obtain ⟨v,hv,hv'⟩ := hx'
  obtain ⟨w,hw,hw'⟩ := hy'
  have hxy : (x-y).val = y₁-x₁ := by
    change x.val-y.val = y₁-x₁
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using he
  rw [← sub_eq_zero, ← map_sub]
  refine D₁.blocked (y := w-v) p₀ hu ha ?_ ?_ ?_
  · rw [hxy]
    simpa only [Nat.reduceAdd] using rect_sub hy hx
  · simpa only [Nat.reduceAdd] using rect_sub (rect_four.mpr hw) (rect_four.mpr hv)
  · rw [hxy, form_sub, form_sub]
    linear_combination hv' - hw'


end Detector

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

theorem clears_factor (hc : Clears F m u) :
    Detector.ClearsScalar (p₀.factor * pick F u) m := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨c*p₀.A.det,?_⟩
  change (c:F.K) * p₀.factor = _
  rw [hc]; ring

/-- Two independent long directions enforce a squared denominator saving.
An exponent in each of two additive quotients supplies disjoint translates. -/
theorem packing {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (hu : Limited F u H) (ha : H+9 ≤ a)
    (hm : 0 < m) (hc : Clears F m u) (hw : ∀ i ∉ short M Z, m ≤ M i)
    (hh : ∀ n, 0 < n → Detector.ClearsScalar (p₀.factor * pick F u) n → l ≤ n)
    (hv : ∀ v ∈ V, Rep β M z v ∧ Rep β M t (u*v)) :
    V.card * l^2 ≤ (rect M 5).card := by
  obtain ⟨w,hw',hi⟩ := Detector.shifts ho hn hr hm (p₀.clears_factor hc) hw hh
  choose! f hf he using fun v h => (hv v h).1
  have hsize : ∀ v ∈ V, f v ∈ rect M 4 := fun v h => rect_four.mpr (hf v h)
  have ht : ∀ v ∈ V, Rep β M t (u*(z + form β (f v))) :=
    fun v h => by rw [← he v h]; exact (hv v h).2
  have eq : V.card * l^2 = (V ×ˢ (univ : Finset (Fin l × Fin l))).card := by
    simp [sq]
  rw [eq]
  refine card_le_card_of_injOn (fun x => f x.1+(w x.2).val) ?_ ?_
  · intro x hx
    obtain ⟨hx,_⟩ := mem_product.mp hx
    simpa only [Nat.reduceAdd,Finset.mem_coe] using rect_add (hsize x.1 hx) (hw' x.2)
  intro x hx y hy heq
  obtain ⟨hx,_⟩ := mem_product.mp hx
  obtain ⟨hy,_⟩ := mem_product.mp hy
  have hj := hi x.2 y.2 fun D =>
    D.same p₀ hu ha (hsize _ hx) (hsize _ hy) (ht _ hx) (ht _ hy) heq
  change f x.1+(w x.2).val = f y.1+(w y.2).val at heq
  rw [hj] at heq
  have he' := add_right_cancel heq
  exact Prod.ext ((he x.1 hx).trans (by rw [he']; exact (he y.1 hy).symm)) hj


end Pivot

end Project
end Erdos89.Rotation

end

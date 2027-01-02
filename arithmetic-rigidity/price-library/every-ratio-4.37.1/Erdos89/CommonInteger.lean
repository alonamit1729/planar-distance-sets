module

public import Erdos89.RayBox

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

def integer (F : StableField) (x : ι → ℤ) : ι → 𝓞 F.K := fun i => x i
def ints (F : StableField) (x : ι → ℤ) : ι → F.K := fun i => x i

theorem cast_integer (F : StableField) (x : ι → ℤ) : cast F (integer F x) = ints F x := by
  ext i
  simp [cast, integer, ints]

theorem integer_value (F : StableField) (β : ι → ℂ) (x : ι → ℤ) :
    value F β (integer F x) = form β x := by
  simp [value_eq, form, integer]

theorem integer_size {x : ι → ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i) (ht : H ≤ exp a) :
    integer F x ∈ sized F M a := by
  apply mem_sized.mpr
  intro i σ
  simpa [integer] using (h i).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))

theorem cast_add (F : StableField) (x y : ι → 𝓞 F.K) : cast F (x+y) = cast F x + cast F y := by
  ext i; simp [cast]

theorem cast_sub (F : StableField) (x y : ι → 𝓞 F.K) : cast F (x-y) = cast F x - cast F y := by
  ext i; simp [cast]

theorem cast_mul (F : StableField) (c : 𝓞 F.K) (x : ι → 𝓞 F.K) :
    cast F (c • x) = (c:F.K) • cast F x := by
  ext i; simp [cast]

theorem cast_nat (F : StableField) (m : ℕ) (x : ι → 𝓞 F.K) :
    cast F ((m:𝓞 F.K) • x) = (m:F.K) • cast F x := by
  rw [cast_mul]; simp

theorem size_mono {x : ι → 𝓞 F.K} (h : x ∈ sized F M a) (he : a ≤ b) : x ∈ sized F M b :=
  mem_sized.mpr fun i σ => (mem_sized.mp h i σ).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (Nat.cast_nonneg _))

theorem size_mul {x : ι → 𝓞 F.K} {c : 𝓞 F.K}
    (hc : c ∈ Lattice.box F.K (exp a)) (h : x ∈ sized F M b) :
    c • x ∈ sized F M (a+b) := by
  apply mem_sized.mpr
  intro i σ
  rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, exp_add, mul_assoc]
  exact mul_le_mul (mem_box.mp hc σ) (mem_sized.mp h i σ) (norm_nonneg _) (exp_pos _).le

theorem size_nat {x : ι → 𝓞 F.K}
    (hm : (m:ℝ) ≤ exp a) (h : x ∈ sized F M b) :
    (m:𝓞 F.K) • x ∈ sized F M (a+b) :=
  size_mul (mem_box.mpr fun σ => by simpa using hm) h

theorem two_exp (a : ℝ) : exp a + exp a ≤ exp (a+1) := by
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

theorem size_add {x y : ι → 𝓞 F.K} (hx : x ∈ sized F M a) (hy : y ∈ sized F M a) :
    x+y ∈ sized F M (a+1) := by
  apply mem_sized.mpr
  intro i σ
  rw [Pi.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (mem_sized.mp hx i σ) (mem_sized.mp hy i σ)).trans ?_)
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (two_exp _) (Nat.cast_nonneg _)

theorem size_sub {x y : ι → 𝓞 F.K} (hx : x ∈ sized F M a) (hy : y ∈ sized F M a) :
    x-y ∈ sized F M (a+1) := by
  apply mem_sized.mpr
  intro i σ
  rw [Pi.sub_apply, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (mem_sized.mp hx i σ) (mem_sized.mp hy i σ)).trans ?_)
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (two_exp _) (Nat.cast_nonneg _)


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

def Express (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) (s : ℂ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧ ∃ x ∈ sized F M a, value F β x = m*s

theorem limited_sub (hu : Limited F u a) (hv : Limited F v b) :
    Limited F (u-v) (a+b+1) := by
  obtain ⟨m,hm,hM,hu⟩ := hu
  obtain ⟨n,hn,hN,hv⟩ := hv
  have he : (m*n:ℝ) ≤ exp (a+b) := by rw [exp_add]; gcongr
  refine ⟨m*n,mul_pos hm hn,?_,?_⟩
  · rw [Nat.cast_mul]
    exact he.trans (exp_le_exp.mpr (by linarith))
  · rw [Nat.cast_mul, show (m:ℂ)*n*(u-v) = n*(m*u)-m*(n*v) by ring]
    refine ((whole_scale hu n).sub (whole_scale hv m)).mono (le_trans ?_ (two_exp _))
    rw [exp_add, mul_comm (n:ℝ)]
    gcongr

theorem limited_data (h : Limited F u a) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧
      ∃ c ∈ Lattice.box F.K (exp a), inc F c = m*u := by
  obtain ⟨m,hm,hM,hu⟩ := h
  exact ⟨m,hm,hM,(whole_box ..).mp hu⟩

theorem Express.mono (h : Express F β M a v) (he : a ≤ b) : Express F β M b v := by
  obtain ⟨m,hm,hM,x,hx,h⟩ := h
  exact ⟨m,hm,hM.trans (exp_le_exp.mpr he),_,size_mono hx he,h⟩

theorem Express.mul (hu : Limited F u a) (h : Express F β M b v) :
    Express F β M (a+b) (u*v) := by
  obtain ⟨m,hm,hM,c,hc,he⟩ := limited_data hu
  obtain ⟨n,hn,hN,x,hx,h⟩ := h
  refine ⟨m*n,mul_pos hm hn,by rw [Nat.cast_mul, exp_add]; gcongr,_,size_mul hc hx,?_⟩
  rw [value_mul, he, h, Nat.cast_mul]; ring

theorem Express.sub (h : Express F β M a u) (h' : Express F β M b v) :
    Express F β M (a+b+1) (u-v) := by
  obtain ⟨m,hm,hM,x,hx,h⟩ := h
  obtain ⟨n,hn,hN,y,hy,h'⟩ := h'
  have he : (m*n:ℝ) ≤ exp (a+b) := by rw [exp_add]; gcongr
  have hx' := size_nat hN hx
  rw [add_comm] at hx'
  refine ⟨m*n,mul_pos hm hn,?_,_,size_sub hx' (size_nat hM hy),?_⟩
  · rw [Nat.cast_mul]
    exact he.trans (exp_le_exp.mpr (by linarith))
  rw [value_sub, value_mul, value_mul, h, h', map_natCast, map_natCast, Nat.cast_mul]
  ring

theorem express_form {x : ι → ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i)
    (ht : H ≤ exp a) (ha : 0 ≤ a) : Express F β M a (form β x) := by
  refine ⟨1,one_pos,by simpa using one_le_exp ha,_,integer_size h ht,?_⟩
  rw [integer_value, Nat.cast_one, one_mul]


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

def Rep (β : ι → ℂ) (M : ι → ℕ) (s v : ℂ) :=
  ∃ x : ι → ℤ, (∀ i, |(x i:ℝ)| ≤ 4*M i) ∧ v = s + form β x

def Witness (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (H : ℝ) (s t u : ℂ) :=
  Limited F u H ∧ ∃ v, Rep β M s v ∧ Rep β M t (u*v)

def Twin (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (H : ℝ) (s t : ℂ) :=
  ∃ u w, u ≠ w ∧ Witness F β M H s t u ∧ Witness F β M H s t w

theorem Witness.offset (h : Witness F β M H z t u) :
    Express F β M (H+9) (u*z-t) := by
  obtain ⟨hu,v,⟨x,hx,hv⟩,y,hy,he⟩ := h
  have h4 : (4:ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
  have ex : Express F β M 4 (form β x) := express_form hx h4 (by norm_num)
  have ey : Express F β M 4 (form β y) := express_form hy h4 (by norm_num)
  have hn := ey.sub (ex.mul hu)
  rw [show u*z-t = form β y-u*form β x by rw [hv, mul_add] at he; linear_combination he]
  exact hn.mono (by linarith)

def initialCost (F : StableField) (H : ℝ) :=
  (F.degree+1)*(H+H+1) + (H+9+(H+9)+1)

def shiftCost (F : StableField) (H : ℝ) :=
  H + initialCost F H + (H+9) + 1

theorem Twin.solve (h : Twin F β M H z t) :
    Express F β M (shiftCost F H) z ∧ Express F β M (shiftCost F H) t := by
  obtain ⟨u,w,hn,hu,hw⟩ := h
  have he : Express F β M (initialCost F H) z := by
    have he := (hu.offset.sub hw.offset).mul
      (limited_inverse (limited_sub hu.1 hw.1) (sub_ne_zero.mpr hn))
    rw [show u*z-t-(w*z-t) = (u-w)*z by ring, inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)] at he
    exact he
  have hp := limited_lower hu.1
  refine ⟨he.mono (by unfold shiftCost; linarith),?_⟩
  have ht := (he.mul hu.1).sub hu.offset
  rwa [sub_sub_cancel] at ht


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

/-- The coefficient vector is fixed for a given offset, across all motion equations. -/
structure Shift (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (h : ℝ) (z : ℂ) where
  m : ℕ
  pos : 0 < m
  small : (m:ℝ) ≤ exp h
  vec : ι → 𝓞 F.K
  size : vec ∈ sized F M h
  eqn : value F β vec = m*z

def Express.shift (h₀ : Express F β M h z) : Shift F β M h z := Classical.choice (by
  obtain ⟨m,hm,hM,x,hx,he⟩ := h₀
  exact ⟨⟨m,hm,hM,x,hx,he⟩⟩)

namespace Shift

variable (q : Shift F β M h z) {x₀ : ι → ℤ}

def plus (x : ι → ℤ) := q.vec + (q.m:𝓞 F.K) • integer F x

theorem value_plus (x : ι → ℤ) : value F β (q.plus x) = q.m*(z + form β x) := by
  rw [plus, value_add, value_mul, q.eqn, map_natCast, integer_value, mul_add]

theorem size_plus (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4 * M i) : q.plus x₀ ∈ sized F M (h+5) := by
  have hx' : integer F x₀ ∈ sized F M 4 :=
    integer_size hx (by linarith [add_one_le_exp 4])
  rw [show h+5=h+4+1 by ring]
  exact size_add (size_mono q.size (by linarith)) (size_nat q.small hx')

theorem cast_plus (x : ι → ℤ) :
    cast F (q.plus x) = cast F q.vec + (q.m:F.K) • ints F x := by
  rw [plus, cast_add, cast_nat, cast_integer]

theorem nz : (q.m:F.K) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'

def center (p₀ : Model F β M a Z) :=
  (q.m:F.K)⁻¹ • p₀.project (cast F q.vec)

theorem project_plus (p₀ : Model F β M a Z) (x : ι → ℤ) :
    p₀.project (cast F (q.plus x)) =
      (q.m:F.K) • (q.center p₀ + p₀.project (ints F x)) := by
  rw [cast_plus, map_add, map_smul, smul_add, center, smul_inv_smul₀ q.nz]

theorem good (p₀ : Model F β M a Z) (ha : h+5 ≤ a)
    (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4 * M i)
    (he : q.center p₀ + p₀.project (ints F x₀) = 0) : p₀.Good (z + form β x₀) := by
  refine ⟨q.m,q.pos,q.small.trans (exp_le_exp.mpr (by linarith)),_,
    size_mono (q.size_plus hx) ha,q.value_plus _,?_⟩
  rw [q.project_plus, he, smul_zero]

end Shift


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

theorem lift_equation {x y : ι → 𝓞 F.K}
    (hu : Limited F u H) (hx : x ∈ sized F M b) (hy : y ∈ sized F M b)
    (ha : H+b+1 ≤ a) (he : value F β y = u*value F β x) :
    cast F y - pick F u • cast F x ∈ space F β M a := by
  obtain ⟨m,hm,hM,c,hc,ec⟩ := limited_data hu
  have hh : (m:𝓞 F.K) • y - c • x ∈ rels F β M a := by
    refine ⟨size_mono (size_sub (size_nat hM hy) (size_mul hc hx)) ha,?_⟩
    rw [value_sub, value_mul, value_mul, map_natCast, ec, he, mul_assoc, sub_self]
  have hn := rels_mem hh
  have hc' : (c:F.K) = (m:F.K) * pick F u := by
    apply Subtype.ext
    rw [Subfield.coe_mul, pick_spec hu.mem]
    simpa using (show ((c:F.K):ℂ) = m*u from ec)
  rw [cast_sub, cast_nat, cast_mul, hc', mul_smul, ← smul_sub] at hn
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hm.ne' : (m:F.K) ≠ 0)).mp hn

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ y₀ : ι → 𝓞 F.K}

theorem equal_project (hx : x₀ ∈ sized F M b) (hy : y₀ ∈ sized F M b)
    (ha : b+1 ≤ a) (he : value F β y₀ = value F β x₀) :
    p₀.project (cast F y₀) = p₀.project (cast F x₀) := by
  have hh : y₀ - x₀ ∈ rels F β M a :=
    ⟨size_mono (size_sub hy hx) ha, by rw [value_sub, he, sub_self]⟩
  have hn := LinearMap.mem_ker.mp (p₀.vanish (rels_mem hh))
  rwa [cast_sub, map_sub, sub_eq_zero] at hn

theorem project_eqn (hu : Limited F u H) (hx : x₀ ∈ sized F M b) (hy : y₀ ∈ sized F M b)
    (ha : H+b+1 ≤ a) (he : value F β y₀ = u*value F β x₀) :
    p₀.project (cast F y₀) = pick F u • p₀.project (cast F x₀) := by
  have hn := LinearMap.mem_ker.mp (p₀.vanish (lift_equation hu hx hy ha he))
  rwa [map_sub, map_smul, sub_eq_zero] at hn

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

namespace Shift

variable (q : Shift F β M h z) (q' : Shift F β M h t)
    (p₀ : Model F β M a Z) {x₀ y₀ : ι → ℤ}

def point (x : ι → ℤ) := q.center p₀ + p₀.project (ints F x)

def both (x : ι → ℤ) := (q'.m:𝓞 F.K) • q.plus x

theorem both_size (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) :
    q.both q' x₀ ∈ sized F M (h+(h+5)) := size_nat q'.small (q.size_plus hx)

theorem both_project (x : ι → ℤ) :
    p₀.project (cast F (q.both q' x)) = (q'.m*q.m:F.K) • q.point p₀ x := by
  rw [both, cast_nat, map_smul, q.project_plus, mul_smul]
  rfl

theorem both_value (x : ι → ℤ) :
    value F β (q.both q' x) = (q'.m*q.m:ℂ)*(z+form β x) := by
  rw [both, value_mul, map_natCast, q.value_plus, mul_assoc]

theorem equivariant (hu : Limited F u H) (ha : H+(h+(h+5))+1 ≤ a)
    (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) (hy : ∀ i, |(y₀ i:ℝ)| ≤ 4*M i)
    (he : u*(z+form β x₀) = t+form β y₀) :
    q'.point p₀ y₀ = pick F u • q.point p₀ x₀ := by
  have hv : value F β (q'.both q y₀) = u * value F β (q.both q' x₀) := by
    rw [both_value, both_value, ← he]; ring
  have hp := p₀.project_eqn hu (q.both_size q' hx) (q'.both_size q hy) ha hv
  rw [both_project, both_project, mul_comm (q.m:F.K), smul_comm (pick F u)] at hp
  exact (smul_right_inj (mul_ne_zero q'.nz q.nz)).mp hp

end Shift

def projPrice (F : StableField) (r : ℕ) (a Z : ℝ) :=
  F.degree * (reducedPrice r a Z + Z)

def Clears (F : StableField) (n : ℕ) (u : ℂ) :=
  ∃ x : 𝓞 F.K, (x:F.K) = n*pick F u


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

def coord (x : ι → 𝓞 F.K) := mask (𝓞 F.K) (short M Z) (p₀.liftInt x)

theorem coord_eq (x : ι → 𝓞 F.K) (i : ι) :
    (p₀.coord x i:F.K) = p₀.project (cast F x) i := by
  change cast F (p₀.coord x) i = _
  rw [coord, clip_cast, lift_cast]
  rfl

theorem coord_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hx : x₀ ∈ sized F M a) (i : ι) :
    p₀.coord x₀ i ∈ Lattice.box F.K (exp (reducedPrice (Fintype.card ι) a Z+Z)) :=
  mem_box.mpr fun σ => short_bound (p₀.lift_bound ha hZ hx) σ i

theorem clear_projection (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hx : x₀ ∈ sized F M a)
    {v₀ : ι → F.K} (hv : p₀.project (cast F x₀) = v₀) (hn : v₀ ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp (projPrice F (Fintype.card ι) a Z) ∧
      ∀ (u : ℂ) (y : ι → 𝓞 F.K), p₀.project (cast F y) = pick F u • v₀ → Clears F n u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hne : p₀.coord x₀ i ≠ 0 := by
    intro h
    apply hi
    rw [← hv, ← coord_eq, h]
    rfl
  have hh := p₀.coord_bound ha hZ hx i
  have h1 : 1 ≤ exp (reducedPrice (Fintype.card ι) a Z + Z) := by
    apply one_le_exp
    unfold reducedPrice pivotPrice; positivity
  obtain ⟨c,_,hc⟩ := cofactor hh h1 hne
  refine ⟨_,norm_pos hne,?_,?_⟩
  · rw [projPrice, exp_nat_mul]
    exact principal_bound hh
  intro u y hy
  refine ⟨p₀.coord y i*c,?_⟩
  have he : (p₀.coord y i:F.K) = pick F u * (p₀.coord x₀ i:F.K) := by
    rw [coord_eq, hy, coord_eq, hv]
    rfl
  have hc' := congrArg (fun x : 𝓞 F.K => (x:F.K)) hc
  simp at hc' he ⊢
  have he' : algebraMap (𝓞 F.K) F.K (p₀.coord y i) =
      pick F u * algebraMap (𝓞 F.K) F.K (p₀.coord x₀ i) := he
  rw [he', mul_assoc, hc', mul_comm]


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

namespace Shift
variable (q : Shift F β M h z) (q' : Shift F β M h t)
    (p₀ : Model F β M a Z) {x₀ y₀ : ι → ℤ} {v₀ : ι → F.K}

def Has (v₀ : ι → F.K) (v : ℂ) :=
  ∃ x : ι → ℤ, (∀ i, |(x i:ℝ)| ≤ 4*M i) ∧
    v = z+form β x ∧ q.point p₀ x = v₀

theorem partners (hu : Limited F u H) (ha : H+(h+(h+5))+1 ≤ a)
    (hv : q.Has p₀ v₀ v) (ht : Rep β M t (u*v)) :
    q'.Has p₀ (pick F u • v₀) (u*v) := by
  obtain ⟨x,hx,rfl,rfl⟩ := hv
  obtain ⟨y,hy,he⟩ := ht
  exact ⟨y,hy,he,q.equivariant q' p₀ hu ha hx hy he⟩

theorem common_integer (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hh : h+(h+5) ≤ a)
    (hn : v₀ ≠ 0) (hv : q.Has p₀ v₀ v) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp (projPrice F (Fintype.card ι) a Z) ∧
      ∀ u w, q'.Has p₀ (pick F u • v₀) w → Clears F n u := by
  obtain ⟨x,hx,_,rfl⟩ := hv
  obtain ⟨n,hp,hN,he⟩ := p₀.clear_projection ha hZ
    (size_mono (q.both_size q' hx) hh) (q.both_project q' p₀ x)
    (smul_ne_zero (mul_ne_zero q'.nz q.nz) hn)
  refine ⟨n,hp,hN,?_⟩
  rintro u _ ⟨y,_,_,hy⟩
  apply he u (q'.both q y)
  rw [both_project, hy, mul_comm (q.m:F.K), smul_comm (pick F u)]


end Shift

end Project
end Erdos89.Rotation

end

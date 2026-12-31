module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Realizing directions over a subfield as slopes in a plane

For an extension of fields E ⊆ K, a finite sample in K can be lifted to
a graph in K² so that parallelism of its secants detects proportionality
over E. Only the second coordinate must be chosen. The extension need
not be finite-dimensional.
-/

public section
namespace Module

/-- One E-linear coordinate into E, combined with the original K-coordinate,
exactly separates the E-directions of all nonzero secants of a finite
indexed sample. Equal sample points are allowed. -/
theorem exists_dual_secant_slopes (E : Type*) {K ι : Type*}
    [Field E] [Infinite E] [Field K] [Algebra E K] [Finite ι] (z : ι → K) :
    ∃ f : Dual E K,
      (∀ i j, z i ≠ z j → f (z i) ≠ f (z j)) ∧
      ∀ i j k l, z i ≠ z j → z k ≠ z l →
        ((algebraMap E K (f (z i)) - algebraMap E K (f (z j))) / (z i - z j) =
         (algebraMap E K (f (z k)) - algebraMap E K (f (z l))) / (z k - z l) ↔
        ∃ a : E, z i - z j = a • (z k - z l)) := by
  let J := {p : ι × ι // z p.1 ≠ z p.2}
  obtain ⟨f,hf⟩ := exists_dual_forall_apply_ne_zero (K := E)
    (fun p : J => z p.val.1 - z p.val.2) (fun p => sub_ne_zero.mpr p.property)
  have hne (i j) (h : z i ≠ z j) : f (z i - z j) ≠ 0 := hf ⟨(i,j),h⟩
  refine ⟨f,fun i j h => sub_ne_zero.mp (by rw [← map_sub]; exact hne i j h),?_⟩
  intro i j k l hij hkl
  rw [← map_sub,← map_sub,← map_sub,← map_sub,
    div_eq_div_iff (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hkl)]
  constructor
  · intro he
    refine ⟨f (z i - z j) / f (z k - z l),?_⟩
    apply mul_left_cancel₀ ((map_ne_zero (algebraMap E K)).mpr (hne k l hkl))
    rw [Algebra.smul_def,←mul_assoc,←map_mul,mul_div_cancel₀ _ (hne k l hkl)]
    exact he.symm
  · rintro ⟨a,ha⟩
    rw [ha,map_smul,smul_eq_mul,map_mul,Algebra.smul_def,mul_assoc,mul_left_comm]
end Module

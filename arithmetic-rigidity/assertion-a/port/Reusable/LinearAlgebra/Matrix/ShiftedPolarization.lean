module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Ring

/-!
# Polarization of a Hermitian matrix at an arbitrary base point

Mixed second differences eliminate the base point. Evaluating them on
coordinate vectors recovers both components of every entry, including
diagonal entries, over either the real or complex field.
-/

@[expose] public section

open RCLike

namespace Matrix

variable {n K : Type*} [Fintype n] [RCLike K]

/-- The real part of the quadratic form associated to a square matrix. -/
noncomputable def realForm (A : Matrix n n K) (x : n → K) : ℝ :=
  re (star x ⬝ᵥ (A *ᵥ x))

variable {A : Matrix n n K}

/-- Half the mixed second difference of a Hermitian quadratic form at any
base point is the real part of the associated sesquilinear form. -/
theorem IsHermitian.re_dotProduct_mulVec_eq_shift (ha : A.IsHermitian) (x u v : n → K) :
    re (star u ⬝ᵥ (A *ᵥ v)) = (A.realForm (x + u + v) - A.realForm (x + u) -
      A.realForm (x + v) + A.realForm x) / 2 := by
  simp only [realForm, star_add, mulVec_add, add_dotProduct, dotProduct_add, map_add]
  rw [← ha.star_dotProduct_mulVec_comm u v, RCLike.star_def, conj_re]
  ring

variable [DecidableEq n]

/-- Recover the real component of an entry by shifts along two basis vectors. -/
theorem IsHermitian.re_apply_eq_shift (ha : A.IsHermitian) (x : n → K) (i j : n) :
    re (A i j) = (A.realForm (x + Pi.single i 1 + Pi.single j 1) -
      A.realForm (x + Pi.single i 1) - A.realForm (x + Pi.single j 1) + A.realForm x) / 2 := by
  rw [← ha.re_dotProduct_mulVec_eq_shift, Pi.star_single, star_one, mulVec_single_one,
    single_dotProduct, one_mul, col_apply]

/-- Recover the imaginary component by multiplying the first shift by the
imaginary unit. Over the real field the first shift vanishes. -/
theorem IsHermitian.im_apply_eq_shift (ha : A.IsHermitian) (x : n → K) (i j : n) :
    im (A i j) = (A.realForm (x + Pi.single i I + Pi.single j 1) -
      A.realForm (x + Pi.single i I) - A.realForm (x + Pi.single j 1) + A.realForm x) / 2 := by
  rw [← ha.re_dotProduct_mulVec_eq_shift, Pi.star_single, RCLike.star_def, conj_I,
    mulVec_single_one, single_dotProduct, col_apply, neg_mul, map_neg, I_mul_re, neg_neg]

end Matrix

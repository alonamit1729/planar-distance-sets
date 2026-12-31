module

public import Application.SphereRouting
public import Reusable.Analysis.HopfChord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The projective Jacobian kernel of Price §3

Unit column representatives need not be distinct. All determinants are
over the column field. The exponent includes its real dimension.
-/

@[expose] public section

open Real Finset EuclideanGeometry Matrix

namespace PriceEntropy

variable {K ι : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- The two-column absolute determinant to the real Jacobian power. -/
noncomputable def directionKernel (u : ι → V) (i j : ι) :=
  ‖u i 0 * u j 1 - u i 1 * u j 0‖ ^ (2 * Module.finrank ℝ K)

/-- Apply a matrix and normalize the resulting representative. -/
noncomputable def directionImage (B : Mat) (u : V) : V :=
  ((‖B.toEuclideanLin u‖ : ℝ) : K)⁻¹ • B.toEuclideanLin u

theorem directionKernel_eq {u : ι → V} (hu : ∀ i, ‖u i‖ = 1) :
    directionKernel u = chordKernel (Module.finrank ℝ K) (hopfCoords ∘ u) := by
  funext i j
  simp only [directionKernel, chordKernel, Function.comp_apply, pow_mul, hopf_chord (hu i) (hu j)]

theorem directionImage_unit {B : Mat} {u : V} (h : 0 < ‖B.toEuclideanLin u‖) :
    ‖directionImage B u‖ = 1 := by
  rw [directionImage,norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos h,inv_mul_cancel₀ h.ne']

/-- Exact covariance of the determinant kernel, also for collinear representatives. -/
theorem directionKernel_image {B : Mat} (hB : B.det = 1) {u : ι → V}
    (h : ∀ i, 0 < ‖B.toEuclideanLin (u i)‖) (i j : ι) :
    directionKernel (directionImage B ∘ u) i j *
      ‖B.toEuclideanLin (u i)‖ ^ (2 * Module.finrank ℝ K) *
      ‖B.toEuclideanLin (u j)‖ ^ (2 * Module.finrank ℝ K) = directionKernel u i j := by
  let v (a : ι) := B.toEuclideanLin (u a)
  have he : v i 0 * v j 1 - v i 1 * v j 0 = u i 0 * u j 1 - u i 1 * u j 0 := by
    calc
      _ = B.det * (u i 0 * u j 1 - u i 1 * u j 0) := by
        change (B *ᵥ (u i).ofLp) 0 * (B *ᵥ (u j).ofLp) 1 -
          (B *ᵥ (u i).ofLp) 1 * (B *ᵥ (u j).ofLp) 0 = _
        simp only [Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
        ring
      _ = _ := by rw [hB,one_mul]
  let r (a : ι) := ((‖v a‖ : ℝ) : K)⁻¹
  have hr (a) : ‖r a‖ = ‖v a‖⁻¹ := by unfold r; rw [norm_inv,RCLike.norm_ofReal,abs_of_pos (h a)]
  unfold directionKernel
  rw [← mul_pow,← mul_pow]
  congr 1
  change ‖r i * v i 0 * (r j * v j 1) - r i * v i 1 * (r j * v j 0)‖ *
    ‖v i‖ * ‖v j‖ = _
  rw [show r i * v i 0 * (r j * v j 1) - r i * v i 1 * (r j * v j 0) =
    r i * r j * (v i 0 * v j 1 - v i 1 * v j 0) by ring,he,norm_mul,norm_mul,hr,hr]
  have hi : 0 < ‖v i‖ := h i
  have hj : 0 < ‖v j‖ := h j
  field_simp

/-- Entrywise continuity gives measurable choices without picking branches
of a projective section. -/
theorem continuous_spin_entry (i j : Fin 2) :
    Continuous (fun z : E => spinFactor z i j) := by
  have hn (z : E) : (↑(√(2 * (1 + √(1 + ‖z‖ ^ 2)))) : K) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (by positivity)
  have hc : Continuous (fun z : E => (↑(√(2 * (1 + √(1 + ‖z‖ ^ 2)))) : K)⁻¹) :=
    (RCLike.continuous_ofReal.comp (by fun_prop)).inv₀ hn
  simp only [spinFactor, Matrix.smul_apply, smul_eq_mul]
  refine hc.mul ?_
  fin_cases i <;> fin_cases j <;> simp <;> try fun_prop
  exact continuous_star.comp (WithLp.continuous_snd 2 ℝ K)

end PriceEntropy

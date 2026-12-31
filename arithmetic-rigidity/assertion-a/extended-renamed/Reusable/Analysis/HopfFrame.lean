module

public import Reusable.Analysis.SpinFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Outer products in quadratic Hopf coordinates

The scalar part of the frame operator is half its trace. Its traceless
part depends real-linearly on the weighted sum of the Hopf coordinates.
This applies in dimension two over either the real or the complex field.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexConjugate

namespace EuclideanGeometry

variable {K ι : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Real-linear realization of Hopf coordinates as traceless Hermitian
matrices. The second coordinate occupies the lower left entry. -/
noncomputable def hopfHermitian : E →ₗ[ℝ] Mat where
  toFun x := !![(x.fst : K), conj x.snd; x.snd, -(x.fst : K)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [show (x + y).fst = x.fst + y.fst from rfl,
        show (x + y).snd = x.snd + y.snd from rfl, add_comm]
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [show (r • x).fst = r * x.fst from rfl,
        show (r • x).snd = r • x.snd from rfl,
        RCLike.real_smul_eq_coe_mul]

/-- Twice the outer product has scalar part the squared norm times the
identity, and traceless part the Hermitian matrix of the Hopf point. -/
theorem two_smul_vecMulVec_eq_hopfHermitian (v : V) :
    (2 : ℝ) • vecMulVec v.ofLp (star v.ofLp) =
      ‖v‖ ^ 2 • (1 : Mat) + hopfHermitian (hopfCoords v) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hopfHermitian, hopfCoords, vecMulVec_apply, RCLike.star_def,
      RCLike.real_smul_eq_coe_mul, map_ofNat, RCLike.mul_conj] <;> ring

/-- Frame operator formula for any finite family with real weights.
Positivity, unit length and normalization of the weights are unnecessary. -/
theorem sum_smul_vecMulVec_eq_hopfHermitian (s : Finset ι) (w : ι → ℝ) (v : ι → V) :
    (∑ i ∈ s, w i • vecMulVec (v i).ofLp (star (v i).ofLp)) =
      (1 / 2 : ℝ) • ((∑ i ∈ s, w i * ‖v i‖ ^ 2) • (1 : Mat) +
        hopfHermitian (∑ i ∈ s, w i • hopfCoords (v i))) := by
  rw [sum_smul, map_sum, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, ← smul_smul, ← smul_add, ← two_smul_vecMulVec_eq_hopfHermitian,
    smul_comm (1 / 2 : ℝ), smul_smul (1 / 2 : ℝ), one_div, inv_mul_cancel₀ (by norm_num),
    one_smul]

/-- For a weighted unit frame of total weight one, zero mean Hopf
coordinates give the isotropic second moment. -/
theorem sum_smul_vecMulVec_of_hopfCoords_eq_zero [Fintype ι] {w : ι → ℝ} {v : ι → V}
    (hv : ∀ i, ‖v i‖ = 1) (hw : ∑ i, w i = 1)
    (h : ∑ i, w i • hopfCoords (v i) = 0) :
    (∑ i, w i • vecMulVec (v i).ofLp (star (v i).ofLp)) = (1 / 2 : ℝ) • (1 : Mat) := by
  rw [sum_smul_vecMulVec_eq_hopfHermitian, h, map_zero, add_zero]
  simp only [hv, one_pow, mul_one, hw, one_smul]

end EuclideanGeometry

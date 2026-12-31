module

public import Reusable.Analysis.HopfChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hopf coordinates cover the unit sphere

Over a real or complex scalar field, a unit vector in the target lifts
to a unit column. Away from the south pole, take the first coordinate
of the column to be positive real. No continuous section is needed.
-/

public section

open Real
open scoped ComplexConjugate

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)

/-- Continuity of the homogeneous Hopf map. -/
theorem continuous_hopfCoords (K : Type*) [RCLike K] :
    Continuous (hopfCoords (K := K)) := by
  have h (i : Fin 2) : Continuous (fun u : EuclideanSpace K (Fin 2) => u i) :=
    PiLp.continuous_apply 2 _ i
  exact (WithLp.prod_continuous_toLp 2 ℝ K).comp
    ((((h 0).norm.pow 2).sub ((h 1).norm.pow 2)).prodMk
      (continuous_const.smul ((h 1).mul (RCLike.continuous_conj.comp (h 0)))))

/-- The squared half-distance on the unit sphere is the squared
determinant norm of any two unit lifts. -/
theorem dist_hopfCoords_sq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (hopfCoords u) (hopfCoords v) ^ 2 / 4 = ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 := by
  rw [← hopf_chord hu hv, dist_eq_norm, norm_sub_sq_real, norm_hopfCoords, norm_hopfCoords,
    hu, hv]
  ring

private theorem hopf_lift (z : E) (hz : ‖z‖ = 1) : ∃ u : V, hopfCoords u = z := by
  have he := WithLp.prod_norm_sq_eq_of_L2 z
  rw [hz, one_pow, Real.norm_eq_abs, sq_abs] at he
  by_cases h : z.fst = -1
  · have h₀ : z.snd = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [h] at he
      linarith only [he]
    refine ⟨!₂[0, 1], WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · change ‖(0 : K)‖ ^ 2 - ‖(1 : K)‖ ^ 2 = z.fst
      simp [h]
    · change (2 : ℝ) • ((1 : K) * conj (0 : K)) = z.snd
      simp [h₀]
  have hpos : 0 < (1 + z.fst) / 2 := by
    have hle : -1 ≤ z.fst := by nlinarith only [he, sq_nonneg ‖z.snd‖]
    linarith only [hle.lt_of_ne (Ne.symm h)]
  let a := √((1 + z.fst) / 2)
  have ha : 0 < a := sqrt_pos.mpr hpos
  have ha₂ : a ^ 2 = (1 + z.fst) / 2 := sq_sqrt hpos.le
  have hden : 2 * (a : K) ≠ 0 := mul_ne_zero two_ne_zero (RCLike.ofReal_ne_zero.mpr ha.ne')
  refine ⟨!₂[(a : K), z.snd / (2 * (a : K))], WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · change ‖(a : K)‖ ^ 2 - ‖z.snd / (2 * (a : K))‖ ^ 2 = z.fst
    rw [norm_div, div_pow, norm_mul, RCLike.norm_ofReal, sq_abs, mul_pow, sq_abs,
      ← RCLike.ofReal_ofNat 2, RCLike.norm_ofReal, sq_abs]
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff (ne_of_gt (mul_pos
      (by norm_num) (pow_pos ha 2))), ha₂]
    linarith only [he]
  · change (2 : ℝ) • (z.snd / (2 * (a : K)) * conj (a : K)) = z.snd
    rw [RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_ofNat,
      mul_left_comm, div_mul_cancel₀ _ hden]

/-- Surjectivity from the unit sphere of two-dimensional vectors to
the unit sphere of Hopf coordinates. -/
theorem exists_hopfCoords (z : E) (hz : ‖z‖ = 1) :
    ∃ u : V, ‖u‖ = 1 ∧ hopfCoords u = z := by
  obtain ⟨u, hu⟩ := hopf_lift z hz
  refine ⟨u, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, hu⟩
  rw [← norm_hopfCoords, hu, hz, one_pow]

end EuclideanGeometry

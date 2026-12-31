module

public import Application.BoxScalar
public import Application.TangentFrame
import Application.ReciprocalBlock
import Application.RotationBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# One embedding orbit as a point block in Price §29

Use reciprocal diagonal actions for real pairs and complex quartets. A compact
pair needs one complex coordinate, represented on the real two-dimensional
rotation block. Translation terms are shared by all matches at each label.
-/

public section
open Real WithLp EuclideanSpace
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2800000

variable {Y γ : Type} {q : ℝ}

private theorem reciprocal_box {K : Type} [RCLike K] (hq : 10000 ≤ q)
    (u : γ → K) (hu : ∀ j, u j ≠ 0) (hlog : ∀ j, |log ‖u j‖| ≤ 2*q^3)
    (x y : Y → K) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (b d : γ → K) :
    ∃ (p : PointBlock K Y γ q) (t : γ → BlockCol K),
      (∀ i, ‖p.point i‖ ≤ 2) ∧
      (∀ i k, ‖x i - x k‖ ≤ ‖p.point i - p.point k‖ ∧
        ‖y i - y k‖ ≤ ‖p.point i - p.point k‖) ∧
      (∀ j i k, x k = u j * x i + b j → y k = (u j)⁻¹ * y i + d j →
        p.point k = p.comparisonMap j (p.point i) + t j) := by
  let v := fun i => (!₂[x i, y i] : BlockCol K)
  have hbound (j) : ‖u j‖ + ‖(u j)⁻¹‖ ≤ exp (q^4 / 2) :=
    Reciprocal.multiplier_bound (hu j) (by linarith) (by linarith) (hlog j)
  refine ⟨Reciprocal.block v u hu hbound, fun j => !₂[b j, d j], ?_, ?_, ?_⟩
  · intro i
    change ‖v i‖ ≤ 2
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖x i‖^2 + ‖y i‖^2 ≤ 2^2
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hy i) 2]
  · intro i k
    exact ⟨PiLp.norm_apply_le (v i - v k) 0, PiLp.norm_apply_le (v i - v k) 1⟩
  · intro j i k ha hc
    rw [Reciprocal.comparisonMap_block_apply]
    change v k = !₂[u j * x i, (u j)⁻¹ * y i] + !₂[b j, d j]
    ext l
    fin_cases l
    · exact ha
    · exact hc

/-- Realize a real pair, compact conjugate pair or complex quartet using a
single fixed chart with the orbit's full real dimension. The chart dominates
both normalized coordinate differences and works for every affine match. -/
theorem exists_box_orbit_block (hq : 10000 ≤ q) (u : γ → ℂ)
    (hu : ∀ j, u j ≠ 0) (hlog : ∀ j, |log ‖u j‖| ≤ 2*q^3)
    (x y : Y → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (b d : γ → ℂ) (w : ℕ)
    (ht : ((∀ i, star (x i) = x i) ∧ (∀ i, star (y i) = y i) ∧
      (∀ j, star (u j) = u j) ∧ w = 2) ∨
      ((∀ i, star (x i) = y i) ∧ (∀ j, ‖u j‖ = 1) ∧ w = 2) ∨ w = 4) :
    letI : ∀ f, RCLike (boxScalar f) := boxRCLike
    ∃ (f : Bool) (p : PointBlock (boxScalar f) Y γ q) (t : γ → BlockCol (boxScalar f)),
      Module.finrank ℝ (BlockCol (boxScalar f)) = w ∧
      (∀ i, ‖p.point i‖ ≤ 2) ∧
      (∀ i k, ‖x i - x k‖ ≤ ‖p.point i - p.point k‖ ∧
        ‖y i - y k‖ ≤ ‖p.point i - p.point k‖) ∧
      (∀ j i k, x k = u j * x i + b j → y k = (u j)⁻¹ * y i + d j →
        p.point k = p.comparisonMap j (p.point i) + t j) := by
  have hdim : Module.finrank ℝ (BlockCol ℝ) = 2 := finrank_euclideanSpace_fin
  rcases ht with ⟨hxr,hyr,hur,rfl⟩ | ⟨hxy,hunit,rfl⟩ | rfl
  · have rx (i) : ((x i).re : ℂ) = x i := Complex.conj_eq_iff_re.mp (hxr i)
    have ry (i) : ((y i).re : ℂ) = y i := Complex.conj_eq_iff_re.mp (hyr i)
    have ru (j) : ((u j).re : ℂ) = u j := Complex.conj_eq_iff_re.mp (hur j)
    have hne (j) : (u j).re ≠ 0 := by
      intro he
      apply hu j
      rw [← ru j, he, Complex.ofReal_zero]
    obtain ⟨p,t,hp,hd,ha⟩ := reciprocal_box hq (fun j => (u j).re) hne
      (fun j => by rw [← Complex.norm_real, ru]; exact hlog j)
      (fun i => (x i).re) (fun i => (y i).re)
      (fun i => by rw [← Complex.norm_real, rx]; exact hx i)
      (fun i => by rw [← Complex.norm_real, ry]; exact hy i)
      (fun j => (b j).re) (fun j => (d j).re)
    refine ⟨false, p, t, hdim, hp, ?_, ?_⟩
    · intro i k
      have h := hd i k
      rw [← Complex.norm_real, ← Complex.norm_real ((y i).re - (y k).re),
        Complex.ofReal_sub, Complex.ofReal_sub, rx, rx, ry, ry] at h
      exact h
    · intro j i k h1 h2
      apply ha j i k
      · rw [h1, ← ru j, ← rx i, ← Complex.ofReal_mul, Complex.add_re]
        simp only [Complex.ofReal_re]
      · rw [h2, ← ru j, ← ry i, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.add_re]
        simp only [Complex.ofReal_re]
  · let e := Complex.orthonormalBasisOneI.repr
    let v := fun i => e (x i)
    have hq' : 1 ≤ q := by linarith
    refine ⟨false, PointBlock.compact v u hq', fun j => e (b j), hdim, ?_, ?_, ?_⟩
    · intro i
      change ‖e (x i)‖ ≤ 2
      rw [e.norm_map]
      linarith only [hx i]
    · intro i k
      change ‖x i - x k‖ ≤ ‖e (x i) - e (x k)‖ ∧ ‖y i - y k‖ ≤ ‖e (x i) - e (x k)‖
      rw [← map_sub, e.norm_map, ← hxy i, ← hxy k, ← star_sub, norm_star]
      exact ⟨le_rfl, le_rfl⟩
    · intro j i k h1 _
      change e (x k) = (PointBlock.compact v u hq').comparisonMap j (e (x i)) + e (b j)
      apply e.symm.injective
      rw [e.symm_apply_apply, map_add, e.symm_apply_apply,
        PointBlock.comparisonMap_compact _ _ _ _ (hunit j), e.symm_apply_apply, h1]
  · obtain ⟨p,t,hp,hd,ha⟩ := reciprocal_box hq u hu hlog x y hx hy b d
    refine ⟨true, p, t, ?_, hp, hd, ha⟩
    change Module.finrank ℝ (BlockCol ℂ) = 4
    have hC : Module.finrank ℝ ℂ = 2 :=
      Complex.orthonormalBasisOneI.repr.toLinearEquiv.finrank_eq.trans hdim
    rw [← Module.finrank_mul_finrank ℝ ℂ (BlockCol ℂ), finrank_euclideanSpace_fin, hC]

end PriceEntropy

module

public import Application.Offset
public import Reusable.Analysis.ProjectiveIncidence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Compactified normal offsets in §3.4

The graph stores a point with two columns, a unit lift of the output
direction, and a normal offset. Radial rescaling of point and offset
separately gives a closed identity for their lengths. On the point
boundary only one output line can have an interior offset. Under an
invertible projective transformation this also determines the input line.
-/

@[expose] public section

open EuclideanGeometry Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Incidence of the radially rescaled point and offset norm.
Only the point and the offset are rescaled. The lift stays on its sphere. -/
def offsetIncidence (D : Y) (w : V) (q : ℝ) : Prop :=
  (1 - q) * ‖offset w D‖ = q * (1 - ‖D‖)

private theorem offset_real_smul (r : ℝ) (w : V) (y : Y) :
    offset w (r • y) = r • offset w y := by
  ext i
  fin_cases i <;> simp [offset, RCLike.real_smul_eq_coe_mul] <;> ring

/-- The rescaled data obey the identity on every finite observation,
including when the point or offset is zero. -/
theorem offsetIncidence_of_columns (w : V) (y : Y) :
    offsetIncidence ((1 + ‖y‖)⁻¹ • y) w (‖offset w y‖ / (1 + ‖offset w y‖)) := by
  have hp : 0 < 1 + ‖y‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)
  have hr : 0 < 1 + ‖offset w y‖ :=
    add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  rw [offsetIncidence, offset_real_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  field_simp
  ring

/-- Incidence is a closed constraint even for an escaping sequence. -/
theorem isClosed_offsetIncidence {X : Type*} [TopologicalSpace X]
    {D : X → Y} {w : X → V} {q : X → ℝ}
    (hD : Continuous D) (hw : Continuous w) (hq : Continuous q) :
    IsClosed {x | offsetIncidence (D x) (w x) (q x)} := by
  have ho : Continuous (fun x => offset (w x) (D x)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have hc (j : Fin 2) : Continuous (fun u : V => u j) := PiLp.continuous_apply 2 _ j
    fin_cases i
    · exact (((hc 1).comp hw).neg.mul ((hc 0).comp hD.fst)).add
        (((hc 0).comp hw).mul ((hc 1).comp hD.fst))
    · exact (((hc 1).comp hw).neg.mul ((hc 0).comp hD.snd)).add
        (((hc 0).comp hw).mul ((hc 1).comp hD.snd))
  exact isClosed_eq ((continuous_const.sub hq).mul ho.norm)
    (hq.mul (continuous_const.sub hD.norm))

variable {D : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)}
    {q q' : ℝ} {w w' z z' : EuclideanSpace K (Fin 2)}
    {L : Matrix (Fin 2) (Fin 2) K}

/-- Escape of an offset forces escape of the point. -/
theorem offsetIncidence.eq_one_imp (h : offsetIncidence D w q) (hq : q = 1) :
    ‖D‖ = 1 := by
  rw [offsetIncidence, hq, sub_self, zero_mul, one_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

private theorem boundary_offset_zero (h : offsetIncidence D w q)
    (hD : ‖D‖ = 1) (hq : q ≠ 1) : offset w D = 0 := by
  rw [offsetIncidence, hD, sub_self, mul_zero] at h
  exact norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hq.symm))

private theorem offset_zero_incidence (h : offset w D = 0) :
    projectiveIncidence 1 w D.1 ∧ projectiveIncidence 1 w D.2 := by
  have h0 := congrArg (fun u : V => u 0) h
  have h1 := congrArg (fun u : V => u 1) h
  have he : (1 : Mat).toEuclideanLin w = w := by
    change (1 : Mat).toLpLin 2 2 w = w
    rw [toLpLin_one, LinearMap.id_apply]
  simp only [projectiveIncidence, he]
  simpa [offset, sub_eq_add_neg, add_comm, neg_mul] using And.intro h0 h1

/-- At a point on the boundary, any two interior offsets must have
the same output line. The nonzero column can depend on the point. -/
theorem hopfCoords_eq_of_boundary_offset
    (hD : ‖D‖ = 1) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (ho : offsetIncidence D w q) (ho' : offsetIncidence D w' q')
    (hq : q ≠ 1) (hq' : q' ≠ 1) : hopfCoords w = hopfCoords w' := by
  have h := offset_zero_incidence (boundary_offset_zero ho hD hq)
  have h' := offset_zero_incidence (boundary_offset_zero ho' hD hq')
  have hd : (1 : Mat).det ≠ 0 := by simp
  by_cases h1 : D.1 = 0
  · have h2 : D.2 ≠ 0 := fun he => by
      have hz : D = 0 := Prod.ext h1 he
      simp [hz] at hD
    exact hopfCoords_eq_of_det_ne_zero hd hw hw' h2 h.2 h'.2
  · exact hopfCoords_eq_of_det_ne_zero hd hw hw' h1 h.1 h'.1

/-- For a fixed boundary point and invertible change of directions,
the exceptional inputs with interior offset lie on one projective line. -/
theorem hopfCoords_eq_of_boundary (hd : L.det ≠ 0) (hD : ‖D‖ = 1)
    (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (h : projectiveIncidence L z w) (h' : projectiveIncidence L z' w')
    (ho : offsetIncidence D w q) (ho' : offsetIncidence D w' q')
    (hq : q ≠ 1) (hq' : q' ≠ 1) : hopfCoords z = hopfCoords z' :=
  hopfCoords_eq_of_det_ne_zero_of_hopfCoords hd hz hz' hw hw' h h'
    (hopfCoords_eq_of_boundary_offset hD hw hw' ho ho' hq hq')

end PriceEntropy

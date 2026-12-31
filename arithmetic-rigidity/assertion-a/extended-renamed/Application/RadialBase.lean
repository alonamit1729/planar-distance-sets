module

public import Application.CenteredRecord

/-!
# Compact coordinates for the point and the inverse matrix

The inverse matrix is stored in the unit sphere for the entrywise maximum
norm. Its projective incidence relation survives multiplication by the
positive real normalizing scalar. The point is compactified in the closed
unit ball by dividing by one plus its norm.
-/

public section

open MeasureTheory EuclideanGeometry Matrix Metric Set Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "Entries" => (Fin 2 → Fin 2 → K)

/-- Compact common base of the single and paired records. The two factors
carry the standard product norm in their ambient spaces. -/
abbrev RadialBase (K : Type*) [RCLike K] :=
  (sphere (0 : Fin 2 → Fin 2 → K) 1) ×
    (closedBall (0 : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) 1)

/-- The inverse matrix, including its possible singular limits. -/
@[expose] def RadialBase.L (a : RadialBase K) : Mat := Matrix.of a.1.val

/-- The compactified point, including the sphere at infinity. -/
@[expose] def RadialBase.D (a : RadialBase K) : Y := a.2.val

/-- The inverse matrix projection is continuous. -/
theorem RadialBase.continuous_L (K : Type*) [RCLike K] :
    Continuous (RadialBase.L (K := K)) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst))

/-- The compactified point projection is continuous. -/
theorem RadialBase.continuous_D (K : Type*) [RCLike K] :
    Continuous (RadialBase.D (K := K)) :=
  continuous_subtype_val.comp continuous_snd

/-- Every inverse matrix in the compactification is nonzero. -/
theorem RadialBase.L_ne_zero (a : RadialBase K) : a.L ≠ 0 := by
  intro h
  have he : a.1.val = 0 := Matrix.of.injective h
  have hn := mem_sphere_zero_iff_norm.mp a.1.property
  rw [he, norm_zero] at hn
  exact zero_ne_one hn

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι}

private noncomputable def rawEntries (R : P.Route) (N : P.Normalization) (y : Y) :
    Entries := Matrix.of.symm (N.A * (R.B y)⁻¹)

private theorem rawEntries_ne_zero (R : P.Route) (N : P.Normalization) (y : Y) :
    rawEntries R N y ≠ 0 := by
  intro h
  have he : N.A * (R.B y)⁻¹ = 0 := congrArg Matrix.of h
  have hd := congrArg Matrix.det he
  rw [det_mul, N.det, det_nonsing_inv, (R.valid y).determinant, Ring.inverse_one,
    mul_one, det_zero] at hd
  exact one_ne_zero hd

private theorem measurable_rawEntries (R : P.Route) (N : P.Normalization) :
    Measurable (rawEntries R N) := by
  have hb : Measurable (fun y => Matrix.of.symm (R.B y)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => R.mB i j
  have hc : Continuous (fun z : Entries => Matrix.of.symm (N.A * (Matrix.of z).adjugate)) := by
    have hz : Continuous (fun z : Entries => Matrix.of z) := continuous_matrix
      fun i j => (continuous_apply j).comp (continuous_apply i)
    have ha : Continuous (fun _ : Entries => N.A) := continuous_const
    exact continuous_pi fun i => continuous_pi fun j =>
      (ha.matrix_mul hz.matrix_adjugate).matrix_elem i j
  have he (y : Y) : (R.B y)⁻¹ = (R.B y).adjugate := by
    rw [Matrix.inv_def, (R.valid y).determinant, Ring.inverse_one, one_smul]
  unfold rawEntries
  simp_rw [he]
  exact hc.measurable.comp hb

private theorem unit_entries (R : P.Route) (N : P.Normalization) (y : Y) :
    ((↑‖rawEntries R N y‖ : K)⁻¹ • rawEntries R N y) ∈ sphere (0 : Entries) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rawEntries_ne_zero R N y))]

private theorem compact_column (z : Y) :
    (1 + ‖z‖)⁻¹ • z ∈ closedBall (0 : Y) 1 := by
  have hp : 0 < 1 + ‖z‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp,
    inv_mul_le_iff₀ hp, mul_one]
  exact le_add_of_nonneg_left zero_le_one

/-- A single measurable base variable for all recorded directions and offsets. -/
noncomputable def Route.radial (R : P.Route) (N : P.Normalization) (y : Y) : RadialBase K :=
  (⟨_, unit_entries R N y⟩, ⟨_, compact_column (affineColumns N.A N.R N.T y)⟩)

/-- The base is a point-measurable function even for routes depending
only measurably on the point. -/
theorem Route.measurable_radial (R : P.Route) (N : P.Normalization) :
    Measurable (R.radial N) := by
  have hE := measurable_rawEntries R N
  have hZ : Measurable (affineColumns N.A N.R N.T) :=
    (affineColumnsHomeomorph (N.det.trans_ne one_ne_zero) N.invertible N.T).measurable
  have hc : Measurable (fun y => (↑‖rawEntries R N y‖ : K)) :=
    RCLike.continuous_ofReal.measurable.comp hE.norm
  have h₁ : Measurable (fun y => ((↑‖rawEntries R N y‖ : K)⁻¹ • rawEntries R N y)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      hc.inv.mul ((hE.eval (a := i)).eval (a := j))
  have h₂ : Measurable (fun y => (1 + ‖affineColumns N.A N.R N.T y‖)⁻¹ •
      affineColumns N.A N.R N.T y) :=
    (measurable_const.add hZ.norm).inv.smul hZ
  exact h₁.subtype_mk.prodMk h₂.subtype_mk

/-- The recorded normalized matrix is a scalar multiple of the inverse change. -/
theorem Route.radial_L (R : P.Route) (N : P.Normalization) (y : Y) :
    ∃ c : K, (R.radial N y).L = c • (N.A * (R.B y)⁻¹) :=
  ⟨(↑‖rawEntries R N y‖ : K)⁻¹, rfl⟩

/-- The compactified point uses the same common affine change. -/
theorem Route.radial_D (R : P.Route) (N : P.Normalization) (y : Y) :
    (R.radial N y).D =
      (1 + ‖affineColumns N.A N.R N.T y‖)⁻¹ • affineColumns N.A N.R N.T y := by rfl

/-- Recover the determinant-one representative and affine point in the
interior. Values of this formula at the exceptional boundary are arbitrary. -/
@[expose] noncomputable def RadialBase.recover (u : RadialBase K) : Entries × Y :=
  ((Real.sqrt ‖u.L.det‖)⁻¹ • u.1.val, (1 - ‖u.D‖)⁻¹ • u.D)

/-- The formulas defining the recovery map are Borel on the entire base. -/
theorem RadialBase.measurable_recover (K : Type*) [RCLike K] :
    Measurable (RadialBase.recover (K := K)) := by
  have hl := (RadialBase.continuous_L K).matrix_det.norm.measurable.sqrt.inv
  have hd := (RadialBase.continuous_D K).measurable
  have hE : Measurable (fun u : RadialBase K => u.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  refine Measurable.prodMk ?_ ((measurable_const.sub hd.norm).inv.smul hd)
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    hl.smul ((hE.eval (a := i)).eval (a := j))

/-- Recovery is continuous at every nonsingular matrix with point away
from the sphere at infinity. -/
theorem RadialBase.continuousAt_recover {u : RadialBase K}
    (h : u.L.det ≠ 0 ∧ ‖u.D‖ ≠ 1) : ContinuousAt RadialBase.recover u := by
  have hl := (Real.continuous_sqrt.comp
    (RadialBase.continuous_L K).matrix_det.norm).continuousAt (x := u)
  have hd := (RadialBase.continuous_D K).continuousAt (x := u)
  have he : Continuous (fun x : RadialBase K => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have h₁ := hl.inv₀ (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr h.1))
  have h₂ := (continuousAt_const.sub hd.norm).inv₀ (sub_ne_zero.mpr h.2.symm)
  exact (h₁.smul he.continuousAt).prodMk_nhds (h₂.smul hd)

private theorem recover_column (z : Y) :
    (1 - ‖(1 + ‖z‖)⁻¹ • z‖)⁻¹ • ((1 + ‖z‖)⁻¹ • z) = z := by
  have hp : 0 < 1 + ‖z‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_eq_div,
    one_sub_div hp.ne', add_sub_cancel_right, one_div, inv_inv, smul_inv_smul₀ hp.ne']

/-- Normalizing then recovering exactly preserves both original columns
and the inverse matrix, since the unscaled matrix has determinant one. -/
theorem Route.recover_radial (R : P.Route) (N : P.Normalization) (y : Y) :
    (R.radial N y).recover =
      (Matrix.of.symm (N.A * (R.B y)⁻¹), affineColumns N.A N.R N.T y) := by
  have hL : (R.radial N y).L =
      (↑‖rawEntries R N y‖ : K)⁻¹ • (N.A * (R.B y)⁻¹) := rfl
  refine Prod.ext ?_ ?_
  · change (Real.sqrt ‖(R.radial N y).L.det‖)⁻¹ •
      ((↑‖rawEntries R N y‖ : K)⁻¹ • rawEntries R N y) = rawEntries R N y
    rw [hL, det_smul, det_mul, N.det, det_nonsing_inv, (R.valid y).determinant,
      Ring.inverse_one, mul_one, mul_one, Fintype.card_fin, norm_pow,
      Real.sqrt_sq (norm_nonneg _), norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_inv]
    funext i j
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    exact mul_inv_cancel_left₀
      (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (rawEntries_ne_zero R N y))) _
  · exact recover_column _

end PriceEntropy.BlockLaw

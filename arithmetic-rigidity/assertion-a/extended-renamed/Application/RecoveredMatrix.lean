module

public import Application.RadialBase
public import Application.JointBoundary
import Reusable.MeasureTheory.ObservationLimit

/-!
# Recovering a measurable determinant-one matrix from the compact base

The radial compactification retains the phase of each determinant. The
equation that the determinant equals its norm is closed, even at singular
matrices. Pass that equation to the weak limit before excluding the boundary
and undoing the normalization. The exceptional cases receive the identity.
-/

public section

open MeasureTheory Matrix Metric Set Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "Obs" => X × X × Set.Icc (0 : ℝ) 1
local notation "Base" => RadialBase K
local notation "Sing" => Base × Obs
local notation "Pair" => Base × Obs × Obs

/-- Determinant-one recovery, extended by the identity wherever the raw
recovery does not have determinant one. -/
@[expose] noncomputable def RadialBase.sl (u : RadialBase K) : Mat :=
  if (Matrix.of u.recover.1).det = 1 then Matrix.of u.recover.1 else 1

/-- The extended representative has determinant one everywhere. -/
theorem RadialBase.det_sl (u : RadialBase K) : u.sl.det = 1 := by
  unfold sl
  split
  · assumption
  · exact Matrix.det_one

/-- The recovered determinant-one matrix has Borel entries. -/
theorem RadialBase.measurable_sl (K : Type*) [RCLike K] :
    Measurable (fun u : RadialBase K => Matrix.of.symm u.sl) := by
  have hm := (RadialBase.measurable_recover K).fst
  have hc : Continuous (fun x : Fin 2 → Fin 2 → K => Matrix.of x) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hs := measurableSet_eq_fun (hc.matrix_det.measurable.comp hm)
    (measurable_const (a := (1 : K)))
  unfold sl
  simp only [apply_ite Matrix.of.symm, Equiv.symm_apply_apply]
  exact Measurable.ite hs hm measurable_const

private theorem RadialBase.det_recovery (u : RadialBase K) :
    (Matrix.of u.recover.1).det = (↑‖u.L.det‖ : K)⁻¹ * u.L.det := by
  change ((Real.sqrt ‖u.L.det‖)⁻¹ • u.L).det = _
  rw [det_smul_of_tower, Fintype.card_fin, inv_pow, Real.sq_sqrt (norm_nonneg _),
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv]

/-- On the nonsingular part with nonnegative real determinant the chosen
representative is a positive real multiple of the compactified matrix. -/
theorem RadialBase.sl_eq_smul (u : RadialBase K) (hn : u.L.det ≠ 0)
    (hd : u.L.det = (↑‖u.L.det‖ : K)) :
    u.sl = (↑((Real.sqrt ‖u.L.det‖)⁻¹) : K) • u.L := by
  have ht : (Matrix.of u.recover.1).det = 1 := by
    rw [u.det_recovery, ← hd, inv_mul_cancel₀ hn]
  rw [sl, ite_eq_left ht]
  change (Real.sqrt ‖u.L.det‖)⁻¹ • u.L = _
  exact RCLike.real_smul_eq_coe_smul _ _

private theorem Route.radial_det {ι : Type*} [Fintype ι] {P : BlockLaw K ι}
    (r : P.Route) (N : P.Normalization) (y : Y) :
    (r.radial N y).L.det = (↑‖(r.radial N y).L.det‖ : K) := by
  have he := (r.radial N y).det_recovery
  rw [r.recover_radial N y, Prod.fst, Equiv.apply_symm_apply, det_mul, N.det, det_nonsing_inv,
    (r.valid y).determinant, Ring.inverse_one, mul_one] at he
  by_cases hn : (r.radial N y).L.det = 0
  · simp [hn]
  exact ((inv_mul_eq_one₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))).mp
    he.symm).symm

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)]
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

set_option synthInstance.maxSize 512

/-- Nonnegative real determinant is a closed support condition on every
single-record limit. This holds even without near equality. -/
theorem Route.ae_radial_det (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {a : J → FiniteMeasure Sing} {ρ : FiniteMeasure Sing}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p
      ((r n).singleData (N n) ((r n).radial (N n))))
    (ha : Tendsto a l (𝓝 ρ)) :
    ∀ᵐ u ∂((ρ : Measure Sing).map Prod.fst), u.L.det = (↑‖u.L.det‖ : K) := by
  have hc := (RadialBase.continuous_L K).matrix_det
  have hcl : IsClosed {u : Base | u.L.det = (↑‖u.L.det‖ : K)} :=
    isClosed_eq hc (RCLike.continuous_ofReal.comp hc.norm)
  apply (ae_map_iff measurable_fst.aemeasurable hcl.measurableSet).mpr
  exact FiniteMeasure.Observes.ae_mem_of_tendsto hs ha (hcl.preimage continuous_fst)
    (fun n y _ => (r n).radial_det (N n) y)

variable [∀ n, Nonempty (κ n)]

/-- The measurable determinant-one representative has the prescribed
projective action almost surely under the limiting lifted base law.
The scalar is positive real, including over the complex field. -/
theorem NearEquality.ae_sl (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {a : J → FiniteMeasure Sing} {b : J → FiniteMeasure Pair}
    {ρ : FiniteMeasure Sing} {τ : FiniteMeasure Pair}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p
      ((r n).singleData (N n) ((r n).radial (N n))))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) ((r n).radial (N n))))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    ∀ᵐ u ∂((ρ : Measure Sing).map Prod.fst), ∃ c : ℝ, 0 < c ∧ u.sl = (↑c : K) • u.L := by
  have ht := fun n => (r n).measurable_radial (N n)
  have hbd := (h.lifted_no_boundary r N ht (RadialBase.continuous_L K)
    (RadialBase.continuous_D K) RadialBase.L_ne_zero (fun n => (r n).radial_L (N n))
    (fun n => (r n).radial_D (N n)) hs hp ha hb).2.2
  filter_upwards [hbd, Route.ae_radial_det r N hs ha] with u hu hd
  exact ⟨(Real.sqrt ‖u.L.det‖)⁻¹, inv_pos.mpr (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hu.1)),
    u.sl_eq_smul hu.1 hd⟩

end PriceEntropy.BlockLaw

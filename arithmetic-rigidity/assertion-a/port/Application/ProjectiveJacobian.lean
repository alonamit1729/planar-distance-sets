module

public import Application.ProjectiveChange
public import Application.HopfVolume
import Reusable.MeasureTheory.AngularJacobian
import Reusable.MeasureTheory.SLColumns
import Reusable.MeasureTheory.PairDensityMap

/-!
# Transport of Price's uniform direction and pair laws

A radial volume calculation upstairs and the Hopf quotient give the
single Jacobian. Covariance of the interaction kernel contributes a second
copy of this factor per direction.
-/

@[expose] public section

open MeasureTheory Metric Matrix EuclideanGeometry
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "S" => hopfSection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "β" => Module.finrank ℝ K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

local notation "η" => Measure.unitSphereProbability V

private theorem liftChange_eq {L : Mat} (hL : L.det = 1) :
    liftChange hL =
      ((columnEquiv (hL.trans_ne one_ne_zero)).restrictScalars ℝ).toContinuousLinearEquiv.sphereAction := by
  funext x
  apply Subtype.ext
  change (↑‖L.toEuclideanLin x.val‖ : K)⁻¹ • L.toEuclideanLin x.val =
    ‖L.toEuclideanLin x.val‖⁻¹ • L.toEuclideanLin x.val
  rw [← RCLike.ofReal_inv]
  exact (RCLike.real_smul_eq_coe_smul _ _).symm

private theorem liftChange_map {L : Mat} (hL : L.det = 1) :
    (η).map (liftChange hL) =
      (η).withDensity ((fun z => ENNReal.ofReal (projectiveJac L⁻¹ z)) ∘ (H)) := by
  let e := ((columnEquiv (hL.trans_ne one_ne_zero)).restrictScalars ℝ).toContinuousLinearEquiv
  have he : MeasurePreserving e (volume : Measure V) volume := volume_preserving_column L hL
  have hinv (u : V) : e.symm u = L⁻¹.toEuclideanLin u := by
    apply e.injective
    rw [e.apply_symm_apply]
    change u = (Matrix.toLpLin 2 2 L) ((Matrix.toLpLin 2 2 L⁻¹) u)
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Matrix.mul_nonsing_inv L
      (isUnit_iff_ne_zero.mpr (hL.trans_ne one_ne_zero)), Matrix.toLpLin_one, LinearMap.id_apply]
  have hdim : Module.finrank ℝ V = 2 * β := by
    rw [← Module.finrank_mul_finrank ℝ K V, finrank_euclideanSpace_fin, mul_comm]
  rw [show liftChange hL = e.sphereAction from liftChange_eq hL, e.map_unitSphereProbability he]
  simp only [hinv, hdim, Function.comp_def, projectiveJac_hopf]

/-- The density at the target uses the inverse matrix. This holds for
real and complex directions with the same real-dimension convention. -/
theorem map_projectiveChange {L : Mat} (hL : L.det = 1) :
    (σ).map (projectiveChange hL) =
      (σ).withDensity (fun z => ENNReal.ofReal (projectiveJac L⁻¹ z)) := by
  have hf : Measurable (projectiveChange hL) :=
    measurable_projectiveChange (L := fun _ => L) (fun _ => hL) measurable_const measurable_id
  have hj : Measurable (fun z => ENNReal.ofReal (projectiveJac L⁻¹ z)) :=
    (measurable_projectiveJac (L := fun _ => L⁻¹) measurable_const measurable_id).ennreal_ofReal
  have hm : Measurable (liftChange hL) := by
    rw [liftChange_eq]
    exact (ContinuousLinearEquiv.continuous_sphereAction _).measurable
  have hH := (H).continuous.measurable
  rw [← map_hopfProjection K, Measure.map_map hf hH,
    show projectiveChange hL ∘ (H) = (H) ∘ liftChange hL from funext (projectiveChange_hopf hL),
    ← Measure.map_map hH hm, liftChange_map, Measure.map_withDensity_comp _ hH hj]

/-- Covariance of the interaction factor. It is important that this
calculation also holds for identical directions. -/
theorem directionPairDensity_change {B : Mat} (hB : B.det = 1) (z w : Z) :
    directionPairDensity (projectiveChange hB z, projectiveChange hB w) =
      directionPairDensity (z,w) * projectiveJac B z * projectiveJac B w := by
  let u : Z → V := fun a => (S a).val
  have hu (a : Z) : ‖u a‖ = 1 := mem_sphere_zero_iff_norm.mp (S a).prop
  have hp (a : Z) : 0 < ‖B.toEuclideanLin (u a)‖ :=
    column_stretch_pos (hB.trans_ne one_ne_zero) (hu a)
  have he := directionKernel_image hB hp z w
  have heq : hopfCoords ∘ u = Subtype.val := funext fun a =>
    congrArg Subtype.val (hopfProjection_section K a)
  rw [directionKernel_eq (u := directionImage B ∘ u) (fun i => directionImage_unit (hp i)),
    directionKernel_eq hu, heq] at he
  change chordKernel β Subtype.val (projectiveChange hB z) (projectiveChange hB w) *
    ‖B.toEuclideanLin (u z)‖ ^ (2 * β) * ‖B.toEuclideanLin (u w)‖ ^ (2 * β) =
    chordKernel β Subtype.val z w at he
  have h₁ := pow_ne_zero (2 * β) (hp z).ne'
  have h₂ := pow_ne_zero (2 * β) (hp w).ne'
  simp only [directionPairDensity, projectiveJac, ← he, ← mul_assoc]
  change _ = _ * (‖B.toEuclideanLin (u z)‖ ^ (2 * β))⁻¹ *
    (‖B.toEuclideanLin (u w)‖ ^ (2 * β))⁻¹
  rw [mul_right_comm _ (‖B.toEuclideanLin (u w)‖ ^ (2 * β)), mul_inv_cancel_right₀ h₁,
    mul_inv_cancel_right₀ h₂]

/-- The density of the pair of projective directions in (3.11) in
factor coordinates, where the Gram matrix is the adjoint times the factor. -/
noncomputable def planeDensity (B : Mat) (p : Z × Z) : ℝ :=
  directionPairDensity p * projectiveJac B p.1 ^ 2 * projectiveJac B p.2 ^ 2

theorem measurable_planeDensity {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Mat} {p : Ω → Z × Z}
    (hm : Measurable (fun t => Matrix.of.symm (B t))) (hp : Measurable p) :
    Measurable (fun t => planeDensity (B t) (p t)) :=
  (((continuous_directionPairDensity K).measurable.comp hp).mul
    ((measurable_projectiveJac hm hp.fst).pow_const 2)).mul
      ((measurable_projectiveJac hm hp.snd).pow_const 2)

/-- Full pair change of variables (3.7) to (3.11). There is no
absolute continuity assumption on the distribution of the matrix. -/
theorem map_projectiveChange_pair {L : Mat} (hL : L.det = 1) :
    (Π₂).map (Prod.map (projectiveChange hL) (projectiveChange hL)) =
      ((σ).prod σ).withDensity (fun p => ENNReal.ofReal (planeDensity L⁻¹ p)) := by
  have hf : Measurable (projectiveChange hL) :=
    measurable_projectiveChange (L := fun _ => L) (fun _ => hL) measurable_const measurable_id
  have hj : Measurable (fun z => ENNReal.ofReal (projectiveJac L⁻¹ z)) :=
    (measurable_projectiveJac (L := fun _ => L⁻¹) measurable_const measurable_id).ennreal_ofReal
  have hb := (continuous_directionPairDensity K).measurable.ennreal_ofReal
  have h := Measure.map_weighted_square
    (k := fun p => ENNReal.ofReal (directionPairDensity p))
    hf hj hb (map_projectiveChange hL) (by
      intro z w
      have eq := directionPairDensity_change (det_inv_one hL)
        (projectiveChange hL z) (projectiveChange hL w)
      rw [projectiveChange_inv, projectiveChange_inv] at eq
      simp only [eq, ENNReal.ofReal_mul (directionPairDensity_nonneg _),
        ENNReal.ofReal_mul (mul_nonneg (directionPairDensity_nonneg _) (projectiveJac_nonneg _ _))])
  refine h.trans ?_
  congr 1
  funext p
  rw [planeDensity, ENNReal.ofReal_mul (mul_nonneg (directionPairDensity_nonneg _)
    (sq_nonneg _)), ENNReal.ofReal_mul (directionPairDensity_nonneg _),
    ENNReal.ofReal_pow (projectiveJac_nonneg _ _), ENNReal.ofReal_pow (projectiveJac_nonneg _ _)]

set_option maxHeartbeats 500000 in
/-- The joint change for a random determinant-one matrix. The input pair
with law (3.7) must be independent of the base, while the two input
directions need not be independent of each other. -/
theorem map_projectiveChange_joint {T : Type*} [MeasurableSpace T] (μ : Measure T)
    {L : T → Mat} (hL : ∀ t, (L t).det = 1)
    (hm : Measurable (fun t => Matrix.of.symm (L t))) :
    (μ.prod Π₂).map (fun p =>
      (p.1, Prod.map (projectiveChange (hL p.1)) (projectiveChange (hL p.1)) p.2)) =
    (μ.prod ((σ).prod σ)).withDensity
      (fun p => ENNReal.ofReal (planeDensity (L p.1)⁻¹ p.2)) := by
  have hm' := measurable_sl_inv hL hm
  have hd : Measurable (fun p : T × Z × Z => ENNReal.ofReal (planeDensity (L p.1)⁻¹ p.2)) := by
    have hmat : Measurable (fun p : T × Z × Z => Matrix.of.symm (L p.1)⁻¹) :=
      hm'.comp measurable_fst
    exact (measurable_planeDensity hmat measurable_snd).ennreal_ofReal
  refine Measure.map_prod_of_fiber_density (F := fun p : T × Z × Z =>
    Prod.map (projectiveChange (hL p.1)) (projectiveChange (hL p.1)) p.2) ?_ hd ?_
  · exact (measurable_projectiveChange (L := L ∘ Prod.fst) (fun t => hL t.1)
      (hm.comp measurable_fst) measurable_snd.fst).prodMk
      (measurable_projectiveChange (L := L ∘ Prod.fst) (fun t => hL t.1)
      (hm.comp measurable_fst) measurable_snd.snd)
  · exact ae_of_all _ fun t => map_projectiveChange_pair (hL t)

end PriceEntropy

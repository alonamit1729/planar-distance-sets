module

public import Erdos89.PointBound

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def ratioDir (u : Row K) : K := u.2 / u.1
def rootRad (v : K) := (Real.sqrt (1+‖v‖^2) ^ dim K)⁻¹

theorem ratioDir_meas : Measurable (ratioDir (K:=K)) := by unfold ratioDir; fun_prop

theorem ratioDir_cont {u : Row K} (h : u.1 ≠ 0) :
    ContinuousAt ratioDir u := continuous_snd.continuousAt.div continuous_fst.continuousAt h

@[fun_prop] theorem rootRad_cont : Continuous (rootRad (K:=K)) := by
  unfold rootRad
  exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)

theorem rootRad_pos (v : K) : 0 < rootRad v := by unfold rootRad; positivity

theorem rootRad_sq (v : K) : rootRad v ^ 2 = ((1+‖v‖^2)^dim K)⁻¹ := by
  unfold rootRad
  rw [inv_pow,← pow_mul,mul_comm (dim K),pow_mul,Real.sq_sqrt (by positivity)]

theorem rootRad_unit {u : Row K} (hu : rowSq u = 1) (h : u.1 ≠ 0) :
    rootRad (ratioDir u) = ‖u.1‖ ^ dim K := by
  have hp := norm_pos_iff.mpr h
  have he : 1+‖ratioDir u‖^2 = (‖u.1‖^2)⁻¹ := by
    rw [ratioDir,norm_div,div_pow]
    field_simp
    exact hu
  rw [rootRad,he,Real.sqrt_inv,Real.sqrt_sq hp.le,inv_pow,inv_inv]

theorem rootRad_int (K : Type) [RCLike K] :
    Integrable (fun v : K => rootRad v^2) volume := by
  simp only [rootRad_sq]
  have hi := integrable_rpow_neg_one_add_norm_sq (E:=K) (μ:=volume) (r:=2*beta K)
    (show beta K < 2 * beta K by linarith [beta_pos K])
  have he (v : K) : (1+‖v‖^2)^(-(2*beta K)/2) = ((1+‖v‖^2)^dim K)⁻¹ := by
    rw [show -(2*beta K)/2 = -beta K by ring,Real.rpow_neg (by positivity),beta,Real.rpow_natCast]
  simpa only [he] using hi

def angularMass (K : Type) [RCLike K] := ∫⁻ v : K, radial (dim K) v

theorem radial_root (v : K) : radial (dim K) v = ENNReal.ofReal (rootRad v ^ 2) := by
  rw [rootRad_sq,radial]

theorem angularMass_reg (K : Type) [RCLike K] : Regular (angularMass K) := by
  have hp := integral_pos_of_integrable_nonneg_nonzero (rootRad_cont.pow 2) (rootRad_int K)
    (fun _ => sq_nonneg _) (x:=0) (pow_ne_zero _ (rootRad_pos 0).ne')
  unfold angularMass
  simp only [radial_root]
  rw [← ofReal_integral_eq_lintegral_ofReal (rootRad_int K) (Eventually.of_forall fun x =>
    sq_nonneg _)]
  exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩

theorem base_sqrt (z : Mat K) : base z = (Real.sqrt (gram z) ^ dim K)⁻¹ := by
  rw [base,Real.rpow_neg (gram_pos z).le,show beta K/2=1/2*beta K by ring,
    Real.rpow_mul_natCast (gram_pos z).le,Real.sqrt_eq_rpow]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem Angular.lbound {ν : Measure (Row K)} (h : Angular ν) (z : Mat K) :
    ∫⁻ u, ENNReal.ofReal (kernelAt u z) ∂ν ≤ ENNReal.ofReal (base z) := by
  have := h.prob
  have hi := (integrable_const (μ:=ν) (1:ℝ)).mono' (kernelAt_left z).aestronglyMeasurable
    (Eventually.of_forall fun u => kernel_bdd u z)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => (rowKernel_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (h.bound z)

theorem base_column_bound (z : Mat K) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hz : r^2 * a ≤ gram z) : r^dim K * base z ≤ (Real.sqrt a ^ dim K)⁻¹ := by
  have hs := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le] at hs
  have h := pow_le_pow_left₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) hs (dim K)
  rw [mul_pow] at h
  rw [base_sqrt]
  have hp := gram_pos z
  field_simp
  exact h

theorem Angular.nonvertical {ν : Measure (Row K)} (h : Angular ν) :
    ∀ᵐ u ∂ν, u.1 ≠ 0 := by
  have hn : dim K ≠ 0 := by rcases dim_cases K with h | h <;> omega
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply le_bot_iff.mp
  have hl := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α:=ℝ) hn))
  rw [ENNReal.ofReal_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  let z : Mat K := (0,(↑r,0))
  have hb : r^2 * 1 ≤ gram z := by
    simp only [z,gram,rowSq,Prod.fst_zero,Prod.snd_zero,norm_zero,RCLike.norm_ofReal,sq_abs]
    linarith [sq_nonneg ‖area (0:Row K) ((↑r:K),0)‖]
  have hh := base_column_bound z hr zero_lt_one hb
  simp only [Real.sqrt_one,one_pow,inv_one] at hh
  have hu : base z ≤ (r^dim K)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]; exact hh
  refine le_trans ?_ ((h.lbound z).trans (ENNReal.ofReal_le_ofReal hu))
  rw [← setLIntegral_one]
  apply le_trans _ (setLIntegral_le_lintegral (s:={u : Row K | u.1 = 0}) _)
  apply setLIntegral_mono (kernelAt_left z).measurable.ennreal_ofReal
  intro u hu
  change u.1 = 0 at hu
  simp [kernelAt,normalRow,hu,z,rowKernel,rowSq]

def column (r : ℝ) (v : K) : Mat K := ((↑r,0),(↑r*v,0))

theorem base_column {r : ℝ} (hr : 0 < r) (v : K) :
    r^dim K * base (column r v) ≤ rootRad v := by
  apply base_column_bound _ hr (by positivity)
  simp only [gram,rowSq,column,area_apply,zero_mul,mul_zero,sub_zero,norm_zero,norm_mul,
    RCLike.norm_ofReal,mul_pow,sq_abs]
  linarith

theorem kernel_column (r : ℝ) (v : K) (u : Row K) :
    ENNReal.ofReal (kernelAt u (column r v)) =
      radial (dim K) ((↑r:K) * (u.1*v-u.2)) := by
  have he : normalRow u (column r v) = ((↑r:K)*(u.1*v-u.2),0) := by
    ext1 <;> simp [normalRow,column]
    ring
  rw [kernelAt,he,rowKernel,Real.rpow_neg (add_nonneg zero_le_one (rowSq_nn _)),beta,Real.rpow_natCast,radial]
  simp [rowSq]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def ray (r : ℝ) (u : Row K) (v : K) :=
  ENNReal.ofReal (r^dim K * rootRad v) * radial (dim K) ((↑r:K)*(u.1*v-u.2))

theorem ray_meas (r : ℝ) : Measurable (Function.uncurry (ray (K:=K) r)) := by
  unfold Function.uncurry ray radial
  fun_prop

theorem Angular.ray_bound {ν : Measure (Row K)} (h : Angular ν)
    {r : ℝ} (hr : 0 < r) (v : K) :
    ∫⁻ u, ray r u v ∂ν ≤ radial (dim K) v := by
  simp only [ray,← kernel_column]
  rw [lintegral_const_mul _ (kernelAt_left _).measurable.ennreal_ofReal,radial_root]
  refine le_trans (mul_le_mul_right (h.lbound _) _) ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (rootRad_pos v).le),sq,
    mul_right_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (base_column hr v) (rootRad_pos _).le)

theorem Angular.lray {ν : Measure (Row K)} (h : Angular ν)
    {r : ℝ} (hr : 0 < r) (s : Set K) :
    ∫⁻ u, ∫⁻ v in s, ray r u v ∂volume ∂ν ≤ ∫⁻ v in s, radial (dim K) v := by
  have := h.prob
  rw [lintegral_lintegral_swap (ray_meas r).aemeasurable]
  exact lintegral_mono (h.ray_bound hr)

def zoom (r : ℝ) (u : Row K) (x : K) :=
  ratioDir u + ((↑r:K)*u.1)⁻¹*x

theorem zoom_tendsto (u : Row K) (x : K) :
    Tendsto (fun r => zoom r u x) atTop (𝓝 (ratioDir u)) := by
  have ht : Tendsto (fun r : ℝ => (↑r:K)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,RCLike.ofReal_inv,RCLike.ofReal_zero] using
      (RCLike.continuous_ofReal (K:=K)).continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero (𝕜:=ℝ))
  simpa only [zoom,mul_inv,zero_mul,add_zero] using
    (tendsto_const_nhds (x:=ratioDir u)).add ((ht.mul (tendsto_const_nhds
      (x:=u.1⁻¹))).mul (tendsto_const_nhds (x:=x)))

theorem zoom_volume {r : ℝ} (hr : 0 < r) {u : Row K} (hu : u.1 ≠ 0) :
    MeasurePreserving (zoom r u)
      (ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) • volume) volume := by
  have h := (measurePreserving_add_left (volume : Measure K) (ratioDir u)).comp
    (mul_preserves ((↑r:K)*u.1)⁻¹ (inv_ne_zero (mul_ne_zero
      (RCLike.ofReal_ne_zero.mpr hr.ne') hu)))
  rwa [norm_inv,norm_mul,RCLike.norm_ofReal,abs_of_pos hr] at h

theorem zoom_ray {r : ℝ} (hr : 0 < r) {u : Row K} (hu : u.1 ≠ 0) (x : K) :
    ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) * ray r u (zoom r u x) =
      ENNReal.ofReal (((‖u.1‖^dim K)⁻¹)*rootRad (zoom r u x)) * radial (dim K) x := by
  have hn : (↑r:K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  have he : (↑r:K)*(u.1*zoom r u x-u.2) = x := by
    unfold zoom ratioDir
    field_simp
    ring
  rw [ray,he,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [inv_pow,mul_pow]
  field_simp

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem zoom_tendsto_ray {u : Row K} (hu : rowSq u = 1) (hn : u.1 ≠ 0)
    {s : Set K} (hs : IsOpen s) (hm : ratioDir u ∈ s) (x : K) :
    Tendsto (fun r : ℝ => ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) *
      s.indicator (ray r u) (zoom r u x)) atTop (𝓝 (radial (dim K) x)) := by
  have hh := (tendsto_const_nhds (x:=(‖u.1‖^dim K)⁻¹)).mul
    ((rootRad_cont.tendsto _).comp (zoom_tendsto u x))
  rw [rootRad_unit hu hn,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))] at hh
  have ht := ENNReal.Tendsto.mul_const (b:=radial (dim K) x) (ENNReal.tendsto_ofReal hh)
    (Or.inl (by simp))
  rw [ENNReal.ofReal_one,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(zoom_tendsto u x).eventually (hs.mem_nhds hm)]
    with r hr hr'
  rw [indicator_of_mem hr',zoom_ray hr hn]
  rfl

theorem ray_lower {u : Row K} (hu : rowSq u = 1) (hn : u.1 ≠ 0)
    {s : Set K} (hs : IsOpen s) (hm : ratioDir u ∈ s) :
    angularMass K ≤ liminf (fun r => ∫⁻ v in s, ray r u v) atTop := by
  let f := fun (r : ℝ) (x : K) => ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) *
      s.indicator (ray r u) (zoom r u x)
  have hf (r : ℝ) : Measurable (s.indicator (ray r u)) :=
    ((ray_meas r).comp (measurable_const.prodMk measurable_id)).indicator hs.measurableSet
  have hz (r : ℝ) : Measurable (zoom r u) := by unfold zoom; fun_prop
  have he : ∀ᶠ r in atTop, (∫⁻ x, f r x) = ∫⁻ v in s, ray r u v := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [← lintegral_indicator hs.measurableSet,← (zoom_volume hr hn).lintegral_comp (hf r),
      lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ (show Measurable (fun x => s.indicator (ray r u) (zoom r u x)) from (hf r).comp (hz r))]
  rw [← liminf_congr he]
  refine le_trans ?_ (lintegral_liminf_le (f:=f)
    (fun r => measurable_const.mul ((hf r).comp (hz r))))
  exact lintegral_mono (fun x => (zoom_tendsto_ray hu hn hs hm x).liminf_eq.ge)

theorem Angular.ratio_open {ν : Measure (Row K)} (h : Angular ν)
    {s : Set K} (hs : IsOpen s) :
    angularMass K * ν.map ratioDir s ≤ ∫⁻ v in s, radial (dim K) v := by
  have := h.prob
  rw [Measure.map_apply ratioDir_meas hs.measurableSet,← setLIntegral_const,
    ← lintegral_indicator (ratioDir_meas hs.measurableSet)]
  have hm (r : ℝ) : Measurable (fun u : Row K => ∫⁻ v in s, ray r u v) :=
    (ray_meas r).lintegral_prod_right
  refine le_trans ?_ ((lintegral_liminf_le (μ:=ν) (u:=atTop) hm).trans
    (le_trans (liminf_le_limsup (f:=atTop)) (limsup_le_of_le (h:=?_))))
  · refine lintegral_mono_ae ?_
    filter_upwards [h.unit,h.nonvertical] with u hu hn
    by_cases hx : ratioDir u ∈ s
    · rw [indicator_of_mem (mem_preimage.mpr hx)]
      exact ray_lower hu hn hs hx
    rw [indicator_of_notMem (show u ∉ ratioDir ⁻¹' s from hx)]
    exact bot_le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact h.lray hr s

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def dirMass (K : Type) [RCLike K] : Measure K :=
  volume.withDensity (radial (dim K))

def standardDir (K : Type) [RCLike K] : Measure K :=
  (angularMass K)⁻¹ • dirMass K

theorem dirMass_univ (K : Type) [RCLike K] : dirMass K univ = angularMass K := by
  rw [dirMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

instance dirMass_fin (K : Type) [RCLike K] : IsFiniteMeasure (dirMass K) :=
  ⟨by rw [dirMass_univ]; exact (angularMass_reg K).2⟩

instance standardDir_prob (K : Type) [RCLike K] : IsProbabilityMeasure (standardDir K) :=
  ⟨by rw [standardDir,Measure.smul_apply,smul_eq_mul,dirMass_univ,
    ENNReal.inv_mul_cancel (angularMass_reg K).1.ne' (angularMass_reg K).2.ne]⟩

theorem Angular.standard {ν : Measure (Row K)} (h : Angular ν) :
    ν.map ratioDir = standardDir K := by
  have := h.prob
  have := map_prob h.prob ratioDir_meas
  apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
  refine Measure.le_iff.mpr (fun s _ => ?_)
  rw [s.measure_eq_iInf_isOpen (standardDir K)]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU =>
    (measure_mono hs).trans ?_
  rw [standardDir,Measure.smul_apply,smul_eq_mul,dirMass,withDensity_apply _ hU.measurableSet]
  have hh := mul_le_mul_right (h.ratio_open hU) (angularMass K)⁻¹
  rwa [ENNReal.inv_mul_cancel_left (angularMass_reg K).1.ne' (angularMass_reg K).2.ne] at hh

def joinWt (u v : Row K) : ℝ := ‖area u v‖^(2 * dim K)
def unitDir (s : K) : Row K := (Real.sqrt (1+‖s‖^2))⁻¹ • ((1,s) : Row K)
def slopeWt (z : Row K) := joinWt (unitDir z.1) (unitDir z.2)

theorem unitDir_sq (s : K) : rowSq (unitDir s) = 1 := by
  rw [unitDir,rowSq_smul,inv_pow,Real.sq_sqrt (by positivity)]
  simp only [rowSq,norm_one,one_pow]
  exact inv_mul_cancel₀ (by positivity)

theorem ratio_unitDir (s : K) : ratioDir (unitDir s) = s := by
  have hp : 0 < Real.sqrt (1+‖s‖^2) := by positivity
  simp only [ratioDir,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,
    mul_one,RCLike.ofReal_inv]
  have hn := RCLike.ofReal_ne_zero (K:=K) |>.mpr hp.ne'
  field_simp

@[fun_prop] theorem unitDir_cont : Continuous (unitDir (K:=K)) := by
  have hh : Continuous (fun s : K => (Real.sqrt (1+‖s‖^2))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  exact hh.smul (continuous_const.prodMk continuous_id)

@[fun_prop] theorem slopeWt_cont : Continuous (slopeWt (K:=K)) := by
  unfold slopeWt joinWt
  simp only [area_apply]
  have hs : Continuous (fun z : Row K => unitDir z.1) := unitDir_cont.comp continuous_fst
  have ht : Continuous (fun z : Row K => unitDir z.2) := unitDir_cont.comp continuous_snd
  exact ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)).norm.pow _

theorem joinWt_nn (u v : Row K) : 0 ≤ joinWt u v := pow_nonneg (norm_nonneg _) _

theorem joinWt_le {u v : Row K} (hu : rowSq u = 1) (hv : rowSq v = 1) :
    joinWt u v ≤ 1 := by
  have h := turn_size u v
  rw [hu,hv,one_mul,rowSq,turn_snd] at h
  have hh : ‖area u v‖ ≤ 1 := by nlinarith [sq_nonneg ‖(turn u v).1‖]
  exact pow_le_one₀ (norm_nonneg _) hh

theorem slopeWt_le (z : Row K) : slopeWt z ≤ 1 :=
  joinWt_le (unitDir_sq _) (unitDir_sq _)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem slopeWt_formula (z : Row K) :
    slopeWt z = ‖z.1-z.2‖^(2*dim K) * (rootRad z.1 ^ 2 * rootRad z.2 ^ 2) := by
  let a := (Real.sqrt (1+‖z.1‖^2))⁻¹
  let b := (Real.sqrt (1+‖z.2‖^2))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : area (unitDir z.1) (unitDir z.2) = (a:K)*(b:K)*(z.2-z.1) := by
    simp only [area_apply,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,a,b]
    ring
  rw [slopeWt,joinWt,he,norm_mul,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,
    abs_of_pos ha,abs_of_pos hb,norm_sub_rev,mul_pow,mul_pow]
  rw [mul_comm 2 (dim K),pow_mul a,pow_mul b]
  simp only [a,b,inv_pow,rootRad]
  ring

theorem slopeWt_enn (z : Row K) :
    ENNReal.ofReal (slopeWt z) = jac z.1 z.2 *
      (radial (dim K) z.1 * radial (dim K) z.2) := by
  rw [slopeWt_formula,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),
    jac,radial_root,radial_root]

theorem radial_double (s : K) :
    radial (2*dim K) s = radial (dim K) s ^ 2 := by
  rw [radial,radial,mul_comm 2,pow_mul,← inv_pow,ENNReal.ofReal_pow (by positivity)]

def pairLaw (μ : Measure K) (a : ℝ) :=
  (μ.prod μ).withDensity (fun z => ENNReal.ofReal (a * slopeWt z))

def pairFactor (K : Type) [RCLike K] :=
  ENNReal.ofReal (beta K+1) * ((angularMass K)⁻¹ * (angularMass K)⁻¹)

theorem pairFactor_reg (K : Type) [RCLike K] : Regular (pairFactor K) := by
  have hr := (angularMass_reg K).inv
  exact Regular.mul ⟨ENNReal.ofReal_pos.mpr (by linarith [beta_pos K]),ENNReal.ofReal_lt_top⟩
    (hr.mul hr)

theorem pair_standard (K : Type) [RCLike K] :
    pairLaw (standardDir K) (beta K+1) = reference K (pairFactor K) := by
  have hr : Measurable (radial (K:=K) (dim K)) := by unfold radial; fun_prop
  have hm : Measurable (fun z : Row K => ENNReal.ofReal ((beta K+1)*slopeWt z)) :=
    (measurable_const.mul slopeWt_cont.measurable).ennreal_ofReal
  unfold pairLaw standardDir
  rw [Measure.prod_smul_left,Measure.prod_smul_right,dirMass,prod_withDensity hr hr,
    withDensity_smul_measure,withDensity_smul_measure,
    ← withDensity_mul _ (show Measurable (fun z : Row K => radial (dim K) z.1 * radial (dim K) z.2) from (hr.comp measurable_fst).mul (hr.comp measurable_snd)) hm,
    ← withDensity_smul' _ _ (angularMass_reg K).inv.2.ne,
    ← withDensity_smul' _ _ (angularMass_reg K).inv.2.ne]
  unfold reference
  apply withDensity_congr_ae
  filter_upwards with z
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,slopePair,pairFactor,
    ENNReal.ofReal_mul (show 0 ≤ beta K+1 by linarith [beta_pos K]),slopeWt_enn,radial_double]
  ring

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem weak_of_integrals {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {m : ℕ → Measure X} {μ : Measure X}
    (hm : ∀ i, IsProbabilityMeasure (m i))
    (h : ∀ f : BoundedContinuousFunction X ℝ,
      Tendsto (fun i => ∫ x, f x ∂m i) atTop (𝓝 (∫ x, f x ∂μ))) :
    Weak atTop m μ := by
  have hp : IsProbabilityMeasure μ := by
    have ht := h 1
    have : ∀ i, IsProbabilityMeasure (m i) := hm
    change Tendsto (fun i => ∫ _ : X, (1:ℝ) ∂m i) atTop (𝓝 (∫ _ : X, (1:ℝ) ∂μ)) at ht
    simp only [integral_const,smul_eq_mul,mul_one,
      probReal_univ] at ht
    exact ⟨(ENNReal.toReal_eq_one_iff _).mp (tendsto_nhds_unique ht tendsto_const_nhds)⟩
  exact ⟨hm,hp,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h⟩

theorem pair_integral (μ : Measure K) {a : ℝ} (ha : 0 ≤ a) (f : Row K → ℝ) :
    ∫ z, f z ∂pairLaw μ a = a * ∫ z, slopeWt z * f z ∂μ.prod μ := by
  have hm : Measurable (fun z : Row K => ENNReal.ofReal (a*slopeWt z)) :=
    (measurable_const.mul slopeWt_cont.measurable).ennreal_ofReal
  rw [pairLaw,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg ha (show 0 ≤ slopeWt z from joinWt_nn _ _)),smul_eq_mul,mul_assoc]

theorem Weak.pair {μ : ℕ → Measure K} {P : Measure K} (h : Weak atTop μ P)
    {a : ℕ → ℝ} {b : ℝ} (ha : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop (𝓝 b))
    (hp : ∀ i, IsProbabilityMeasure (pairLaw (μ i) (a i))) :
    Weak atTop (fun i => pairLaw (μ i) (a i)) (pairLaw P b) := by
  apply weak_of_integrals hp
  intro f
  have hb := ge_of_tendsto ht (Eventually.of_forall ha)
  have hf (z : Row K) : ‖slopeWt z * f z‖ ≤ ‖f‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ slopeWt z from joinWt_nn _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (slopeWt_le _)).trans (f.norm_coe_le_norm _)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => slopeWt z * f z)
    (slopeWt_cont.mul f.continuous) ‖f‖ hf
  simp only [pair_integral _ (ha _),pair_integral _ hb]
  exact ht.mul ((h.prod h).test F)

theorem Weak.test_on_unit {μ : ℕ → Measure (Row K)} {P : Measure (Row K)}
    (h : Weak atTop μ P) (hu : ∀ i, ∀ᵐ z ∂μ i, rowSq z = 1)
    {f : Row K → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ z, f z ∂μ i) atTop (𝓝 (∫ z, f z ∂P)) := by
  obtain ⟨C,hC⟩ := (unit_compact K).exists_bound_of_continuousOn hf.continuousOn
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC (1,0) (by simp [rowSq]))
  let g := fun z => max (-C) (min C (f z))
  have hg : Continuous g := continuous_const.max (continuous_const.min hf)
  have hb (z : Row K) : ‖g z‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have he (q : Measure (Row K)) (hu' : ∀ᵐ z ∂q, rowSq z = 1) :
      (∫ z, g z ∂q) = ∫ z, f z ∂q := by
    apply integral_congr_ae
    filter_upwards [hu'] with z hz
    have hh := abs_le.mp (hC z hz)
    exact (congrArg (max (-C)) (min_eq_right hh.2)).trans (max_eq_right hh.1)
  have ht : Tendsto (fun i => ∫ z, g z ∂μ i) atTop (𝓝 (∫ z, g z ∂P)) :=
    h.test (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hb)
  have hP : ∀ᵐ z ∂P, rowSq z = 1 := h.support (unit_compact K).isClosed (Eventually.of_forall hu)
  simpa only [he _ hP,he _ (hu _)] using ht

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def VolumeTest.value (T : VolumeTest K) (s : K) := T.gain (unitDir s)

def SharpTests (m : ℕ → Measure K) :=
  ∀ T : VolumeTest K, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∫ s, T.value s ∂m i ≤ ε

theorem SharpTests.angular {m : ℕ → Measure K}
    (h : SharpTests m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : Measure (Row K)} (hw : Weak atTop (fun i => (m (φ i)).map unitDir) P) :
    Angular P := by
  have hu (i : ℕ) : ∀ᵐ z ∂(m (φ i)).map unitDir, rowSq z = 1 := by
    rw [ae_map_iff unitDir_cont.measurable.aemeasurable (unit_compact K).measurableSet]
    exact Eventually.of_forall unitDir_sq
  refine ⟨hw.limit,hw.support (unit_compact K).isClosed (Eventually.of_forall hu),?_⟩
  intro T
  by_contra! hpos
  have hl := hw.test_on_unit hu T.gain_cont
  have hn := hφ.eventually (h T _ (half_pos hpos))
  obtain ⟨i,hi,hi'⟩ := (hn.and (hl.eventually_const_lt (half_lt_self hpos))).exists
  rw [integral_map unitDir_cont.measurable.aemeasurable T.gain_cont.aestronglyMeasurable] at hi'
  exact hi'.not_ge hi

theorem SharpTests.converge {m : ℕ → Measure K} (h : SharpTests m)
    (hp : ∀ i, IsProbabilityMeasure (m i)) :
    Weak atTop m (standardDir K) := by
  refine ⟨hp,inferInstance,tendsto_of_subseq_tendsto ?_⟩
  intro ns hns
  obtain ⟨P,ms,hms,hw⟩ := weak_subseq
    (fun i => map_prob (hp (ns i)) unitDir_cont.measurable) (unit_compact K) (by
      intro i
      simp only [mem_ofPred_eq]
      rw [ae_map_iff unitDir_cont.measurable.aemeasurable (unit_compact K).measurableSet]
      exact Eventually.of_forall unitDir_sq)
  have ha := h.angular (hns.comp hms.tendsto_atTop) hw
  have hl := hw.map ratioDir_meas (ha.nonvertical.mono fun _ hx => ratioDir_cont hx)
  have he : ratioDir ∘ unitDir (K:=K) = id := funext ratio_unitDir
  simp only [Function.comp_apply,Measure.map_map ratioDir_meas unitDir_cont.measurable,he,
    Measure.map_id,ha.standard] at hl
  exact ⟨ms,hl.tendsto⟩

theorem SharpTests.pair_limit {m μ : ℕ → Measure K} (h : SharpTests m)
    (hp : ∀ i, IsProbabilityMeasure (m i)) (hp' : ∀ i, IsProbabilityMeasure (μ i))
    (hb : Below atTop m μ) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ht : Tendsto a atTop (𝓝 (beta K+1)))
    (hm : ∀ i, IsProbabilityMeasure (pairLaw (μ i) (a i))) :
    Weak atTop (fun i => pairLaw (μ i) (a i)) (reference K (pairFactor K)) := by
  rw [← pair_standard]
  exact ((h.converge hp).of_below hb hp').pair ha ht hm

end Erdos89.Pencil

end

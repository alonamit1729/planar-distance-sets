module

public import Erdos89.SharpIntegral

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem rowSq_ge (x : Row K) : ‖x‖^2 ≤ rowSq x := by
  rw [Prod.norm_def,rowSq]
  rcases le_total ‖x.1‖ ‖x.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem gram_ge (z : Mat K) : ‖z‖^2 ≤ gram z := by
  rw [Prod.norm_def,gram]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    linarith [rowSq_ge z.2,rowSq_nn z.1,sq_nonneg ‖area z.1 z.2‖]
  rw [max_eq_left h]
  linarith [rowSq_ge z.1,rowSq_nn z.2,sq_nonneg ‖area z.1 z.2‖]

theorem unit_compact (K : Type) [RCLike K] : IsCompact {u : Row K | rowSq u = 1} := by
  refine (isCompact_closedBall (0 : Row K) 1).of_isClosed_subset
    (isClosed_eq rowSq_cont continuous_const) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  change rowSq x = 1 at hx
  nlinarith [rowSq_ge x]

theorem kernel_bdd (u : Row K) (z : Mat K) : ‖kernelAt u z‖ ≤ 1 := by
  rw [kernelAt,Real.norm_eq_abs,abs_of_pos (rowKernel_pos _)]
  exact rowKernel_le _

def capture (f : Mat K → ℝ) (u : Row K) := ∫ z, f z * kernelAt u z

theorem capture_int {f : Mat K → ℝ} (hi : Integrable f volume) (u : Row K) :
    Integrable (fun z => f z * kernelAt u z) volume := by
  simpa only [mul_comm] using hi.bdd_mul (kernelAt_right u).aestronglyMeasurable
    (Eventually.of_forall (kernel_bdd u))

theorem capture_cont {f : Mat K → ℝ} (hi : Integrable f volume) :
    Continuous (capture f) := by
  rw [continuous_iff_seqContinuous]
  intro s a ha
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (capture_int hi (s n)).aestronglyMeasurable) hi.norm
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bdd _ _)
  filter_upwards with z
  exact tendsto_const_nhds.mul (((kernelAt_left z).tendsto _).comp ha)

structure VolumeTest (K : Type) [RCLike K] where
  v : Mat K → ℝ
  cont : Continuous v
  supp : HasCompactSupport v
  nn : ∀ z, 0 ≤ v z
  pos : 0 < v 0

namespace VolumeTest

variable (T : VolumeTest K)

def mass := ∫ z, T.v z ^ 4
def signal := capture (fun z => T.v z ^ 3)

theorem integrable_pow {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun z => T.v z ^ n) volume :=
  (T.cont.pow n).integrable_of_hasCompactSupport
    (T.supp.comp_left (g := fun x => x^n) (zero_pow hn))

theorem mass_pos : 0 < T.mass :=
  integral_pos_of_integrable_nonneg_nonzero (T.cont.pow 4) (T.integrable_pow (by decide))
    (fun _ => pow_nonneg (T.nn _) _) (pow_ne_zero _ T.pos.ne')

theorem signal_pos (u : Row K) : 0 < T.signal u :=
  integral_pos_of_integrable_nonneg_nonzero ((T.cont.pow 3).mul (kernelAt_right u))
    (capture_int (T.integrable_pow (by decide)) u)
    (fun _ => mul_nonneg (pow_nonneg (T.nn _) _) (rowKernel_pos _).le)
    (mul_ne_zero (pow_ne_zero _ T.pos.ne') (rowKernel_pos _).ne')

@[fun_prop] theorem signal_cont : Continuous T.signal :=
  capture_cont (T.integrable_pow (by decide))

def gain (u : Row K) := Real.log (T.signal u) -
  3/4 * Real.log T.mass - 1/4 * Real.log (jointMass K)

@[fun_prop] theorem gain_cont : Continuous T.gain :=
  ((T.signal_cont.log (fun u => (T.signal_pos u).ne')).sub continuous_const).sub continuous_const

end VolumeTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def crop (N : ℕ) (z : Mat K) := min 1 (max 0 ((N:ℝ)+1-gram z))

@[fun_prop] theorem crop_cont (N : ℕ) : Continuous (crop (K:=K) N) := by
  unfold crop
  fun_prop

theorem crop_supp (N : ℕ) : HasCompactSupport (crop (K:=K) N) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (N+2 : ℝ))
  intro z hz
  rw [mem_closedBall,dist_zero_right,not_le] at hz
  have h : N+1-gram z ≤ 0 := by nlinarith [gram_ge z, Nat.cast_nonneg (α:=ℝ) N]
  simp [crop,max_eq_left h]

theorem crop_bounds (N : ℕ) (z : Mat K) : crop N z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem crop_eq {N : ℕ} {z : Mat K} (h : gram z ≤ N) : crop N z = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

theorem crop_eq_on {φ : Mat K → ℝ} (hφ : HasCompactSupport φ) :
    ∀ᶠ N : ℕ in atTop, ∀ z, φ z ≠ 0 → crop N z = 1 := by
  obtain ⟨C,hC⟩ := hφ.isCompact.exists_bound_of_continuousOn gram_cont.continuousOn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN z hz
  exact crop_eq ((le_trans (le_abs_self _) (hC z (subset_tsupport _ hz))).trans hN)

theorem crop_integral (N : ℕ) {u : Row K} (hu : rowSq u = 1) :
    capture (fun z => (base z * crop N z)^3) u =
    capture (fun z => (base z * crop N z)^3) ((1,0) : Row K) := by
  let f := fun z : Mat K => (base z * crop N z)^3 * rowKernel z.2
  have hf : Continuous f := by unfold f; fun_prop
  have he : ∫ z, f (turnMat u z) = ∫ z, f z := by
    rw [← integral_map (turnMat_preserves hu).measurable.aemeasurable hf.aestronglyMeasurable,
      (turnMat_preserves hu).map_eq]
  simpa only [capture,f,base,crop,turn_invariant hu,turnMat_snd,kernelAt,normalRow,
    one_smul,zero_smul,sub_zero] using he

theorem captured_limit (K : Type) [RCLike K] :
    Tendsto (fun N => capture (fun z : Mat K => (base z * crop N z)^3) (1,0))
      atTop (𝓝 (jointMass K)) := by
  let u : Row K := (1,0)
  have hu : rowSq u = 1 := by simp [rowSq,u]
  rw [← (unit_norm hu).2]
  apply tendsto_integral_of_dominated_convergence _ _ (unit_norm hu).1
  · intro N
    filter_upwards with z
    have hb := base_pos z
    have hc := crop_bounds N z
    have hk : 0 < kernelAt u z := rowKernel_pos _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (pow_nonneg (mul_nonneg hb.le hc.1) _) hk.le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hb.le hc.1)
      (mul_le_of_le_one_right hb.le hc.2) _) hk.le
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (gram z))]
      with N hN
    simp only [crop_eq (N:=N) (z:=z) hN,mul_one,u]
  intro N
  exact (show Continuous
    (fun z => (base z * crop N z)^3 * kernelAt u z) by fun_prop).aestronglyMeasurable

theorem capture_crop {φ : Mat K → ℝ} (hφ : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, crop N (0 : Mat K) = 1 ∧ (∀ z, φ z ≠ 0 → crop N z = 1) ∧
      ∀ u : Row K, rowSq u = 1 →
      jointMass K - ε ≤ capture (fun z => (base z * crop N z)^3) u := by
  obtain ⟨N,h₀,h₁,h₂⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (gram (0 : Mat K)))).and ((crop_eq_on hφ).and
      ((captured_limit K).eventually (lt_mem_nhds (sub_lt_self _ hε))))).exists
  exact ⟨N,crop_eq h₀,h₁,fun u hu => (crop_integral N hu).symm ▸ le_of_lt h₂⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

structure BumpTest (K : Type) [RCLike K] where
  φ : Mat K → ℝ
  cont : Continuous φ
  supp : HasCompactSupport φ
  bounds : ∀ z, φ z ∈ Icc (0:ℝ) 1

namespace BumpTest

variable (B : BumpTest K)

def tilt (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : crop N (0 : Mat K) = 1) :
    VolumeTest K where
  v z := base z * (crop N z + t * B.φ z)
  cont := base_cont.mul ((crop_cont N).add (continuous_const.mul B.cont))
  supp := by
    have hs : HasCompactSupport (fun z => t * B.φ z) :=
      B.supp.comp_left (g:=fun x => t*x) (mul_zero t)
    exact HasCompactSupport.mul_left ((crop_supp N).add hs)
  nn z := mul_nonneg (base_pos _).le
    (add_nonneg (crop_bounds N _).1 (mul_nonneg ht.le (B.bounds z).1))
  pos := mul_pos (base_pos _) (add_pos_of_pos_of_nonneg (by rw [hN]; norm_num)
    (mul_nonneg ht.le (B.bounds _).1))

def testFn (z : Mat K) := base z ^ 3 * B.φ z

def moment := ∫ z, B.testFn z * base z

def response := capture B.testFn

@[fun_prop] theorem cont_test : Continuous B.testFn := (base_cont.pow _).mul B.cont

theorem supp_test : HasCompactSupport B.testFn := HasCompactSupport.mul_left B.supp

theorem test_int : Integrable B.testFn volume :=
  B.cont_test.integrable_of_hasCompactSupport B.supp_test

theorem test_nn (z : Mat K) : 0 ≤ B.testFn z :=
  mul_nonneg (pow_nonneg (base_pos _).le _) (B.bounds _).1

theorem moment_int : Integrable (fun z => B.testFn z * base z) volume :=
  (B.cont_test.mul base_cont).integrable_of_hasCompactSupport B.supp_test.mul_right

theorem response_bounds {u : Row K} (hu : rowSq u = 1) :
    B.response u ∈ Icc (0:ℝ) (jointMass K) := by
  refine ⟨integral_nonneg (fun z => mul_nonneg (B.test_nn _) (rowKernel_pos _).le),?_⟩
  rw [← (unit_norm hu).2]
  exact integral_mono (capture_int B.test_int u) (unit_norm hu).1 (fun z =>
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (base_pos _).le _) (B.bounds _).2)
      (rowKernel_pos _).le)

private theorem fourth_bound {a b t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) (hle : t ≤ 1) :
    (a + t*b)^4 ≤ (1+11*t^2) + 4*t*b := by
  have hp := mul_nonneg ht.le hb.1
  have hs : t*b ≤ t := mul_le_of_le_one_right ht.le hb.2
  have h₁ : (t*b)^2 ≤ t^2 := pow_le_pow_left₀ hp hs _
  have h₂ : (t*b)^3 ≤ t^2 := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (sq_nonneg _) (hs.trans hle)).trans h₁
  have h₃ : (t*b)^4 ≤ t^2 := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hp _) (hs.trans hle)).trans h₂
  have h := pow_le_pow_left₀ (add_nonneg ha.1 hp) (add_le_add_left ha.2 (t*b)) 4
  linarith only [h,h₁,h₂,h₃]

theorem tilt_mass {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) {N : ℕ}
    (hN : crop N (0 : Mat K) = 1) :
    (B.tilt t ht N hN).mass ≤ (1+11*t^2) * jointMass K + 4*t*B.moment := by
  rw [← (base_norm K).2,moment,← integral_const_mul,← integral_const_mul,
    ← integral_add ((base_norm K).1.const_mul _) (B.moment_int.const_mul _)]
  refine integral_mono ((B.tilt t ht N hN).integrable_pow (by decide))
    (((base_norm K).1.const_mul _).add (B.moment_int.const_mul _)) ?_
  intro z
  simp only [tilt,testFn,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left
    (fourth_bound (crop_bounds N z) (B.bounds z) ht hle) (pow_nonneg (base_pos z).le 4)]

theorem tilt_signal {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : crop N (0 : Mat K) = 1)
    (hc : ∀ z, B.φ z ≠ 0 → crop N z = 1) (u : Row K) :
    capture (fun z => (base z * crop N z)^3) u + 3*t*B.response u ≤
      (B.tilt t ht N hN).signal u := by
  have hi : Integrable (fun z : Mat K => (base z * crop N z)^3) volume :=
    by
      apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
      refine HasCompactSupport.intro (crop_supp (K:=K) N).isCompact ?_
      intro z hz
      have h0 : crop N z = 0 := by
        by_contra h
        exact hz (subset_tsupport _ h)
      simp [h0]
  have hj := (capture_int B.test_int u).const_mul (3*t)
  rw [response,capture,capture,← integral_const_mul,← integral_add (capture_int hi u) hj]
  refine integral_mono ((capture_int hi u).add hj)
    (capture_int ((B.tilt t ht N hN).integrable_pow (by decide)) u) ?_
  intro z
  simp only [tilt,testFn]
  by_cases hz : B.φ z = 0
  · simp [hz]
  rw [hc _ hz]
  have hp := mul_nonneg ht.le (B.bounds z).1
  have h : 1 + 3*t*B.φ z ≤ (1+t*B.φ z)^3 := by
    linarith only [sq_nonneg (t*B.φ z),pow_nonneg hp 3]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (pow_nonneg (base_pos z).le 3)) (show 0 ≤ kernelAt u z from (rowKernel_pos _).le)]

end BumpTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem log_shift_lower {x s : ℝ} (hs : -(1:ℝ)/2 ≤ s) (hx : 1+s ≤ x) :
    s - 2*s^2 ≤ Real.log x := by
  have hp : 0 < 1+s := by linarith only [hs]
  refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos hp).trans (Real.log_le_log hp hx))
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [sub_mul,sub_mul,inv_mul_cancel₀ hp.ne']
  linarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 2*s+1 by linarith only [hs])]

theorem signal_log_lower {x m J t : ℝ} (hJ : 0 < J) (hx : 0 < x)
    (hm : m ∈ Icc (0:ℝ) J) (ht : 0 < t) (hle : t ≤ 1/4)
    (h : J-t^2*J+3*t*m ≤ x) :
    3*t*(m/J) - 19*t^2 ≤ Real.log x - Real.log J := by
  have hp : 0 ≤ m/J := div_nonneg hm.1 hJ.le
  have hq : m/J ≤ 1 := (div_le_one hJ).mpr hm.2
  let s := 3*t*(m/J)-t^2
  have h₁ : -3*t ≤ s := by
    unfold s
    nlinarith [mul_nonneg ht.le hp]
  have h₂ : s ≤ 3*t := by
    unfold s
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hq)]
  have h₃ : -(1:ℝ)/2 ≤ s := by
    unfold s
    nlinarith [mul_nonneg ht.le hp]
  have h₄ : 1+s ≤ x/J := by
    rw [le_div_iff₀ hJ]
    unfold s
    field_simp
    linarith only [h]
  rw [← Real.log_div hx.ne' hJ.ne']
  refine le_trans ?_ (log_shift_lower h₃ h₄)
  have ht₂ : s^2 ≤ 9*t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  unfold s at *
  linarith only [ht₂]

theorem mass_log_upper {x n J t : ℝ} (hJ : 0 < J) (hx : 0 < x)
    (h : x ≤ (1+11*t^2)*J+4*t*n) :
    Real.log x - Real.log J ≤ 11*t^2 + 4*t*(n/J) := by
  rw [← Real.log_div hx.ne' hJ.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hJ)).trans ?_
  field_simp
  linarith only [h]

theorem BumpTest.variation (B : BumpTest K) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1/4) :
    ∃ T : VolumeTest K, ∀ u : Row K, rowSq u = 1 →
      3*t*((B.response u-B.moment) / jointMass K) - 28*t^2 ≤ T.gain u := by
  have hJ := joint_pos K
  obtain ⟨N,hN,hc,hb⟩ := capture_crop B.supp (mul_pos (sq_pos_of_pos ht) hJ)
  let T := B.tilt t ht N hN
  refine ⟨T,fun u hu => ?_⟩
  have h₁ := signal_log_lower hJ (T.signal_pos u) (B.response_bounds hu) ht hle
    ((add_le_add_left (hb _ hu) _).trans (B.tilt_signal ht hN hc u))
  have h₂ := mass_log_upper hJ T.mass_pos (B.tilt_mass ht (by linarith) hN)
  rw [VolumeTest.gain,sub_div]
  linarith only [h₁,h₂,sq_nonneg t]

theorem uniform_test (K : Type) [RCLike K] {ε : ℝ} (hε : 0 < ε) :
    ∃ T : VolumeTest K, ∀ u, rowSq u = 1 → -ε ≤ T.gain u := by
  let B : BumpTest K := ⟨fun _ => 0,continuous_const,HasCompactSupport.zero,
    fun _ => ⟨le_rfl,zero_le_one⟩⟩
  let t := min (1/4 : ℝ) (ε/28)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨T,hT⟩ := B.variation ht (min_le_left _ _)
  have h : 28*t^2 ≤ ε := by
    nlinarith [show t ≤ 1/4 from min_le_left _ _, show t ≤ ε/28 from min_le_right _ _]
  refine ⟨T,fun u hu => le_trans ?_ (hT u hu)⟩
  have hm : B.moment = 0 := by simp [B,BumpTest.moment,BumpTest.testFn]
  have hr := div_nonneg (B.response_bounds hu).1 (joint_pos K).le
  rw [hm,sub_zero]
  linarith only [h,mul_nonneg ht.le hr]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

structure Angular (ν : Measure (Row K)) : Prop where
  prob : IsProbabilityMeasure ν
  unit : ∀ᵐ u ∂ν, rowSq u = 1
  tests : ∀ T : VolumeTest K, ∫ u, T.gain u ∂ν ≤ 0

def kbar (ν : Measure (Row K)) (z : Mat K) := ∫ u, kernelAt u z ∂ν

theorem kbar_cont (ν : Measure (Row K)) [IsFiniteMeasure ν] :
    Continuous (kbar ν) := by
  rw [continuous_iff_seqContinuous]
  intro s a ha
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (kernelAt_left (s n)).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => kernel_bdd _ _)
  filter_upwards with u
  exact ((kernelAt_right u).tendsto _).comp ha

theorem unit_integrable {ν : Measure (Row K)} [IsFiniteMeasure ν]
    (hu : ∀ᵐ u ∂ν, rowSq u = 1) {f : Row K → ℝ} (hf : Continuous f) :
    Integrable f ν := by
  obtain ⟨C,hC⟩ := (unit_compact K).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hu.mono fun u h => hC _ h)

theorem Angular.moment_bound {ν : Measure (Row K)} (h : Angular ν) (B : BumpTest K) :
    ∫ u, B.response u ∂ν ≤ B.moment := by
  have := h.prob
  have hi : Integrable B.response ν := unit_integrable h.unit (capture_cont B.test_int)
  by_contra! hlt
  let a := ((∫ u, B.response u ∂ν)-B.moment)/jointMass K
  have ha : 0 < a := div_pos (sub_pos.mpr hlt) (joint_pos K)
  let t := min (1/4:ℝ) (a/28)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨T,hT⟩ := B.variation ht (min_le_left _ _)
  have h₁ := (integral_mono_ae
    ((((hi.sub (integrable_const B.moment)).div_const (jointMass K)).const_mul (3*t)).sub
      (integrable_const (28*t^2)))
    (unit_integrable h.unit T.gain_cont) (h.unit.mono hT)).trans (h.tests T)
  simp only [Pi.sub_apply] at h₁
  have hj : Integrable (fun x => 3*t*((B.response x-B.moment)/jointMass K)) ν :=
    ((hi.sub (integrable_const B.moment)).div_const (jointMass K)).const_mul _
  rw [integral_sub hj
    (integrable_const _), integral_const_mul, integral_div, integral_sub hi (integrable_const _),
    integral_const, integral_const,probReal_univ,one_smul,one_smul] at h₁
  change 3*t*a - 28*t^2 ≤ 0 at h₁
  nlinarith [show t ≤ a/28 from min_le_right _ _]

theorem BumpTest.integral_response (B : BumpTest K) (ν : Measure (Row K))
    [IsFiniteMeasure ν] :
    ∫ u, B.response u ∂ν = ∫ z, B.testFn z * kbar ν z := by
  let f (u : Row K) (z : Mat K) := B.testFn z * kernelAt u z
  have hm : Continuous (Function.uncurry f) :=
    (B.cont_test.comp continuous_snd).mul kernelAt_cont
  have hi : Integrable (Function.uncurry f) (ν.prod volume) := by
    refine (B.test_int.norm.comp_snd ν).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖B.testFn x.2 * kernelAt x.1 x.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bdd _ _)
  change (∫ u, ∫ z, f u z ∂volume ∂ν) = _
  rw [integral_integral_swap hi]
  simp only [f,integral_const_mul,kbar]

theorem Angular.weighted {ν : Measure (Row K)} (h : Angular ν) (B : BumpTest K) :
    ∫ z, B.testFn z * (kbar ν z - base z) ≤ 0 := by
  have := h.prob
  have hi : Integrable (fun z => B.testFn z * kbar ν z) volume :=
    (B.cont_test.mul (kbar_cont ν)).integrable_of_hasCompactSupport B.supp_test.mul_right
  simp only [mul_sub,integral_sub hi B.moment_int,← B.integral_response]
  exact sub_nonpos.mpr (h.moment_bound B)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem Angular.bound {ν : Measure (Row K)} (h : Angular ν) (z : Mat K) :
    kbar ν z ≤ base z := by
  have := h.prob
  by_contra! hl
  obtain ⟨N,hN⟩ := exists_nat_ge (gram z)
  let F := fun x => kbar ν x - base x
  have hc : Continuous F := (kbar_cont ν).sub base_cont
  let g := fun x => min 1 (max 0 (F x))
  let B : BumpTest K :=
    { φ := fun x => crop N x * g x
      cont := (crop_cont N).mul (continuous_const.min (continuous_const.max hc))
      supp := HasCompactSupport.mul_right (crop_supp N)
      bounds := fun x => ⟨mul_nonneg (crop_bounds N _).1
        (le_min zero_le_one (le_max_left _ _)), (mul_le_of_le_one_right (crop_bounds N x).1
          (min_le_left _ _)).trans (crop_bounds N _).2⟩ }
  have hnn : 0 ≤ (fun x => B.testFn x * F x) := by
    intro x
    rcases le_total 0 (F x) with hp|hp
    · exact mul_nonneg (B.test_nn _) hp
    change 0 ≤ B.testFn x * F x
    simp [BumpTest.testFn,B,g,max_eq_left hp]
  have hp : 0 < F z := sub_pos.mpr hl
  have hz : B.testFn z * F z ≠ 0 := by
    have hg : 0 < g z := lt_min one_pos (lt_max_of_lt_right hp)
    exact (mul_pos (mul_pos (pow_pos (base_pos _) _)
      (mul_pos (show 0 < crop N z by rw [crop_eq hN]; exact one_pos) hg)) hp).ne'
  have ht := B.cont_test.mul hc
  exact (h.weighted B).not_gt (integral_pos_of_integrable_nonneg_nonzero ht
    (ht.integrable_of_hasCompactSupport B.supp_test.mul_right) hnn hz)

end Erdos89.Pencil

end

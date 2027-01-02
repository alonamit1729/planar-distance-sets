module

public import Erdos89.BinnedGap

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace ChartTest

variable (A : ChartTest K)

def q (t : K) := gaugeQ A.b A.r t
def dir (t : K) := unitDir (angle A.b A.r t)

theorem q_pos (t : K) : 0 < A.q t := gaugeQ_pos _ A.scale _

def transform (z : Mat K) : Mat K :=
  (√A.r • z.1, (√A.r)⁻¹ • normal A.b z)

@[fun_prop] theorem transform_cont : Continuous A.transform := by
  unfold transform
  simp only [normal_apply]
  fun_prop

theorem transform_preserves : MeasurePreserving A.transform volume volume := by
  let a := (↑(√A.r) : K)
  have hn : a ≠ 0 := RCLike.ofReal_ne_zero.mpr (sqrt_pos.mpr A.scale).ne'
  have he : A.transform = block (E:=Row K) a 0 (-(a⁻¹ * A.b)) a⁻¹ := by
    ext1 z
    simp only [transform,normal_apply,block,a,zero_smul,zero_add,neg_smul,
      ← RCLike.ofReal_inv,mul_smul,← RCLike.algebraMap_eq_ofReal,algebraMap_smul,
      smul_add,sub_eq_add_neg,smul_neg,add_comm]
  rw [he]
  apply blockVolume (n:=2*dim K) scale_row
  rw [zero_mul,sub_zero,mul_inv_cancel₀ hn,norm_one]

theorem transformed_normal (t : K) (z : Mat K) :
    normalRow (A.dir t) (A.transform z) = (√(A.q t))⁻¹ • normal t z := by
  let s := angle A.b A.r t
  have hr := A.scale
  have hp := sqrt_pos.mpr hr
  have he : normal s (A.transform z) = (√A.r)⁻¹ • normal t z := by
    have hx : A.r • s = t - A.b := smul_inv_smul₀ hr.ne' _
    simp only [normal_apply,transform]
    rw [← smul_right_inj (show √A.r ≠ 0 from hp.ne'),smul_inv_smul₀ hp.ne',
      smul_sub,smul_inv_smul₀ hp.ne',smul_comm s,smul_smul,
      ← sq,sq_sqrt hr.le,← smul_assoc,hx,sub_smul]
    abel
  have hz : A.q t = A.r * (1+‖s‖^2) := gaugeQ_shift A.b hr t
  have hn : normalRow (unitDir s) (A.transform z) =
      (√(1+‖s‖^2))⁻¹ • normal s (A.transform z) := by
    simp only [normalRow,unitDir,Prod.smul_fst,Prod.smul_snd,smul_assoc,one_smul,
      normal_apply,smul_sub]
  rw [dir,hn,he,hz,sqrt_mul hr.le,mul_inv,smul_smul,mul_comm]

def profile (t : K) (x : Row K) := rowKernel ((√(A.q t))⁻¹ • x)

theorem profile_pos (t : K) (x : Row K) : 0 < A.profile t x := rowKernel_pos _

@[fun_prop] theorem profile_cont (t : K) : Continuous (A.profile t) :=
  by unfold profile; fun_prop

theorem profile_apply (t : K) (x : Row K) :
    A.profile t x = (A.q t / (A.q t + rowSq x)) ^ dim K := by
  have hp := A.q_pos t
  have hs := rowSq_nn x
  rw [profile,rowKernel,Real.rpow_neg (add_nonneg zero_le_one (rowSq_nn _)),beta,
    Real.rpow_natCast,rowSq_smul,inv_pow,Real.sq_sqrt hp.le,← inv_pow]
  congr 1
  field_simp

theorem profile_normal (t : K) (z : Mat K) (S : ℝ) :
    A.profile t (S⁻¹ • normal t z) =
      kernelAt (A.dir t) (A.transform (S⁻¹ • z)) := by
  rw [kernelAt,transformed_normal,profile]
  congr 2
  simp only [normal_apply,Prod.smul_snd,Prod.smul_fst,smul_sub,smul_comm t S⁻¹]

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

theorem row_rank (K : Type) [RCLike K] :
    Module.finrank ℝ (Row K) = 2*dim K := by
  rw [Module.finrank_prod,two_mul]

theorem mat_rank (K : Type) [RCLike K] :
    Module.finrank ℝ (Mat K) = 4*dim K := by
  rw [Module.finrank_prod,row_rank]
  omega

namespace ChartTest

variable (A : ChartTest K) {S : ℝ}

def normalizer (t : K) := √(A.q t ^ dim K * offsetMass K)

theorem normalizer_pos (t : K) : 0 < A.normalizer t :=
  sqrt_pos.mpr (mul_pos (pow_pos (A.q_pos _) _) (offset_pos _))

def wave (S : ℝ) (t : K) (x : Row K) :=
  A.profile t (S⁻¹ • x) / (S^dim K * A.normalizer t)

@[fun_prop] theorem wave_cont (S : ℝ) (t : K) : Continuous (A.wave S t) := by
  unfold wave
  fun_prop

theorem wave_pos (hs : 0 < S) (t : K) (x : Row K) : 0 < A.wave S t x :=
  div_pos (A.profile_pos _ _) (mul_pos (pow_pos hs _) (A.normalizer_pos _))

theorem profile_int (t : K) :
    Integrable (fun x => A.profile t x ^ 2) volume :=
  (kernel_norm K).1.comp_smul (inv_ne_zero (sqrt_pos.mpr (A.q_pos t)).ne')

theorem profile_sq (t : K) : ∫ x, A.profile t x ^ 2 = A.normalizer t ^ 2 := by
  have hp := A.q_pos t
  unfold profile normalizer
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x : Row K => rowKernel x^2) _
    (hR:=(inv_pos.mpr (sqrt_pos.mpr hp)).le),row_rank,smul_eq_mul,inv_pow,inv_inv,pow_mul,
    sq_sqrt hp.le,(kernel_norm K).2,sq_sqrt (mul_nonneg (pow_nonneg hp.le _) (offset_pos _).le)]

theorem wave_int (hs : 0 < S) (t : K) :
    Integrable (fun x => A.wave S t x ^ 2) volume := by
  simp only [wave,div_pow]
  exact ((A.profile_int t).comp_smul (inv_ne_zero hs.ne')).div_const _

theorem wave_sq (hs : 0 < S) (t : K) : ∫ x, A.wave S t x ^ 2 = 1 := by
  have hp := A.normalizer_pos t
  simp only [wave,div_pow]
  rw [integral_div,Measure.integral_comp_smul_of_nonneg volume (fun x => A.profile t x^2)
    S⁻¹ (hR:=(inv_pos.mpr hs).le),row_rank,smul_eq_mul,inv_pow,inv_inv,
    A.profile_sq,mul_comm 2 (dim K),pow_mul,mul_pow,div_self (by positivity)]

theorem wave_mass (hs : 0 < S) (t : K) :
    ∫⁻ x, ENNReal.ofReal (A.wave S t x ^ 2) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (A.wave_int hs t)
    (Eventually.of_forall fun _ => sq_nonneg _),A.wave_sq hs,ENNReal.ofReal_one]

def amplitude (S : ℝ) (z : Mat K) :=
  A.T.v (A.transform (S⁻¹ • z)) / (S^dim K * √(√A.T.mass))

@[fun_prop] theorem amplitude_cont (S : ℝ) : Continuous (A.amplitude S) := by
  have := A.T.cont
  unfold amplitude
  fun_prop

theorem amplitude_nn (hs : 0 < S) (z : Mat K) : 0 ≤ A.amplitude S z :=
  div_nonneg (A.T.nn _) (by positivity)

theorem transform_integral {f : Mat K → ℝ} (hf : Continuous f) (hs : 0 < S) :
    ∫ z : Mat K, f (A.transform (S⁻¹ • z)) = (S^dim K)^4 * ∫ z, f z := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => f (A.transform z)) _
    (hR:=(inv_pos.mpr hs).le),mat_rank,inv_pow,inv_inv,mul_comm 4,pow_mul,smul_eq_mul,
    ← integral_map A.transform_preserves.measurable.aemeasurable hf.aestronglyMeasurable,
    A.transform_preserves.map_eq]

theorem amplitude_fourth (hs : 0 < S) : ∫ z, A.amplitude S z ^ 4 = 1 := by
  have hm := A.T.mass_pos
  simp only [amplitude,div_pow]
  rw [integral_div,A.transform_integral (f:=fun x => A.T.v x ^ 4) (A.T.cont.pow 4) hs,mul_pow]
  change ((S^dim K)^4 * A.T.mass) / _ = _
  rw [show (√(√A.T.mass))^4 = A.T.mass by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hm.le]]
  exact div_self (by positivity)

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace ChartTest

variable (A : ChartTest K) {S : ℝ}

def strength (t : K) := A.T.signal (A.dir t) /
  ((√(√A.T.mass))^3 * A.normalizer t)

def weighted (S : ℝ) (t : K) (z : Mat K) :=
  A.amplitude S z ^ 3 * A.wave S t (normal t z)

theorem strength_pos (t : K) : 0 < A.strength t :=
  div_pos (A.T.signal_pos _) (mul_pos
    (pow_pos (sqrt_pos.mpr (sqrt_pos.mpr A.T.mass_pos)) _) (A.normalizer_pos _))

theorem amplitude_int (hs : 0 < S) {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun z => A.amplitude S z ^ n) volume := by
  simp only [amplitude,div_pow]
  exact ((A.transform_preserves.integrable_comp_of_integrable
    (A.T.integrable_pow hn)).comp_smul (inv_ne_zero hs.ne')).div_const _

theorem weighted_nn (hs : 0 < S) (t : K) (z : Mat K) : 0 ≤ A.weighted S t z :=
  mul_nonneg (pow_nonneg (A.amplitude_nn hs _) _) (A.wave_pos hs _ _).le

theorem weighted_formula (S : ℝ) (t : K) (z : Mat K) :
    A.weighted S t z =
      (A.T.v (A.transform (S⁻¹ • z))^3 *
        kernelAt (A.dir t) (A.transform (S⁻¹ • z))) /
        ((S^dim K)^4 * ((√(√A.T.mass))^3 * A.normalizer t)) := by
  rw [weighted,amplitude,wave,profile_normal,div_pow,div_mul_div_comm,mul_pow]
  congr 1
  ring

theorem weighted_int (hs : 0 < S) (t : K) :
    Integrable (A.weighted S t) volume := by
  simp only [funext (A.weighted_formula S t)]
  exact ((A.transform_preserves.integrable_comp_of_integrable
    (capture_int (A.T.integrable_pow (n:=3) (by decide)) (A.dir t))).comp_smul
      (inv_ne_zero hs.ne')).div_const _

theorem weighted_mass (hs : 0 < S) (t : K) :
    ∫ z, A.weighted S t z = A.strength t := by
  have hc : Continuous (fun z => A.T.v z ^ 3 * kernelAt (A.dir t) z) :=
    (A.T.cont.pow 3).mul (kernelAt_right _)
  simp only [A.weighted_formula]
  rw [integral_div,A.transform_integral hc hs,mul_div_mul_left _ _ (by positivity)]
  rfl

theorem score_log (t : K) : A.score t = 2 * log (A.strength t) := by
  have hp := A.T.mass_pos
  have hq := pow_pos (A.q_pos t) (dim K)
  have ho := offset_pos K
  have hb : 0 < beta K+1 := by linarith [beta_pos K]
  have he : log (jointMass K) = log (beta K+1) + 2*log (offsetMass K) := by
    rw [joint_offset,log_mul hb.ne' (sq_pos_of_pos ho).ne',log_pow]
    norm_num
  rw [score,strength,log_div (A.T.signal_pos _).ne'
    (mul_pos (by positivity) (A.normalizer_pos t)).ne',
    log_mul (by positivity) (A.normalizer_pos t).ne',log_pow _ 3,log_sqrt (sqrt_nonneg _),
    log_sqrt hp.le,normalizer,log_sqrt (mul_pos hq ho).le,log_mul hq.ne' ho.ne']
  unfold VolumeTest.value VolumeTest.gain dir q
  rw [he]
  push_cast
  ring

theorem exp_score (t : K) : exp (A.score t) = A.strength t ^ 2 := by
  rw [score_log,← show ((2:ℕ):ℝ) = 2 by norm_num,exp_nat_mul,exp_log (A.strength_pos _)]

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

private theorem norm_shift {U : Type} [NormedAddCommGroup U] {a b : U}
    {η d : ℝ} (hη : 0 < η) (hd : ‖a-b‖ ≤ d) :
    ‖a‖^2 ≤ (1+η)*‖b‖^2 + (1+η⁻¹)*d^2 := by
  have hp := (norm_nonneg _).trans hd
  have hm : 2*‖b‖*d ≤ η*‖b‖^2+η⁻¹*d^2 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    rw [mul_add,← mul_assoc η η⁻¹,mul_inv_cancel₀ hη.ne']
    linarith only [sq_nonneg (η*‖b‖-d)]
  have hb := (norm_le_insert b a).trans (add_le_add_right
    ((norm_sub_rev b a).le.trans hd) ‖b‖)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,hm]

theorem row_shift {x y : Row K} {η d : ℝ} (hη : 0 < η) (hd : ‖x-y‖ ≤ d) :
    rowSq x ≤ (1+η)*rowSq y + 2*(1+η⁻¹)*d^2 := by
  rw [Prod.norm_def] at hd
  unfold rowSq
  linarith only [norm_shift (a:=x.1) (b:=y.1) hη (le_of_max_le_left hd),
    norm_shift (a:=x.2) (b:=y.2) hη (le_of_max_le_right hd)]

namespace ChartTest

variable {A : ChartTest K} {B : Menu K} {k : ℝ}

theorem Valid.b_bound (h : A.Valid B (exp k)) : ‖A.b‖ ≤ exp (15*k) := by
  simpa only [← exp_nat_mul,Nat.cast_ofNat] using h.1

theorem Valid.r_bound (h : A.Valid B (exp k)) : A.r ≤ exp (15*k) := by
  simpa only [← exp_nat_mul,Nat.cast_ofNat] using h.2.1

theorem Valid.ri_bound (h : A.Valid B (exp k)) : A.r⁻¹ ≤ exp (15*k) := by
  simpa only [← exp_nat_mul,Nat.cast_ofNat] using h.2.2.1

theorem Valid.q_lower (h : A.Valid B (exp k)) (t : K) :
    exp (-(15*k)) ≤ A.q t := by
  rw [exp_neg]
  exact (inv_le_of_inv_le₀ A.scale h.ri_bound).trans (gaugeQ_ge _ A.scale _)

theorem Valid.q_delta (h : A.Valid B (exp k)) (hk : 1000 ≤ k)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
    A.q t ≤ A.q u + exp (-50*k) := by
  have hb := h.b_bound
  have hr := h.ri_bound
  have h₁ := (norm_sub_le t A.b).trans (add_le_add ht hb)
  have h₂ := (norm_sub_le u A.b).trans (add_le_add hu hb)
  have hd : ‖t-A.b‖ - ‖u-A.b‖ ≤ exp (-100*k) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rwa [sub_sub_sub_cancel_right]
  apply sub_le_iff_le_add'.mp
  rw [q,q,gaugeQ,gaugeQ,add_sub_add_left_eq_sub,← mul_sub,sq_sub_sq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (inv_pos.mpr A.scale).le)
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
    (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  cap_bound
  simp only [max_eq_right (show k ≤ 15*k by linarith),max_self]
  linarith

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace ChartTest

variable {A : ChartTest K} {B : Menu K} {k S : ℝ}

theorem Valid.total_shift (h : A.Valid B (exp k)) (hk : 1000 ≤ k)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
    {x y : Row K} (hd : ‖x-y‖ ≤ exp (-100*k)) :
    A.q t + rowSq x ≤ exp (exp (-k)) * (A.q u + rowSq y) := by
  have hh : exp (-50*k) + 2*(1+(exp (-k))⁻¹)*exp (-100*k)^2 ≤
      exp (-k) * A.q u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.q_lower _) (exp_pos _).le)
    rw [← exp_add]
    cap_bound
    simp only [neg_neg,max_eq_right (show 0 ≤ k by linarith)]
    rw [max_eq_left (by linarith)]
    linarith
  have hy := mul_le_mul_of_nonneg_right (add_one_le_exp (exp (-k)))
    (add_nonneg (A.q_pos u).le (rowSq_nn y))
  linarith only [hh,hy,h.q_delta hk ht hu he,row_shift (exp_pos (-k)) hd]

theorem Valid.q_log (h : A.Valid B (exp k)) (hk : 1000 ≤ k)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
    log (A.q t) ≤ exp (-k) + log (A.q u) := by
  have hh := h.total_shift hk ht hu he (x:=0) (y:=0) (by simpa using (exp_pos (-100*k)).le)
  have hz : rowSq (0 : Row K) = 0 := by simp [rowSq]
  rw [hz,add_zero,add_zero] at hh
  have hl := log_le_log (A.q_pos _) hh
  rwa [log_mul (exp_pos _).ne' (A.q_pos _).ne',log_exp] at hl

theorem wave_log (A : ChartTest K) (hS : 0 < S) (t : K) (x : Row K) :
    log (A.wave S t x) = beta K / 2 * log (A.q t) -
      beta K * log (A.q t + rowSq (S⁻¹ • x)) - beta K * log S - log (offsetMass K)/2 := by
  have hp := A.q_pos t
  have hn := A.normalizer_pos t
  have hr := rowSq_nn (S⁻¹ • x)
  have ho := offset_pos K
  rw [wave,log_div (A.profile_pos _ _).ne' (mul_pos (pow_pos hS _) hn).ne',
    profile_apply,log_pow,log_div hp.ne' (by positivity),
    log_mul (pow_pos hS _).ne' hn.ne',log_pow,normalizer,log_sqrt (by positivity),
    log_mul (pow_pos hp _).ne' ho.ne',log_pow,beta]
  ring

theorem Valid.wave_le (h : A.Valid B (exp k)) (hk : 1000 ≤ k) (hS : 0 < S)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
    {x y : Row K} (hd : ‖x-y‖ ≤ S*exp (-100*k)) :
    A.wave S t x ≤ exp (3*exp (-k)) * A.wave S u y := by
  have hh : ‖S⁻¹ • y - S⁻¹ • x‖ ≤ exp (-100*k) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS),norm_sub_rev,
      inv_mul_le_iff₀ hS]
    exact hd
  have ha := h.total_shift hk hu ht (by rwa [norm_sub_rev]) hh
  have hb := h.q_log hk ht hu he
  have hl := log_le_log (add_pos_of_pos_of_nonneg (A.q_pos _) (rowSq_nn _)) ha
  rw [log_mul (exp_pos _).ne' (add_pos_of_pos_of_nonneg (A.q_pos _) (rowSq_nn _)).ne',
    log_exp] at hl
  rw [← log_le_log_iff (A.wave_pos hS t x) (mul_pos (exp_pos _) (A.wave_pos hS u y)),
    log_mul (exp_pos _).ne' (A.wave_pos hS _ _).ne',log_exp,
    A.wave_log hS,A.wave_log hS]
  rcases beta_cases K with he'|he' <;> rw [he'] <;> linarith only [hb,hl,exp_pos (-k)]

end ChartTest

end Erdos89.Pencil

end

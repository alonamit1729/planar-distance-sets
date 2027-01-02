module

public import Erdos89.StripCut

@[expose] public section

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

/-- Unit triangular bump, rescaled with its area fixed. -/
def bump (t : ℝ) := max (1 - |t|) 0
def hat (r t : ℝ) := bump (r⁻¹*t) / r
def c := ∫ t, bump t

@[fun_prop] theorem cont_bump : Continuous bump := by unfold bump; fun_prop
@[fun_prop] theorem cont_hat (u : ℝ) : Continuous (hat u) := by unfold hat; fun_prop

theorem bump_pos (t : ℝ) : 0 ≤ bump t := le_max_right .. 
theorem hat_pos (hr : 0 < r) (t : ℝ) : 0 ≤ hat r t := div_nonneg (bump_pos _) hr.le

theorem bump_sup : HasCompactSupport bump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro t ht
  change bump t ≠ 0 at ht
  have h : |t| ≤ 1 := by
    by_contra! h
    exact ht (max_eq_right (by linarith))
  exact abs_le.mp h

theorem c_pos : 0 < c :=
  cont_bump.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_sup
    bump_pos (x := 0) (by norm_num [bump])

theorem hat_integral (hr : 0 < r) : ∫ t, hat r t = c := by
  simp only [hat,integral_div]
  have h := Measure.integral_comp_smul volume bump r⁻¹
  simp only [Module.finrank_self,pow_one,inv_inv,abs_of_pos hr,smul_eq_mul] at h
  rw [h,mul_div_cancel_left₀ _ hr.ne']
  rfl

theorem hat_shift (hr : 0 < r) (x : ℝ) : ∫ t, hat r (t+x) = c :=
  (integral_add_right_eq_self (hat r) x).trans (hat_integral hr)

theorem hat_le (hr : 0 < r) (t : ℝ) : hat r t ≤ 1/r := by
  exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg t,abs_nonneg (r⁻¹*t)])
    zero_le_one) hr.le

theorem hat_ge (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r/2) : 1/(2*r) ≤ hat r t := by
  have e : |r⁻¹*t| ≤ 1/2 := by
    rw [abs_mul,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr]; linarith
  calc
    _ = (1/2)/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_of_le_left (by linarith)) hr.le

theorem hat_support (hr : 0 < r) {t : ℝ} (ht : hat r t ≠ 0) : |t| ≤ r := by
  by_contra! h
  have he : 1 ≤ |r⁻¹*t| := by
    rw [abs_mul,abs_inv,abs_of_pos hr,le_inv_mul_iff₀ hr]
    linarith
  exact ht (by rw [hat,bump,max_eq_right (by linarith),zero_div])

theorem hat_lip (t s : ℝ) :
    |hat 4 t - hat 4 s| ≤ |t-s| := by
  have h := (abs_max_sub_max_le_abs (1-|(4:ℝ)⁻¹*t|) (1-|4⁻¹*s|) 0)
  rw [sub_sub_sub_cancel_left,abs_sub_comm (|4⁻¹*s|)] at h
  have he := abs_abs_sub_abs_le (4⁻¹*t) (4⁻¹*s)
  rw [← mul_sub,abs_mul] at he
  rw [hat,hat,← sub_div,abs_div]
  unfold bump
  norm_num at h he ⊢
  linarith [abs_nonneg (t-s)]

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

abbrev Param := ℝ × ℝ

def proj (x : ℂ) (z : Param) := z.2 + (x.re+z.1*x.im)

def ray (r : ℝ) (x : ℂ) (z : Param) := hat r (proj x z)

def weight (z : Param) := hat 4 z.1

@[fun_prop] theorem cont_proj (x : ℂ) : Continuous (proj x) := by unfold proj; fun_prop
@[fun_prop] theorem cont_ray (r : ℝ) (x : ℂ) : Continuous (ray r x) := by unfold ray; fun_prop
@[fun_prop] theorem cont_weight : Continuous weight := by unfold weight; fun_prop

theorem wp (z : Param) : 0 ≤ weight z := hat_pos (by norm_num) _
theorem rp (hr : 0 < r) (x : ℂ) (z : Param) : 0 ≤ ray r x z := hat_pos hr _

theorem ws {z : Param} (h : weight z ≠ 0) : |z.1| ≤ 4 := hat_support (by norm_num) h
theorem rs (hr : 0 < r) {z : Param} (h : ray r x z ≠ 0) : |proj x z| ≤ r :=
  hat_support hr h

theorem compact_bound {f : Param → ℝ} (hf : Continuous f)
    (h : ∀ z, f z ≠ 0 → |z.1| ≤ a ∧ |z.2| ≤ b) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_Icc (a := -b) (b := b)))
  intro z hz
  exact ⟨abs_le.mp (h z hz).1, abs_le.mp (h z hz).2⟩

theorem abs_proj (hr : 0 < r) (hz : ray r x z ≠ 0) (ha : |z.1| ≤ a) :
    |z.2| ≤ r + (|x.re| + a*|x.im|) := by
  have ht : |x.re + z.1*x.im| ≤ |x.re| + a*|x.im| :=
    (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
  have hm := rs hr hz
  unfold proj at hm
  rw [abs_le] at ht hm ⊢
  constructor <;> linarith

theorem weighted (hr : 0 < r) {f : Param → ℝ} (hf : Continuous f) (x : ℂ) :
    Integrable (fun z => weight z * ray r x z * f z) := by
  apply compact_bound (a := 4) (b := r+(|x.re|+4*|x.im|)) (by fun_prop)
  intro z hz
  have h := left_ne_zero_of_mul hz
  have h₁ := ws (left_ne_zero_of_mul h)
  exact ⟨h₁,abs_proj hr (right_ne_zero_of_mul h) h₁⟩

theorem weighted_one (hr : 0 < r) (x : ℂ) :
    Integrable (fun z => weight z * ray r x z) := by
  simpa using weighted hr (continuous_const (y := (1:ℝ))) x

theorem wr_mass (hr : 0 < r) (x : ℂ) :
    ∫ z, weight z * ray r x z = c*c := by
  rw [show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod _ (weighted_one hr x)]
  simp only [weight,ray,proj,integral_const_mul,hat_shift hr]
  rw [integral_mul_const,hat_integral (by norm_num)]

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

def meet (x y : ℂ) : ℝ := (x.re-y.re)/(y.im-x.im)

theorem project_diff (hu : 0 < u) (hv : 0 < v)
    (hz : ray u x z * ray v y z ≠ 0) :
    |y.re-x.re + z.1*(y.im-x.im)| ≤ u+v := by
  have h₁ := rs hu (left_ne_zero_of_mul hz)
  have h₂ := rs hv (right_ne_zero_of_mul hz)
  rw [show y.re-x.re + z.1*(y.im-x.im) = proj y z - proj x z by unfold proj; ring]
  exact (abs_sub _ _).trans (by linarith)

theorem slope_le (hu : 0 < u) (hv : 0 < v)
    (hz : ray u x z * ray v y z ≠ 0) (h : y.im-x.im ≠ 0) :
    |z.1 - meet x y| ≤ (u+v)/|y.im-x.im| := by
  rw [le_div_iff₀ (abs_pos.mpr h),← abs_mul,meet,sub_mul,div_mul_cancel₀ _ h]
  rw [show z.1 * (y.im-x.im) - (x.re-y.re) = y.re-x.re+z.1*(y.im-x.im) by ring]
  exact project_diff hu hv hz

theorem pair_int (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    Integrable (fun z => ray u x z * ray v y z) := by
  let M := (u+v)/|y.im-x.im| + |meet x y|
  apply compact_bound (a := M) (b := u+(|x.re|+M*|x.im|)) (by fun_prop)
  intro z hz
  have he : |z.1| ≤ M := (abs_sub_abs_le_abs_sub _ _).trans (slope_le hu hv hz h) |>
    sub_le_iff_le_add.mp
  exact ⟨he,abs_proj hu (left_ne_zero_of_mul hz) he⟩

theorem at_zero (hu : 0 < u) (hv : 0 < v) (h : y.im ≠ 0) :
    ∫ z, ray u 0 z * ray v y z = c*c / |y.im| := by
  have hd : y.im-(0:ℂ).im ≠ 0 := by simpa using h
  rw [show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod_symm _ (pair_int hu hv hd)]
  have he (t : ℝ) : ∫ q, ray u 0 (q,t) * ray v y (q,t) = hat u t * (|y.im|⁻¹*c) := by
    simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,integral_const_mul]
    have hc := Measure.integral_comp_smul volume (fun p => hat v (p+(t+y.re))) y.im
    simp only [Module.finrank_self,pow_one,smul_eq_mul,abs_inv,hat_shift hv] at hc
    congr 1
    convert hc using 1
    apply integral_congr_ae
    filter_upwards with q
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const,hat_integral hu]
  ring

theorem pair_mass (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    ∫ z, ray u x z * ray v y z = c*c / |y.im-x.im| := by
  have h' : (y-x).im ≠ 0 := h
  rw [← show (y-x).im = y.im-x.im from rfl,← at_zero hu hv h',
    show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod _ (pair_int hu hv h),
    integral_prod _ (pair_int hu hv (show (y-x).im-(0:ℂ).im ≠ 0 by simpa))]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_add_right_eq_self (fun t => ray u 0 (q,t) * ray v (y-x) (q,t))
    (x.re + q*x.im)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,Complex.sub_re,
    Complex.sub_im]
  congr 2
  ring

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

def kernel (u v : ℝ) (x y : ℂ) := ∫ z, weight z * ray u x z * ray v y z

theorem kernel_pos (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    0 ≤ kernel u v x y := integral_nonneg fun _ =>
  mul_nonneg (mul_nonneg (wp _) (rp hu _ _)) (rp hv _ _)

theorem kernel_swap (u v : ℝ) (x y : ℂ) : kernel u v x y = kernel v u y x := by
  unfold kernel
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem kernel_top (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * v ≤ c*c := by
  unfold kernel
  rw [← integral_mul_const,← wr_mass hu x]
  apply integral_mono ((weighted hu (cont_ray v y) x).mul_const _) (weighted_one hu x)
  intro z
  dsimp only
  rw [mul_assoc]
  apply mul_le_of_le_one_right (mul_nonneg (wp _) (rp hu _ _))
  exact (le_div_iff₀ hv).mp (hat_le hv _)

theorem support_geom (hu : 0 < u) (hv : 0 < v)
    (hz : weight z * ray u x z * ray v y z ≠ 0) :
    ‖y-x‖ ≤ u+v+5*|y.im-x.im| := by
  have hl := left_ne_zero_of_mul hz
  have hm := ws (left_ne_zero_of_mul hl)
  have hd := project_diff hu hv (mul_ne_zero (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hz))
  have h : |z.1*(y.im-x.im)| ≤ 4*|y.im-x.im| := by rw [abs_mul]; gcongr
  have h' : |y.re-x.re| ≤ u+v+4*|y.im-x.im| := by
    rw [abs_le] at hd h ⊢
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im (y-x)).trans (by
    rw [Complex.sub_re,Complex.sub_im]; linarith)

theorem kernel_zero (hu : 0 < u) (hv : 0 < v)
    (h : u+v+5*|y.im-x.im| < ‖y-x‖) : kernel u v x y = 0 := by
  unfold kernel
  rw [integral_eq_zero_of_ae]
  filter_upwards with z
  by_contra hn
  exact h.not_ge (support_geom hu hv hn)

theorem kernel_chord (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * |y.im-x.im| ≤ c*c := by
  by_cases h : y.im-x.im = 0
  · rw [h,abs_zero,mul_zero]
    exact mul_self_nonneg _
  rw [← le_div_iff₀ (abs_pos.mpr h),← pair_mass hu hv h]
  apply integral_mono (weighted hu (cont_ray v y) x) (pair_int hu hv h)
  intro z
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (rp hu _ _)
    ((hat_le (by norm_num : (0:ℝ) < 4) _).trans (by norm_num))) (rp hv _ _)

theorem kernel_off (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * ‖y-x‖ ≤ 7*(c*c) := by
  by_cases h : u+v+5*|y.im-x.im| < ‖y-x‖
  · rw [kernel_zero hu hv h,zero_mul]
    nlinarith
  have hx := kernel_top hv hu y x
  rw [kernel_swap] at hx
  calc
    _ ≤ kernel u v x y * (u+v+5*|y.im-x.im|) :=
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (kernel_pos hu hv ..)
    _ ≤ _ := by linarith [kernel_top hu hv x y,kernel_chord hu hv x y]

theorem kernel_main (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    |kernel u v x y - hat 4 (meet x y) * (c*c / |y.im-x.im|)| ≤
      (u+v)/|y.im-x.im| * (c*c / |y.im-x.im|) := by
  have hp := pair_int hu hv h
  have hq := weighted hu (cont_ray v y) x
  unfold kernel
  rw [← pair_mass hu hv h,← integral_const_mul,← integral_const_mul,
    ← integral_sub hq (hp.const_mul _)]
  apply le_trans (abs_integral_le_integral_abs ..)
  apply integral_mono (hq.sub (hp.const_mul _)).abs (hp.const_mul _)
  intro z
  simp only [Pi.sub_apply]
  rw [mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg (rp hu x z) (rp hv y z))]
  by_cases hz : ray u x z * ray v y z = 0
  · rw [hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right ((hat_lip ..).trans (slope_le hu hv hz h))
    (mul_nonneg (rp hu _ _) (rp hv _ _))

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

def gap (r a : ℝ) (x y : ℂ) :=
  kernel r r x y - kernel r a x y - kernel a r x y + kernel a a x y

theorem gap_crude (hr : 0 < r) (ha : r ≤ a) (x y : ℂ) :
    gap r a x y * max r ‖y-x‖ ≤ 14*(c*c) := by
  have hp := hr.trans_le ha
  have h : gap r a x y ≤ kernel r r x y + kernel a a x y := by
    unfold gap
    linarith only [kernel_pos hr hp x y,kernel_pos hp hr x y]
  apply (mul_le_mul_of_nonneg_right h (le_max_of_le_left hr.le)).trans
  rcases max_choice r ‖y-x‖ with e|e <;> rw [e,add_mul]
  · nlinarith only [kernel_top hr hr x y,kernel_top hp hp x y,
      mul_le_mul_of_nonneg_left ha (kernel_pos hp hp x y),mul_self_nonneg c]
  · linarith only [kernel_off hr hr x y,kernel_off hp hp x y]

theorem gap_large (hr : 0 < r) (ha : r ≤ a) (h : 4*a < ‖y-x‖) :
    gap r a x y * ‖y-x‖^2 ≤ 800*a*(c*c) := by
  have hp := hr.trans_le ha
  have hD := norm_nonneg (y-x)
  by_cases ht : 10*|y.im-x.im| < ‖y-x‖
  · rw [gap,kernel_zero hr hr (by linarith),kernel_zero hr hp (by linarith),
      kernel_zero hp hr (by linarith),kernel_zero hp hp (by linarith)]
    simp only [sub_zero,add_zero,zero_mul]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have h₀ : 0 < |y.im-x.im| := by linarith
  have hn := abs_pos.mp h₀
  have e : gap r a x y ≤ (2*a)/|y.im-x.im| * (c*c / |y.im-x.im|) * 4 := by
    have h' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha h₀.le) (div_nonneg (mul_self_nonneg c) h₀.le)
    unfold gap
    have h₁ := (abs_le.mp (kernel_main hr hr hn)).2
    have h₂ := (abs_le.mp (kernel_main hr hp hn)).1
    have h₃ := (abs_le.mp (kernel_main hp hr hn)).1
    have h₄ := (abs_le.mp (kernel_main hp hp hn)).2
    simp only [div_eq_mul_inv] at h' h₁ h₂ h₃ h₄ ⊢
    linarith only [h',h₁,h₂,h₃,h₄]
  calc
    _ ≤ (2*a)/|y.im-x.im| * (c*c / |y.im-x.im|)*4 * (10*|y.im-x.im|)^2 :=
      mul_le_mul e (pow_le_pow_left₀ hD (le_of_not_gt ht) 2) (sq_nonneg _)
        (by have := c_pos; positivity)
    _ = _ := by field_simp; ring

def toll (a t : ℝ) := min (1/t) (a/t^2)

theorem gap_toll (hr : 0 < r) (ha : r ≤ a) (x y : ℂ) :
    gap r a x y ≤ 800*(c*c) * toll a (max r ‖y-x‖) := by
  have ht : 0 < max r ‖y-x‖ := lt_of_lt_of_le hr (le_max_left _ _)
  have hc := gap_crude hr ha x y
  have hp := mul_self_nonneg c
  rw [toll,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [hc,hp]
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos ht)]
    rcases lt_or_ge (4*a) ‖y-x‖ with h|h
    · rw [max_eq_right (by linarith)]
      linarith only [gap_large hr ha h]
    have hm : max r ‖y-x‖ ≤ 4*a := max_le (by linarith) h
    rw [sq,← mul_assoc]
    apply (mul_le_mul hc hm ht.le (by positivity)).trans
    nlinarith only [mul_nonneg (hr.trans_le ha).le hp]

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

def total (E : Finset ℂ) (r : ℝ) (z : Param) := ∑ x ∈ E, ray r x z

def gram (r a : ℝ) (x y : ℂ) (z : Param) :=
  weight z * (ray r x z - ray a x z) * (ray r y z - ray a y z)

def error (E : Finset ℂ) (r a : ℝ) (z : Param) :=
  weight z * (total E r z - total E a z)^2

theorem gram_int (hr : 0 < r) (ha : 0 < a) (x y : ℂ) :
    Integrable (gram r a x y) ∧ (∫ z, gram r a x y z) = gap r a x y := by
  have e : gram r a x y = fun z => (weight z * ray r x z * ray r y z -
      weight z * ray r x z * ray a y z) -
      (weight z * ray a x z * ray r y z - weight z * ray a x z * ray a y z) := by
    funext z; unfold gram; ring
  rw [e]
  have h₁ := weighted hr (cont_ray r y) x
  have h₂ := weighted hr (cont_ray a y) x
  have h₃ := weighted ha (cont_ray r y) x
  have h₄ := weighted ha (cont_ray a y) x
  refine ⟨(h₁.sub h₂).sub (h₃.sub h₄),?_⟩
  apply (integral_sub' (h₁.sub h₂) (h₃.sub h₄)).trans
  rw [integral_sub' h₁ h₂,integral_sub' h₃ h₄,gap]
  unfold kernel
  ring

theorem error_int (E : Finset ℂ) (hr : 0 < r) (ha : r ≤ a) :
    Integrable (error E r a) ∧
    (∫ z, error E r a z) ≤ 800*(c*c) *
      ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖) := by
  have e : error E r a = fun z => ∑ x ∈ E, ∑ y ∈ E, gram r a x y z := by
    funext z
    simp only [error,gram,total,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,sq]
    ring
  have hm (x y : ℂ) := gram_int hr (hr.trans_le ha) x y
  have hx (x : ℂ) : Integrable (fun z => ∑ y ∈ E, gram r a x y z) :=
    integrable_finsetSum _ (fun y _ => (hm x y).1)
  rw [e]
  refine ⟨integrable_finsetSum _ (fun x _ => hx x),?_⟩
  rw [integral_finsetSum _ (fun x _ => hx x),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [integral_finsetSum _ (fun y _ => (hm x y).1),Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => (hm x y).2.trans_le (gap_toll hr ha x y)

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

def plaque (r : ℝ) (w z : Param) :=
  hat (r/16) (z.1 + -w.1) * hat (r/16) (z.2 + -w.2)

theorem plaque_int (hr : 0 < r) (w : Param) :
    Integrable (plaque r w) ∧ ∫ z, plaque r w z = c*c := by
  have h : 0 < r/16 := by positivity
  constructor
  · apply compact_bound (a := r/16 + |w.1|) (b := r/16 + |w.2|)
      (by unfold plaque; fun_prop)
    intro z hz
    have ht := hat_support h (left_ne_zero_of_mul hz)
    have hu := hat_support h (right_ne_zero_of_mul hz)
    rw [← sub_eq_add_neg] at ht hu
    constructor
    · linarith [abs_sub_abs_le_abs_sub z.1 w.1]
    · linarith [abs_sub_abs_le_abs_sub z.2 w.2]
  · rw [show (volume : Measure Param) = volume.prod volume from rfl,
      show plaque r w = fun z => (fun t => hat (r/16) (t + -w.1)) z.1 *
        (fun t => hat (r/16) (t + -w.2)) z.2 from rfl]
    exact (integral_prod_mul (fun t => hat (r/16) (t + -w.1))
      (fun t => hat (r/16) (t + -w.2))).trans (by rw [hat_shift h,hat_shift h])

variable {w : Param}

theorem plaque_support (hr : 0 < r) (h : plaque r w z ≠ 0) :
    |z.1-w.1| ≤ r/16 ∧ |z.2-w.2| ≤ r/16 := by
  simp only [sub_eq_add_neg]
  exact ⟨hat_support (by positivity) (left_ne_zero_of_mul h),
    hat_support (by positivity) (right_ne_zero_of_mul h)⟩

theorem ray_ge (hr : 0 < r) (h : plaque r w z ≠ 0) (hx : ‖x‖ ≤ 2)
    (hp : |proj x w| ≤ r/4) : 1/(2*r) ≤ ray r x z := by
  have hm := (Complex.abs_im_le_norm x).trans hx
  obtain ⟨h₁,h₂⟩ := plaque_support hr h
  apply hat_ge hr
  have h3 : |(z.1-w.1)*x.im| ≤ r/16*2 := by rw [abs_mul]; gcongr
  unfold proj at hp ⊢
  rw [abs_le] at hp h₂ h3 ⊢
  constructor <;> linarith

def inside (E : Finset ℂ) (r : ℝ) (w : Param) :=
  E.filter fun x => |proj x w| ≤ r/4

structure Mark (E : Finset ℂ) (r a : ℝ) (x y : ℂ) (w : Param) : Prop where
  slope : |w.1| ≤ 1
  f : x ∈ inside E r w
  s : y ∈ inside E r w
  high : E.card*(4*r) ≤ a * (inside E r w).card

theorem total_nonneg (E : Finset ℂ) (hr : 0 < r) (z : Param) :
    0 ≤ total E r z := Finset.sum_nonneg fun _ _ => rp hr _ _

theorem high (hr : 0 < r) (ha : 0 < a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (h : plaque r w z ≠ 0) (hm : Mark E r a x y w) :
    2 * total E a z ≤ total E r z := by
  calc
    _ ≤ 2 * ∑ _x ∈ E, 1/a := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun _ _ => hat_le ha _)) zero_le_two
    _ ≤ ∑ _x ∈ inside E r w, 1/(2*r) := by
      rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
      linarith [hm.high]
    _ ≤ ∑ x ∈ inside E r w, ray r x z :=
      Finset.sum_le_sum fun x hx => ray_ge hr h (he x (Finset.mem_filter.mp hx).1)
        (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      fun _ _ _ => rp hr _ _

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

theorem marked_near (hr : 0 < r) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    {w : Param} (hm : Mark E r a x y w) (z : Param) :
    plaque r w z ≤ 1024 * (ray r x z * ray r y z) := by
  by_cases h : plaque r w z = 0
  · rw [h]
    exact mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
  have hp (t) : hat (r/16) t ≤ 32 * (1/(2*r)) := (hat_le (by positivity) _).trans_eq (by ring)
  have hf (p) (h' : p ∈ inside E r w) := ray_ge hr h (he _ (Finset.mem_filter.mp h').1)
    (Finset.mem_filter.mp h').2
  calc
    _ ≤ 32*ray r x z * (32*ray r y z) := mul_le_mul
      ((hp _).trans (by gcongr; exact hf _ hm.f)) ((hp _).trans (by gcongr; exact hf _ hm.s))
      (hat_pos (by positivity) _) (mul_nonneg (by norm_num) (rp hr _ _))
    _ = _ := by ring

open Finset in
theorem mark_sum (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S : Finset Segment} {W : Segment → Param}
    (hM : ∀ p ∈ S, Mark E r a p.1 p.2 (W p)) (z : Param) :
    ∑ p ∈ S, plaque r (W p) z ≤ 32768 * error E r a z := by
  have hsub : S ⊆ E ×ˢ E := by
    intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp (hM p hp).f).1,(mem_filter.mp (hM p hp).s).1⟩
  by_cases h : ∀ p ∈ S, plaque r (W p) z = 0
  · rw [sum_eq_zero h]
    exact mul_nonneg (by norm_num) (mul_nonneg (wp _) (sq_nonneg _))
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  have hw : 1/8 ≤ weight z := by
    have hb : |z.1| ≤ (4:ℝ)/2 := by
      linarith [abs_sub_abs_le_abs_sub z.1 (W p).1,(plaque_support hr h).1,(hM p hp).slope]
    simpa only [weight,show (2:ℝ)*4=8 by norm_num] using hat_ge (by norm_num : (0:ℝ)<4) hb
  have ht : total E r z ≤ 2*(total E r z-total E a z) := by
    linarith [high hr (hr.trans_le ha) he h (hM p hp)]
  calc
    _ ≤ ∑ p ∈ S, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum fun _ hp => marked_near hr he (hM _ hp) z
    _ ≤ ∑ p ∈ E ×ˢ E, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
    _ = 1024*(total E r z)^2 := by
      rw [← mul_sum,sum_product,total,sq,sum_mul]
      simp only [mul_sum]
    _ ≤ 1024 * (2*(total E r z-total E a z))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (total_nonneg E hr _) ht 2) (by norm_num)
    _ = 32768 * (1/8*(total E r z-total E a z)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by norm_num)

open Finset in
theorem crowded (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S : Finset Segment}
    (hM : ∀ p ∈ S, ∃ w, Mark E r a p.1 p.2 w) :
    (S.card:ℝ) ≤ 30000000 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖) := by
  choose! W hw using hM
  have hi := error_int E hr ha
  have h := integral_mono (integrable_finsetSum S (fun p _ => (plaque_int hr (W p)).1))
    (hi.1.const_mul 32768) (mark_sum hr hr' ha he hw)
  rw [integral_finsetSum S (fun p _ => (plaque_int hr (W p)).1)] at h
  simp only [(plaque_int hr _).2,sum_const,nsmul_eq_mul] at h
  have heq := integral_const_mul (μ := (volume : Measure Param)) (32768:ℝ) (error E r a)
  apply le_trans (b := 26214400 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖))
  · apply le_of_mul_le_mul_right _ (show 0 < c*c by have := c_pos; positivity)
    change (S.card:ℝ)*(c*c) ≤ ∫ z, 32768*error E r a z at h
    rw [heq] at h
    linarith [hi.2]
  · apply mul_le_mul_of_nonneg_right (by norm_num)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      have := hr.trans_le ha
      unfold toll
      positivity

end Erdos89.Shade

end

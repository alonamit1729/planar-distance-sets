module

public import Erdos89.BalanceEstimate

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def slack (x : ℝ) := x - 1 - log x
def shortage (x : ℝ) := max (1-x) 0

theorem slack_nn {x : ℝ} (hx : 0 < x) : 0 ≤ slack x :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hx)

theorem slack_sqrt {x : ℝ} (hx : 0 < x) : (√x-1)^2 ≤ slack x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  unfold slack
  linarith only [h,sq_sqrt hx.le]

theorem shortage_sq {x : ℝ} (hx : 0 < x) : shortage x ^ 2 ≤ 4 * slack x := by
  have h := slack_sqrt hx
  unfold shortage
  rcases le_total 1 x with hl|hl
  · rw [max_eq_right (by linarith)]
    linarith [slack_nn hx]
  rw [max_eq_left (by linarith)]
  have hh : 1 - x ≤ 2*(1 - √x) := by
    linarith only [sq_sqrt hx.le,sq_nonneg (√x-1)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hl) hh 2,h]

theorem shortage_nn (x : ℝ) : 0 ≤ shortage x := le_max_right _ _

theorem add_shortage (x : ℝ) : 1 ≤ x + shortage x := by
  linarith [show 1-x ≤ shortage x from le_max_left _ _]

theorem slack_tendsto {x : ℕ → ℝ} (hx : ∀ i, 0 < x i)
    (h : Tendsto (fun i => slack (x i)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 1) := by
  have hs : Tendsto (fun i => √(x i)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.eventually_lt_const (sq_pos_of_pos hε)] with i hi
    rw [Real.dist_eq]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact (slack_sqrt (hx i)).trans_lt hi)
  simpa only [sq_sqrt (hx _).le,one_pow] using hs.pow 2

variable (p : Law Ω)

def draw (f : Ω → X) : Measure X := p.mix (fun x => Measure.dirac (f x))

instance draw_prob (f : Ω → X) : IsProbabilityMeasure (p.draw f) :=
  p.mix_prob (fun _ _ => inferInstance)

theorem draw_integral (f : Ω → X) [MeasurableSingletonClass X] (g : X → ℝ) :
    ∫ x, g x ∂p.draw f = p.avg (fun x => g (f x)) := by
  rw [draw,mix_integral _ (fun x => Measure.dirac (f x)) g (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem draw_lintegral (f : Ω → X) [MeasurableSingletonClass X] (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂p.draw f = ∑ x ∈ p.space, ENNReal.ofReal (p.wt x) * g (f x) := by
  rw [draw,mix_lintegral]
  simp only [lintegral_dirac]

theorem avg_square (f : Ω → ℝ) : p.avg f ^ 2 ≤ p.avg (fun x => f x ^ 2) := by
  have hh := p.avg_nonneg (f:=fun x => f x ^ 2 - (2*p.avg f)*f x + p.avg f ^ 2)
    (fun x _ => by linarith [sq_nonneg (f x - p.avg f)])
  rw [avg_add,avg_sub,avg_mul,avg_const] at hh
  linarith

theorem avg_shortage {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) :
    p.avg (fun x => shortage (w x)) ≤ 2 * √(p.avg (fun x => slack (w x))) := by
  have he := p.avg_mono (f:=fun x => shortage (w x) ^ 2) (g:=fun x => 4 * slack (w x))
    (fun x hx => shortage_sq (hw x hx))
  rw [p.avg_mul] at he
  have hn := p.avg_nonneg (f:=fun x => slack (w x)) (fun x hx => slack_nn (hw x hx))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hn]
  linarith [p.avg_square (fun x => shortage (w x))]

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable (p : Law Ω)

theorem mix_deficit {m : Ω → Measure X}
    (hm : ∀ x ∈ p.space, IsProbabilityMeasure (m x)) {w : Ω → ℝ}
    (hw : ∀ x ∈ p.space, 0 ≤ w x) (s : Set X) :
    p.mix m s ≤ (∑ x ∈ p.space, ENNReal.ofReal (p.wt x * w x) * m x s) +
      ENNReal.ofReal (p.avg (fun x => shortage (w x))) := by
  rw [mix_eval,avg,ENNReal.ofReal_sum_of_nonneg (fun x hx =>
    mul_nonneg (p.pos _ hx).le (shortage_nn _)),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have := hm x hx
  have hp := (p.pos x hx).le
  have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_shortage (w x)) hp)
  rw [mul_one,mul_add,ENNReal.ofReal_add (mul_nonneg hp (hw x hx))
    (mul_nonneg hp (shortage_nn _))] at hh
  refine (mul_le_mul_left hh (m x s)).trans ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right bot_le (prob_le_one)) _

theorem mix_slack {m : Ω → Measure X}
    (hm : ∀ x ∈ p.space, IsProbabilityMeasure (m x)) {w : Ω → ℝ}
    (hw : ∀ x ∈ p.space, 0 < w x) (s : Set X) :
    p.mix m s ≤ (∑ x ∈ p.space, ENNReal.ofReal (p.wt x * w x) * m x s) +
      ENNReal.ofReal (2 * √(p.avg (fun x => slack (w x)))) :=
  (p.mix_deficit hm (fun _ hx => (hw _ hx).le) s).trans
    (add_le_add_right (ENNReal.ofReal_le_ofReal (p.avg_shortage hw)) _)

theorem avg_pos {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) : 0 < p.avg w :=
  Finset.sum_pos (fun x hx => mul_pos (p.pos x hx) (hw x hx)) p.nonempty

theorem avg_slack {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) :
    p.avg (fun x => slack (w x / p.avg w)) =
      log (p.avg w) - p.avg (fun x => log (w x)) := by
  have hp := p.avg_pos hw
  have he : p.avg (fun x => log (w x / p.avg w)) = p.avg (fun x => log (w x)-log (p.avg w)) :=
    p.avg_congr fun x hx => log_div (hw x hx).ne' hp.ne'
  unfold slack
  rw [avg_sub,he,avg_sub,avg_sub,avg_div,avg_const,avg_const,div_self hp.ne']
  ring

def tilt (w : Ω → ℝ) (hw : ∀ x ∈ p.space, 0 < w x) : Law Ω where
  space := p.space
  wt x := p.wt x * (w x / p.avg w)
  pos x hx := mul_pos (p.pos x hx) (div_pos (hw _ hx) (p.avg_pos hw))
  total := by
    change p.avg (fun x => w x / p.avg w) = 1
    rw [avg_div,div_self (p.avg_pos hw).ne']

theorem draw_tilt (f : Ω → X) {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) (s : Set X) :
    p.draw f s ≤ (p.tilt w hw).draw f s +
      ENNReal.ofReal (2 * √(log (p.avg w) - p.avg (fun x => log (w x)))) := by
  rw [← avg_slack _ hw,draw,draw,mix_eval (p.tilt w hw)]
  exact p.mix_slack (fun x _ => inferInstance)
    (fun x hx => div_pos (hw x hx) (p.avg_pos hw)) s

theorem below_of_error {m n : ℕ → Measure X} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, ∀ s : Set X, MeasurableSet s →
      m i s ≤ n i s + ENNReal.ofReal (2 * √(e i))) :
    Erdos89.Pencil.Below atTop m n := by
  refine ⟨_,?_,Eventually.of_forall h⟩
  simpa only [Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (he.sqrt.const_mul 2)

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

structure Posterior (K : Type) [RCLike K] where
  p : Law K
  a : K → ℝ
  pos : ∀ t ∈ p.space, 0 < a t
  b : K
  r : ℝ
  scale : 0 < r

def angle (b : K) (r : ℝ) (t : K) := r⁻¹ • (t-b)

theorem angle_inv (b : K) {r : ℝ} (hr : 0 < r) (t : K) :
    b + (↑r:K) * angle b r t = t := by
  rw [angle,← RCLike.real_smul_eq_coe_mul,smul_inv_smul₀ hr.ne',add_sub_cancel]

theorem angle_pair (b : K) {r : ℝ} (hr : 0 < r) (t u : K) :
    gaugeQ b r t ^ dim K * gaugeQ b r u ^ dim K *
      slopeWt (angle b r t,angle b r u) = ‖t-u‖^(2 * dim K) := by
  have hs : ‖angle b r t - angle b r u‖ = r⁻¹ * ‖t-u‖ := by
    rw [angle,angle,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
  rw [slopeWt_formula,hs,rootRad_sq,rootRad_sq,gaugeQ_shift _ hr,gaugeQ_shift _ hr]
  simp only [angle,mul_pow,inv_pow,pow_mul]
  have ht : 0 < 1 + ‖r⁻¹ • (t-b)‖^2 := by positivity
  have hu : 0 < 1 + ‖r⁻¹ • (u-b)‖^2 := by positivity
  field_simp
  ring

namespace Posterior

variable (D : Posterior K)

def s := angle D.b D.r
def q := gaugeQ D.b D.r
def weight (t : K) := D.a t * D.q t ^ dim K
def B := D.p.avg D.weight
def coef (t : K) := D.p.wt t * D.a t
def cross (t u : K) := D.coef t * D.coef u * ‖t-u‖^(2*dim K)
def mass := ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, D.cross t u

theorem q_pos (t : K) : 0 < D.q t := gaugeQ_pos _ D.scale _

theorem weight_pos (t : K) (ht : t ∈ D.p.space) : 0 < D.weight t :=
  mul_pos (D.pos t ht) (pow_pos (D.q_pos _) _)

theorem B_pos : 0 < D.B := D.p.avg_pos D.weight_pos

theorem coef_pos (t : K) (ht : t ∈ D.p.space) : 0 < D.coef t :=
  mul_pos (D.p.pos _ ht) (D.pos _ ht)

theorem cross_nn {t u : K} (ht : t ∈ D.p.space) (hu : u ∈ D.p.space) :
    0 ≤ D.cross t u :=
  mul_nonneg (mul_nonneg (D.coef_pos _ ht).le (D.coef_pos _ hu).le)
    (pow_nonneg (norm_nonneg _) _)

theorem mass_nn : 0 ≤ D.mass :=
  Finset.sum_nonneg (fun _ ht => Finset.sum_nonneg (fun _ hu => D.cross_nn ht hu))

def original := D.p.draw D.s
def changed := (D.p.tilt D.weight D.weight_pos).draw D.s

instance original_prob : IsProbabilityMeasure D.original := Law.draw_prob _ _
instance changed_prob : IsProbabilityMeasure D.changed := Law.draw_prob _ _

def factor := D.B^2 / D.mass
def pairs := if 0 < D.mass then pairLaw D.changed D.factor
  else Measure.dirac ((0,1) : Row K)

theorem factor_nn : 0 ≤ D.factor := div_nonneg (sq_nonneg _) D.mass_nn

theorem exact_cross {t u : K} (hm : 0 < D.mass) :
    D.mass * ((D.p.tilt D.weight D.weight_pos).wt t *
      ((D.p.tilt D.weight D.weight_pos).wt u * (D.factor * slopeWt (D.s t,D.s u)))) =
    D.cross t u := by
  have hb := D.B_pos
  have he : D.q t ^ dim K * D.q u ^ dim K * slopeWt (D.s t,D.s u) = ‖t-u‖^(2 * dim K) :=
    angle_pair D.b D.scale _ _
  change D.mass * (D.p.wt t * (D.weight t / D.B) *
    (D.p.wt u * (D.weight u / D.B) * (D.factor * _))) = _
  rw [factor,cross,← he,coef,coef,weight,weight]
  field_simp

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

theorem pair_draw (p : Law K) (s : K → K) (a : ℝ) {f : Row K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂pairLaw (p.draw s) a =
      ∑ t ∈ p.space, ENNReal.ofReal (p.wt t) * ∑ u ∈ p.space, ENNReal.ofReal (p.wt u) *
        (ENNReal.ofReal (a * slopeWt (s t,s u)) * f (s t,s u)) := by
  have hm : Measurable (fun z : Row K => ENNReal.ofReal (a*slopeWt z)) :=
    (measurable_const.mul slopeWt_cont.measurable).ennreal_ofReal
  rw [pairLaw,lintegral_withDensity_eq_lintegral_mul _ hm hf,
    lintegral_prod _ (hm.mul hf).aemeasurable,Law.draw_lintegral]
  simp only [Law.draw_lintegral,Pi.mul_apply]

namespace Posterior

variable (D : Posterior K)

theorem cross_zero (hm : D.mass = 0) (t : K) (ht : t ∈ D.p.space)
    (u : K) (hu : u ∈ D.p.space) : D.cross t u = 0 := by
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ ht => Finset.sum_nonneg fun _ hu => D.cross_nn ht hu)).mp hm t ht
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ hu => D.cross_nn ht hu)).mp hh u hu

theorem pairs_expansion {f : Row K → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal D.mass * (∫⁻ z, f z ∂D.pairs) =
    ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, ENNReal.ofReal (D.cross t u) * f (D.s t,D.s u) := by
  by_cases hm : 0 < D.mass
  · let p := D.p.tilt D.weight D.weight_pos
    rw [pairs,if_pos hm,changed,pair_draw _ _ _ hf,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← mul_assoc,← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_mul hm.le,← ENNReal.ofReal_mul (mul_nonneg hm.le (p.pos t ht).le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm.le (p.pos t ht).le) (p.pos u hu).le)]
    rw [← D.exact_cross hm]
    simp only [p,mul_assoc]
  have he := le_antisymm (le_of_not_gt hm) D.mass_nn
  rw [he,ENNReal.ofReal_zero,zero_mul]
  symm
  exact Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun u hu => by
    rw [D.cross_zero he t ht u hu,ENNReal.ofReal_zero,zero_mul]

theorem pairs_apply {s : Set (Row K)} (hs : MeasurableSet s) :
    ENNReal.ofReal D.mass * D.pairs s =
    ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, ENNReal.ofReal (D.cross t u) *
      s.indicator 1 (D.s t,D.s u) := by
  simpa only [lintegral_indicator hs,Pi.one_apply,setLIntegral_one] using
    D.pairs_expansion (measurable_one.indicator hs)

instance pairs_prob : IsProbabilityMeasure D.pairs := by
  by_cases hm : 0 < D.mass
  · constructor
    have hh := D.pairs_expansion (f:=(1 : Row K → ℝ≥0∞)) measurable_one
    simp only [Pi.one_apply,lintegral_one,mul_one] at hh
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
    rw [hh,mul_one]
    unfold mass
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ ht =>
      Finset.sum_nonneg fun _ hu => D.cross_nn ht hu)]
    exact Finset.sum_congr rfl fun _ ht =>
      (ENNReal.ofReal_sum_of_nonneg (fun _ hu => D.cross_nn ht hu)).symm
  rw [pairs,if_neg hm]
  infer_instance

theorem pairs_distinct : ∀ᵐ z ∂D.pairs, z.1 ≠ z.2 := by
  by_cases hm : 0 < D.mass
  · rw [ae_iff]
    simp only [ne_eq,not_not]
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
    rw [pairs_apply _ (measurableSet_eq_fun measurable_fst measurable_snd),mul_zero]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases hs : D.s t = D.s u
    · have he : t = u := by
        rw [← angle_inv D.b D.scale t,← angle_inv D.b D.scale u]
        exact congrArg (fun x => D.b + (↑D.r:K)*x) hs
      have hn : 2 * dim K ≠ 0 := by rcases dim_cases K with h|h <;> omega
      rw [cross,he,sub_self,norm_zero,zero_pow hn,mul_zero,ENNReal.ofReal_zero,zero_mul]
    rw [indicator_of_notMem (show (D.s t,D.s u) ∉ {z : Row K | z.1 = z.2} from hs),mul_zero]
  rw [pairs,if_neg hm]
  simp

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

structure Menu (K : Type) [RCLike K] where
  allows : VolumeTest K → Prop
  err : ℝ
  pos : 0 < err
  base : ∃ T, allows T ∧ ∀ u : Row K, rowSq u = 1 → -err ≤ T.gain u

def Exhausts (A : ℕ → Menu K) :=
  Tendsto (fun i => (A i).err) atTop (𝓝 0) ∧ ∀ T, ∀ᶠ i in atTop, (A i).allows T

theorem Exhausts.comp {A : ℕ → Menu K} (h : Exhausts A)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Exhausts (A ∘ φ) :=
  ⟨h.1.comp hφ,fun T => hφ.eventually (h.2 T)⟩

structure ChartTest (K : Type) [RCLike K] where
  b : K
  r : ℝ
  scale : 0 < r
  T : VolumeTest K

def ChartTest.score (U : ChartTest K) (t : K) :=
  2 * U.T.value (angle U.b U.r t) + log (beta K+1)/2 - log (gaugeQ U.b U.r t ^ dim K)

def ChartTest.Valid (U : ChartTest K) (A : Menu K) (L : ℝ) :=
  ‖U.b‖ ≤ L^15 ∧ U.r ≤ L^15 ∧ U.r⁻¹ ≤ L^15 ∧ A.allows U.T

namespace Posterior

variable (D : Posterior K)

def award (T : VolumeTest K) := D.p.avg (fun t => T.value (D.s t))
def test (T : VolumeTest K) : ChartTest K := ⟨D.b,D.r,D.scale,T⟩

structure Chosen (A : Menu K) (T : VolumeTest K) : Prop where
  ok : A.allows T
  floor : -A.err ≤ D.award T
  good : ∀ U, A.allows U → min 1 (D.award U) ≤ D.award T + A.err

theorem choose (A : Menu K) : ∃ T, D.Chosen A T := by
  obtain ⟨B,hB,hb⟩ := A.base
  have hh : -A.err ≤ D.award B := D.p.le_avg fun _ _ => hb _ (unitDir_sq _)
  let s := (fun T => min 1 (D.award T)) '' {T | A.allows T}
  have hs : s.Nonempty := ⟨_,B,hB,rfl⟩
  have hb' : BddAbove s := by
    refine ⟨1,?_⟩
    rintro _ ⟨T,_,rfl⟩
    exact min_le_left _ _
  obtain ⟨_,⟨T,hT,rfl⟩,ht⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ A.pos)
  have hu (U) (hU : A.allows U) : min 1 (D.award U) ≤ D.award T + A.err := by
    have he : min 1 (D.award U) ≤ sSup s := le_csSup hb' ⟨U,hU,rfl⟩
    linarith only [he,ht,min_le_right (1:ℝ) (D.award T)]
  rcases le_total (D.award B) (D.award T) with hk|hk
  · exact ⟨T,hT,hh.trans hk,hu⟩
  exact ⟨B,hB,hh,fun U hU => (hu U hU).trans (add_le_add_left hk _)⟩

def jensen := log D.B - D.p.avg (fun t => log (D.weight t))
def target := D.B^2 / (beta K+1)
def defect (A : Menu K) (L : ℝ) (T : VolumeTest K) := D.mass + L⁻¹ - 1 +
  2*D.p.avg (fun t => (D.test T).score t - log (D.a t)) + 4*A.err

theorem jensen_nn : 0 ≤ D.jensen := sub_nonneg.mpr
  (D.p.log_mean D.B_pos D.weight_pos le_rfl)

theorem target_pos : 0 < D.target :=
  div_pos (sq_pos_of_pos D.B_pos) (by linarith [beta_pos K])

theorem score_eq (T : VolumeTest K) :
    D.p.avg (fun t => (D.test T).score t - log (D.a t)) =
      2*D.award T + log (beta K+1)/2 - D.p.avg (fun t => log (D.weight t)) := by
  rw [award,← D.p.avg_mul,← D.p.avg_const (log (beta K+1)/2),
    ← D.p.avg_add,← D.p.avg_sub]
  apply D.p.avg_congr
  intro t ht
  rw [weight,log_mul (D.pos t ht).ne' (pow_pos (D.q_pos _) _).ne']
  unfold test ChartTest.score s q
  ring

theorem split_defect (A : Menu K) (L : ℝ) (T : VolumeTest K) :
    D.defect A L T = (D.mass + L⁻¹ - D.target) + Law.slack D.target +
      2*D.jensen + 4*(D.award T + A.err) := by
  have hp : 0 < beta K+1 := by linarith [beta_pos K]
  rw [defect,score_eq,jensen,Law.slack,target,
    log_div (sq_pos_of_pos D.B_pos).ne' hp.ne',log_pow]
  push_cast
  ring

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace Posterior

variable {D : Posterior K} {A : Menu K} {L : ℝ} {T : VolumeTest K}

structure Fit (D : Posterior K) (A : Menu K) (L : ℝ) (T : VolumeTest K) : Prop where
  valid : (D.test T).Valid A L
  chosen : D.Chosen A T
  balanced : D.target ≤ D.mass + L⁻¹

theorem Fit.parts (h : D.Fit A L T) :
    D.mass + L⁻¹ - D.target ≤ D.defect A L T ∧ Law.slack D.target ≤ D.defect A L T ∧
    D.jensen ≤ D.defect A L T ∧ D.award T + A.err ≤ D.defect A L T := by
  rw [split_defect]
  have h₁ := h.balanced
  have h₂ := Law.slack_nn D.target_pos
  have h₃ := D.jensen_nn
  have h₄ := h.chosen.floor
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

theorem Fit.nn (h : D.Fit A L T) : 0 ≤ D.defect A L T := D.jensen_nn.trans h.parts.2.2.1

theorem Fit.compete (h : D.Fit A L T) (U : VolumeTest K) (hU : A.allows U) :
    min 1 (D.award U) ≤ D.defect A L T :=
  (h.chosen.good _ hU).trans h.parts.2.2.2

theorem fit_exists (A : Menu K) (p : Law K) (a : K → ℝ) (hL : 100 ≤ L)
    (hp : ∀ t ∈ p.space, 0 < a t) (ha : ∀ t ∈ p.space, a t ≤ L)
    (hr : ∀ t ∈ p.space, ‖t‖ ≤ L) :
    ∃ (D : Posterior K) (T : VolumeTest K), D.p = p ∧ D.a = a ∧ D.Fit A L T := by
  let C : Cloud K K := ⟨p.space,fun t => p.wt t * a t,id⟩
  have hc : C.Bounded L := by
    refine ⟨hL,fun t ht => mul_nonneg (p.pos t ht).le (hp t ht).le,?_,hr⟩
    simpa only [Cloud.total,C,mul_one,Law.avg] using p.avg_le ha
  obtain ⟨b,r,hr,hb,hr₁,hr₂,hc'⟩ := hc.center
  let D : Posterior K := ⟨p,a,hp,b,r,hr⟩
  obtain ⟨T,hT⟩ := D.choose A
  refine ⟨D,T,rfl,rfl,⟨hb,hr₁,hr₂,hT.ok⟩,hT,?_⟩
  have hs : C.cost b r = D.B := by
    simp only [Cloud.cost,Cloud.total,C,id,Posterior.B,Law.avg,D,weight,q,mul_assoc]
  have hm : C.pairCost = D.mass := by
    simp only [Cloud.pairCost,Cloud.total,C,id,Posterior.mass,D,cross,coef,
      Finset.mul_sum,mul_assoc]
  rw [hs,hm,mul_comm (beta K+1)] at hc'
  exact (div_le_iff₀ (by linarith [beta_pos K] : 0 < beta K+1)).mpr hc'

theorem shortage_bound (h : D.Fit A L T) (hL : 0 < L) :
    Law.shortage D.mass ≤ 2*√(D.defect A L T) + L⁻¹ := by
  have he := (Law.shortage_sq D.target_pos).trans
    (mul_le_mul_of_nonneg_left h.parts.2.1 (by norm_num))
  have hs : Law.shortage D.target ≤ 2*√(D.defect A L T) :=
    le_of_sq_le_sq (by rw [mul_pow,sq_sqrt h.nn]; norm_num; exact he) (by positivity)
  refine max_le ?_ (by positivity)
  linarith only [h.balanced,Law.add_shortage D.target,hs]

end Posterior

end Erdos89.Pencil

end

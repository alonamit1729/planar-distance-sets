module

public import Erdos89.AngularLimit

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

def gaugeQ (b : K) (r : ℝ) (t : K) := r + r⁻¹ * ‖t-b‖^2
def gaugeZ (b : K) (r : ℝ) (t : K) := r - r⁻¹ * ‖t-b‖^2
def gaugeX (b t : K) := 2 * RCLike.re (t-b)
def gaugeY (b t : K) := 2 * RCLike.im (t-b)

theorem gaugeQ_ge (b : K) {r : ℝ} (hr : 0 < r) (t : K) : r ≤ gaugeQ b r t :=
  le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hr).le (sq_nonneg _))

theorem gaugeQ_pos (b : K) {r : ℝ} (hr : 0 < r) (t : K) : 0 < gaugeQ b r t :=
  hr.trans_le (gaugeQ_ge _ hr _)

theorem gaugeQ_shift (b : K) {r : ℝ} (hr : 0 < r) (t : K) :
    gaugeQ b r t = r * (1+‖r⁻¹ • (t-b)‖^2) := by
  rw [gaugeQ,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

theorem gauge_pair (b : K) {r : ℝ} (hr : 0 < r) (t u : K) :
    2*‖t-u‖^2 = gaugeQ b r t * gaugeQ b r u - gaugeX b t * gaugeX b u -
      gaugeY b t * gaugeY b u - gaugeZ b r t * gaugeZ b r u := by
  simp only [gaugeQ,gaugeX,gaugeY,gaugeZ,RCLike.norm_sq_eq_def,map_sub]
  field_simp
  ring

theorem gauge_light (b : K) {r : ℝ} (hr : 0 < r) (t : K) :
    gaugeQ b r t ^ 2 = gaugeX b t ^ 2 + gaugeY b t ^ 2 + gaugeZ b r t ^ 2 := by
  have h := gauge_pair b hr t t
  rw [sub_self,norm_zero] at h
  linarith only [h]

theorem shift_identity (b v t : K) (r x : ℝ) :
    gaugeQ (b+x•v) r t =
      gaugeQ b r t + r⁻¹ * (-2 * RCLike.re (conj v * (t-b)) * x + ‖v‖^2 * x^2) := by
  simp only [gaugeQ,RCLike.norm_sq_eq_def,map_sub,map_add,RCLike.smul_re,RCLike.smul_im,
    RCLike.mul_re,RCLike.conj_re,RCLike.conj_im]
  ring

theorem gauge_deriv (b v t : K) (r : ℝ) :
    HasDerivAt (fun x : ℝ => gaugeQ (b+x•v) r t)
      (-r⁻¹ * (2 * RCLike.re (conj v * (t-b)))) 0 := by
  simp only [shift_identity]
  convert! (hasDerivAt_const (0:ℝ) (gaugeQ b r t)).add
    ((((hasDerivAt_id' (0:ℝ)).const_mul (-2 * RCLike.re (conj v * (t-b)))).add
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul (‖v‖^2))).const_mul r⁻¹) using 1
  norm_num

theorem scale_deriv (b t : K) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => gaugeQ b x t) (r⁻¹ * gaugeZ b r t) r := by
  convert! (hasDerivAt_id' r).add
    (((hasDerivAt_id' r).inv hr.ne').mul_const (‖t-b‖^2)) using 1
  unfold gaugeZ
  field_simp
  ring

structure Cloud (Ω : Type*) (K : Type) where
  s : Finset Ω
  w : Ω → ℝ
  t : Ω → K

namespace Cloud

variable (C : Cloud Ω K)

def total (f : K → ℝ) := ∑ i ∈ C.s, C.w i * f (C.t i)
def cost (b : K) (r : ℝ) := C.total (fun t => gaugeQ b r t ^ dim K)
def pairCost := C.total (fun t => C.total (fun u => ‖t-u‖^(2*dim K)))

def Optimal (b : K) (r : ℝ) :=
  ∀ b' : K, ∀ r' : ℝ, 0 < r' → C.cost b r ≤ C.cost b' r'

def Balanced (b : K) (r : ℝ) :=
  C.total (fun t => gaugeQ b r t ^ (dim K-1) * gaugeX b t) = 0 ∧
  C.total (fun t => gaugeQ b r t ^ (dim K-1) * gaugeY b t) = 0 ∧
  C.total (fun t => gaugeQ b r t ^ (dim K-1) * gaugeZ b r t) = 0

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {b : K} {r : ℝ}

theorem total_deriv_zero {f : K → ℝ → ℝ} {g : K → ℝ} {a d : ℝ}
    (hd : d ≠ 0) (h : IsLocalMin (fun x => C.total (fun t => f t x ^ dim K)) a)
    (hf : ∀ t, HasDerivAt (f t) (d * g t) a) :
    C.total (fun t => f t a ^ (dim K-1) * g t) = 0 := by
  have ht := h.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u:=C.s)
    (fun i _ => ((hf (C.t i)).fun_pow (dim K)).const_mul (C.w i)))
  apply (mul_eq_zero.mp (show beta K * d * C.total
    (fun t => f t a ^ (dim K-1) * g t) = 0 from ?_)).resolve_left
    (mul_ne_zero (beta_pos K).ne' hd)
  rw [← ht,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold beta
  ring

theorem Optimal.balanced (h : C.Optimal b r) (hr : 0 < r) : C.Balanced b r := by
  have hs (v : K) :
      C.total (fun t => gaugeQ b r t ^ (dim K-1) * (2 * RCLike.re (conj v * (t-b)))) = 0 := by
    have hm : IsLocalMin (fun x : ℝ => C.cost (b+x•v) r) 0 := by
      filter_upwards with x
      simp only [zero_smul,add_zero]
      exact h _ _ hr
    simpa only [zero_smul,add_zero] using
      (total_deriv_zero (C:=C) (f:=fun t x => gaugeQ (b+x•v) r t)
        (g:=fun t => 2 * RCLike.re (conj v * (t-b)))
        (neg_ne_zero.mpr (inv_ne_zero hr.ne')) hm (fun t => gauge_deriv b v t r))
  refine ⟨?_,?_,?_⟩
  · simpa only [gaugeX,map_one,one_mul] using hs 1
  · simpa only [gaugeY,RCLike.conj_I,neg_mul,map_neg,RCLike.I_mul_re,neg_neg]
      using hs RCLike.I
  have hm : IsLocalMin (fun x : ℝ => C.cost b x) r := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact h _ _ hx
  exact total_deriv_zero (C:=C) (f:=fun t x => gaugeQ b x t) (g:=gaugeZ b r)
    (inv_ne_zero hr.ne') hm (fun t => scale_deriv b t hr)

variable (C)

def duo (f : K → K → ℝ) := C.total (fun t => C.total (f t))

omit [RCLike K] in
theorem duo_sub (f g : K → K → ℝ) :
    C.duo (fun t u => f t u - g t u) = C.duo f - C.duo g := by
  simp only [duo,total,mul_sub,Finset.sum_sub_distrib]

omit [RCLike K] in
theorem duo_add (f g : K → K → ℝ) :
    C.duo (fun t u => f t u + g t u) = C.duo f + C.duo g := by
  simp only [duo,total,mul_add,Finset.sum_add_distrib]

omit [RCLike K] in
theorem duo_mul (a : ℝ) (f : K → K → ℝ) :
    C.duo (fun t u => a * f t u) = a * C.duo f := by
  simp only [duo,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [RCLike K] in
theorem duo_sq (f : K → ℝ) :
    C.duo (fun t u => f t * f u) = C.total f ^ 2 := by
  simp only [duo,total,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {b : K} {r : ℝ}

omit [RCLike K] in
theorem inner_bound (X Y Z : K → ℝ) (C : Cloud Ω K) :
    C.total (fun t => X t ^ 2 + Y t ^ 2 + Z t ^ 2) ^ 2 ≤
      3 * C.duo (fun t u => (X t*X u + Y t*Y u + Z t*Z u)^2) := by
  have he (t u : K) : (X t*X u + Y t*Y u + Z t*Z u)^2 =
      X t^2*X u^2 + Y t^2*Y u^2 + Z t^2*Z u^2 +
      2*((X t*Y t)*(X u*Y u) + (Y t*Z t)*(Y u*Z u) + (X t*Z t)*(X u*Z u)) := by ring
  have ha : C.total (fun t => X t ^ 2 + Y t ^ 2 + Z t ^ 2) =
      C.total (fun t => X t^2) + C.total (fun t => Y t^2) + C.total (fun t => Z t^2) := by
    simp only [total,mul_add,Finset.sum_add_distrib]
  simp only [he,ha,duo_add,duo_mul]
  rw [duo_sq C (fun t => X t^2),duo_sq C (fun t => Y t^2),duo_sq C (fun t => Z t^2),
    duo_sq C (fun t => X t*Y t),duo_sq C (fun t => Y t*Z t),duo_sq C (fun t => X t*Z t)]
  nlinarith only [sq_nonneg (C.total (fun t => X t^2) - C.total (fun t => Y t^2)),
    sq_nonneg (C.total (fun t => Y t^2) - C.total (fun t => Z t^2)),
    sq_nonneg (C.total (fun t => X t^2) - C.total (fun t => Z t^2)),
    sq_nonneg (C.total (fun t => X t*Y t)),sq_nonneg (C.total (fun t => Y t*Z t)),
    sq_nonneg (C.total (fun t => X t*Z t))]

theorem Balanced.one (h : C.Balanced b r) (hr : 0 < r) (hd : dim K = 1) :
    C.cost b r ^ 2 = 2 * C.pairCost := by
  obtain ⟨hx,hy,hz⟩ := h
  simp only [hd,Nat.sub_self,pow_zero,one_mul] at hx hy hz
  unfold cost pairCost
  rw [hd,mul_one]
  change _ = 2 * C.duo (fun t u => ‖t-u‖^2)
  rw [← duo_mul]
  simp only [gauge_pair b hr,pow_one,duo_sub,duo_sq,hx,hy,hz,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sub_zero]

theorem Balanced.two (h : C.Balanced b r) (hr : 0 < r) (hd : dim K = 2) :
    C.cost b r ^ 2 ≤ 3 * C.pairCost := by
  obtain ⟨hx,hy,hz⟩ := h
  simp only [hd,show (2:ℕ)-1=1 from rfl,pow_one] at hx hy hz
  let Q := gaugeQ b r
  let X := gaugeX b
  let Y := gaugeY b
  let Z := gaugeZ b r
  have hh (t u : K) : 4*‖t-u‖^4 =
      Q t^2*Q u^2 + (X t*X u + Y t*Y u + Z t*Z u)^2 -
      2*((Q t*X t)*(Q u*X u) + (Q t*Y t)*(Q u*Y u) + (Q t*Z t)*(Q u*Z u)) := by
    have he : 2*‖t-u‖^2 = Q t*Q u-X t*X u-Y t*Y u-Z t*Z u := gauge_pair b hr _ _
    linarith only [congrArg (fun x : ℝ => x^2) he]
  have he : 4*C.pairCost =
      C.total (fun t => Q t^2) ^ 2 +
        C.duo (fun t u => (X t*X u + Y t*Y u + Z t*Z u)^2) := by
    rw [pairCost,hd,show (2:ℕ)*2=4 from rfl]
    change 4 * C.duo (fun t u => ‖t-u‖^4) = _
    rw [← duo_mul]
    simp only [hh,duo_sub,duo_add,duo_mul]
    rw [duo_sq C (fun t => Q t^2),duo_sq C (fun t => Q t*X t),duo_sq C (fun t => Q t*Y t),
      duo_sq C (fun t => Q t*Z t)]
    simp [Q,X,Y,Z,hx,hy,hz]
  have hi := inner_bound X Y Z C
  have hQ (t) : X t^2 + Y t^2 + Z t^2 = Q t^2 := (gauge_light b hr t).symm
  simp only [hQ] at hi
  rw [cost,hd]
  change C.total (fun t => Q t^2) ^ 2 ≤ _
  linarith only [hi,he]

theorem Optimal.bound (h : C.Optimal b r) (hr : 0 < r) :
    C.cost b r ^ 2 ≤ (beta K+1) * C.pairCost := by
  have hh := h.balanced hr
  unfold beta
  rcases dim_cases K with hd | hd
  · rw [hh.one hr hd,hd]; norm_num
  rw [hd,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num]
  exact hh.two hr hd

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable (C : Cloud Ω K)

def extra (ε : ℝ) (x : K) : Cloud (Option Ω) K where
  s := insert none (C.s.image some)
  w := fun a => Option.elim a ε C.w
  t := fun a => Option.elim a x C.t

def padded (ε : ℝ) := (C.extra ε 0).extra ε 1

omit [RCLike K] in
theorem extra_total (ε : ℝ) (x : K) (f : K → ℝ) :
    (C.extra ε x).total f = ε * f x + C.total f := by
  unfold total
  simp only [extra,Finset.sum_insert (show none ∉ C.s.image some by simp),
    Finset.sum_image (show InjOn (@some Ω) ↑C.s from fun _ _ _ _ => Option.some.inj)]
  rfl

theorem padded_total (ε : ℝ) (f : K → ℝ) :
    (C.padded ε).total f = C.total f + ε * f 0 + ε * f 1 := by
  rw [padded,extra_total,extra_total]
  ring

omit [RCLike K] in
theorem total_add (f g : K → ℝ) :
    C.total (fun t => f t + g t) = C.total f + C.total g := by
  simp only [total,mul_add,Finset.sum_add_distrib]

omit [RCLike K] in
theorem total_mul (a : ℝ) (f : K → ℝ) :
    C.total (fun t => a * f t) = a * C.total f := by
  simp only [total,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

theorem extra_pair (ε : ℝ) (x : K) :
    (C.extra ε x).pairCost = C.pairCost +
      2 * ε * C.total (fun t => ‖t-x‖^(2*dim K)) := by
  have hn : 2 * dim K ≠ 0 := by rcases dim_cases K with h|h <;> omega
  unfold pairCost
  simp only [extra_total,sub_self,norm_zero,zero_pow hn,mul_zero,zero_add,total_add,total_mul]
  have he : (fun u => ‖x-u‖^(2*dim K)) = fun u => ‖u-x‖^(2*dim K) :=
    funext fun u => congrArg (fun v => v^(2*dim K)) (norm_sub_rev x u)
  rw [he]
  ring

theorem padded_pair (ε : ℝ) :
    (C.padded ε).pairCost = C.pairCost +
      2*ε*(C.total (fun t => ‖t-0‖^(2*dim K)) +
        C.total (fun t => ‖t-1‖^(2*dim K)) + ε) := by
  rw [padded,extra_pair,extra_pair,extra_total,zero_sub,norm_neg,norm_one,one_pow]
  ring

def Nonnegative := ∀ i ∈ C.s, 0 ≤ C.w i

omit [RCLike K] in
theorem total_nn (hn : C.Nonnegative) {f : K → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ C.total f :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hn i hi) (hf _)

omit [RCLike K] in
theorem total_le (hn : C.Nonnegative) {f : K → ℝ} {a : ℝ}
    (hf : ∀ i ∈ C.s, f (C.t i) ≤ a) :
    C.total f ≤ a * C.total (fun _ => 1) := by
  simp only [total,mul_one,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hn _ hi)

theorem cost_nn (hn : C.Nonnegative) (b : K) {r : ℝ} (hr : 0 < r) : 0 ≤ C.cost b r :=
  C.total_nn hn (fun _ => pow_nonneg (gaugeQ_pos _ hr _).le _)

theorem cost_pad (ε : ℝ) (b : K) (r : ℝ) :
    (C.padded ε).cost b r =
      C.cost b r + ε * gaugeQ b r 0 ^ dim K + ε * gaugeQ b r 1 ^ dim K :=
  C.padded_total _ _

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {ε H : ℝ}

theorem size_one {x : ℝ} (hH : 1 ≤ H) (hx : x^dim K ≤ H) : x ≤ H := by
  by_cases h : 1 ≤ x
  · exact (le_self_pow₀ h (by rcases dim_cases K with h|h <;> omega)).trans hx
  exact (le_of_not_ge h).trans hH

private theorem bounds_at {b : K} {r : ℝ} (hH : 1 ≤ H) (hr : 0 < r)
    (hz : gaugeQ b r 0 ≤ H) (ho : gaugeQ b r 1 ≤ H) :
    ‖b‖ ≤ H ∧ (4*H)⁻¹ ≤ r ∧ r ≤ H := by
  have hr' := (gaugeQ_ge _ hr _).trans hz
  have hs (t : K) (ht : gaugeQ b r t ≤ H) : ‖t-b‖^2 ≤ H*r := by
    have hh := (le_add_of_nonneg_left hr.le).trans ht
    rw [inv_mul_le_iff₀ hr,mul_comm] at hh
    exact hh
  have h₀ := hs 0 hz
  rw [zero_sub,norm_neg] at h₀
  have h₁ := hs 1 ho
  have hn := norm_le_insert b (1:K)
  rw [norm_one,norm_sub_rev] at hn
  refine ⟨by nlinarith,?_,hr'⟩
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 4 * H)]
  nlinarith [sq_nonneg (‖b‖-‖1-b‖)]

theorem coercive (hn : C.Nonnegative) (he : 0 < ε) (hH : 1 ≤ H)
    {b : K} {r : ℝ} (hr : 0 < r) (hc : (C.padded ε).cost b r ≤ ε*H) :
    ‖b‖ ≤ H ∧ (4*H)⁻¹ ≤ r ∧ r ≤ H := by
  rw [cost_pad] at hc
  have h₀ := mul_nonneg he.le (pow_nonneg (gaugeQ_pos b hr (0:K)).le (dim K))
  have h₁ := mul_nonneg he.le (pow_nonneg (gaugeQ_pos b hr (1:K)).le (dim K))
  apply bounds_at hH hr <;> apply size_one (K:=K) hH <;>
    apply (mul_le_mul_iff_right₀ he).mp <;> linarith only [hc,h₀,h₁,C.cost_nn hn b hr]

theorem continuous_cost (C : Cloud Ω K) {s : Set (K × ℝ)} (h : ∀ x ∈ s, 0 < x.2) :
    ContinuousOn (fun x => C.cost x.1 x.2) s := by
  unfold cost total
  apply continuousOn_finsetSum
  intro i _
  have hi : ContinuousOn (fun x : K × ℝ => x.2⁻¹) s :=
    continuous_snd.continuousOn.inv₀ (fun x hx => (h x hx).ne')
  unfold gaugeQ
  exact continuousOn_const.mul
    ((continuous_snd.continuousOn.add (hi.mul
      ((continuousOn_const.sub continuous_fst.continuousOn).norm.pow _))).pow _)

theorem minimize (hn : C.Nonnegative) (he : 0 < ε) (hH : 1 ≤ H)
    (hc : (C.padded ε).cost 0 1 ≤ ε*H) :
    ∃ (b : K) (r : ℝ), 0 < r ∧ ‖b‖ ≤ H ∧ r ≤ H ∧ r⁻¹ ≤ 4*H ∧
      (C.padded ε).Optimal b r := by
  let s := closedBall (0:K) H ×ˢ Icc ((4*H)⁻¹) H
  have hp : 0 < (4*H)⁻¹ := inv_pos.mpr (by linarith)
  have hs : IsCompact s := (isCompact_closedBall _ _).prod isCompact_Icc
  have hm {b : K} {r : ℝ} (hr : 0 < r) (hc' : (C.padded ε).cost b r ≤ ε*H) :
      (b,r) ∈ s := by
    obtain ⟨hb,hr₁,hr₂⟩ := coercive hn he hH hr hc'
    exact ⟨mem_closedBall.mpr (by simpa using hb),hr₁,hr₂⟩
  obtain ⟨⟨b,r⟩,hx,hmin⟩ := hs.exists_isMinOn ⟨_,hm zero_lt_one hc⟩
    ((C.padded ε).continuous_cost (fun x hx => hp.trans_le hx.2.1))
  have hr : 0 < r := hp.trans_le hx.2.1
  refine ⟨b,r,hr,by simpa using mem_closedBall.mp hx.1,hx.2.2,?_,?_⟩
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le hp hx.2.1 |>.trans_eq
      (show 1 / (4*H)⁻¹ = 4*H by simp)
  intro a t ht
  rcases le_total ((C.padded ε).cost a t) (ε*H) with hk|hk
  · exact hmin (hm ht hk)
  exact (hmin (hm zero_lt_one hc)).trans (hc.trans hk)

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {L : ℝ}

structure Bounded (C : Cloud Ω K) (L : ℝ) : Prop where
  large : 100 ≤ L
  nn : C.Nonnegative
  sum : C.total (fun _ => 1) ≤ L
  range : ∀ i ∈ C.s, ‖C.t i‖ ≤ L

theorem Bounded.start (h : C.Bounded L) : C.cost 0 1 ≤ 4*L^5 := by
  have hp : 1 ≤ L := by linarith [h.large]
  have hs : 1 ≤ L^2 := one_le_pow₀ hp
  calc
    _ ≤ (2 * L^2)^2 * C.total (fun _ => 1) := by
      apply C.total_le h.nn
      intro i hi
      have hu := pow_le_pow_left₀ (norm_nonneg _) (h.range i hi) 2
      simp only [gaugeQ,inv_one,sub_zero,one_mul]
      apply (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖C.t i‖^2)
        (show 1 + ‖C.t i‖^2 ≤ 2*L^2 by linarith) _).trans
      exact pow_le_pow_right₀ (by linarith) (by rcases dim_cases K with h|h <;> omega)
    _ ≤ (2 * L^2)^2 * L := mul_le_mul_of_nonneg_left h.sum (sq_nonneg _)
    _ = _ := by ring

theorem Bounded.moment (h : C.Bounded L) (v : K) (hv : ‖v‖ ≤ 1) :
    C.total (fun t => ‖t-v‖^(2*dim K)) ≤ 16*L^5 := by
  have hp : 1 ≤ L := by linarith [h.large]
  calc
    _ ≤ (2 * L)^4 * C.total (fun _ => 1) := by
      apply C.total_le h.nn
      intro i hi
      have hx : ‖C.t i-v‖ ≤ 2*L := (norm_sub_le _ _).trans (by linarith [h.range i hi])
      exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans
        (pow_le_pow_right₀ (by linarith) (by rcases dim_cases K with h|h <;> omega))
    _ ≤ (2 * L)^4 * L := mul_le_mul_of_nonneg_left h.sum (by positivity)
    _ = _ := by ring

theorem Bounded.perturbed (h : C.Bounded L) :
    (C.padded ((L^8)⁻¹)).cost 0 1 ≤ (L^8)⁻¹ * L^14 ∧
    (C.padded ((L^8)⁻¹)).pairCost ≤ C.pairCost + L⁻¹ := by
  have hn := h.large
  have hp : 1 ≤ L := by linarith
  have ht : 0 < L := by linarith
  have hε : (L^8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have hs : 1 ≤ L^5 := one_le_pow₀ hp
  constructor
  · rw [cost_pad,show (L^8)⁻¹*L^14=L^6 by field_simp]
    simp only [gaugeQ,inv_one,one_mul,sub_zero,norm_zero,norm_one,one_pow,
      show (0:ℝ)^2=0 by norm_num,add_zero,mul_one]
    have h₂ : ((1:ℝ)+1)^dim K ≤ 4 := by rcases dim_cases K with hd|hd <;> norm_num [hd]
    linarith only [h.start,hε,hs,mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (L^8)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right hn (show 0 ≤ L^5 by positivity)]
  rw [padded_pair]
  apply add_le_add_right
  have he : 2 * (C.total (fun t => ‖t-0‖^(2*dim K)) +
      C.total (fun t => ‖t-1‖^(2*dim K)) + (L^8)⁻¹) ≤ L^7 := by
    have hq : 66 ≤ L^2 := by nlinarith
    linarith only [h.moment 0 (by simp),h.moment 1 (by simp),hε,hs,
      mul_le_mul_of_nonneg_right hq (show 0 ≤ L^5 by positivity)]
  rw [mul_comm 2,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  convert! he using 1
  field_simp

theorem Bounded.center (h : C.Bounded L) :
    ∃ (b : K) (r : ℝ), 0 < r ∧ ‖b‖ ≤ L^15 ∧ r ≤ L^15 ∧ r⁻¹ ≤ L^15 ∧
      C.cost b r ^ 2 ≤ (beta K+1) * (C.pairCost + L⁻¹) := by
  have hn := h.large
  have hp : 1 ≤ L := by linarith
  have ht : 0 < L := by linarith
  have he : 0 < (L^8)⁻¹ := by positivity
  obtain ⟨b,r,hr,hb,hr₁,hr₂,ho⟩ := minimize h.nn he (one_le_pow₀ hp) h.perturbed.1
  have hs : L^14 ≤ L^15 := pow_le_pow_right₀ hp (by decide)
  refine ⟨b,r,hr,hb.trans hs,hr₁.trans hs,hr₂.trans ?_,?_⟩
  · rw [pow_succ L 14,mul_comm (L^14) L]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc : C.cost b r ≤ (C.padded ((L^8)⁻¹)).cost b r := by
    rw [cost_pad]
    exact (le_add_of_nonneg_right (mul_nonneg he.le
      (pow_nonneg (gaugeQ_pos _ hr _).le _))).trans (le_add_of_nonneg_right
      (mul_nonneg he.le (pow_nonneg (gaugeQ_pos _ hr _).le _)))
  exact (pow_le_pow_left₀ (C.cost_nn h.nn b hr) hc _).trans
    ((ho.bound hr).trans (mul_le_mul_of_nonneg_left h.perturbed.2
      (by linarith [beta_pos K])))

end Cloud

end Erdos89.Pencil

end

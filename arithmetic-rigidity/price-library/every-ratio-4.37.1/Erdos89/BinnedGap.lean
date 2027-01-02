module

public import Erdos89.EndpointCells

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

structure BinData (Ω X K J : Type) where
  p : Law Ω
  y : Ω → X
  t : Ω → K
  key : X → K → J
  N : ℝ
  pos : 0 < N

namespace BinData

variable (B : BinData Ω X K J)

def bin (x : Ω) := B.key (B.y x) (B.t x)
def label := joint B.bin B.t
def prior := B.p.marginal B.y
def post (y : X) := (B.p.given B.y y).marginal B.t
def weight (y : X) (t : K) := B.p.mass (joint B.t B.y) (t,y)
def density (k : J) (t : K) := B.p.mass B.label (k,t) / B.N
def raw (y : X) (t : K) :=
  B.density (B.key y t) t * √(B.prior.wt y) / B.weight y t
def cost (y : X) (t : K) := B.weight y t / B.density (B.key y t) t
def seen (y : X) (t : K) := (t,y) ∈ B.p.values (joint B.t B.y)

theorem density_nn (k : J) (t : K) : 0 ≤ B.density k t :=
  div_nonneg (B.p.mass_nonneg _ _) B.pos.le

theorem weight_nn (y : X) (t : K) : 0 ≤ B.weight y t := B.p.mass_nonneg _ _

theorem cost_nn (y : X) (t : K) : 0 ≤ B.cost y t :=
  div_nonneg (B.weight_nn _ _) (B.density_nn _ _)

theorem after_seen {y : X} (hy : y ∈ B.prior.space) {t : K} :
    t ∈ (B.post y).space ↔ B.seen y t := by
  change t ∈ (B.p.given B.y y).values B.t ↔ _
  rw [B.p.given_values hy,B.p.mem_after,seen,B.p.mem_values]
  simp only [joint,Prod.mk.injEq,and_comm]

theorem seen_y {y : X} {t : K} (h : B.seen y t) : y ∈ B.prior.space :=
  (Finset.mem_product.mp (B.p.joint_subset _ _ h)).2

theorem seen_t {y : X} {t : K} (h : B.seen y t) : t ∈ B.p.values B.t :=
  (Finset.mem_product.mp (B.p.joint_subset _ _ h)).1

theorem obs (x : Ω) (hx : x ∈ B.p.space) : B.seen (B.y x) (B.t x) :=
  B.p.val_mem (joint B.t B.y) hx

theorem seen_bin {y : X} {t : K} (h : B.seen y t) :
    B.key y t ∈ B.p.after B.bin B.t t := by
  obtain ⟨x,hx,he⟩ := B.p.mem_values.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.t x,B.y x) = (t,y) from he)
  exact B.p.mem_after.mpr ⟨x,hx,rfl,rfl⟩

theorem weight_pos {y : X} {t : K} (h : B.seen y t) : 0 < B.weight y t :=
  B.p.mass_pos h

theorem density_pos {y : X} {t : K} (h : B.seen y t) :
    0 < B.density (B.key y t) t := by
  obtain ⟨x,hx,he⟩ := B.p.mem_values.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.t x,B.y x) = (t,y) from he)
  exact div_pos (B.p.observed B.label hx) B.pos

theorem raw_pos {y : X} {t : K} (h : B.seen y t) : 0 < B.raw y t :=
  div_pos (mul_pos (B.density_pos h) (sqrt_pos.mpr (B.prior.pos _ (B.seen_y h))))
    (B.weight_pos h)

theorem cost_pos {y : X} {t : K} (h : B.seen y t) : 0 < B.cost y t :=
  div_pos (B.weight_pos h) (B.density_pos h)

theorem raw_identity {y : X} {t : K} (h : B.seen y t) :
    √(B.prior.wt y) * ((B.post y).wt t * B.raw y t) = B.density (B.key y t) t := by
  have hp := B.prior.pos _ (B.seen_y h)
  have hw := B.weight_pos h
  have he : (B.post y).wt t = B.weight y t / B.prior.wt y := B.p.given_mass (B.seen_y h) B.t t
  rw [he,raw]
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem log_identity {y : X} {t : K} (h : B.seen y t) :
    log (B.cost y t) - log (B.prior.wt y)/2 = -log (B.raw y t) := by
  have hp := B.prior.pos _ (B.seen_y h)
  have hw := B.weight_pos h
  have hd := B.density_pos h
  rw [cost,raw,log_div hw.ne' hd.ne',
    log_div (mul_pos hd (sqrt_pos.mpr hp)).ne' hw.ne',
    log_mul hd.ne' (sqrt_pos.mpr hp).ne',log_sqrt hp.le]
  ring

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω X K J)

theorem mass_bin (k : J) (t : K) :
    ∑ y ∈ B.p.after B.y B.label (k,t), B.weight y t = B.p.mass B.label (k,t) := by
  rw [← B.p.total_after B.y B.label (k,t)]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a,ha,he,rfl⟩ := B.p.mem_after.mp hy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.bin a,B.t a) = (k,t) from he)
  unfold weight mass
  congr 1
  ext z
  simp only [mem_fiber,joint,label,Prod.mk.injEq,bin]
  constructor
  · rintro ⟨hz,ht,hy⟩
    exact ⟨hz,hy,by rw [hy,ht],ht⟩
  exact fun ⟨hz,hy,_,ht⟩ => ⟨hz,ht,hy⟩

theorem cost_budget (t : K) (k : J) (E : Finset X)
    (hk : ∀ y ∈ E, B.key y t = k) :
    ∑ y ∈ E, B.cost y t ≤ B.N := by
  have hs : ∑ y ∈ E, B.weight y t ≤ B.p.mass B.label (k,t) := by
    rw [← B.mass_bin]
    rw [← Finset.sum_filter_ne_zero E]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro y hym
      obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hym
      have hne : (B.p.fiber (joint B.t B.y) (t,y)).Nonempty := by
        by_contra! hempty
        exact hn (by simp [weight,mass,hempty])
      obtain ⟨z,hz⟩ := hne
      obtain ⟨hz,he⟩ := B.p.mem_fiber.mp hz
      obtain ⟨ht,hy'⟩ := Prod.mk.inj (show (B.t z,B.y z) = (t,y) from he)
      exact B.p.mem_after.mpr ⟨z,hz,Prod.ext (by
        change B.key (B.y z) (B.t z) = k
        rw [ht,hy',hk _ hy]) ht,hy'⟩
    exact fun _ _ _ => B.weight_nn _ _
  have he (y) (hy : y ∈ E) : B.cost y t = B.weight y t / B.density k t := by
    rw [cost,hk _ hy]
  rw [Finset.sum_congr rfl he,← Finset.sum_div]
  rcases (B.density_nn k t).eq_or_lt with h|h
  · rw [← h,div_zero]; exact B.pos.le
  rw [div_le_iff₀ h,density,mul_div_cancel₀ _ B.pos.ne']
  exact hs

theorem score_identity (W : X → K → ℝ) :
    B.p.ent B.y / 2 +
      B.p.avg (fun z => W (B.y z) (B.t z) + log (B.cost (B.y z) (B.t z))) =
      B.prior.avg (fun y => (B.post y).avg (fun t => W y t - log (B.raw y t))) := by
  unfold prior post
  rw [B.p.avg_posterior B.t B.y (fun y t => W y t - log (B.raw y t)),ent,← avg_div,← avg_add]
  apply B.p.avg_congr
  intro z hz
  have he := B.log_identity (B.obs z hz)
  change _ - log (B.p.mass B.y (B.y z))/2 = _ at he
  linarith only [he]

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω X K J) (E : J → Set (Row K))

def overlay (t : K) (x : Row K) :=
  ∑ k ∈ B.p.after B.bin B.t t, (E k).indicator
    (fun _ => ENNReal.ofReal (B.density k t)) x

theorem overlay_meas (hm : ∀ j, MeasurableSet (E j)) (t : K) :
    Measurable (B.overlay E t) :=
  Finset.measurable_sum _ fun j _ => measurable_const.indicator (hm j)

theorem overlay_integral {H : ℝ} (hp : 0 < H)
    (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) (t : K) :
    ∫⁻ x, B.overlay E t x = ENNReal.ofReal (B.p.mass B.t t * H) := by
  rw [← B.p.total_after B.bin B.t t,Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (B.p.mass_nonneg _ _) hp.le)]
  unfold overlay
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hm j))]
  apply Finset.sum_congr rfl
  intro k _
  rw [lintegral_indicator (hm k),setLIntegral_const,hv,
    ← ENNReal.ofReal_mul (B.density_nn _ _),density,← mul_assoc,
    div_mul_cancel₀ _ B.pos.ne']
  rfl

def envelope {H : ℝ} (hp : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) : LabelDensity K where
  slopes := B.p.values B.t
  f := B.overlay E
  meas := B.overlay_meas E hm
  finite t := by rw [B.overlay_integral E hp hm hv]; exact ENNReal.ofReal_lt_top

theorem envelope_total {H : ℝ} (hp : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) :
    (B.envelope E hp hm hv).labelLaw univ = ENNReal.ofReal H := by
  rw [LabelDensity.total]
  simp only [envelope,B.overlay_integral E hp hm hv]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (B.p.mass_nonneg _ _) hp.le),
    ← Finset.sum_mul,B.p.mass_total,one_mul]

theorem envelope_covers {H : ℝ} (hp : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) {C : Cells X K}
    (he : ∀ y t, B.seen y t → ∀ z ∈ C.box y, normal t z ∈ E (B.key y t))
    {y : X} (hy : y ∈ B.prior.space) {D : Posterior K}
    (hd : D.p = B.post y) (ha : ∀ t, D.a t ≤ B.raw y t) :
    (B.envelope E hp hm hv).Covers D (C.box y) (B.prior.wt y) := by
  constructor
  · rw [hd]
    exact fun t ht => B.seen_t ((B.after_seen hy).mp ht)
  intro t ht z hz
  have h := (B.after_seen hy).mp (hd ▸ ht)
  have hh : D.coef t ≤ (B.post y).wt t * B.raw y t := by
    unfold Posterior.coef
    rw [hd]
    exact mul_le_mul_of_nonneg_left (ha t) ((B.post y).pos t ((B.after_seen hy).mpr h)).le
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh
    (sqrt_nonneg _))) ?_
  rw [B.raw_identity h]
  have hf := Finset.single_le_sum (f:=fun k => (E k).indicator
    (fun _ => ENNReal.ofReal (B.density k t)) (normal t z))
    (fun _ _ => bot_le) (B.seen_bin h)
  rw [indicator_of_mem (he _ _ h z hz)] at hf
  exact hf

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω (α × γ) K J)

def left (x : Ω) := (B.y x).1
def right (x : Ω) := (B.y x).2

def Narrow (W : ℝ) :=
  ∀ t ∈ B.p.values B.t, ∀ k : J, ∀ F : Finset (α × γ),
    (∀ y ∈ F, B.key y t = k) →
    (∀ a : α, ((F.filter (fun y => y.1 = a)).card:ℝ) ≤ W * B.N) ∧
    (∀ b : γ, ((F.filter (fun y => y.2 = b)).card:ℝ) ≤ W * B.N)

theorem count_weight {ι ρ : Type} (p : Law Ω) (X : Ω → ι) (F : Finset ρ) (v : ρ → ι)
    (h : ∀ y ∈ F, v y ∈ p.values X) {M : ℝ}
    (hc : ∀ i, ((F.filter (fun y => v y = i)).card:ℝ) ≤ M) :
    ∑ y ∈ F, p.mass X (v y) ≤ M := by
  rw [← Finset.sum_fiberwise_of_maps_to h,← mul_one M,← p.mass_total X,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : ∑ y ∈ F.filter (fun y => v y = i), p.mass X (v y) =
      ∑ _y ∈ F.filter (fun y => v y = i), p.mass X i := by
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (p.mass_nonneg _ _)

theorem count_pair {F : Finset (α × γ)} {k : J} {t : K} {W : ℝ}
    (hc : B.Narrow W) (ht : t ∈ B.p.values B.t)
    (hf : ∀ y ∈ F, B.seen y t ∧ B.key y t = k) :
    ∑ y ∈ F, √(B.p.productMass B.left B.right y) ≤ W * B.N := by
  obtain ⟨ha,hb⟩ := hc t ht k F fun y hy => (hf y hy).2
  have hm (y) (hy : y ∈ F) : y ∈ B.p.values (joint B.left B.right) := B.seen_y (hf y hy).1
  have h₁ := count_weight B.p B.left F Prod.fst (fun y hy =>
    (Finset.mem_product.mp (B.p.joint_subset _ _ (hm y hy))).1) ha
  have h₂ := count_weight B.p B.right F Prod.snd (fun y hy =>
    (Finset.mem_product.mp (B.p.joint_subset _ _ (hm y hy))).2) hb
  calc
    _ ≤ ∑ y ∈ F, (B.p.mass B.left y.1 + B.p.mass B.right y.2)/2 := by
      apply Finset.sum_le_sum
      intro y _
      rw [productMass,Real.sqrt_mul (B.p.mass_nonneg _ _)]
      linarith only [sq_nonneg (√(B.p.mass B.left y.1) - √(B.p.mass B.right y.2)),
        Real.sq_sqrt (B.p.mass_nonneg B.left y.1),Real.sq_sqrt (B.p.mass_nonneg B.right y.2)]
    _ ≤ _ := by rw [← Finset.sum_div,Finset.sum_add_distrib]; linarith

theorem count_all {W : ℝ} (hc : B.Narrow W) :
    ∑ z ∈ B.p.values (joint B.t B.y), B.density (B.key z.2 z.1) z.1 *
      √(B.p.productMass B.left B.right z.2) ≤ W := by
  let f := fun z : K × (α × γ) => (B.key z.2 z.1,z.1)
  let S := B.p.values (joint B.t B.y)
  have hf : ∀ z ∈ S, f z ∈ B.p.values B.label := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := B.p.mem_values.mp hz
    exact B.p.val_mem B.label hx
  rw [← Finset.sum_fiberwise_of_maps_to hf,← one_mul W,← B.p.mass_total B.label,
    Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  rintro ⟨k,t⟩ hk
  let G := S.filter (fun z => f z = (k,t))
  have he (z) (hz : z ∈ G) : z.1 = t ∧ B.key z.2 z.1 = k := by
    have ⟨h₁,h₂⟩ := Prod.mk.inj (Finset.mem_filter.mp hz).2
    exact ⟨h₂,h₁⟩
  let F := G.image Prod.snd
  have hi : InjOn Prod.snd (G : Set (K × (α × γ))) :=
    fun x hx y hy h => Prod.ext ((he x hx).1.trans (he y hy).1.symm) h
  have hm (y) (hy : y ∈ F) : B.seen y t ∧ B.key y t = k := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [← (he z hz).1]
    exact ⟨(Finset.mem_filter.mp hz).1,(he z hz).2⟩
  have ht := (Finset.mem_product.mp (B.p.joint_subset _ _ hk)).2
  have ha := B.count_pair hc ht hm
  unfold F at ha
  rw [Finset.sum_image hi] at ha
  have hb := mul_le_mul_of_nonneg_left ha (B.density_nn k t)
  rw [Finset.mul_sum,mul_comm W,← mul_assoc,density,div_mul_cancel₀ _ B.pos.ne'] at hb
  refine le_trans ?_ hb
  exact le_of_eq (Finset.sum_congr rfl fun z hz => by
    rw [(he _ hz).2,(he _ hz).1,density])

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

theorem clipped_log {a L r : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r) :
    log a - log (min L a) ≤ a*√r/L + Law.slack r/2 := by
  rcases le_total a L with h|h
  · rw [min_eq_right h,sub_self]
    have := Law.slack_nn hr
    positivity
  rw [min_eq_left h]
  have hs := sqrt_pos.mpr hr
  have he := log_le_sub_one_of_pos (div_pos (mul_pos ha hs) hL)
  rw [log_div (mul_pos ha hs).ne' hL.ne',log_mul ha.ne' hs.ne',log_sqrt hr.le] at he
  unfold Law.slack
  linarith

namespace BinData

variable (B : BinData Ω (α × γ) K J)

def ratio (y : α × γ) := B.p.infoRatio B.left B.right y
def info := B.p.info B.left B.right

theorem info_nn : 0 ≤ B.info := B.p.info_nonneg _ _

theorem ratio_positive {y : α × γ} (hy : y ∈ B.prior.space) : 0 < B.ratio y :=
  B.p.ratio_pos _ _ hy

theorem info_bound :
    B.p.avg (fun x => Law.slack (B.ratio (B.y x))) ≤ B.info := by
  rw [← avg_marginal B.p B.y (fun y => Law.slack (B.ratio y))]
  exact B.p.ratio_slack B.left B.right

theorem adjust_ratio {y : α × γ} (hy : y ∈ B.prior.space) :
    √(B.prior.wt y)*√(B.ratio y) = √(B.p.productMass B.left B.right y) := by
  rw [← sqrt_mul (B.prior.pos _ hy).le]
  exact congrArg Real.sqrt (B.p.cancel_ratio B.left B.right hy)

theorem count_adjusted {W : ℝ} (hc : B.Narrow W) :
    B.p.avg (fun x => B.raw (B.y x) (B.t x) * √(B.ratio (B.y x))) ≤ W := by
  refine le_trans (B.p.avg_factors (joint B.t B.y)
    (fun z => B.raw z.2 z.1 * √(B.ratio z.2))).le ?_
  apply le_trans _ (B.count_all hc)
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro ⟨t,y⟩ h
  change B.weight y t * (B.raw y t * √(B.ratio y)) = _
  rw [raw,← mul_assoc,mul_div_cancel₀ _ (B.weight_pos h).ne',mul_assoc,B.adjust_ratio (B.seen_y h)]

theorem clip_bound {W L : ℝ} (hc : B.Narrow W) (hL : 0 < L) :
    B.prior.avg (fun y => (B.post y).avg (fun t => log (B.raw y t) - log (min L (B.raw y t))))
      ≤ W / L + B.info / 2 := by
  unfold prior post
  rw [B.p.avg_posterior B.t B.y (fun y t => log (B.raw y t) - log (min L (B.raw y t)))]
  refine le_trans (B.p.avg_mono fun x hx => clipped_log (B.raw_pos (B.obs x hx)) hL
    (B.ratio_positive (B.seen_y (B.obs x hx)))) ?_
  rw [avg_add,avg_div,avg_div]
  exact add_le_add (div_le_div_of_nonneg_right (B.count_adjusted hc) hL.le)
    (div_le_div_of_nonneg_right B.info_bound (by norm_num))

theorem score_clipped {W L : ℝ} (hc : B.Narrow W) (hL : 0 < L) (F : α × γ → K → ℝ) :
    B.prior.avg (fun y => (B.post y).avg (fun t => F y t - log (min L (B.raw y t)))) ≤
      B.p.ent B.y/2 + B.p.avg (fun x => F (B.y x) (B.t x) + log (B.cost (B.y x) (B.t x))) +
      (W/L + B.info/2) := by
  rw [B.score_identity]
  refine le_trans ?_ (add_le_add_right (B.clip_bound hc hL) _)
  rw [← avg_add]
  apply B.prior.avg_mono
  intro y _
  rw [← avg_add]
  exact (B.post y).avg_mono fun t _ => by linarith

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω X K J) {c L W H δ : ℝ} {A : Menu K}

def Bounded (L : ℝ) := ∀ x ∈ B.p.space, ‖B.t x‖ ≤ L

theorem prepare (hA : Menu K) (hL : 100 ≤ L) (hB : B.Bounded L) :
    ∃ (D : X → Posterior K) (T : X → VolumeTest K),
      (∀ y, ((D y).test (T y)).Valid hA L) ∧
      ∀ y ∈ B.prior.space, (D y).p = B.post y ∧
        (D y).a = (fun t => min L (B.raw y t)) ∧ (D y).Fit hA L (T y) := by
  have hx (y) (hy : y ∈ B.prior.space) :=
    Posterior.fit_exists hA (B.post y) (fun t => min L (B.raw y t)) hL
      (fun _ ht => lt_min (by linarith) (B.raw_pos ((B.after_seen hy).mp ht)))
      (fun _ _ => min_le_left _ _) (fun t ht => by
        obtain ⟨x,hx,rfl⟩ := B.p.mem_values.mp (B.seen_t ((B.after_seen hy).mp ht))
        exact hB x hx)
  obtain ⟨z,hz⟩ := B.prior.nonempty
  let v : X → X := fun y => if y ∈ B.prior.space then y else z
  have hv (y) : v y ∈ B.prior.space := by unfold v; split <;> assumption
  choose D T h using fun y => hx (v y) (hv y)
  refine ⟨D,T,fun y => (h y).2.2.valid,?_⟩
  intro y hy
  simpa only [v,if_pos hy] using h y

variable (F : BinData Ω (α × γ) K J)

theorem discrete_gap (h : BlockGap A L δ c) (hL : 100 ≤ L) (hB : F.Bounded L)
    (hn : F.Narrow W) {C : Cells (α × γ) K} {U V : Mat K →ₗ[ℝ] Row K}
    (he : C.Endpoints U V)
    {E : J → Set (Row K)} (hH : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (F.N*H))
    (hf : ∀ y t, F.seen y t → ∀ z ∈ C.box y, normal t z ∈ E (F.key y t))
    (hd : H^2 ≤ 1+δ) (hδ : 0 ≤ δ) :
    ∃ G : α × γ → ChartTest K, (∀ y, (G y).Valid A L) ∧
      c ≤ F.p.ent F.y/2 +
        F.p.avg (fun x => (G (F.y x)).score (F.t x) + log (F.cost (F.y x) (F.t x))) +
        W/L + F.info := by
  obtain ⟨D,T,hg,hf'⟩ := F.prepare A hL hB
  let G := fun y => (D y).test (T y)
  refine ⟨G,hg,?_⟩
  have hr (y) (hy : y ∈ F.prior.space) :
      (F.envelope E hH hm hv).Covers (D y) (C.box y) (F.prior.wt y) := by
    obtain ⟨ha,hb,_⟩ := hf' y hy
    exact F.envelope_covers E hH hm hv hf hy ha (fun t => by rw [hb]; exact min_le_right _ _)
  have hs := h.cells (T:=T) (fun y hy => (hf' y hy).2.2) hr
    (F.envelope_total E hH hm hv) hH hd hδ he.left he.right F.info_nn
    (he.control F.p F.left F.right)
  have hh := F.score_clipped hn (by linarith : 0 < L) (fun y => (G y).score)
  have hx : F.prior.avg (fun y => (D y).p.avg (fun t =>
      ((D y).test (T y)).score t - log ((D y).a t))) =
      F.prior.avg (fun y => (F.post y).avg (fun t =>
        (G y).score t - log (min L (F.raw y t)))) := by
    apply F.prior.avg_congr
    intro y hy
    rw [(hf' y hy).1,(hf' y hy).2.1]
  rw [hx] at hs
  linarith only [hs,hh]

end BinData

end Erdos89.Pencil

end

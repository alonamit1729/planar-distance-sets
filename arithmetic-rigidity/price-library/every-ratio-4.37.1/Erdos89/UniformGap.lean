module

public import Erdos89.FitPosterior

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace Posterior

variable {D : ℕ → Posterior K} {A : ℕ → Menu K} {L : ℕ → ℝ} {T : ℕ → VolumeTest K}

structure Tight (D : ℕ → Posterior K) (A : ℕ → Menu K)
    (L : ℕ → ℝ) (T : ℕ → VolumeTest K) : Prop where
  fit : ∀ i, (D i).Fit (A i) (L i) (T i)
  cap : Tendsto L atTop atTop
  tests : Exhausts A
  loss : Tendsto (fun i => (D i).defect (A i) (L i) (T i)) atTop (𝓝 0)

theorem Tight.sharp (h : Tight D A L T) : SharpTests (fun i => (D i).original) := by
  intro U ε hε
  filter_upwards [h.tests.2 U,h.loss.eventually_lt_const (lt_min one_pos hε)] with i hi hl
  rw [original,Law.draw_integral]
  have hh := ((h.fit i).compete U hi).trans_lt hl
  rcases lt_min_iff.mp hh with ⟨h₁,h₂⟩
  exact le_of_lt (by
    change (D i).award U < ε
    rw [min_eq_right ((min_lt_iff.mp h₁).resolve_left (lt_irrefl _)).le] at h₂
    exact h₂)

theorem Tight.below (h : Tight D A L T) :
    Below atTop (fun i => (D i).original) (fun i => (D i).changed) := by
  have hj : Tendsto (fun i => (D i).jensen) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
      (fun i => (D i).jensen_nn) (fun i => (h.fit i).parts.2.2.1)
  exact Law.below_of_error hj fun i s _ => (D i).p.draw_tilt _ (D i).weight_pos s

theorem Tight.target (h : Tight D A L T) :
    Tendsto (fun i => (D i).target) atTop (𝓝 1) :=
  Law.slack_tendsto (fun i => (D i).target_pos)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
      (fun i => Law.slack_nn (D i).target_pos) (fun i => (h.fit i).parts.2.1))

theorem Tight.mass (h : Tight D A L T) : Tendsto (fun i => (D i).mass) atTop (𝓝 1) := by
  have he : Tendsto (fun i => (D i).mass + (L i)⁻¹ - (D i).target) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
      (fun i => sub_nonneg.mpr (h.fit i).balanced) (fun i => (h.fit i).parts.1)
  simpa only [sub_add_cancel,add_sub_cancel_right,zero_add,sub_zero,Function.comp_apply] using
    (he.add h.target).sub (tendsto_inv_atTop_zero.comp h.cap)

theorem Tight.factors (h : Tight D A L T) :
    Tendsto (fun i => (D i).factor) atTop (𝓝 (beta K+1)) := by
  have hp : beta K+1 ≠ 0 := by linarith [beta_pos K]
  have ht := (h.target.mul_const (beta K+1)).div h.mass one_ne_zero
  rw [one_mul,div_one] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [Pi.div_apply,Posterior.target,div_mul_cancel₀ _ hp,factor]

theorem Tight.converge (h : Tight D A L T) :
    Weak atTop (fun i => (D i).pairs) (reference K (pairFactor K)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.mass.eventually_const_lt zero_lt_one)
  have he (i : ℕ) : (D (i+N)).pairs = pairLaw (D (i+N)).changed (D (i+N)).factor :=
    if_pos (hN _ (Nat.le_add_left _ _))
  have ht := tendsto_add_atTop_nat N
  have hs : SharpTests (fun i => (D (i+N)).original) :=
    fun U ε hε => ht.eventually (h.sharp U ε hε)
  have hw := hs.pair_limit (μ:=fun i => (D (i+N)).changed) (a:=fun i => (D (i+N)).factor)
    (fun i => inferInstance) (fun i => inferInstance) (h.below.comp ht)
    (fun i => (D (i+N)).factor_nn) (h.factors.comp ht) (fun i => he i ▸ (D (i+N)).pairs_prob)
  have hw' : Weak atTop (fun i => (D (i+N)).pairs) (reference K (pairFactor K)) :=
    hw.same (Eventually.of_forall fun i => (he i).symm) (fun i => inferInstance)
  exact ⟨fun _ => inferInstance,hw'.limit,(tendsto_add_atTop_iff_nat N).mp hw'.tendsto⟩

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

variable {Ω : Type}

def outputLaw (m : Measure (Line K)) (D : Posterior K) :=
  (m.prod D.pairs).map evaluate

theorem evaluate_meas : Measurable (evaluate (K:=K)) := by
  unfold evaluate onLine
  fun_prop

def RawBound (p : Law Ω) (m : Ω → Measure (Line K)) (D : Ω → Posterior K)
    (P : Measure (Label K)) (δ : ℝ) :=
  ∀ s, MeasurableSet s →
    (∑ x ∈ p.space, ENNReal.ofReal (p.wt x * (D x).mass) * outputLaw (m x) (D x) s) ≤
      P.prod P s + ENNReal.ofReal δ

def EndpointBound (μ : Measure (Mat K)) (U V : Mat K →ₗ[ℝ] Row K) (I : ℝ) :=
  ∀ s, MeasurableSet s → μ.map (U.prod V) s ≤ (μ.map U).prod (μ.map V) s +
    ENNReal.ofReal (2*√I)

structure Batch (A : Menu K) (L δ : ℝ) where
  X : Type
  p : Law X
  D : X → Posterior K
  T : X → VolumeTest K
  m : X → Measure (Line K)
  P : Measure (Label K)
  U : Mat K →ₗ[ℝ] Row K
  V : Mat K →ₗ[ℝ] Row K
  I : ℝ
  pos : 0 ≤ I
  fit : ∀ x ∈ p.space, (D x).Fit A L (T x)
  sample : ∀ x ∈ p.space, IsProbabilityMeasure (m x)
  line : ∀ x ∈ p.space, ∀ᵐ a ∂m x, goodLine a
  prob : IsProbabilityMeasure P
  diffuse : Diffuse P
  raw : RawBound p m D P δ
  left : Function.Surjective U
  right : Function.Surjective V
  independent : EndpointBound ((p.mix m).map decode) U V I

namespace Batch

variable {A : Menu K} {L δ : ℝ} (B : Batch A L δ)

def err (x : B.X) := (B.D x).defect A L (B.T x)
def loss := B.p.avg B.err + B.I
def income := B.p.avg (fun x => (B.D x).p.avg (fun t =>
  ((B.D x).test (B.T x)).score t - log ((B.D x).a t)))

theorem err_nn (x : B.X) (hx : x ∈ B.p.space) : 0 ≤ B.err x :=
  (B.fit _ hx).nn

theorem loss_nn : 0 ≤ B.loss := add_nonneg (B.p.avg_nonneg B.err_nn) B.pos

theorem out_prob (x : B.X) (hx : x ∈ B.p.space) :
    IsProbabilityMeasure (outputLaw (B.m x) (B.D x)) := by
  have := B.sample _ hx
  exact map_prob (by infer_instance) evaluate_meas

theorem avg_mass (hδ : 0 ≤ δ) :
    B.p.avg (fun x => (B.D x).mass) ≤ 1 + δ := by
  have := B.prob
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,Law.avg,
    ENNReal.ofReal_sum_of_nonneg (fun x hx => mul_nonneg (B.p.pos _ hx).le (B.D x).mass_nn)]
  have hr := B.raw _ MeasurableSet.univ
  rw [measure_univ] at hr
  refine le_trans ?_ hr
  refine Finset.sum_le_sum fun x hx => ?_
  have := B.out_prob x hx
  rw [measure_univ,mul_one]

theorem loss_bound (hδ : 0 ≤ δ) :
    B.loss ≤ 2*B.income + B.I + δ + L⁻¹ + 4*A.err := by
  unfold loss err Posterior.defect income
  rw [Law.avg_add,Law.avg_add,Law.avg_sub,Law.avg_add,Law.avg_const,Law.avg_const,Law.avg_mul,
    Law.avg_const]
  linarith only [B.avg_mass hδ]

theorem compare (s : Set (Label K × Label K)) (hs : MeasurableSet s) :
    (experiment B.p B.m (fun x => (B.D x).pairs)).map evaluate s ≤
      B.P.prod B.P s + (ENNReal.ofReal δ +
        ENNReal.ofReal (B.p.avg (fun x => Law.shortage (B.D x).mass))) := by
  rw [experiment,Law.mix_map _ _ evaluate_meas,← add_assoc]
  exact (B.p.mix_deficit B.out_prob (fun x _ => (B.D x).mass_nn) s).trans
    (add_le_add_left (B.raw s hs) _)

end Batch

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace Batch

variable {A : ℕ → Menu K} {L δ : ℕ → ℝ}
    {B : ∀ i, Batch (A i) (L i) (δ i)}

theorem small (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0)) :
    Law.SmallMean (fun i => (B i).p) (fun i => (B i).err) :=
  ⟨fun i => (B i).err_nn,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (B i).p.avg_nonneg (B i).err_nn)
      (fun i => le_add_of_nonneg_right (B i).pos)⟩

theorem shortage_limit (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) :
    Tendsto (fun i => (B i).p.avg (fun x => Law.shortage ((B i).D x).mass)) atTop (𝓝 0) := by
  apply (small h).test (f:=fun i x => Law.shortage ((B i).D x).mass) zero_le_one
  · intro i x _
    rw [abs_of_nonneg (Law.shortage_nn _)]
    exact max_le (sub_le_self _ ((B i).D x).mass_nn) zero_le_one
  intro φ hφ x hx he
  have ht : Posterior.Tight (fun i => (B (φ i)).D (x i)) (A ∘ φ) (L ∘ φ)
      (fun i => (B (φ i)).T (x i)) :=
    ⟨fun i => (B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩
  simpa only [Law.shortage,sub_self,max_self] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ht.mass).max (tendsto_const_nhds (x:=(0:ℝ)))

theorem atSmall (hL : Tendsto L atTop atTop) (hA : Exhausts A) :
    Law.AtSmall (fun i => (B i).p) (fun i => (B i).err)
      (fun i x => ((B i).D x).pairs) (reference K (pairFactor K)) := by
  intro φ hφ x hx he
  exact Posterior.Tight.converge (A:=A ∘ φ) (L:=L ∘ φ) (D:=fun i => (B (φ i)).D (x i))
    (T:=fun i => (B (φ i)).T (x i))
    ⟨fun i => (B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩

theorem limit_prob (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) :
    IsProbabilityMeasure (reference K (pairFactor K)) := by
  have hx (i) : ∃ x ∈ (B i).p.space, (B i).err x ≤ (B i).p.avg (B i).err := by
    by_contra! hc
    have hh := (B i).p.avg_pos (w:=fun x => (B i).err x - (B i).p.avg (B i).err)
      (fun _ hx => sub_pos.mpr (hc _ hx))
    rw [Law.avg_sub,Law.avg_const,sub_self] at hh
    exact lt_irrefl _ hh
  choose x hx he using hx
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (small h).small (fun i => (B i).err_nn _ (hx i)) he
  exact (atSmall (B:=B) hL hA id tendsto_id x hx ht).limit

theorem impossible (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) (hδ : Tendsto δ atTop (𝓝 0)) : False := by
  have := limit_prob h hL hA
  refine finite_gap (pairFactor_reg K) (atSmall (B:=B) hL hA) (small h)
    (fun i => (B i).sample) (fun _ _ _ => inferInstance) (fun i => (B i).line)
    (fun _ _ _ => Posterior.pairs_distinct _) (fun i => (B i).prob)
    (fun i => (B i).diffuse) ?_ (fun i => (B i).left) (fun i => (B i).right) ?_
  · refine ⟨_,?_,Eventually.of_forall fun i => (B i).compare⟩
    simpa only [ENNReal.ofReal_zero,add_zero] using (ENNReal.tendsto_ofReal hδ).add
      (ENNReal.tendsto_ofReal (shortage_limit h hL hA))
  have hi : Tendsto (fun i => (B i).I) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (B i).pos) (fun i => le_add_of_nonneg_left ((B i).p.avg_nonneg (B i).err_nn))
  exact Law.below_of_error hi (fun i => (B i).independent)

end Batch

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

theorem batch_gap {A : ℕ → Menu K} {L δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ B : Batch (A i) (L i) (δ i), c ≤ B.loss := by
  simp only [eventually_atTop]
  by_contra! hc
  choose φ hφ B hB using fun j : ℕ => hc (1/((j:ℝ)+1)) (by positivity) j
  have ht := tendsto_atTop_mono hφ tendsto_id
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (fun i => (B i).loss_nn)
    (fun i => (hB i).le)
  exact Batch.impossible (A:=A ∘ φ) (L:=L ∘ φ) (δ:=δ ∘ φ) (B:=B)
    he (hL.comp ht) (hA.comp ht) (hδ.comp ht)

theorem income_gap {A : ℕ → Menu K} {L δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, 0 ≤ δ i →
      ∀ B : Batch (A i) (L i) (δ i), c ≤ B.income + B.I / 2 := by
  obtain ⟨c,hc,h⟩ := batch_gap hL hA hδ
  have he : Tendsto (fun i => δ i + (L i)⁻¹ + 4*(A i).err) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (hδ.add (tendsto_inv_atTop_zero.comp hL)).add (hA.1.const_mul 4)
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [h,he.eventually_lt_const (half_pos hc)] with i hi he' hd B
  linarith only [hi B,B.loss_bound hd,he']

end Erdos89.Pencil

end

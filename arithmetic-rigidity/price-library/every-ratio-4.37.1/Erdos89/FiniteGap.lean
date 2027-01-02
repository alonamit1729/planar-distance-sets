module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.CompactGap

@[expose] public section

/-!
# Mixing general probability measures with finite weights
-/

noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Law Ω) {m : Ω → Measure X} {ν : Measure Y}

def mix (p : Law Ω) (m : Ω → Measure X) : Measure X :=
  ∑ x ∈ p.space, ENNReal.ofReal (p.wt x) • m x

theorem mix_eval (m : Ω → Measure X) (s : Set X) :
    p.mix m s = ∑ x ∈ p.space, ENNReal.ofReal (p.wt x) * m x s := by
  simp only [mix,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]

theorem mix_prob (h : ∀ x ∈ p.space, IsProbabilityMeasure (m x)) :
    IsProbabilityMeasure (p.mix m) := by
  constructor
  rw [mix_eval]
  have he : ∀ x ∈ p.space, ENNReal.ofReal (p.wt x) * m x Set.univ =
      ENNReal.ofReal (p.wt x) := by
    intro x hx
    have := h x hx
    rw [measure_univ,mul_one]
  rw [Finset.sum_congr rfl he,← ENNReal.ofReal_sum_of_nonneg (fun x hx => (p.pos x hx).le),
    p.total,ENNReal.ofReal_one]

theorem mix_map (m : Ω → Measure X) {f : X → Y} (hf : Measurable f) :
    (p.mix m).map f = p.mix (fun x => (m x).map f) := by
  ext s hs
  simp only [Measure.map_apply hf hs,mix_eval]

theorem mix_lintegral (m : Ω → Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ a, f a ∂p.mix m = ∑ x ∈ p.space,
      ENNReal.ofReal (p.wt x) * ∫⁻ a, f a ∂m x := by
  simp only [mix,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]

theorem mix_integral (m : Ω → Measure X) (f : X → ℝ)
    (hf : ∀ x ∈ p.space, Integrable f (m x)) :
    ∫ a, f a ∂p.mix m = p.avg (fun x => ∫ a, f a ∂m x) := by
  rw [mix,integral_finsetSum_measure,avg]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [integral_smul_measure,ENNReal.toReal_ofReal (p.pos x hx).le,smul_eq_mul]
  exact fun x hx => (hf x hx).smul_measure ENNReal.ofReal_ne_top

theorem mix_prod (m : Ω → Measure X) (ν : Measure Y) [SFinite ν] :
    (p.mix m).prod ν = p.mix (fun x => (m x).prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs,mix_lintegral,mix_eval]
  exact Finset.sum_congr rfl fun _ _ => by rw [Measure.prod_apply hs]

theorem prod_mix (m : Ω → Measure X) (ν : Measure Y) [SFinite ν] [∀ x, IsProbabilityMeasure (m x)] :
    ν.prod (p.mix m) = p.mix (fun x => ν.prod (m x)) := by
  have := p.mix_prob (m:=m) (fun _ _ => inferInstance)
  ext s hs
  rw [Measure.prod_apply_symm hs,mix_lintegral,mix_eval]
  exact Finset.sum_congr rfl fun _ _ => by rw [Measure.prod_apply_symm hs]

theorem mix_congr {m n : Ω → Measure X} (he : ∀ x ∈ p.space, m x = n x) :
    p.mix m = p.mix n :=
  Finset.sum_congr rfl fun x hx => by rw [he _ hx]

theorem ae_mix {s : X → Prop} (h : ∀ x ∈ p.space, ∀ᵐ a ∂m x, s a) :
    ∀ᵐ a ∂p.mix m, s a := by
  rw [ae_iff,mix_eval]
  exact Finset.sum_eq_zero fun x hx => by rw [ae_iff.mp (h x hx),mul_zero]

theorem mix_pair_fst (m : Ω → Measure X) (n : Ω → Measure Y)
    (h : ∀ x ∈ p.space, IsProbabilityMeasure (n x)) :
    (p.mix fun x => (m x).prod (n x)).fst = p.mix m := by
  rw [Measure.fst,mix_map _ _ measurable_fst]
  apply mix_congr
  intro x hx
  have := h x hx
  exact Measure.fst_prod

theorem mix_pair_map (m : Ω → Measure X) (n : Ω → Measure Y)
    (hm : ∀ x ∈ p.space, IsProbabilityMeasure (m x))
    (h : ∀ x ∈ p.space, IsProbabilityMeasure (n x)) {Z : Type*} [MeasurableSpace Z]
    {f : X → Z} (hf : Measurable f) :
    (p.mix fun x => (m x).prod (n x)).map (Prod.map f id) =
      p.mix (fun x => ((m x).map f).prod (n x)) := by
  rw [mix_map _ _ (hf.prodMap measurable_id)]
  apply mix_congr
  intro x hx
  have := h x hx
  have := hm x hx
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e f : ∀ i, Ω i → ℝ}

theorem abs_avg_le {X : Type*} (p : Law X) (f : X → ℝ) :
    |p.avg f| ≤ p.avg (fun x => |f x|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
  exact fun x hx => by rw [abs_mul,abs_of_pos (p.pos x hx)]

structure SmallMean (p : ∀ i, Law (Ω i)) (e : ∀ i, Ω i → ℝ) : Prop where
  nonneg : ∀ i, ∀ x ∈ (p i).space, 0 ≤ e i x
  small : Tendsto (fun i => (p i).avg (e i)) atTop (𝓝 0)

theorem SmallMean.comp (h : SmallMean p e) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    SmallMean (fun i => p (φ i)) (fun i => e (φ i)) :=
  ⟨fun i => h.nonneg (φ i), h.small.comp hφ⟩

theorem SmallMean.uniform (h : SmallMean p e)
    (hf : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ x : ∀ i, Ω (φ i), (∀ i, x i ∈ (p (φ i)).space) →
      Tendsto (fun i => e (φ i) (x i)) atTop (𝓝 0) →
      Tendsto (fun i => f (φ i) (x i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ x ∈ (p i).space, e i x < δ → |f i x| < ε := by
  simp only [eventually_atTop]
  by_contra! hc
  choose φ hφ x hx he hh using fun j : ℕ =>
    hc (1/((j:ℝ)+1)) (by positivity) j
  have ht := tendsto_atTop_mono hφ tendsto_id
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    (fun i => h.nonneg _ _ (hx i)) (fun i => (he i).le)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (hf φ ht x hx h0) _ hε).exists
  simp only [Real.dist_eq,sub_zero] at hi
  exact (hh i).not_gt hi

theorem SmallMean.test (h : SmallMean p e) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ i, ∀ x ∈ (p i).space, |f i x| ≤ B)
    (hf : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ x : ∀ i, Ω (φ i), (∀ i, x i ∈ (p (φ i)).space) →
      Tendsto (fun i => e (φ i) (x i)) atTop (𝓝 0) →
      Tendsto (fun i => f (φ i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => (p i).avg (f i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := h.uniform hf (half_pos hε)
  have ht : Tendsto (fun i => B/δ * (p i).avg (e i)) atTop (𝓝 0) := by
    simpa using h.small.const_mul (B/δ)
  filter_upwards [hd,ht.eventually_lt_const (half_pos hε)] with i hi hi'
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt (abs_avg_le _ _)
  have ha : (p i).avg (fun x => |f i x|) ≤
      (p i).avg (fun x => ε/2 + B/δ * e i x) := by
    apply avg_mono
    intro x hx
    by_cases he : e i x < δ
    · exact (hi x hx he).le.trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hb hδ.le) (h.nonneg i x hx)))
    apply (hB i x hx).trans (le_add_of_nonneg_of_le (half_pos hε).le _)
    exact (div_mul_cancel₀ B hδ.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt he) (div_nonneg hb hδ.le))
  rw [avg_add,avg_const,avg_mul] at ha
  exact ha.trans_lt (by linarith)

end Erdos89.Law

end

/-!
# Conditional limits in finite mixtures
-/

noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e f : ∀ i, Ω i → ℝ}

open Erdos89.Pencil

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    {m : ∀ i, Ω i → Measure X} {g : ∀ i, Ω i → Measure Y} {μ : Measure X} {ν : Measure Y}

def AtSmall (p : ∀ i, Law (Ω i)) (e : ∀ i, Ω i → ℝ)
    (g : ∀ i, Ω i → Measure Y) (ν : Measure Y) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    ∀ x : ∀ i, Ω (φ i), (∀ i, x i ∈ (p (φ i)).space) →
    Tendsto (fun i => e (φ i) (x i)) atTop (𝓝 0) →
    Weak atTop (fun i => g (φ i) (x i)) ν

omit [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] in
theorem AtSmall.comp (h : AtSmall p e g ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    AtSmall (fun i => p (φ i)) (fun i => e (φ i)) (fun i => g (φ i)) ν :=
  fun ψ hψ x hx he => h (φ ∘ ψ) (hφ.comp hψ) x hx he

theorem AtSmall.joint [IsProbabilityMeasure ν] (h : AtSmall p e g ν) (he : SmallMean p e)
    (hg : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (g i x))
    (hm : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (m i x))
    {s : Set X} (hs : IsCompact s) (hx : ∀ i, ∀ x ∈ (p i).space, ∀ᵐ z ∂m i x, z ∈ s)
    (hw : Weak atTop (fun i => (p i).mix (m i)) μ) :
    Weak atTop (fun i => (p i).mix (fun x => (m i x).prod (g i x))) (μ.prod ν) := by
  have := hw.limit
  refine ⟨fun i => (p i).mix_prob ?_,inferInstance,?_⟩
  · intro x h'
    have := hg i x h'
    have := hm i x h'
    exact inferInstanceAs (IsProbabilityMeasure ((m i x).prod (g i x)))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let D := fun i x =>
    (∫ z, f z ∂(m i x).prod (g i x)) - ∫ z, f z ∂(m i x).prod ν
  have hu : ∀ i, ∀ x ∈ (p i).space, |D i x| ≤ ‖f‖+‖f‖ := by
    intro i x h'
    have := hg i x h'
    have := hm i x h'
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_integral_le_norm _)
      (f.norm_integral_le_norm _))
  have hν : Weak (atTop : Filter ℕ) (fun _ => ν) ν :=
    ⟨fun _ => inferInstance,inferInstance,tendsto_const_nhds⟩
  have hD : Tendsto (fun i => (p i).avg (D i)) atTop (𝓝 0) := by
    refine he.test (by positivity) hu ?_
    intro φ hφ x hh he'
    have h' := h φ hφ x hh he'
    apply tendsto_of_subseq_tendsto
    intro ψ hψ
    obtain ⟨ξ,θ,hθ,hξ⟩ := weak_subseq
      (m:=fun i => m (φ (ψ i)) (x (ψ i))) (fun i => hm _ _ (hh _)) hs
      (fun i => hx _ _ (hh _))
    refine ⟨θ,?_⟩
    have ht := (hξ.prod (h'.comp (hψ.comp hθ.tendsto_atTop))).test f
    have ht' := (hξ.prod hν).test f
    rw [← sub_self (∫ z, f z ∂ξ.prod ν)]
    exact ht.sub ht'
  have ht := hD.add ((hw.prod hν).test f)
  rw [zero_add] at ht
  refine ht.congr (fun i => ?_)
  change (p i).avg (D i) + (∫ z, f z ∂((p i).mix (m i)).prod ν) =
    ∫ z, f z ∂(p i).mix (fun x => (m i x).prod (g i x))
  rw [mix_prod,mix_integral,mix_integral]
  · unfold D
    rw [avg_sub,sub_add_cancel]
  · intro x h'
    have := hm i x h'
    have := hg i x h'
    exact f.integrable _
  intro x h'
  have := hm i x h'
  exact f.integrable _

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e : ∀ i, Ω i → ℝ}
    {m : ∀ i, Ω i → Measure (Line K)} {g : ∀ i, Ω i → Measure (Row K)}
    {ν : Measure (Row K)} {P : ℕ → Measure (Label K)}

def experiment {X : Type*} (p : Law X) (m : X → Measure (Line K)) (g : X → Measure (Row K)) :=
  p.mix (fun x => (m x).prod (g x))

theorem pack_line_meas : Measurable (pack : Line K → Record K) :=
  (show Continuous (pack : Line K → Record K) from pack_cont).measurable

theorem record_law {X : Type*} (q : Law X) (M : X → Measure (Line K)) (G : X → Measure (Row K))
    (hm : ∀ x ∈ q.space, IsProbabilityMeasure (M x))
    (hg : ∀ x ∈ q.space, IsProbabilityMeasure (G x))
    {r : Measure (Label K)} (T : Gauge r) :
    (T.redraw (experiment q M G)).map record =
      q.mix (fun x => ((M x).map (pack ∘ T.lift)).prod (G x)) := by
  unfold Gauge.redraw experiment
  rw [Measure.map_map record_cont.measurable (T.lift_cont.measurable.prodMap measurable_id)]
  exact q.mix_pair_map M G hm hg (pack_line_meas.comp T.lift_cont.measurable)

theorem standard_law [IsProbabilityMeasure ν] (h : Law.AtSmall p e g ν)
    (he : Law.SmallMean p e)
    (hm : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (m i x))
    (hg : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (g i x))
    (G : ∀ i, Gauge (P i)) :
    Standardized (fun i => (G i).redraw (experiment (p i) (m i) (g i))) ν := by
  intro φ hφ μ hw
  have hf (i) : Measurable (pack ∘ (G i).lift) :=
    pack_line_meas.comp (G i).lift_cont.measurable
  let u : ∀ i, Ω i → Measure (Record K) := fun i x => (m i x).map (pack ∘ (G i).lift)
  have hq (i) : ((G i).redraw (experiment (p i) (m i) (g i))).fst.map pack =
      (p i).mix (u i) := by
    rw [Gauge.redraw_fst,experiment, Law.mix_pair_fst _ _ _ (hg i),
      Measure.map_map pack_line_meas (G i).lift_cont.measurable]
    exact (p i).mix_map _ (hf i)
  simp only [hq] at hw
  simp only [record_law _ _ _ (hm _) (hg _)]
  have hp : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (u i x) :=
    fun i x hx => map_prob (hm i x hx) (hf i)
  have hs (i) (x) : ∀ᵐ z ∂u i x, z ∈ shell (Line K) :=
    (ae_map_iff (hf i).aemeasurable (show IsClosed (shell (Line K)) from shell_closed).measurableSet).mpr
      (Eventually.of_forall fun _ => pack_shell _)
  exact (h.comp hφ.tendsto_atTop).joint (he.comp hφ.tendsto_atTop)
    (fun i => hg (φ i)) (fun i => hp (φ i)) shell_compact (fun i x _ => hs (φ i) x) hw

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

def Diffuse (m : Measure (Label K)) :=
  ∀ s : Set (Label K), MeasurableSet s →
    (∀ t : K, ∀ᵐ b ∂volume, (t,b) ∉ s) → m s = 0

def different (K : Type) := {z : Label K × Label K | z.1.1 ≠ z.2.1}

theorem different_meas : MeasurableSet (different K) :=
  (isOpen_ne_fun continuous_fst.fst continuous_snd.fst).measurableSet

theorem ae_avoid_eq (p : K → K) (hp : Function.Injective p) :
    ∀ᵐ x ∂volume, p x ≠ 0 := by
  by_cases he : ∃ c, p c = 0
  · obtain ⟨c,hc⟩ := he
    exact (units_ae c).mono (fun x hx h => hx (hp (h.trans hc.symm)))
  exact Eventually.of_forall fun x hx => he ⟨x,hx⟩

theorem skip_affine {a : Coeff K} (ha : a.2.2 ≠ 0) (t : K) :
    ∀ᵐ b ∂volume, affineValue a (t,b) ≠ 0 := by
  by_cases h : a.2.2.2 = 0
  · have hn : a.2.2.1 ≠ 0 := fun e => ha (Prod.ext e h)
    have hs := ae_avoid_eq (fun x => a.1+a.2.1*t+a.2.2.1*x)
      (fun _ _ he => mul_left_cancel₀ hn (add_left_cancel he))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with x hx
    simpa [affineValue,h] using hx
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards with x
    exact ae_avoid_eq (fun y => affineValue a (t,(x,y)))
      (fun _ _ he => mul_left_cancel₀ h (add_left_cancel he))
  exact (isOpen_ne_fun (by unfold affineValue; fun_prop) continuous_const).measurableSet

variable {m : Measure (Label K)} [IsProbabilityMeasure m]

theorem thin_direction (hd : (1:ℝ≥0∞)/2 ≤ m.prod m (different K)) (c : K) :
    m {z | z.1 = c} < (7:ℝ≥0∞)/8 := by
  let s := {z : Label K | z.1 = c}
  have hm : MeasurableSet s := measurableSet_eq_fun measurable_fst measurable_const
  have h : different K ⊆ sᶜ ×ˢ univ ∪ univ ×ˢ sᶜ := by
    intro z hz
    by_cases he : z.1.1 = c
    · exact Or.inr ⟨mem_univ _,fun he' => hz (he.trans (Eq.symm he'))⟩
    exact Or.inl ⟨he,mem_univ _⟩
  have hi := (measureReal_mono (μ:=m.prod m) h).trans (measureReal_union_le _ _)
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_compl_eq_one_sub hm] at hi
  have hu : m.real univ = 1 := by simp [Measure.real]
  rw [hu] at hi
  have hl := ENNReal.toReal_mono (measure_ne_top _ _) hd
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)]
  norm_num [ENNReal.toReal_div] at hl ⊢
  change 1/2 ≤ (m.prod m).real (different K) at hl
  change m.real s < 7/8
  linarith

theorem Diffuse.thin (h : Diffuse m) (hd : (1:ℝ≥0∞)/2 ≤ m.prod m (different K)) :
    Thin m := by
  intro a ha
  by_cases he : a.2.2 = 0
  · by_cases hf : a.2.1 = 0
    · have hn : a.1 ≠ 0 := fun e => ha (Prod.ext e (Prod.ext hf he))
      simp [affineValue,he,hf,hn]
    apply lt_of_le_of_lt _ (thin_direction hd (-a.1/a.2.1))
    apply measure_mono
    intro z hz
    simp only [mem_ofPred_eq,affineValue,he,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] at hz
    exact (eq_div_iff hf).mpr (by linear_combination hz)
  rw [h _ (measurableSet_eq_fun (by unfold affineValue;fun_prop) measurable_const)
    (fun t => skip_affine he t)]
  norm_num

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e : ∀ i, Ω i → ℝ}
    {m : ∀ i, Ω i → Measure (Line K)} {g : ∀ i, Ω i → Measure (Row K)}
    {ν : Measure (Row K)} {P : ℕ → Measure (Label K)}

theorem experiment_prob {X : Type*} {q : Law X} {M : X → Measure (Line K)}
    {G : X → Measure (Row K)}
    (hm : ∀ x ∈ q.space, IsProbabilityMeasure (M x))
    (hg : ∀ x ∈ q.space, IsProbabilityMeasure (G x)) :
    IsProbabilityMeasure (experiment q M G) := by
  apply Law.mix_prob
  intro x hx
  have := hm x hx
  have := hg x hx
  infer_instance

theorem experiment_distinct {X : Type*} {q : Law X} {M : X → Measure (Line K)}
    {G : X → Measure (Row K)}
    (hm : ∀ x ∈ q.space, IsProbabilityMeasure (M x))
    (hg : ∀ x ∈ q.space, IsProbabilityMeasure (G x))
    (hv : ∀ x ∈ q.space, ∀ᵐ a ∂M x, goodLine a)
    (hd : ∀ x ∈ q.space, ∀ᵐ z ∂G x, z.1 ≠ z.2) :
    (experiment q M G).map evaluate (different K) = 1 := by
  have := experiment_prob hm hg
  rw [Measure.map_apply evaluate_cont.measurable different_meas,
    ← measure_univ (μ:=experiment q M G)]
  apply measure_congr
  apply q.ae_mix
  intro x hx
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hv x hx),
    Measure.quasiMeasurePreserving_snd.ae (hd x hx)] with z ha ht
  have hne : z ∈ evaluate ⁻¹' different K := by
    intro e
    change z.1.1.1 + z.2.1*z.1.2.1 = z.1.1.1 + z.2.2*z.1.2.1 at e
    exact ht (mul_right_cancel₀ ha (add_left_cancel e))
  exact iff_of_true hne (mem_univ z)

theorem Below.asymptotic_thin {M : ℕ → Measure (Label K × Label K)}
    (h : Below atTop M (fun i => (P i).prod (P i)))
    (hp : ∀ i, IsProbabilityMeasure (P i)) (hd : ∀ i, Diffuse (P i))
    (hm : ∀ i, M i (different K) = 1) : ∀ᶠ i in atTop, Thin (P i) := by
  obtain ⟨e,he,hh⟩ := h
  have ht : Tendsto (fun i => (1:ℝ≥0∞)/2 + e i) atTop (𝓝 ((1:ℝ≥0∞)/2)) := by
    simpa using he.const_add ((1:ℝ≥0∞)/2)
  have hs : (1:ℝ≥0∞)/2 < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  filter_upwards [hh,ht.eventually_lt_const hs] with i hi hi'
  apply (hd i).thin
  have hle := hi _ different_meas
  rw [hm i] at hle
  by_contra! hf
  exact hi'.not_ge (hle.trans (add_le_add_left hf.le _))

theorem finite_gap {c : ℝ≥0∞} (hc : Regular c) [IsProbabilityMeasure (reference K c)]
    (h : Law.AtSmall p e g (reference K c)) (he : Law.SmallMean p e)
    (hm : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (m i x))
    (hg : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (g i x))
    (hv : ∀ i, ∀ x ∈ (p i).space, ∀ᵐ a ∂m i x, goodLine a)
    (hd : ∀ i, ∀ x ∈ (p i).space, ∀ᵐ z ∂g i x, z.1 ≠ z.2)
    (hp : ∀ i, IsProbabilityMeasure (P i)) (hf : ∀ i, Diffuse (P i))
    (hj : Below atTop (fun i => (experiment (p i) (m i) (g i)).map evaluate)
      (fun i => (P i).prod (P i)))
    {A B : ℕ → Mat K →ₗ[ℝ] Row K}
    (ha : ∀ i, Function.Surjective (A i)) (hb : ∀ i, Function.Surjective (B i))
    (hs : Separate (fun i => ((p i).mix (m i)).map decode) A B) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hj.asymptotic_thin hp hf
    (fun i => experiment_distinct (hm i) (hg i) (hv i) (hd i)))
  let φ := fun i : ℕ => i+N
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right hij N
  have ht := hφ.tendsto_atTop
  let M := fun i => experiment (p i) (m i) (g i)
  have hM (i) : (M i).fst = (p i).mix (m i) :=
    (p i).mix_pair_fst _ _ (hg i)
  have hx : NearExtremal (M ∘ φ) (P ∘ φ) (reference K c) := by
    refine ⟨fun i => experiment_prob (hm _) (hg _), fun _ => hp _,inferInstance,
      withDensity_absolutelyContinuous _ _,?_,fun i => hN _ (Nat.le_add_left _ _),
      standard_law (h.comp ht) (he.comp ht) (fun i => hm (φ i)) (fun i => hg (φ i)),
      hj.comp ht⟩
    intro i
    rw [Function.comp_apply,hM]
    exact (p _).ae_mix (hv _)
  have hs' : Separate (fun i => ((M ∘ φ) i).fst.map decode) (A ∘ φ) (B ∘ φ) := by
    simp only [Function.comp_apply,hM]
    exact hs.comp hφ
  exact hx.impossible hc (fun i => ha (φ i)) (fun i => hb (φ i)) hs'

end Erdos89.Pencil

end

module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.IndependentRows

@[expose] public section

/-!
# Passing probability laws to a limit
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {l : Filter ι} {k : Filter κ} {m n r : ι → Measure X} {μ : Measure X}

/-- Domination up to a vanishing error, uniform in measurable sets. -/
def Below (l : Filter ι) (m n : ι → Measure X) : Prop :=
  ∃ e : ι → ℝ≥0∞, Tendsto e l (𝓝 0) ∧
    ∀ᶠ i in l, ∀ s, MeasurableSet s → m i s ≤ n i s + e i

theorem Below.comp (h : Below l m n) {φ : κ → ι} (hφ : Tendsto φ k l) :
    Below k (m ∘ φ) (n ∘ φ) := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨_,he.comp hφ,hφ.eventually hh⟩

theorem Below.trans (h : Below l m n) (h' : Below l n r) : Below l m r := by
  obtain ⟨e,he,hh⟩ := h
  obtain ⟨f,hf,hf'⟩ := h'
  refine ⟨fun i => f i + e i,by simpa using hf.add he,?_⟩
  filter_upwards [hh,hf'] with i hi hi' s hs
  rw [← add_assoc]
  exact (hi s hs).trans (add_le_add_left (hi' s hs) _)

theorem Below.map (h : Below l m n) {f : ι → X → Y} (hf : ∀ i, Measurable (f i)) :
    Below l (fun i => (m i).map (f i)) (fun i => (n i).map (f i)) := by
  obtain ⟨e,he,hh⟩ := h
  refine ⟨e,he,?_⟩
  filter_upwards [hh] with i hi s hs
  rw [Measure.map_apply (hf i) hs,Measure.map_apply (hf i) hs]
  exact hi _ (hf i hs)

theorem map_prob (h : IsProbabilityMeasure μ) {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, h.measure_univ]⟩

variable [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]

def asProb (μ : Measure X) (hp : IsProbabilityMeasure μ) : ProbabilityMeasure X := ⟨μ,hp⟩

structure Weak (l : Filter ι) (m : ι → Measure X) (μ : Measure X) : Prop where
  prob : ∀ i, IsProbabilityMeasure (m i)
  limit : IsProbabilityMeasure μ
  tendsto : Tendsto (fun i => asProb (m i) (prob i))
    l (𝓝 (asProb μ limit))

theorem Weak.comp (h : Weak l m μ) {φ : κ → ι} (hφ : Tendsto φ k l) :
    Weak k (m ∘ φ) μ := ⟨fun i => h.prob (φ i),h.limit,h.tendsto.comp hφ⟩

theorem Weak.same (h : Weak l m μ) (he : m =ᶠ[l] n) (hp : ∀ i, IsProbabilityMeasure (n i)) :
    Weak l n μ := by
  refine ⟨hp,h.limit,h.tendsto.congr' ?_⟩
  exact he.mono fun _ hi => ProbabilityMeasure.toMeasure_injective hi

theorem Weak.unique [T2Space (ProbabilityMeasure X)] [l.NeBot]
    (h : Weak l m μ) {ν : Measure X} (h' : Weak l m ν) : μ = ν :=
  congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h.tendsto h'.tendsto)

theorem Weak.test (h : Weak l m μ) (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂μ)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto f

variable [HasOuterApproxClosed X]

theorem Weak.open_le (h : Weak l m μ) {s : Set X} (hs : IsOpen s) :
    μ s ≤ liminf (fun i => m i s) l :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hs

theorem Weak.closed_le (h : Weak l m μ) {s : Set X} (hs : IsClosed s) :
    limsup (fun i => m i s) l ≤ μ s :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hs

variable [l.IsCountablyGenerated]

theorem Weak.of_below (h : Weak l m μ) (hb : Below l m n)
    (hp : ∀ i, IsProbabilityMeasure (n i)) : Weak l n μ := by
  obtain ⟨e,he,hh⟩ := hb
  refine ⟨hp,h.limit,tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro s hs
  change μ s ≤ liminf (fun i => n i s) l
  rw [← ENNReal.liminf_add_of_right_tendsto_zero he]
  exact (h.open_le hs).trans (liminf_le_liminf (hh.mono fun i hi => hi s hs.measurableSet))

theorem Weak.map (h : Weak l m μ) {f : X → Y} (hf : Measurable f)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    Weak l (fun i => (m i).map f) (μ.map f) := by
  refine ⟨fun i => map_prob (h.prob i) hf,map_prob h.limit hf,
    tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro s hs
  change μ.map f s ≤ liminf (fun i => (m i).map f s) l
  simp only [Measure.map_apply hf hs.measurableSet]
  refine le_trans ?_ ((h.open_le (isOpen_interior (s:=f ⁻¹' s))).trans
    (liminf_le_liminf (Eventually.of_forall fun i => measure_mono interior_subset)))
  apply measure_mono_ae
  filter_upwards [hc] with x hx hxs
  exact mem_interior_iff_mem_nhds.mpr (hx (hs.mem_nhds hxs))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {l : Filter ι} {k : Filter κ} {m n r : ι → Measure X} {μ : Measure X}
variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SecondCountableTopology X]
    [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [SecondCountableTopology Y]

theorem Weak.prod {p : ι → Measure Y} {ν : Measure Y} (h : Weak l m μ) (h' : Weak l p ν) :
    Weak l (fun i => (m i).prod (p i)) (μ.prod ν) := by
  exact ⟨fun i => (ProbabilityMeasure.prod (asProb _ (h.prob i))
    (asProb _ (h'.prob i))).2, (ProbabilityMeasure.prod (asProb _ h.limit)
      (asProb _ h'.limit)).2, (ProbabilityMeasure.continuous_prod.tendsto _).comp
        (h.tendsto.prodMk_nhds h'.tendsto)⟩

omit [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] in
theorem weak_dirac {u : ι → X} {a : X} (h : Tendsto u l (𝓝 a)) :
    Weak l (fun i => Measure.dirac (u i)) (Measure.dirac a) :=
  ⟨fun _ => inferInstance,inferInstance,(continuous_diracProba.tendsto _).comp h⟩

theorem Weak.constant (h : Weak l m μ) {u : ι → Y} {a : Y} (hu : Tendsto u l (𝓝 a)) :
    Weak l (fun i => (m i).map (fun x => (x,u i))) (μ.map (fun x => (x,a))) := by
  have := h.limit
  have : ∀ i, IsProbabilityMeasure (m i) := h.prob
  simpa only [Measure.prod_dirac] using h.prod (weak_dirac hu)

variable [l.IsCountablyGenerated]

theorem Weak.vary [PseudoMetricSpace Z] [BorelSpace Z]
    (h : Weak l m μ) {u : ι → Y} {a : Y} (hu : Tendsto u l (𝓝 a))
    {f : X × Y → Z} (hf : Measurable f)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f (x,a)) :
    Weak l (fun i => (m i).map (fun x => f (x,u i))) (μ.map (fun x => f (x,a))) := by
  have hc' : ∀ᵐ z ∂μ.map (fun x => (x,a)), ContinuousAt f z :=
    (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_of_continuousAt f)).mpr hc
  have he (p : Measure X) (b : Y) :
      (p.map (fun x => (x,b))).map f = p.map (fun x => f (x,b)) :=
    Measure.map_map hf (measurable_id.prodMk measurable_const)
  simpa only [he] using (h.constant hu).map hf hc'

variable {M : ι → Measure (X × Y)} {P : Measure (X × Y)}
    {v : ι → Measure Y}

theorem Weak.independent [l.NeBot] (h : Weak l M P) (hm : ∀ i, IsProbabilityMeasure (m i))
    (hv : ∀ i, IsProbabilityMeasure (v i))
    (hb : Below l M (fun i => (m i).prod (v i))) :
    Weak l m P.fst ∧ Weak l v P.snd ∧ P = P.fst.prod P.snd := by
  have : ∀ i, IsProbabilityMeasure (m i) := hm
  have : ∀ i, IsProbabilityMeasure (v i) := hv
  have h₁ : Weak l m P.fst := by
    apply (h.map measurable_fst (Eventually.of_forall (fun _ => continuous_fst.continuousAt))).of_below _ hm
    have hb' := hb.map (f:=fun _ => Prod.fst) (fun _ => measurable_fst)
    simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hb'
  have h₂ : Weak l v P.snd := by
    apply (h.map measurable_snd (Eventually.of_forall (fun _ => continuous_snd.continuousAt))).of_below _ hv
    have hb' := hb.map (f:=fun _ => Prod.snd) (fun _ => measurable_snd)
    simpa only [Measure.map_snd_prod,measure_univ,one_smul] using hb'
  exact ⟨h₁,h₂,(h.of_below hb (fun i => by infer_instance)).unique (h₁.prod h₂)⟩

theorem Weak.iid [l.NeBot] {M : ι → Measure (X × X)} {P : Measure (X × X)}
    (h : Weak l M P) (hm : ∀ i, IsProbabilityMeasure (m i))
    (hb : Below l M (fun i => (m i).prod (m i))) :
    Weak l m P.fst ∧ P = P.fst.prod P.fst := by
  obtain ⟨h₁,h₂,he⟩ := h.independent hm hm hb
  rw [← h₁.unique h₂] at he
  exact ⟨h₁,he⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {l : Filter ι} {k : Filter κ} {m n r : ι → Measure X} {μ : Measure X}

variable [TopologicalSpace X] [BorelSpace X]

theorem weak_subseq [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] {m : ℕ → Measure X}
    (hm : ∀ i, IsProbabilityMeasure (m i)) {s : Set X} (hs : IsCompact s)
    (hs' : ∀ i, ∀ᵐ x ∂m i, x ∈ s) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ), StrictMono φ ∧ Weak atTop (m ∘ φ) μ := by
  let u := fun i => asProb _ (hm i)
  have hc : IsCompact (closure (range u)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    refine fun ε _ => ⟨s,hs,?_⟩
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact (show m i sᶜ = 0 from hs' i).le.trans bot_le
  obtain ⟨ν,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x:=u) (fun i => subset_closure (mem_range_self i))
  exact ⟨ν,φ,hφ,fun i => hm (φ i),ν.2,ht⟩

variable [TopologicalSpace.PseudoMetrizableSpace X] [l.NeBot]

theorem Weak.open_bound (h : Weak l m μ) {s : Set X} (hs : IsOpen s)
    {a : ℝ≥0∞} (ha : ∀ᶠ i in l, m i s ≤ a) : μ s ≤ a :=
  (h.open_le hs).trans (liminf_le_of_frequently_le ha.frequently)

theorem Weak.closed_bound (h : Weak l m μ) {s : Set X} (hs : IsClosed s)
    {a : ℝ≥0∞} (ha : ∀ᶠ i in l, a ≤ m i s) : a ≤ μ s :=
  (le_limsup_of_frequently_le ha.frequently).trans (h.closed_le hs)

theorem Weak.support (h : Weak l m μ) {s : Set X} (hs : IsClosed s)
    (ha : ∀ᶠ i in l, ∀ᵐ x ∂m i, x ∈ s) : ∀ᵐ x ∂μ, x ∈ s := by
  apply le_bot_iff.mp
  exact h.open_bound hs.isOpen_compl (ha.mono fun i hi => (show m i sᶜ = 0 from hi).le)

omit [l.NeBot] in
theorem Weak.map_cont [l.IsCountablyGenerated]
    [TopologicalSpace Y] [BorelSpace Y]
    (h : Weak l m μ) {f : X → Y} (hf : Continuous f) :
    Weak l (fun i => (m i).map f) (μ.map f) :=
  h.map hf.measurable (Eventually.of_forall fun _ => hf.continuousAt)

end Erdos89.Pencil

end

/-!
# Recording a vector at infinity without losing its direction
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Pack (E : Type*) := ℝ × E

def pack (x : E) : Pack E := (window x,window x • x)

def unpack (p : Pack E) : E := p.1⁻¹ • p.2

def shell (E : Type*) [NormedAddCommGroup E] :=
  {p : Pack E | 0 ≤ p.1 ∧ p.1 + ‖p.2‖ = 1}

omit [NormedSpace ℝ E] in
theorem window_cont : Continuous (window (E:=E)) :=
  (continuous_const.add continuous_norm).inv₀ (fun x => by change (1:ℝ)+‖x‖ ≠ 0; positivity)

@[fun_prop] theorem pack_cont : Continuous (pack (E:=E)) :=
  window_cont.prodMk (window_cont.smul continuous_id)

@[simp] theorem unpack_pack (x : E) : unpack (pack x) = x :=
  inv_smul_smul₀ (window_pos x).ne' _

theorem pack_shell (x : E) : pack x ∈ shell E := by
  refine ⟨(window_pos x).le,?_⟩
  simp only [pack,norm_smul,Real.norm_of_nonneg (window_pos x).le]
  conv_lhs => lhs; rw [← mul_one (window x)]
  rw [← mul_add]
  exact inv_mul_cancel₀ (by positivity : (1:ℝ)+‖x‖ ≠ 0)

omit [NormedSpace ℝ E] in
theorem shell_closed : IsClosed (shell E) :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const)

omit [NormedSpace ℝ E] in
theorem shell_compact [ProperSpace E] : IsCompact (shell E) := by
  apply (isCompact_closedBall (0 : Pack E) 1).of_isClosed_subset shell_closed
  rintro ⟨a,x⟩ ⟨ha,he⟩
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
    abs_of_nonneg ha,max_le_iff]
  constructor <;> linarith [norm_nonneg x]

theorem unpack_cont {p : Pack E} (h : p.1 ≠ 0) : ContinuousAt unpack p :=
  (continuous_fst.continuousAt.inv₀ h).smul continuous_snd.continuousAt

@[fun_prop] theorem unpack_meas [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : Measurable (unpack (E:=E)) :=
  measurable_fst.inv.smul measurable_snd

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem pack_subseq [ProperSpace E] (m : ℕ → Measure E) [∀ i, IsProbabilityMeasure (m i)] :
    ∃ (μ : Measure (Pack E)) (φ : ℕ → ℕ), StrictMono φ ∧
      Weak atTop (fun i => (m (φ i)).map pack) μ ∧ ∀ᵐ p ∂μ, p ∈ shell E := by
  have ha (i : ℕ) : ∀ᵐ p ∂(m i).map pack, p ∈ shell E :=
    (ae_map_iff pack_cont.measurable.aemeasurable shell_closed.measurableSet).mpr
      (Eventually.of_forall pack_shell)
  obtain ⟨μ,φ,hφ,h⟩ := weak_subseq (m:=fun i => (m i).map pack)
    (fun i => map_prob (by infer_instance) pack_cont.measurable) shell_compact ha
  exact ⟨μ,φ,hφ,h,h.support shell_closed (Eventually.of_forall fun i => ha _)⟩

theorem Weak.expand {m : ℕ → Measure E} {μ : Measure (Pack E)}
    (h : Weak atTop (fun i => (m i).map pack) μ) (ha : ∀ᵐ p ∂μ, p.1 ≠ 0) :
    Weak atTop m (μ.map unpack) := by
  have he : unpack (E:=E) ∘ pack = id := funext unpack_pack
  simpa only [Measure.map_map unpack_meas pack_cont.measurable,he,Measure.map_id] using
    h.map unpack_meas (ha.mono fun _ hp => unpack_cont hp)

end Erdos89.Pencil

end

/-!
# Compactness for graph labels

Both the direction and its offset are coordinates of the same affine function
of the standardized slope. At infinity both evaluations escape together.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

abbrev Label (K : Type) := K × Row K
abbrev Line (K : Type) := Label K × Label K
abbrev Record (K : Type) := Pack (Line K)

def onLine (a : Line K) (t : K) := a.1 + t • a.2

def evaluate (z : Line K × Row K) : Label K × Label K :=
  (onLine z.1 z.2.1,onLine z.1 z.2.2)

def probeNorm (a : Record K) (t : K) := a.1 / (a.1 + ‖onLine a.2 t‖)

def inspectPair (z : Record K × Row K) : ℝ × ℝ :=
  (probeNorm z.1 z.2.1,probeNorm z.1 z.2.2)

def record (z : Line K × Row K) : Record K × Row K := (pack z.1,z.2)

@[fun_prop] theorem evaluate_cont : Continuous (evaluate (K:=K)) := by
  unfold evaluate onLine
  fun_prop

@[fun_prop] theorem record_cont : Continuous (record (K:=K)) := by
  unfold record
  fun_prop

@[fun_prop] theorem inspect_meas : Measurable (inspectPair (K:=K)) := by
  unfold inspectPair probeNorm onLine
  fun_prop

theorem onLine_smul (a : Line K) (r : ℝ) (t : K) :
    onLine (r • a) t = r • onLine a t := by
  simp only [onLine,Prod.smul_fst,Prod.smul_snd,smul_add,smul_comm t r]

theorem probe_pack (a : Line K) (t : K) : probeNorm (pack a) t = window (onLine a t) := by
  have hp := window_pos a
  simp only [probeNorm,pack,onLine_smul,norm_smul,Real.norm_of_nonneg hp.le]
  rw [show window a + window a * ‖onLine a t‖ = window a * (1+‖onLine a t‖) by ring,
    mul_comm (window a),div_mul_eq_div_div_swap,div_self hp.ne',one_div]
  rfl

theorem inspect_record (z : Line K × Row K) :
    inspectPair (record z) = Prod.map window window (evaluate z) := by
  simp [inspectPair,record,evaluate,probe_pack]

theorem onLine_zero {a : Line K} (ha : a ≠ 0) :
    ∀ᵐ t ∂volume, onLine a t ≠ 0 := by
  by_cases h : ∃ t, onLine a t = 0
  · obtain ⟨s,hs⟩ := h
    filter_upwards [units_ae s] with t ht he
    have hv : (t-s) • a.2 = 0 := by
      rw [sub_smul]
      unfold onLine at hs he
      exact sub_eq_zero.mpr (add_left_cancel (he.trans hs.symm))
    have hv' := (smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ht)
    rw [onLine,hv',smul_zero,add_zero] at hs
    exact ha (Prod.ext hs hv')
  exact Eventually.of_forall fun t ht => h ⟨t,ht⟩

def validAt (a : Record K) (t : K) : Prop := a.1 + ‖onLine a.2 t‖ ≠ 0

theorem valid_ae {a : Record K} (ha : a ∈ shell (Line K)) :
    ∀ᵐ t ∂volume, validAt a t := by
  by_cases h : a.1 = 0
  · have h₂ : a.2 ≠ 0 := by
      intro he
      have := ha.2
      simp [h,he] at this
    filter_upwards [onLine_zero h₂] with t ht
    simpa [validAt,h] using ht
  exact Eventually.of_forall fun t =>
    ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha.1 (Ne.symm h)) (norm_nonneg _))

theorem inspect_cont {z : Record K × Row K}
    (h : validAt z.1 z.2.1 ∧ validAt z.1 z.2.2) : ContinuousAt inspectPair z := by
  unfold inspectPair probeNorm onLine
  apply ContinuousAt.prodMk
  · exact continuous_fst.fst.continuousAt.div (by fun_prop) h.1
  exact continuous_fst.fst.continuousAt.div (by fun_prop) h.2

theorem inspect_valid {μ : Measure (Record K)} {ν : Measure (Row K)}
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ a ∂μ, a ∈ shell (Line K)) (hν : ν ≪ volume) :
    ∀ᵐ z ∂μ.prod ν, validAt z.1 z.2.1 ∧ validAt z.1 z.2.2 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hμ] with a ha
    have h := valid_ae ha
    exact hν.ae_le (Eventually.and (Measure.quasiMeasurePreserving_fst.ae h)
      (Measure.quasiMeasurePreserving_snd.ae h))
  unfold validAt onLine
  rw [Set.setOf_and]
  apply MeasurableSet.inter <;> exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

theorem iid_event {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set X}
    (h : ∀ᵐ a ∂μ.prod μ, a.1 ∈ s → a.2 ∈ s)
    (hs : 0 < μ s) : ∀ᵐ x ∂μ, x ∈ s := by
  by_contra h'
  have hm : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx hxs
    exact h' (hx.mono fun y hy => hy hxs)
  apply hs.ne'
  simpa [ae_iff] using hm

theorem inspect_finite {μ : Measure (Record K)} {ν : Measure (Row K)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hμ : ∀ᵐ a ∂μ, a ∈ shell (Line K)) (hν : ν ≪ volume)
    (h : (μ.prod ν).map inspectPair = ρ.prod ρ)
    (hp : 0 < ρ (Ici (1/2))) :
    ∀ᵐ a ∂μ, a.1 ≠ 0 := by
  have ha := inspect_valid hμ hν
  have he : ∀ᵐ z ∂ρ.prod ρ, z.1 ≠ 0 → z.2 ≠ 0 := by
    rw [← h]
    apply (ae_map_iff inspect_meas.aemeasurable ?_).mpr
    · filter_upwards [ha] with z hz
      change probeNorm z.1 z.2.1 ≠ 0 → probeNorm z.1 z.2.2 ≠ 0
      simp only [probeNorm,ne_eq,div_eq_zero_iff,validAt] at *
      tauto
    simp only [imp_iff_not_or,not_not]
    exact (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hb : ∀ᵐ r ∂ρ, r ≠ 0 :=
    iid_event (s:={r | r ≠ 0}) he (hp.trans_le (measure_mono (fun x hx => by
      change 1/2 ≤ x at hx
      exact ne_of_gt (by linarith))))
  have he' : ∀ᵐ z ∂μ.prod ν, (inspectPair z).1 ≠ 0 := by
    apply ae_of_ae_map inspect_meas.aemeasurable (p:=fun z => z.1 ≠ 0)
    rw [h]
    exact Measure.quasiMeasurePreserving_fst.ae hb
  filter_upwards [Measure.ae_ae_of_ae_prod he'] with a haa
  obtain ⟨z,hz⟩ := haa.exists
  intro e
  simp [inspectPair,probeNorm,e] at hz

def Anchored (m : Measure (Label K)) :=
  (1:ℝ≥0∞)/4 ≤ m (closedBall 0 1)

theorem Anchored.window_bound {m : Measure (Label K)} (h : Anchored m) :
    (1:ℝ≥0∞)/4 ≤ m.map window (Ici (1/2)) := by
  rw [Measure.map_apply window_cont.measurable measurableSet_Ici]
  apply h.trans (measure_mono _)
  intro x hx
  simp only [mem_closedBall,dist_zero_right] at hx
  change 1/2 ≤ (1+‖x‖)⁻¹
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {μ : Measure (Record K)} {ν : Measure (Row K)}

theorem Below.push_norm (h : Below atTop (fun i => (M i).map evaluate)
    (fun i => (m i).prod (m i))) [∀ i, IsProbabilityMeasure (m i)] :
    Below atTop (fun i => ((M i).map record).map inspectPair)
      (fun i => ((m i).map window).prod ((m i).map window)) := by
  have he := h.map (f:=fun _ => Prod.map window window) (fun _ =>
    window_cont.measurable.prodMap window_cont.measurable)
  have hh : inspectPair ∘ (record (K:=K)) = (Prod.map window window) ∘ evaluate :=
    funext inspect_record
  simpa only [Measure.map_map inspect_meas record_cont.measurable,hh,
    Measure.map_map (window_cont.measurable.prodMap window_cont.measurable)
      evaluate_cont.measurable,Measure.map_prod_map _ _ window_cont.measurable
      window_cont.measurable] using he

theorem no_escape [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i, IsProbabilityMeasure (m i)]
    (hμ : ∀ᵐ a ∂μ, a ∈ shell (Line K)) (hν : ν ≪ volume)
    (h : Weak atTop (fun i => (M i).map record) (μ.prod ν))
    (hm : ∀ᶠ i in atTop, Anchored (m i))
    (hb : Below atTop (fun i => (M i).map evaluate) (fun i => (m i).prod (m i))) :
    ∀ᵐ a ∂μ, a.1 ≠ 0 := by
  have hw := h.map inspect_meas ((inspect_valid hμ hν).mono fun z hz => inspect_cont hz)
  obtain ⟨hv,he⟩ := hw.iid (fun i => map_prob (μ:=m i) (by infer_instance)
    window_cont.measurable) hb.push_norm
  have := hv.limit
  exact inspect_finite hμ hν he ((by norm_num : (0:ℝ≥0∞)<1/4).trans_le
    (hv.closed_bound isClosed_Ici (hm.mono fun _ hi => hi.window_bound)))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {μ : Measure (Record K)} {ν : Measure (Row K)}

def restore (z : Record K × Row K) : Line K × Row K := (unpack z.1,z.2)

theorem Weak.restore_lines [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Weak atTop (fun i => (M i).map record) (μ.prod ν)) (hp : ∀ᵐ p ∂μ, p.1 ≠ 0) :
    Weak atTop M ((μ.map unpack).prod ν) := by
  have hm : Measurable (restore (K:=K)) := (unpack_meas.comp measurable_fst).prodMk measurable_snd
  have hc : ∀ᵐ x ∂μ.prod ν, ContinuousAt restore x := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with x hx
    exact ((unpack_cont hx).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have he : restore ∘ record (K:=K) = id := by
    ext1 z
    simp [Function.comp,restore,record]
  have he' : (μ.prod ν).map restore = (μ.map unpack).prod ν := by
    change (μ.prod ν).map (Prod.map unpack id) = _
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μ ν unpack_meas measurable_id).symm
  simpa only [Measure.map_map hm record_cont.measurable,he,Measure.map_id,he'] using h.map hm hc

/-- Conditional convergence recorded only against the compactified line parameters. -/
def Standardized (M : ℕ → Measure (Line K × Row K)) (ν : Measure (Row K)) :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : Measure (Record K),
    Weak atTop (fun i => (M (φ i)).fst.map pack) μ →
    Weak atTop (fun i => (M (φ i)).map record) (μ.prod ν)

structure Coupled (M : ℕ → Measure (Line K × Row K)) (m : ℕ → Measure (Label K))
    (ν : Measure (Row K)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (M i)
  label : ∀ i, IsProbabilityMeasure (m i)
  slope : IsProbabilityMeasure ν
  ac : ν ≪ volume
  limit : Standardized M ν
  bound : ∀ᶠ i in atTop, Anchored (m i)
  joint : Below atTop (fun i => (M i).map evaluate) (fun i => (m i).prod (m i))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem Coupled.converge (h : Coupled M m ν) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (Line K)) (P : Measure (Label K)),
      StrictMono φ ∧ IsProbabilityMeasure ρ ∧
      Weak atTop (fun i => (M (φ i)).fst) ρ ∧ Weak atTop (m ∘ φ) P ∧
      (ρ.prod ν).map evaluate = P.prod P := by
  have := h.prob
  have := h.slope
  obtain ⟨μ,φ,hφ,hw,hs⟩ := pack_subseq (fun i => (M i).fst)
  change Weak atTop (fun i => (M (φ i)).fst.map pack) μ at hw
  have hh : IsProbabilityMeasure μ := hw.limit
  have hl := h.limit φ hφ μ hw
  have hm : ∀ i, IsProbabilityMeasure ((m ∘ φ) i) := fun i => h.label (φ i)
  have hb : Below atTop (fun i => (M (φ i)).map evaluate)
      (fun i => ((m ∘ φ) i).prod ((m ∘ φ) i)) := h.joint.comp hφ.tendsto_atTop
  have hp := no_escape (m:=m ∘ φ) hs h.ac hl (hφ.tendsto_atTop.eventually h.bound) hb
  have ha := hw.expand hp
  have hf := (hl.restore_lines hp).map_cont evaluate_cont
  obtain ⟨hP,he⟩ := hf.iid hm hb
  exact ⟨φ,_,_,hφ,ha.limit,ha,hP,he⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

def Wide (m : Measure (Label K)) :=
  ∀ f : Label K →ₗ[K] K, f ≠ 0 → ∀ c, ¬∀ᵐ z ∂m, f z = c

def Dispersed (m : ℕ → Measure (Label K)) :=
  ∀ f : Label K →ₗ[K] K, f ≠ 0 → ∀ c, ∃ r : ℝ, 0 < r ∧
    ∃ b : ℝ≥0∞, b < 1 ∧ ∀ᶠ i in atTop, m i {z | ‖f z - c‖ < r} ≤ b

theorem Dispersed.wide {m : ℕ → Measure (Label K)}
    (h : Dispersed m) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : Weak atTop (m ∘ φ) P) : Wide P := by
  have := hw.limit
  intro f hf c he
  obtain ⟨r,hr,b,hb,hs⟩ := h f hf c
  have hl := hw.open_bound (isOpen_lt (f.continuous_of_finiteDimensional.sub
    (continuous_const (y:=c))).norm continuous_const) (hφ.tendsto_atTop.eventually hs)
  have hp : P univ ≤ P {z | ‖f z-c‖ < r} := by
    apply measure_mono_ae
    filter_upwards [he] with z hz _
    change ‖f z - c‖ < r
    simpa [hz] using hr
  rw [measure_univ] at hp
  exact hb.not_ge (hp.trans hl)

def decode (a : Line K) : Mat K :=
  let x := -a.2.1⁻¹ • a.2.2
  (x,a.1.2 + a.1.1 • x)

def goodLine (a : Line K) : Prop := a.2.1 ≠ 0

theorem decode_cont {a : Line K} (ha : goodLine a) : ContinuousAt decode a := by
  unfold decode
  have hh : ContinuousAt (fun a : Line K => a.2.1⁻¹) a :=
    continuous_snd.fst.continuousAt.inv₀ ha
  exact (hh.neg.smul continuous_snd.snd.continuousAt).prodMk
    (continuous_fst.snd.continuousAt.add
      (continuous_fst.fst.continuousAt.smul (hh.neg.smul continuous_snd.snd.continuousAt)))

@[fun_prop] theorem decode_meas : Measurable (decode (K:=K)) := by
  unfold decode
  fun_prop

theorem normal_decode {a : Line K} (ha : goodLine a) (t : K) :
    normal (onLine a t).1 (decode a) = (onLine a t).2 := by
  simp only [normal_apply,onLine,decode,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,add_smul,mul_smul,neg_smul,smul_neg,smul_inv_smul₀
      (show a.2.1 ≠ 0 from ha)]
  abel

structure LimitPair (ρ : Measure (Line K)) (P : Measure (Label K)) (ν : Measure (Row K)) :
    Prop where
  source : IsProbabilityMeasure ρ
  label : IsProbabilityMeasure P
  slope : IsProbabilityMeasure ν
  diffuse : ν ≪ volume
  law : (ρ.prod ν).map evaluate = P.prod P
  wide : Wide P

namespace LimitPair

variable (h : LimitPair ρ P ν)
include h

theorem avoid (c : K) : ∀ᵐ z ∂P, z.1 ≠ c := by
  have := h.label
  have := h.slope
  have hp : ∀ᵐ z ∂P.prod P, z.1.1 = c → z.2.1 = c := by
    rw [← h.law]
    apply (ae_map_iff evaluate_cont.measurable.aemeasurable ?_).mpr
    · apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards with a
        by_cases ha : a.2.1 = 0
        · filter_upwards with x
          simp [evaluate,onLine,ha]
        have hu := units_ae ((c-a.1.1)/a.2.1)
        filter_upwards [h.diffuse.ae_le (Measure.quasiMeasurePreserving_fst.ae hu)] with z hz he
        exact False.elim (hz ((eq_div_iff ha).mpr (by
          change a.1.1 + z.1*a.2.1 = c at he
          linear_combination he)))
      simp only [imp_iff_not_or]
      rw [Set.setOf_or]
      apply MeasurableSet.union
      · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      exact measurableSet_eq_fun (by fun_prop) measurable_const
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  by_contra ha
  have h₀ : 0 < P {z | z.1 = c} := by simpa [ae_iff,pos_iff_ne_zero] using ha
  exact h.wide (LinearMap.fst K K _) (by
    intro he
    have hh := LinearMap.congr_fun he ((1,0) : Label K)
    exact one_ne_zero hh) c (iid_event (s:={z : Label K | z.1 = c}) hp h₀)

theorem regular : ∀ᵐ a ∂ρ, goodLine a := by
  have := h.label
  have := h.slope
  have he : ∀ᵐ z ∂P.prod P, z.2.1 ≠ z.1.1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isOpen_ne_fun continuous_snd.fst continuous_fst.fst).measurableSet).mpr
    exact Eventually.of_forall fun x => h.avoid x.1
  rw [← h.law] at he
  have hp := ae_of_ae_map evaluate_cont.measurable.aemeasurable he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with a ha
  obtain ⟨z,hz⟩ := ha.exists
  intro e
  simp [evaluate,onLine,e] at hz

end LimitPair

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

theorem LimitPair.nonflat (h : LimitPair ρ P ν) : Nonflat (ρ.map decode) := by
  have := h.label
  have := h.slope
  intro f hf a b hh
  let l : Label K →ₗ[K] K :=
    f.comp (LinearMap.snd K K (Row K)) + a • (LinearMap.fst K K (Row K))
  have hl (z : Label K) : l z = f z.2 + a * z.1 := rfl
  have hn : l ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro x
    simpa [hl] using LinearMap.congr_fun he ((0,x) : Label K)
  apply h.wide l hn b
  have he : ∀ᵐ z ∂ρ.prod ν, l (evaluate z).1 = b := by
    have hd := ae_of_ae_map decode_meas.aemeasurable hh
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.regular.and hd)] with z hz
    rw [hl]
    change f (onLine z.1 z.2.1).2 + a * (onLine z.1 z.2.1).1 = b
    rw [← normal_decode hz.1,scalar_offset,hz.2.1,hz.2.2,mul_comm a,sub_add_cancel]
  have hp : ∀ᵐ z ∂P.prod P, l z.1 = b := by
    rw [← h.law]
    exact (ae_map_iff evaluate_cont.measurable.aemeasurable
      (measurableSet_eq_fun (l.continuous_of_finiteDimensional.measurable.comp
        measurable_fst) measurable_const)).mpr he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with z hz
  exact hz.exists.choose_spec

theorem Coupled.limit_pair
    {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    (h : Coupled M m ν) (hd : Dispersed m) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (Line K)) (P : Measure (Label K)),
      StrictMono φ ∧ LimitPair ρ P ν ∧
      Weak atTop (fun i => (M (φ i)).fst.map decode) (ρ.map decode) := by
  obtain ⟨φ,ρ,P,hφ,hρ,hw,hP,he⟩ := h.converge
  have hl : LimitPair ρ P ν :=
    ⟨hρ,hP.limit,h.slope,h.ac,he,hd.wide hφ hP⟩
  exact ⟨φ,ρ,P,hφ,hl,hw.map decode_meas (hl.regular.mono fun z hz => decode_cont hz)⟩

end Erdos89.Pencil

end

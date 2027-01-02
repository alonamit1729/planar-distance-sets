module

public import Erdos89.UniformGap

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def graphPair (t u : K) (z : Mat K) : Label K × Label K :=
  ((t,normal t z),(u,normal u z))

theorem graphPair_meas (t u : K) : Measurable (graphPair t u) := by
  unfold graphPair
  simp only [normal_apply]
  fun_prop

def Posterior.frame (D : Posterior K) (z : Mat K) : Line K :=
  ((D.b,normal D.b z), (↑D.r,-((↑D.r:K) • z.1)))

theorem Posterior.frame_meas (D : Posterior K) : Measurable D.frame := by
  unfold frame
  simp only [normal_apply]
  fun_prop

theorem Posterior.frame_line (D : Posterior K) (z : Mat K) : goodLine (D.frame z) :=
  RCLike.ofReal_ne_zero.mpr D.scale.ne'

theorem Posterior.frame_decode (D : Posterior K) (z : Mat K) : decode (D.frame z) = z := by
  have hn := RCLike.ofReal_ne_zero (K:=K) |>.mpr D.scale.ne'
  simp only [decode,frame,normal_apply,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hn,sub_add_cancel]

theorem Posterior.frame_at (D : Posterior K) (z : Mat K) (t : K) :
    onLine (D.frame z) (D.s t) = (t,normal t z) := by
  have ht : D.b + D.s t * (↑D.r:K) = t := by
    rw [mul_comm]; exact angle_inv _ D.scale _
  simp only [onLine,frame,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,ht,
    smul_neg,smul_smul,normal_apply]
  conv_rhs => rhs; rw [← ht,add_smul]
  congr 1
  abel

def cellLine (D : Posterior K) (E : Set (Mat K)) : Measure (Line K) :=
  (volume.restrict E).map D.frame

theorem cellLine_prob (D : Posterior K) {E : Set (Mat K)} (h : volume E = 1) :
    IsProbabilityMeasure (cellLine D E) :=
  map_prob ⟨by rwa [Measure.restrict_apply_univ]⟩ D.frame_meas

theorem cellLine_regular (D : Posterior K) (E : Set (Mat K)) :
    ∀ᵐ a ∂cellLine D E, goodLine a := by
  simp only [goodLine]
  rw [cellLine,ae_map_iff D.frame_meas.aemeasurable
    (isOpen_ne_fun continuous_snd.fst continuous_const).measurableSet]
  exact Eventually.of_forall D.frame_line

theorem cellLine_decode (D : Posterior K) (E : Set (Mat K)) :
    (cellLine D E).map decode = volume.restrict E := by
  have hm : Measurable (decode (K:=K)) := by unfold decode; fun_prop
  have he : decode ∘ D.frame = id := funext D.frame_decode
  rw [cellLine,Measure.map_map hm D.frame_meas,he,Measure.map_id]

theorem cell_expansion (D : Posterior K) (E : Set (Mat K))
    {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    ENNReal.ofReal D.mass * outputLaw (cellLine D E) D s =
      ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, ENNReal.ofReal (D.cross t u) *
        volume.restrict E (graphPair t u ⁻¹' s) := by
  have : SFinite (cellLine D E) := by unfold cellLine; infer_instance
  rw [outputLaw,Measure.map_apply evaluate_meas hs,Measure.prod_apply_symm (evaluate_meas hs),
    D.pairs_expansion (measurable_measure_prodMk_right (evaluate_meas hs))]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [cellLine,Measure.map_apply D.frame_meas
    (measurable_prodMk_right (evaluate_meas hs))]
  have he : (fun z => evaluate (D.frame z,D.s t,D.s u)) = graphPair t u := by
    ext1 z
    rw [evaluate,D.frame_at,D.frame_at,graphPair]
  rw [← preimage_comp,← preimage_comp]
  exact congrArg (fun f => ENNReal.ofReal (D.cross t u) * volume.restrict E (f ⁻¹' s)) he

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

structure LabelDensity (K : Type) [RCLike K] where
  slopes : Finset K
  f : K → Row K → ℝ≥0∞
  meas : ∀ t, Measurable (f t)
  finite : ∀ t, (∫⁻ x, f t x) < ∞

namespace LabelDensity

variable (R : LabelDensity K)

def sliceLaw (t : K) := (volume.withDensity (R.f t)).map (Prod.mk t)
def labelLaw := ∑ t ∈ R.slopes, R.sliceLaw t

instance finite_slice (t : K) : IsFiniteMeasure (R.sliceLaw t) := by
  have := isFiniteMeasure_withDensity (R.finite t).ne
  unfold sliceLaw
  infer_instance

instance finite_label : IsFiniteMeasure R.labelLaw := by
  unfold labelLaw
  infer_instance

theorem total :
    R.labelLaw univ = ∑ t ∈ R.slopes, ∫⁻ x, R.f t x := by
  simp only [labelLaw,Measure.finsetSum_apply,sliceLaw,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

theorem diffuse : Diffuse R.labelLaw := by
  intro s hs ha
  rw [labelLaw,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [sliceLaw,Measure.map_apply measurable_prodMk_left hs]
  apply withDensity_absolutelyContinuous _ _
  simpa only [ae_iff,not_not] using! ha t

theorem iid {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    R.labelLaw.prod R.labelLaw s =
      ∑ t ∈ R.slopes, ∑ u ∈ R.slopes, (R.sliceLaw t).prod (R.sliceLaw u) s := by
  rw [Measure.prod_apply hs]
  unfold labelLaw
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Measure.prod_apply hs,Measure.prod_apply_symm hs,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun u _ => (Measure.prod_apply_symm hs).symm

def pairMap (t u : K) : Measure (Mat K) :=
  volume.withDensity (fun z => jac t u * (R.f t (normal t z) * R.f u (normal u z)))

theorem pair_density {t u : K} (h : t ≠ u) :
    (R.pairMap t u).map (offsets t u) =
      (volume.withDensity (R.f t)).prod (volume.withDensity (R.f u)) := by
  rw [prod_withDensity (R.meas t) (R.meas u)]
  have hw : Measurable (fun x : Mat K => R.f t x.1 * R.f u x.2) :=
    ((R.meas t).comp measurable_fst).mul ((R.meas u).comp measurable_snd)
  have he := pull_density (offsets_preserve h) hw
  rw [withDensity_smul_measure,← withDensity_smul _
    (hw.comp (offsets_cont _ _).measurable)] at he
  exact he

theorem pair_le (t u : K) {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    R.pairMap t u (graphPair t u ⁻¹' s) ≤ (R.sliceLaw t).prod (R.sliceLaw u) s := by
  by_cases h : t = u
  · have hn : 2*dim K ≠ 0 := by rcases dim_cases K with h|h <;> omega
    simp [pairMap,h,jac,hn]
  have := isFiniteMeasure_withDensity (R.finite t).ne
  have := isFiniteMeasure_withDensity (R.finite u).ne
  have hm : Measurable (Prod.map (Prod.mk t) (Prod.mk u) : Mat K → Label K × Label K) :=
    measurable_prodMk_left.prodMap measurable_prodMk_left
  rw [sliceLaw,sliceLaw,Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
    ← R.pair_density h,Measure.map_apply hm hs,
    Measure.map_apply (offsets_cont _ _).measurable (hm hs)]
  exact le_rfl

end LabelDensity

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type}

structure Cells (Ω : Type) (K : Type) [RCLike K] where
  box : Ω → Set (Mat K)
  meas : ∀ y, MeasurableSet (box y)
  unit : ∀ y, volume (box y) = 1
  disjoint : ∀ ⦃y z⦄, y ≠ z → Disjoint (box y) (box z)

namespace Cells

variable (C : Cells Ω K)

def lines (D : Ω → Posterior K) (y : Ω) := cellLine (D y) (C.box y)

theorem lines_prob (D : Ω → Posterior K) (y : Ω) : IsProbabilityMeasure (C.lines D y) :=
  cellLine_prob _ (C.unit y)

def cloud (p : Law Ω) := p.mix (fun y => volume.restrict (C.box y))

theorem cloud_eq (p : Law Ω) (D : Ω → Posterior K) :
    (p.mix (C.lines D)).map decode = C.cloud p := by
  have hm : Measurable (decode (K:=K)) := by unfold decode; fun_prop
  rw [Law.mix_map _ _ hm]
  exact p.mix_congr fun x _ => cellLine_decode _ _

theorem cell_sum (S : Finset Ω) (μ : Measure (Mat K)) {s : Set (Mat K)} (hs : MeasurableSet s) :
    ∑ y ∈ S, μ (s ∩ C.box y) ≤ μ s := by
  have hd : (S : Set Ω).PairwiseDisjoint (fun y => s ∩ C.box y) :=
    fun _ _ _ _ hn => (C.disjoint hn).mono inter_subset_right inter_subset_right
  rw [← measure_biUnion_finset hd (fun y _ => hs.inter (C.meas y))]
  exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

end Cells

namespace LabelDensity

variable (R : LabelDensity K)

def Covers (D : Posterior K) (E : Set (Mat K)) (w : ℝ) :=
  D.p.space ⊆ R.slopes ∧ ∀ t ∈ D.p.space, ∀ z ∈ E,
    ENNReal.ofReal (Real.sqrt w * D.coef t) ≤ R.f t (normal t z)

theorem factor_le {D : Posterior K} {E : Set (Mat K)} {w : ℝ}
    (h : R.Covers D E w) (hw : 0 < w) {t u : K} (ht : t ∈ D.p.space) (hu : u ∈ D.p.space)
    {z : Mat K} (hz : z ∈ E) :
    ENNReal.ofReal w * ENNReal.ofReal (D.cross t u) ≤
      jac t u * (R.f t (normal t z) * R.f u (normal u z)) := by
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul' (h.2 t ht _ hz) (h.2 u hu _ hz)) _)
  rw [jac,← ENNReal.ofReal_mul hw.le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (D.coef_pos _ ht).le),
    ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  apply le_of_eq
  congr 1
  unfold Posterior.cross
  linear_combination -D.coef t * D.coef u * ‖t-u‖^(2*dim K) * (Real.sq_sqrt hw.le)

theorem cell_le {D : Posterior K} {E : Set (Mat K)} {w : ℝ}
    (h : R.Covers D E w) (hE : MeasurableSet E) (hw : 0 < w)
    {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    ENNReal.ofReal (w*D.mass) * outputLaw (cellLine D E) D s ≤
      ∑ t ∈ R.slopes, ∑ u ∈ R.slopes, R.pairMap t u (graphPair t u ⁻¹' s ∩ E) := by
  rw [ENNReal.ofReal_mul hw.le,mul_assoc,cell_expansion D E hs,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset h.1)
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset h.1)
  refine Finset.sum_le_sum fun u hu => ?_
  have hm := graphPair_meas t u hs
  rw [Measure.restrict_apply hm,← mul_assoc,pairMap,withDensity_apply _ (hm.inter hE),
    ← setLIntegral_const]
  apply setLIntegral_mono' (hm.inter hE)
  exact fun z hz => R.factor_le h hw ht hu hz.2

theorem cells_le {D : Ω → Posterior K} {C : Cells Ω K} {p : Law Ω}
    (h : ∀ y ∈ p.space, R.Covers (D y) (C.box y) (p.wt y))
    {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    (∑ y ∈ p.space, ENNReal.ofReal (p.wt y * (D y).mass) *
      outputLaw (C.lines D y) (D y) s) ≤ R.labelLaw.prod R.labelLaw s := by
  refine (Finset.sum_le_sum fun y hy =>
    R.cell_le (h y hy) (C.meas y) (p.pos y hy) hs).trans ?_
  rw [R.iid hs,Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun u _ => (C.cell_sum _ _ (graphPair_meas _ _ hs)).trans
    (R.pair_le t u hs)

end LabelDensity

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

namespace LabelDensity

variable {Ω : Type} {R : LabelDensity K} {H δ : ℝ}

theorem normalize (hc : R.labelLaw univ = ENNReal.ofReal H) (hp : 0 < H) :
    ∃ P : Measure (Label K), IsProbabilityMeasure P ∧ Diffuse P ∧
      R.labelLaw = ENNReal.ofReal H • P := by
  have hn := (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨(ENNReal.ofReal H)⁻¹ • R.labelLaw,⟨?_⟩,?_,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,hc,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]
  · intro s hs hh
    rw [Measure.smul_apply,R.diffuse s hs hh,smul_zero]
  rw [smul_smul,ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top,one_smul]

theorem raw_bound {D : Ω → Posterior K} {C : Cells Ω K} {p : Law Ω}
    (h : ∀ y ∈ p.space, R.Covers (D y) (C.box y) (p.wt y))
    (hc : R.labelLaw univ = ENNReal.ofReal H) (hp : 0 < H)
    (hd : H^2 ≤ 1+δ) (hδ : 0 ≤ δ) :
    ∃ P : Measure (Label K), IsProbabilityMeasure P ∧ Diffuse P ∧
      RawBound p (C.lines D) D P δ := by
  obtain ⟨P,hP,hf,he⟩ := normalize hc hp
  refine ⟨P,hP,hf,?_⟩
  intro s hs
  refine (R.cells_le h hs).trans ?_
  have : IsFiniteMeasure (ENNReal.ofReal H • P) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [he,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hp.le,← sq]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans ?_
  rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,add_mul,one_mul]
  exact add_le_add_right (mul_le_of_le_one_right bot_le prob_le_one) _

end LabelDensity

variable {Ω : Type} {A : Menu K} {L δ : ℝ}

def BlockGap (A : Menu K) (L δ c : ℝ) :=
  ∀ B : Batch A L δ, c ≤ B.income + B.I/2

theorem BlockGap.cells {c : ℝ} (h : BlockGap A L δ c)
    {p : Law Ω} {C : Cells Ω K} {R : LabelDensity K}
    {D : Ω → Posterior K} {T : Ω → VolumeTest K}
    (ht : ∀ y ∈ p.space, (D y).Fit A L (T y))
    (hm : ∀ y ∈ p.space, R.Covers (D y) (C.box y) (p.wt y))
    {H : ℝ} (hc : R.labelLaw univ = ENNReal.ofReal H) (hp : 0 < H)
    (hd : H^2 ≤ 1+δ) (hδ : 0 ≤ δ)
    {U V : Mat K →ₗ[ℝ] Row K} (hu : Function.Surjective U) (hv : Function.Surjective V)
    {I : ℝ} (hi : 0 ≤ I) (he : EndpointBound (C.cloud p) U V I) :
    c ≤ p.avg (fun y => (D y).p.avg (fun t =>
      ((D y).test (T y)).score t - Real.log ((D y).a t))) + I/2 := by
  obtain ⟨P,hP,hf,hr⟩ := LabelDensity.raw_bound hm hc hp hd hδ
  rw [← C.cloud_eq p D] at he
  exact h ⟨Ω,p,D,T,C.lines D,P,U,V,I,hi,ht,fun y _ => C.lines_prob D y,
    fun _ _ => cellLine_regular _ _,hP,hf,hr,hu,hv,he⟩

end Erdos89.Pencil

end

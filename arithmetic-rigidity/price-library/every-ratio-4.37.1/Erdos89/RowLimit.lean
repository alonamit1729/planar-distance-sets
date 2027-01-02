module

public import Erdos89.LimitPoint

@[expose] public section

/-!
# Affine chart for the limiting direction law
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

def radial (n : ℕ) (s : K) := ENNReal.ofReal (((1+‖s‖^2)^n)⁻¹)

def slopePair (c : ℝ≥0∞) (z : Row K) :=
  jac z.1 z.2 * (c * (radial (2*dim K) z.1 * radial (2*dim K) z.2))

def reference (K : Type) [RCLike K] (c : ℝ≥0∞) : Measure (Row K) :=
  volume.withDensity (slopePair c)

@[fun_prop] theorem slopePair_meas (c : ℝ≥0∞) : Measurable (slopePair (K:=K) c) := by
  unfold slopePair jac radial
  fun_prop

def stretch (a : Line K) := if a.2.1 = 0 then (1:K) else a.2.1

theorem stretch_ne (a : Line K) : stretch a ≠ 0 := by unfold stretch; split <;> simp_all

theorem stretch_meas : Measurable (stretch (K:=K)) :=
  Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
    measurable_const (measurable_fst.comp measurable_snd)

def chartForm (b : K) (r : ℝ) : Form K :=
  ⟨r+r⁻¹*‖b‖^2,(-r⁻¹) • b,r⁻¹⟩

theorem chart_q (b t : K) (r : ℝ) : (chartForm b r).q t = r + r⁻¹*‖t-b‖^2 := by
  simp only [chartForm,Form.q,RCLike.smul_re,RCLike.smul_im,RCLike.norm_sq_eq_def,map_sub]
  ring

theorem chart_normalized (b : K) {r : ℝ} (hr : 0 < r) : Normalized (chartForm b r) := by
  constructor
  · simp only [chartForm,Form.det,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hr)]
    field_simp
    ring
  intro t
  rw [chart_q]
  positivity

def pattern (a : Line K) : Form K := chartForm a.1.1 ‖stretch a‖

theorem pattern_shapes : Shapes (pattern (K:=K)) := by
  have hh : Measurable (fun a : Line K => ‖stretch a‖) := stretch_meas.norm
  refine ⟨?_,?_,?_,fun a => chart_normalized _ (norm_pos_iff.mpr (stretch_ne a))⟩ <;>
    unfold pattern chartForm <;> fun_prop

def slope (a : Line K) (s : K) := (onLine a s).1
def slopes (a : Line K) := Prod.map (slope a) (slope a)

theorem slope_apply (a : Line K) (s : K) : slope a s = a.1.1 + a.2.1 * s := by
  simp [slope,onLine,mul_comm]

theorem slope_volume {a : Line K} (ha : goodLine a) :
    MeasurePreserving (slopes a)
      (ENNReal.ofReal (‖a.2.1‖^(2*dim K)) • volume) volume := by
  have hs := (measurePreserving_add_left volume (a.1.1,a.1.1)).comp (scale_row _ ha)
  have he : slopes a = (fun x => (a.1.1,a.1.1) + x) ∘ (fun x => a.2.1 • x) := by
    ext1 z
    simp [slopes,Prod.ext_iff,slope_apply]
  rwa [he]

theorem inverseQ_slope {a : Line K} (ha : goodLine a) (s : K) (n : ℕ) :
    ENNReal.ofReal (‖a.2.1‖^n) * inverseQ pattern n (slope a s,a) = radial n s := by
  have hr := norm_pos_iff.mpr (show a.2.1 ≠ 0 from ha)
  have hq : (pattern a).q (slope a s) = ‖a.2.1‖ * (1+‖s‖^2) := by
    rw [pattern,chart_q,slope_apply,add_sub_cancel_left,norm_mul,stretch,if_neg ha]
    field_simp
  unfold inverseQ radial
  rw [← ENNReal.ofReal_mul (by positivity),hq,mul_pow,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

theorem jac_slope (a : Line K) (s t : K) :
    jac (slope a s) (slope a t) = ENNReal.ofReal (‖a.2.1‖^(2*dim K)) * jac s t := by
  rw [jac,jac,slope_apply,slope_apply,add_sub_add_left_eq_sub,← mul_sub,
    norm_mul,mul_pow,ENNReal.ofReal_mul (by positivity)]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

theorem mixture_change {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {μ η : Measure B} [SFinite m] [SFinite μ] [SFinite η]
    {f : A → B → B} {q : B × A → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hq : Measurable q)
    (he : ∀ᵐ x ∂m, μ.map (f x) = η.withDensity (fun t => q (t,x))) :
    (m.prod μ).map (fun z => (f z.1 z.2,z.1)) = (η.prod m).withDensity q := by
  have ha : Measurable (fun z : A × B => (f z.1 z.2,z.1)) := hf.prodMk measurable_fst
  ext s hs
  rw [Measure.map_apply ha hs,Measure.prod_apply (ha hs),withDensity_apply q hs,
    ← lintegral_indicator hs,lintegral_prod_symm _ (hq.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  have hm : Measurable (f x) := hf.comp measurable_prodMk_left
  have h := congrArg (fun ν : Measure B => ν ((fun y => (y,x)) ⁻¹' s)) hx
  change (μ.map (f x)) _ = (_ : Measure B) _ at h
  rw [Measure.map_apply hm (measurable_prodMk_right hs),withDensity_apply _
    (measurable_prodMk_right hs),← lintegral_indicator (measurable_prodMk_right hs)] at h
  exact h

variable {c : ℝ≥0∞}

def lineWeight (c : ℝ≥0∞) := pairWeight (inverseQ (pattern (K:=K)) (2*dim K)) c

@[fun_prop] theorem weight_meas (c : ℝ≥0∞) : Measurable (lineWeight (K:=K) c) := by
  have hg := pattern_shapes.meas (K:=K) (2*dim K)
  unfold lineWeight pairWeight jac
  fun_prop

theorem weight_regular (hc : Regular c) {s t : K} (h : s ≠ t) (a : Line K) :
    Regular (lineWeight c ((s,t),a)) :=
  Regular.mul ⟨jac_pos h,ENNReal.ofReal_lt_top⟩ (hc.mul
    ((pattern_shapes.reg _ _ _).mul (pattern_shapes.reg _ _ _)))

theorem weight_change {a : Line K} (ha : goodLine a) (c : ℝ≥0∞) :
    (reference K c).map (slopes a) = volume.withDensity (fun z => lineWeight c (z,a)) := by
  have hm : Measurable (fun z => lineWeight c (z,a)) :=
    (weight_meas c).comp measurable_prodMk_right
  have he := pull_density (slope_volume ha) hm
  rw [withDensity_smul_measure,← withDensity_smul _
    (hm.comp (slope_volume ha).measurable)] at he
  apply Eq.trans _ he
  unfold reference
  congr 2
  ext1 z
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,slopes,Prod.map,
    lineWeight,pairWeight,slopePair,jac_slope,← inverseQ_slope ha]
  ac_rfl

def setSlopes (z : Line K × Row K) := (slopes z.1 z.2,z.1)

@[fun_prop] theorem setSlopes_cont : Continuous (setSlopes (K:=K)) := by
  unfold setSlopes slopes Prod.map slope onLine
  fun_prop

theorem LimitPair.slope_law (h : LimitPair ρ P (reference K c)) :
    (ρ.prod (reference K c)).map setSlopes = (volume.prod ρ).withDensity (lineWeight c) := by
  have := h.slope
  have := h.source
  have hm : Measurable (Function.uncurry (slopes (K:=K))) :=
    setSlopes_cont.measurable.fst
  exact mixture_change hm (weight_meas c) (h.regular.mono (fun _ ha => weight_change ha c))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

def keepFirst {X A : Type*} (z : (X × X) × A) := (z.1.1,z.2)

@[fun_prop] theorem keepFirst_meas {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] :
    Measurable (keepFirst (X:=X) (A:=A)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

def firstWeight {X A : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : (X × X) × A → ℝ≥0∞) (x : X × A) :=
  ∫⁻ t, q ((x.1,t),x.2) ∂μ

theorem firstWeight_meas {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) [SFinite μ] {q : (X × X) × A → ℝ≥0∞} (hq : Measurable q) :
    Measurable (firstWeight μ q) :=
  Measurable.lintegral_prod_right' (f:=fun x : (X × A) × X => q ((x.1.1,x.2),x.1.2))
    (by fun_prop)

theorem firstWeight_project {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) (m : Measure A) [SFinite μ] [SFinite m]
    {q : (X × X) × A → ℝ≥0∞} (hq : Measurable q) :
    (((μ.prod μ).prod m).withDensity q).map keepFirst =
      (μ.prod m).withDensity (firstWeight μ q) := by
  ext s hs
  rw [Measure.map_apply keepFirst_meas hs,withDensity_apply _ (keepFirst_meas hs),
    withDensity_apply _ hs,← lintegral_indicator (keepFirst_meas hs),
    ← lintegral_indicator hs,lintegral_prod_symm _
      (hq.indicator (keepFirst_meas hs)).aemeasurable,
    lintegral_prod_symm _ ((firstWeight_meas μ hq).indicator hs).aemeasurable]
  apply lintegral_congr
  intro a
  have hm : Measurable (fun z => (keepFirst ⁻¹' s).indicator q (z,a)) :=
    (hq.indicator (keepFirst_meas hs)).comp measurable_prodMk_right
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : (x,a) ∈ s
  · simp [indicator,keepFirst,firstWeight,hx]
  simp [indicator,keepFirst,hx]

variable {c : ℝ≥0∞}

theorem weights_nonzero (hc : Regular c) [IsProbabilityMeasure ρ] :
    (∀ᵐ x ∂(volume : Measure K).prod ρ, firstWeight volume (lineWeight c) x ≠ 0) ∧
    (∀ᵐ z ∂(volume : Measure (Row K)).prod ρ, lineWeight c z ≠ 0) := by
  constructor
  · filter_upwards with x he
    have hm : Measurable (fun t => lineWeight c ((x.1,t),x.2)) := by fun_prop
    obtain ⟨t,ht,h⟩ := ((units_ae x.1).and ((lintegral_eq_zero_iff hm).mp he)).exists
    exact (weight_regular hc ht.symm x.2).1.ne' h
  have h : ∀ᵐ z : Row K ∂volume, z.2 ≠ z.1 :=
    (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_fst).measurableSet).mpr
      (Eventually.of_forall units_ae)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact (weight_regular hc hz.symm z.2).1.ne'

theorem first_labels [IsProbabilityMeasure ρ]
    (c : ℝ≥0∞) :
    labels ρ decode (firstWeight volume (lineWeight c)) =
      (labeled volume ρ (doubleMap decode) (lineWeight c)).map
        (fun z => (z.1.1,z.2.1)) := by
  unfold labels labeled
  rw [← firstWeight_project volume ρ (weight_meas c),
    Measure.map_map (measurable_fst.prodMk (single_meas decode_meas)) keepFirst_meas,
    Measure.map_map (show Measurable (fun z : Row K × Mat K => (z.1.1,z.2.1))
      by fun_prop) (measurable_fst.prodMk (double_meas decode_meas))]
  rfl

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}

namespace LimitPair

variable {c : ℝ≥0∞} (h : LimitPair ρ P (reference K c))
include h

theorem pair_graph :
    labeled volume ρ (doubleMap decode) (lineWeight c) = (P.prod P).map interleave := by
  have := h.slope
  unfold labeled
  rw [← h.slope_law,← h.law,Measure.map_map
    (measurable_fst.prodMk (double_meas decode_meas)) setSlopes_cont.measurable,
    Measure.map_map interleave_meas evaluate_cont.measurable]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.regular] with z hz
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact normal_decode hz z.2.1
  exact normal_decode hz z.2.2

theorem single_graph :
    labels ρ decode (firstWeight volume (lineWeight c)) = P := by
  have := h.source
  have := h.label
  rw [first_labels,h.pair_graph,Measure.map_map (show Measurable
    (fun z : Row K × Mat K => (z.1.1,z.2.1)) by fun_prop) interleave_meas]
  exact Measure.fst_prod

theorem graphs (hc : Regular c) :
    IndependentLabels ρ decode (firstWeight volume (lineWeight c)) (lineWeight c) := by
  have := h.source
  obtain ⟨h₁,h₂⟩ := weights_nonzero (ρ:=ρ) hc
  refine ⟨decode_meas, firstWeight_meas _ (weight_meas c),weight_meas c,h₁,h₂,?_,?_⟩
  · have := h.label
    rw [h.single_graph]
    infer_instance
  rw [h.single_graph,h.pair_graph]

theorem no_split (hc : Regular c)
    {A B : Mat K →ₗ[ℝ] Row K} (ha : Function.Surjective A) (hb : Function.Surjective B)
    (hi : Split (ρ.map decode) A B) : False := by
  have := h.source
  have hsb : StandardBorelSpace (Line K) := ⟨⟨inferInstance,inferInstance,PolishSpace.mk⟩⟩
  have hn : 2 * dim K ≠ 0 := mul_ne_zero (by decide) Module.finrank_pos.ne'
  exact (h.graphs hc).no_split h.nonflat pattern_shapes hn hc ha hb hi

end LimitPair

end Erdos89.Pencil

end

/-!
# Keeping the row ranks under passage to a weak limit
-/

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Classical ENNReal Topology InnerProductSpace

namespace Erdos89.Pencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem orthogonal_rows [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (ha : Function.Surjective A) :
    ∃ (B : E →L[ℝ] F) (C : F →L[ℝ] E) (D : F →ₗ[ℝ] F),
      (∀ x, B x = D (A x)) ∧ (∀ y, B (C y) = y) ∧ ‖B‖ ≤ 1 ∧ ‖C‖ ≤ 1 := by
  have hr := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha,finrank_top] at hr
  have hd : finrank ℝ A.kerᗮ = finrank ℝ F := by
    have := A.ker.finrank_add_finrank_orthogonal
    omega
  let f := ((stdOrthonormalBasis ℝ A.kerᗮ).reindex (finCongr hd)).repr.trans
    (stdOrthonormalBasis ℝ F).repr.symm
  let b := f.toContinuousLinearEquiv.toContinuousLinearMap.comp A.kerᗮ.orthogonalProjectionOnto
  let c := A.kerᗮ.subtypeL.comp f.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨g,hg⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  refine ⟨b,c,b.toLinearMap.comp g,?_,?_,?_,?_⟩
  · intro x
    have hm : x - g (A x) ∈ A.ker := by
      rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
    have hh := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hm
    rw [map_sub,sub_eq_zero] at hh
    exact congrArg f hh
  · intro y
    change f (A.kerᗮ.orthogonalProjectionOnto ↑(f.symm y)) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,f.apply_symm_apply]
  · refine b.opNorm_le_bound zero_le_one fun x => ?_
    change ‖f _‖ ≤ _
    rw [f.norm_map,one_mul]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _
  · refine c.opNorm_le_bound zero_le_one fun y => ?_
    change ‖f.symm y‖ ≤ _
    rw [f.symm.norm_map,one_mul]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem row_bound (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ R : ℝ, ∀ A : E →ₗ[ℝ] F, Function.Surjective A →
      ∃ (B : E →L[ℝ] F) (C : F →L[ℝ] E) (D : F →ₗ[ℝ] F),
        (∀ x, B x = D (A x)) ∧ (∀ y, B (C y) = y) ∧ ‖B‖ ≤ R ∧ ‖C‖ ≤ R := by
  let u : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let v : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let U := u.toContinuousLinearMap
  let V := v.toContinuousLinearMap
  let X := u.symm.toContinuousLinearMap
  let Y := v.symm.toContinuousLinearMap
  refine ⟨max (‖Y‖ * ‖U‖) (‖X‖ * ‖V‖),fun A ha => ?_⟩
  obtain ⟨b,c,d,hb,hc,h₁,h₂⟩ := orthogonal_rows
    (v.toLinearEquiv.toLinearMap.comp (A.comp u.symm.toLinearEquiv.toLinearMap))
    (v.surjective.comp (ha.comp u.symm.surjective))
  refine ⟨Y.comp (b.comp U),X.comp (c.comp V),
    v.symm.toLinearEquiv.toLinearMap.comp (d.comp v.toLinearEquiv.toLinearMap),?_,?_,?_,?_⟩
  · intro x
    change v.symm (b (u x)) = v.symm (d (v (A x)))
    rw [hb]
    simp
  · intro y
    change v.symm (b (u (u.symm (c (v y))))) = y
    rw [u.apply_symm_apply,hc,v.symm_apply_apply]
  · exact (Y.opNorm_comp_le _).trans (le_max_of_le_left (mul_le_mul_of_nonneg_left
      ((b.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁)) (norm_nonneg _)))
  exact (X.opNorm_comp_le _).trans (le_max_of_le_right (mul_le_mul_of_nonneg_left
    ((c.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) h₂)) (norm_nonneg _)))

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Classical ENNReal Topology InnerProductSpace

namespace Erdos89.Pencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem row_subseq (A : ℕ → E →ₗ[ℝ] F) (ha : ∀ i, Function.Surjective (A i)) :
    ∃ (φ : ℕ → ℕ) (T : E →L[ℝ] F) (B : ℕ → E →L[ℝ] F) (D : ℕ → F →ₗ[ℝ] F),
      StrictMono φ ∧ Function.Surjective T ∧ Tendsto B atTop (𝓝 T) ∧
      ∀ i x, B i x = D i (A (φ i) x) := by
  obtain ⟨R,hR⟩ := row_bound E F
  choose B C D hB hC h₁ h₂ using fun i => hR (A i) (ha i)
  let g := fun i => (B i,C i)
  have hb (i) : g i ∈ closedBall 0 R := by
    simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,g] using
      And.intro (h₁ i) (h₂ i)
  obtain ⟨⟨T,S⟩,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hT : Tendsto (B ∘ φ) atTop (𝓝 T) := ht.fst_nhds
  have hc (y : F) : Continuous (fun z : (E →L[ℝ] F) × (F →L[ℝ] E) => z.1 (z.2 y)) :=
    continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)
  refine ⟨φ,T,B ∘ φ,D ∘ φ,hφ,?_,hT,fun i => hB _⟩
  exact fun y => ⟨S y,tendsto_nhds_unique (((hc y).tendsto _).comp ht)
    (tendsto_const_nhds.congr fun i => (hC (φ i) y).symm)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {A B : ℕ → E →ₗ[ℝ] F} {m : ℕ → Measure E}

def Separate (m : ℕ → Measure E) (A B : ℕ → E →ₗ[ℝ] F) :=
  Below atTop (fun i => (m i).map ((A i).prod (B i)))
    (fun i => ((m i).map (A i)).prod ((m i).map (B i)))

theorem Separate.transform (h : Separate m A B)
    [∀ i, IsProbabilityMeasure (m i)]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {U V : ℕ → E →L[ℝ] F} {d e : ℕ → F →ₗ[ℝ] F}
    (hu : ∀ i x, U i x = d i (A (φ i) x))
    (hv : ∀ i x, V i x = e i (B (φ i) x)) :
    Below atTop (fun i => (m (φ i)).map (fun x => (U i x,V i x)))
      (fun i => ((m (φ i)).map (U i)).prod ((m (φ i)).map (V i))) := by
  have hm (f : E →ₗ[ℝ] F) := f.continuous_of_finiteDimensional.measurable
  have hn (f : F →ₗ[ℝ] F) := f.continuous_of_finiteDimensional.measurable
  have ht := (Below.comp h hφ.tendsto_atTop).map (f:=fun i => Prod.map (d i) (e i))
    (fun i => (hn _).prodMap (hn _))
  have hl (i) : ((m (φ i)).map ((A (φ i)).prod (B (φ i)))).map
      (Prod.map (d i) (e i)) = (m (φ i)).map (fun x => (U i x,V i x)) := by
    rw [Measure.map_map ((hn _).prodMap (hn _))
      (LinearMap.continuous_of_finiteDimensional _).measurable]
    congr 1
    ext1 x
    exact Prod.ext (hu i x).symm (hv i x).symm
  have hr (i) : (((m (φ i)).map (A (φ i))).prod ((m (φ i)).map (B (φ i)))).map
      (Prod.map (d i) (e i)) =
      ((m (φ i)).map (U i)).prod ((m (φ i)).map (V i)) := by
    rw [← Measure.map_prod_map _ _ (hn _) (hn _),Measure.map_map (hn _) (hm _),
      Measure.map_map (hn _) (hm _),funext (hu i),funext (hv i)]
    rfl
  simpa only [Function.comp_apply,hl,hr] using ht

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Classical ENNReal Topology InnerProductSpace

namespace Erdos89.Pencil

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {A B : ℕ → E →ₗ[ℝ] F} {m : ℕ → Measure E} {μ : Measure E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] [BorelSpace F] in
theorem Separate.comp (h : Separate m A B) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Separate (m ∘ φ) (A ∘ φ) (B ∘ φ) := Below.comp h hφ.tendsto_atTop

theorem Separate.limit (h : Separate m A B) (hw : Weak atTop m μ)
    (ha : ∀ i, Function.Surjective (A i)) (hb : ∀ i, Function.Surjective (B i)) :
    ∃ U V : E →ₗ[ℝ] F, Function.Surjective U ∧ Function.Surjective V ∧
      μ.map (U.prod V) = (μ.map U).prod (μ.map V) := by
  have hprob := hw.prob
  obtain ⟨φ,U,u,d,hφ,hu,hu',hu''⟩ := row_subseq A ha
  obtain ⟨ψ,V,v,e,hψ,hv,hv',hv''⟩ := row_subseq (B ∘ φ) (fun i => hb _)
  have ht := h.transform (hφ.comp hψ) (U:=u ∘ ψ) (d:=d ∘ ψ) (fun i => hu'' _)
    (V:=v) (e:=e) hv''
  let f := fun z : E × (E →L[ℝ] F) × (E →L[ℝ] F) => (z.2.1 z.1,z.2.2 z.1)
  have hf : Continuous f :=
    (continuous_snd.fst.clm_apply continuous_fst).prodMk
      (continuous_snd.snd.clm_apply continuous_fst)
  have hl := (hw.comp (hφ.comp hψ).tendsto_atTop).vary
    ((hu'.comp hψ.tendsto_atTop).prodMk_nhds hv') hf.measurable
    (Eventually.of_forall fun _ => hf.continuousAt)
  obtain ⟨_,_,he⟩ := hl.independent
    (fun i => map_prob (hprob _) (u _).measurable)
    (fun i => map_prob (hprob _) (v _).measurable) ht
  have he' : μ.map (fun x => (U x,V x)) = (μ.map (fun x => (U x,V x))).fst.prod
      (μ.map (fun x => (U x,V x))).snd := he
  unfold Measure.fst Measure.snd at he'
  rw [Measure.map_map measurable_fst (U.measurable.prodMk V.measurable),
    Measure.map_map measurable_snd (U.measurable.prodMk V.measurable)] at he'
  exact ⟨U.toLinearMap,V.toLinearMap,hu,hv,he'⟩

/-- No sequence of normalized affine graph data can approach both independent
graph labels and independent endpoints with the stated conditional direction limit. -/
theorem Coupled.impossible {K : Type} [RCLike K] {c : ℝ≥0∞} (hc : Regular c)
    {M : ℕ → Measure (Line K × Row K)} {p : ℕ → Measure (Label K)}
    (h : Coupled M p (reference K c)) (hd : Dispersed p)
    {U V : ℕ → Mat K →ₗ[ℝ] Row K}
    (ha : ∀ i, Function.Surjective (U i)) (hb : ∀ i, Function.Surjective (V i))
    (hs : Separate (fun i => (M i).fst.map decode) U V) : False := by
  obtain ⟨φ,ρ,P,hφ,hl,hw⟩ := h.limit_pair hd
  obtain ⟨A,B,hA,hB,hi⟩ := (hs.comp hφ).limit hw (fun _ => ha _) (fun _ => hb _)
  exact hl.no_split hc hA hB hi

end Erdos89.Pencil

end

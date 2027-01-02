module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.GraphLaw

@[expose] public section

/-!
# The density in a fiber of a finite measure
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}


variable {L : Measure (X × Y)} {A : X → Measure Y}

theorem Slices.unique [SigmaFinite μ] [IsFiniteMeasure L]
    [MeasurableSpace.CountablyGenerated Y] {B : X → Measure Y}
    (h : Slices μ L A) (h' : Slices μ L B) : A =ᵐ[μ] B := by
  apply ae_measures_equal (h.finite.mono fun x hx => measure_ne_top _ _)
  intro s hs
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h s hs).1 (h' s hs).1
  intro t ht _
  rw [← (h s hs).2 t ht,← (h' s hs).2 t ht]

theorem Slices.density [SFinite μ] [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Slices μ ((μ.prod ν).withDensity f) (fun x => ν.withDensity (fun y => f (x,y))) := by
  intro s hs
  constructor
  · simp only [withDensity_apply _ hs]
    exact hf.lintegral_prod_right'
  intro U hU
  rw [withDensity_apply f (hU.prod hs),setLIntegral_prod _ hf.aemeasurable]
  simp only [withDensity_apply _ hs]

theorem labeled_integral [SFinite μ] [SFinite ρ]
    {g : X × Z → Y} {w : X × Z → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w)
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    labeled μ ρ g w s = ∫⁻ t, slice ρ g w t (Prod.mk t ⁻¹' s) ∂μ := by
  let f := fun x : X × Z => (x.1,g x)
  have hf : Measurable f := measurable_fst.prodMk hg
  rw [labeled,Measure.map_apply hf hs,withDensity_apply _ (hf hs),
    ← lintegral_indicator (hf hs),lintegral_prod _ (hw.indicator (hf hs)).aemeasurable]
  apply lintegral_congr
  intro x
  rw [slice_eval hg x (measurable_prodMk_left hs)]
  rfl

theorem labeled_class [SFinite μ] [SFinite ν] [SFinite ρ]
    {g : X × Z → Y} {w : X × Z → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w)
    (he : ∀ᵐ t ∂μ, Represents (slice ρ g w t) id ν) :
    Represents (labeled μ ρ g w) id (μ.prod ν) := by
  intro p hp
  simp only [id_eq,ae_iff]
  change labeled μ ρ g w {y | p y}ᶜ = 0 ↔ (μ.prod ν) {y | p y}ᶜ = 0
  rw [labeled_integral hg hw hp.compl,Measure.prod_apply hp.compl]
  let b := fun t : X => Prod.mk t ⁻¹' {y | p y}ᶜ
  have hs : Measurable (fun t => slice ρ g w t (b t)) := by
    have hf : Measurable (fun z => (z.1,g z)) := measurable_fst.prodMk hg
    have h := (hw.indicator (hf hp.compl)).lintegral_prod_right' (ν:=ρ)
    unfold b
    simp only [slice_eval hg _ (measurable_prodMk_left hp.compl)]
    exact h
  rw [lintegral_eq_zero_iff hs,lintegral_eq_zero_iff (measurable_measure_prodMk_left hp.compl)]
  apply eventually_congr
  filter_upwards [he] with t ht
  have hh := ht (fun y => p (t,y)) (measurable_prodMk_left hp)
  simp only [id_eq,ae_iff] at hh
  exact hh

theorem Slices.rn [SigmaFinite μ] [SigmaFinite ν] [IsFiniteMeasure L]
    [MeasurableSpace.CountablyGenerated Y] (h : Slices μ L A) (he : Represents L id (μ.prod ν)) :
    ∀ᵐ t ∂μ, A t = ν.withDensity (fun a => L.rnDeriv (μ.prod ν) (t,a)) := by
  apply h.unique
  have hs := Slices.density (μ:=μ) (ν:=ν) (Measure.measurable_rnDeriv L (μ.prod ν))
  rwa [Measure.withDensity_rnDeriv_eq _ _ he.ac] at hs

end Erdos89.Pencil

end

/-!
# Jacobian of two normal coordinates
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}


abbrev dim (K : Type) [RCLike K] := Module.finrank ℝ K

def jac (u v : K) := ENNReal.ofReal (‖u-v‖^(2*dim K))

theorem jac_pos (h : u ≠ v) : 0 < jac u v :=
  ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _)

theorem unit_mul_preserves (c : K) (hc : ‖c‖ = 1) :
    MeasurePreserving (fun x : K => c*x) volume volume := by
  let e : K ≃ₗᵢ[ℝ] K :=
    { (LinearEquiv.smulOfNeZero K K c (by intro h; simp [h] at hc)).restrictScalars ℝ with
      norm_map' := by
        intro x
        change ‖c*x‖ = _
        rw [norm_mul,hc,one_mul] }
  exact e.measurePreserving

theorem mul_preserves (c : K) (hc : c ≠ 0) :
    MeasurePreserving (fun x : K => c*x)
      (ENNReal.ofReal (‖c‖^dim K) • volume) volume := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let d := ‖c‖⁻¹ • c
  have hd : ‖d‖ = 1 := by
    rw [show d = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hs : MeasurePreserving (fun x : K => ‖c‖ • x)
      (ENNReal.ofReal (‖c‖^dim K) • volume) volume := by
    have hm : Measurable (fun x : K => ‖c‖ • x) := by fun_prop
    refine ⟨hm,?_⟩
    rw [Measure.map_smul _ hm.aemeasurable,Measure.map_addHaar_smul _ hn.ne',abs_of_pos (by positivity),
      smul_smul,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one,one_smul]
  have he : (fun x : K => c*x) = (fun x : K => ‖c‖ • x) ∘ (fun x => d*x) := by
    ext1 x
    simp only [Function.comp_apply,d,smul_mul_assoc,smul_inv_smul₀ hn.ne']
  rw [he]
  exact hs.comp ((unit_mul_preserves d hd).smul_measure _)

theorem scale_row (c : K) (hc : c ≠ 0) :
    MeasurePreserving (fun x : Row K => c • x)
      (ENNReal.ofReal (‖c‖^(2*dim K)) • volume) volume := by
  have h := (mul_preserves c hc).prod (mul_preserves c hc)
  rw [Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,← ENNReal.ofReal_mul
    (by positivity),← pow_add,← two_mul] at h
  exact h

theorem shift_row (u : K) :
    MeasurePreserving (fun z : Mat K => (normal u z,z.1)) volume volume := by
  have h : MeasurePreserving (fun z : Mat K => (z.1,normal u z)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure (Row K))).skew_product
      (μc:=volume) (g:=fun x y => y-u • x)
    · unfold Function.uncurry
      fun_prop
    filter_upwards with a
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right _ _).map_eq
  exact Measure.measurePreserving_swap.comp h

theorem offsets_preserve (h : u ≠ v) :
    MeasurePreserving (offsets u v) (jac u v • volume) volume := by
  have hs := (MeasurePreserving.id (volume : Measure (Row K))).prod
    (scale_row (u-v) (sub_ne_zero.mpr h))
  rw [Measure.prod_smul_right] at hs
  have he : offsets u v = (fun z : Mat K => (z.1,z.1+z.2)) ∘
      Prod.map id (fun x : Row K => (u-v) • x) ∘ (fun z => (normal u z,z.1)) := by
    ext1 z
    refine Prod.ext rfl ?_
    change normal v z = normal u z + (u-v) • z.1
    rw [normal_apply,normal_apply,sub_smul]
    abel
  rw [he]
  exact (measurePreserving_prod_add volume volume).comp
    (hs.comp ((shift_row u).smul_measure (jac u v)))

end Erdos89.Pencil

end

/-!
# The two-offset density identity as a weighted image of the point law
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}


theorem pull_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ ν)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply hg.measurable hs,withDensity_apply _ (hg.measurable hs),
    withDensity_apply _ hs,← hg.map_eq,setLIntegral_map hs hf hg.measurable]
  rfl

def labelPDF (L : Measure (K × Row K)) (t : K) (z : Mat K) :=
  L.rnDeriv volume (t,normal t z)

theorem labelPDF_meas (L : Measure (K × Row K)) :
    Measurable (Function.uncurry (labelPDF L)) := by
  apply (Measure.measurable_rnDeriv ..).comp
  simp only [normal_apply]
  fun_prop

theorem labelPDF_one (L : Measure (K × Row K)) (t : K) :
    Measurable (labelPDF L t) := (labelPDF_meas L).comp measurable_prodMk_left

theorem coords_change {u v : K} (h : u ≠ v) (L : Measure (K × Row K)) :
    (volume.withDensity (fun z : Mat K =>
      jac u v * (labelPDF L u z * labelPDF L v z))).map (offsets u v) =
        ((volume : Measure (Row K)).withDensity (fun a => L.rnDeriv volume (u,a))).prod
        ((volume : Measure (Row K)).withDensity (fun a => L.rnDeriv volume (v,a))) := by
  have h₁ (u : K) : Measurable (fun a => L.rnDeriv volume (u,a)) :=
    (Measure.measurable_rnDeriv ..).comp measurable_prodMk_left
  rw [prod_withDensity (h₁ u) (h₁ v)]
  have hw : Measurable (fun x : Mat K => L.rnDeriv volume (u,x.1) * L.rnDeriv volume (v,x.2)) :=
    ((h₁ u).comp measurable_fst).mul ((h₁ v).comp measurable_snd)
  have he := pull_density (offsets_preserve h) hw
  rw [withDensity_smul_measure,← withDensity_smul _
    (hw.comp (offsets_cont _ _).measurable)] at he
  exact he

namespace IndependentLabels

variable [IsFiniteMeasure m] [NeZero m] (h : IndependentLabels m Z w j)
include h

theorem labels_class (hz : Nonflat (m.map Z)) : Represents (labels m Z w) id volume := by
  have : NeZero (m.map Z) := ⟨(Measure.map_ne_zero_iff h.point.aemeasurable).mpr (NeZero.ne _)⟩
  apply labeled_class (single_meas h.point) h.one
  filter_upwards [h.marginal_class,offset_volume hz h.decoupled] with t ht he
  exact ht.2.trans he

theorem labels_density (hz : Nonflat (m.map Z)) :
    ∀ᵐ t ∂volume, singleSlice m Z w t =
      volume.withDensity (fun a => (labels m Z w).rnDeriv volume (t,a)) := by
  have := h.finite
  exact h.slices.rn (h.labels_class hz)

theorem pair_image (hz : Nonflat (m.map Z)) :
    ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      (m.withDensity (fun a => j ((t,u),a))).map Z =
        volume.withDensity (fun z : Mat K =>
          jac t u * (labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.cut,h.labels_density hz] with t ht he
  filter_upwards [ht,h.labels_density hz,units_ae t] with u hu hu' hne
  rw [he,hu'] at hu
  apply ((offsets_cont t u).measurableEmbedding (coordinates hne.symm).injective).map_injective
  rw [coords_change hne.symm,hu,Measure.map_map (offsets_cont ..).measurable h.point]
  rfl

end IndependentLabels

end Erdos89.Pencil

end

/-!
# Conditional product identity at a typical point
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}

open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m]
    {g : K × Ω → ℝ≥0∞} {c : ℝ≥0∞}

def givenPoint {E : Type*} [MeasurableSpace E] (X : Ω → E)
    (m : Measure Ω) [IsFiniteMeasure m] : Kernel E Ω :=
  (m.map (fun a => (X a,id a))).condKernel

instance {E : Type*} [MeasurableSpace E] (X : Ω → E) :
    IsMarkovKernel (givenPoint X m) := by unfold givenPoint; infer_instance

theorem weighted_map {E : Type*} [MeasurableSpace E] {X : Ω → E} {f : Ω → ℝ≥0∞}
    (hX : Measurable X) (hf : Measurable f) :
    (m.withDensity f).map X =
    (m.map X).withDensity (fun z => ∫⁻ a, f a ∂givenPoint X m z) := by
  let ρ := m.map (fun a => (X a,id a))
  ext s hs
  rw [Measure.map_apply hX hs,withDensity_apply _ (hX hs),withDensity_apply _ hs]
  have he := Measure.setLIntegral_condKernel (ρ:=ρ) (hf.comp measurable_snd) hs
    MeasurableSet.univ
  simp only [Measure.restrict_univ,Function.comp_apply] at he
  have hρ : ρ.fst = m.map X := Measure.fst_map_prodMk hX measurable_id
  rw [hρ] at he
  change _ = ∫⁻ z in s, ∫⁻ a, f a ∂ρ.condKernel z ∂m.map X
  rw [he]
  unfold ρ
  rw [setLIntegral_map (hs.prod MeasurableSet.univ)
    (show Measurable (fun z : E × Ω => f z.2) from hf.comp measurable_snd)
    (hX.prodMk measurable_id)]
  rw [show (fun a => (X a,id a)) ⁻¹' s ×ˢ (univ : Set Ω) = X ⁻¹' s by ext; simp]
  rfl

theorem weighted_density {E : Type*} [MeasurableSpace E] {X : Ω → E} {f : Ω → ℝ≥0∞}
    {ν : Measure E} [SigmaFinite ν] (hX : Measurable X)
    (hf : Measurable f) (ha : m.map X ≪ ν) :
    (m.withDensity f).map X = ν.withDensity (fun z =>
      (m.map X).rnDeriv ν z * ∫⁻ a, f a ∂givenPoint X m z) := by
  rw [weighted_map hX hf]
  exact (withDensity_mul ν (Measure.measurable_rnDeriv _ _) (hf.lintegral_kernel
    (κ:=givenPoint X m)) |>.trans (by rw [Measure.withDensity_rnDeriv_eq _ _ ha])).symm

def pairWeight (g : K × Ω → ℝ≥0∞) (c : ℝ≥0∞) (x : Row K × Ω) :=
  jac x.1.1 x.1.2 * (c * (g (x.1.1,x.2) * g (x.1.2,x.2)))

def kernelGram (κ : Kernel (Mat K) Ω) (g : K × Ω → ℝ≥0∞) (z : Mat K) (t u : K) :=
  ∫⁻ a, g (t,a) * g (u,a) ∂κ z

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gram_meas (κ : Kernel (Mat K) Ω) [IsMarkovKernel κ] (hg : Measurable g) :
    Measurable (fun x : Mat K × Row K => kernelGram κ g x.1 x.2.1 x.2.2) := by
  have h : Measurable (fun y : (Mat K × Row K) × Ω =>
      g (y.1.2.1,y.2) * g (y.1.2.2,y.2)) := by fun_prop
  exact h.lintegral_kernel_prod_right' (κ:=κ.comap Prod.fst measurable_fst)

theorem ae_move_out {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace T] {μ : Measure X} {ν : Measure Y} {ρ : Measure T}
    [SFinite μ] [SFinite ν] [SFinite ρ] {p : X → Y → T → Prop}
    (hp : MeasurableSet {z : X × Y × T | p z.1 z.2.1 z.2.2})
    (h : ∀ᵐ y ∂ν, ∀ᵐ t ∂ρ, ∀ᵐ x ∂μ, p x y t) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ᵐ t ∂ρ, p x y t := by
  refine Eventually.mono ((Measure.ae_ae_comm (ν:=ν.prod ρ)
    (p:=fun x z => p x z.1 z.2) hp).mpr ?_) (fun x hx =>
      Measure.ae_ae_of_ae_prod (p:=fun z => p x z.1 z.2) hx)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr h
  exact measurableSet_ae_prod (p:=fun z : (Y × T) × X => p z.2 z.1.1 z.1.2)
    (measurable_swap hp)

def Regular (x : ℝ≥0∞) := 0 < x ∧ x < ∞

theorem regular_meas : MeasurableSet {x | Regular x} :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)

theorem rn_regular {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (h : Represents μ id ν) :
    ∀ᵐ x ∂ν, Regular (μ.rnDeriv ν x) :=
  Eventually.and (h.reverse.ac.ae_le (Measure.rnDeriv_pos h.ac)) (Measure.rnDeriv_lt_top _ _)

theorem label_regular {L : Measure (K × Row K)} [IsFiniteMeasure L]
    (h : Represents L id volume) : ∀ᵐ z ∂volume, ∀ᵐ t ∂volume, Regular (labelPDF L t z) := by
  refine (Measure.ae_ae_comm (p:=fun t z => Regular (labelPDF L t z))
    ((labelPDF_meas L) regular_meas)).mp ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (rn_regular h)] with t ht
  exact (shift_row t).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ht)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}

open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m]
    {g : K × Ω → ℝ≥0∞} {c : ℝ≥0∞}

namespace IndependentLabels

variable [NeZero m] (h : IndependentLabels m Z w (pairWeight g c))
include h

theorem gram_at {t u : K} (hz : Nonflat (m.map Z)) (hg : Measurable g) (hu : t ≠ u)
    (ht : (m.withDensity (fun a => pairWeight g c ((t,u),a))).map Z =
      volume.withDensity (fun z : Mat K => jac t u *
        (labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z))) :
    ∀ᵐ z ∂volume, ((m.map Z).rnDeriv volume z * c) * kernelGram (givenPoint Z m) g z t u =
      labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z := by
  have hm : Measurable (fun a => pairWeight g c ((t,u),a)) :=
    h.two.comp measurable_prodMk_left
  rw [weighted_density h.point hm (h.volume_class hz).ac] at ht
  have hp := (withDensity_eq_iff_of_sigmaFinite
    ((Measure.measurable_rnDeriv ..).mul hm.lintegral_kernel).aemeasurable
    (measurable_const.mul ((labelPDF_one _ _).mul (labelPDF_one _ _))).aemeasurable).mp ht
  filter_upwards [hp] with z he
  apply (ENNReal.mul_right_inj (jac_pos hu).ne' ENNReal.ofReal_ne_top).mp
  simp only [pairWeight,Pi.mul_apply] at he
  have hm' : Measurable (fun a => g (t,a) * g (u,a)) :=
    (hg.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
  rw [lintegral_const_mul _ (show Measurable (fun a => c * (g (t,a) * g (u,a))) from
    measurable_const.mul hm'),lintegral_const_mul _ hm'] at he
  rw [← he]
  unfold kernelGram
  ac_rfl

theorem conditional_gram (hz : Nonflat (m.map Z)) (hg : Measurable g) :
    ∀ᵐ z ∂volume, ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      ((m.map Z).rnDeriv volume z * c) * kernelGram (givenPoint Z m) g z t u =
        labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z := by
  refine ae_move_out ?_ ?_
  · have hl := labelPDF_meas (labels m Z w)
    apply measurableSet_eq_fun
    · exact (((Measure.measurable_rnDeriv ..).comp measurable_fst).mul
        measurable_const).mul (gram_meas _ hg)
    exact (hl.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (hl.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  filter_upwards [h.pair_image hz] with t ht
  filter_upwards [ht, units_ae t] with u he htu
  exact h.gram_at hz hg htu.symm he

end IndependentLabels

end Erdos89.Pencil

end

/-!
# Almost everywhere rank one from the off-diagonal Gram identity

The diagonal has measure zero. Recover an upper bound there by Fatou along
sequences of good parameters converging in the graph of the normalizing factor.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}

theorem Regular.inv {a : ℝ≥0∞} (h : Regular a) : Regular a⁻¹ :=
  ⟨ENNReal.inv_pos.mpr h.2.ne,ENNReal.inv_lt_top.mpr h.1⟩

theorem Regular.mul {a b : ℝ≥0∞} (h : Regular a) (h' : Regular b) : Regular (a*b) :=
  ⟨ENNReal.mul_pos h.1.ne' h'.1.ne',ENNReal.mul_lt_top h.2 h'.2⟩

theorem ae_sequence {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [FirstCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : Ω → X} (hf : Measurable f) (m : Measure Ω) :
    ∀ᵐ t ∂m, ∀ S ∈ ae m, ∃ u : ℕ → Ω, (∀ i, u i ∈ S) ∧
      Tendsto (fun i => f (u i)) atTop (𝓝 (f t)) := by
  have hs : ∀ᵐ y ∂m.map f, y ∈ (m.map f).support := Measure.support_mem_ae
  filter_upwards [ae_of_ae_map hf.aemeasurable hs] with t ht S hS
  have hcl : f t ∈ closure (f '' S) := by
    apply mem_closure_iff.mpr
    intro U hU hu
    have hpos := (Measure.mem_support_iff_forall _).mp ht U (hU.mem_nhds hu)
    rw [Measure.map_apply hf hU.measurableSet] at hpos
    by_contra h
    apply hpos.ne'
    refine measure_mono_null ?_ hS
    exact fun a ha hsa => h ⟨f a,ha,a,hsa,rfl⟩
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hcl
  choose u hu he using hv
  exact ⟨u,hu,by simpa only [he] using hv'⟩

def adjusted (g : K × Ω → ℝ≥0∞) (p : K → ℝ≥0∞) (t : K) (a : Ω) :=
  (p t)⁻¹ * g (t,a)

theorem adjusted_meas (hg : Measurable g) (p : K → ℝ≥0∞) (t : K) :
    Measurable (adjusted g p t) := measurable_const.mul (hg.comp measurable_prodMk_left)

theorem adjusted_gram (hg : Measurable g) {t u : K} (hd : Regular d)
    (ht : Regular (p t)) (hu : Regular (p u))
    (he : d * (∫⁻ a, g (t,a) * g (u,a) ∂m) = p t * p u) :
    ∫⁻ a, adjusted g p t a * adjusted g p u a ∂m = d⁻¹ := by
  have hh : Measurable (fun a => g (t,a) * g (u,a)) :=
    (hg.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
  apply (ENNReal.mul_right_inj hd.1.ne' hd.2.ne).mp
  simp only [adjusted,mul_mul_mul_comm (p t)⁻¹ _ (p u)⁻¹,lintegral_const_mul _ hh]
  rw [mul_left_comm d,he,mul_mul_mul_comm,ENNReal.inv_mul_cancel ht.1.ne' ht.2.ne,
    ENNReal.inv_mul_cancel hu.1.ne' hu.2.ne,one_mul,ENNReal.mul_inv_cancel hd.1.ne' hd.2.ne]

theorem adjusted_diagonal (hg : Measurable g) (hp : Measurable p)
    (hgc : ∀ a, Continuous fun t => g (t,a)) (hgr : ∀ t a, Regular (g (t,a)))
    (hpr : ∀ᵐ t ∂volume, Regular (p t))
    (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      ∫⁻ a, adjusted g p t a * adjusted g p u a ∂m = d) :
    ∀ᵐ t ∂volume, ∫⁻ a, adjusted g p t a * adjusted g p t a ∂m ≤ d := by
  filter_upwards [ae_sequence (measurable_id.prodMk hp) volume,he,hpr] with t hs ht hr
  obtain ⟨u,hu,hl⟩ := hs _ ht
  have h₁ : Tendsto u atTop (𝓝 t) := hl.fst_nhds
  have h₂ : Tendsto (fun i => p (u i)) atTop (𝓝 (p t)) := hl.snd_nhds
  let F := fun (i : ℕ) a => adjusted g p t a * adjusted g p (u i) a
  have hF : ∀ i, Measurable (F i) := fun i =>
    (adjusted_meas hg _ _).mul (adjusted_meas hg _ _)
  have hf (a : Ω) : Tendsto (fun i => F i a) atTop
      (𝓝 (adjusted g p t a * adjusted g p t a)) := by
    have h := hr.inv.mul (hgr t a)
    apply ENNReal.Tendsto.mul tendsto_const_nhds (.inl h.1.ne') _ (.inr h.2.ne)
    exact ENNReal.Tendsto.mul h₂.inv (.inl hr.inv.1.ne') (((hgc a).tendsto t).comp h₁)
      (.inr hr.inv.2.ne)
  have hv : Tendsto (fun i => ∫⁻ a, F i a ∂m) atTop (𝓝 d) :=
    tendsto_const_nhds.congr (fun i => (hu i).symm)
  have h := lintegral_liminf_le (μ:=m) (u:=atTop) hF
  simpa only [fun a => (hf a).liminf_eq,hv.liminf_eq] using h

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}

theorem sq_pair {a b : ℝ≥0∞} (ha : Regular a) (hb : Regular b) :
    a*b+a*b ≤ a*a+b*b ∧ (a*b+a*b = a*a+b*b → a = b) := by
  have h₁ := (ha.mul hb).2.ne
  have h₂ := (ha.mul ha).2.ne
  have h₃ := (hb.mul hb).2.ne
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h₁,h₁⟩)
      (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩),
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h₁,h₁⟩)
      (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩),
    ← ENNReal.toReal_eq_toReal_iff' ha.2.ne hb.2.ne,
    ENNReal.toReal_add h₁ h₁, ENNReal.toReal_add h₂ h₃]
  simp only [ENNReal.toReal_mul]
  constructor
  · nlinarith [sq_nonneg (a.toReal-b.toReal)]
  intro h
  nlinarith [sq_nonneg (a.toReal-b.toReal)]

theorem diagonal_eq {f k : Ω → ℝ≥0∞}
    (hf : Measurable f) (hk : Measurable k) (hfr : ∀ a, Regular (f a))
    (hkr : ∀ a, Regular (k a)) (hd : d < ∞)
    (h₁ : ∫⁻ a, f a * f a ∂m ≤ d) (h₂ : ∫⁻ a, k a * k a ∂m ≤ d)
    (h₃ : ∫⁻ a, f a * k a ∂m = d) : f =ᵐ[m] k := by
  let F := fun a => f a * k a + f a * k a
  let G := fun a => f a * f a + k a * k a
  have hFG : F ≤ᵐ[m] G := Eventually.of_forall (fun a => (sq_pair (hfr a) (hkr a)).1)
  have hF : ∫⁻ a, F a ∂m = d+d := by
    unfold F
    rw [lintegral_add_left (show Measurable (fun a => f a * k a) from hf.mul hk),h₃]
  have hG : ∫⁻ a, G a ∂m ≤ ∫⁻ a, F a ∂m := by
    unfold G
    rw [lintegral_add_left (show Measurable (fun a => f a * f a) from hf.mul hf),hF]
    exact add_le_add h₁ h₂
  have hn : ∫⁻ a, F a ∂m ≠ ∞ := by rw [hF]; exact ENNReal.add_ne_top.mpr ⟨hd.ne,hd.ne⟩
  have he := ae_eq_of_ae_le_of_lintegral_le hFG hn
    ((hf.mul hf).add (hk.mul hk)).aemeasurable hG
  exact he.mono (fun a ha => (sq_pair (hfr a) (hkr a)).2 ha)

theorem proportional [SFinite m] (hg : Measurable g) (hp : Measurable p) (hd : Regular d)
    (hgc : ∀ a, Continuous fun t => g (t,a)) (hgr : ∀ t a, Regular (g (t,a)))
    (hpr : ∀ᵐ t ∂volume, Regular (p t))
    (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      d * (∫⁻ a, g (t,a) * g (u,a) ∂m) = p t * p u) :
    ∃ f : Ω → ℝ≥0∞, (∀ a, Regular (f a)) ∧ (∫⁻ a, f a * f a ∂m = d⁻¹) ∧
      ∀ᵐ a ∂m, ∀ᵐ t ∂volume, g (t,a) = p t * f a := by
  have hc : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      ∫⁻ a, adjusted g p t a * adjusted g p u a ∂m = d⁻¹ := by
    filter_upwards [he,hpr] with t ht hr
    filter_upwards [ht,hpr] with u hu hs
    exact adjusted_gram hg hd hr hs hu
  have hdiag := adjusted_diagonal hg hp hgc hgr hpr hc
  obtain ⟨s,⟨hs,hds⟩,hrs⟩ := ((hc.and hdiag).and hpr).exists
  let f := adjusted g p s
  have hfr : ∀ a, Regular (f a) := fun a => hrs.inv.mul (hgr s a)
  have hall : ∀ᵐ t ∂volume, f =ᵐ[m] adjusted g p t := by
    filter_upwards [hs,hpr,hdiag] with t ht hr hdt
    exact diagonal_eq (adjusted_meas hg _ _) (adjusted_meas hg _ _) hfr
      (fun a => hr.inv.mul (hgr t a)) hd.inv.2 hds hdt ht
  refine ⟨f,hfr,?_,?_⟩
  · obtain ⟨t,ht,he⟩ := (hs.and hall).exists
    exact (lintegral_congr_ae (he.mono (fun a ha => congrArg (f a * ·) ha))).trans ht
  have hf : Measurable f := adjusted_meas hg _ _
  apply (Measure.ae_ae_comm (p:=fun t a => g (t,a) = p t * f a)
    (measurableSet_eq_fun hg ((hp.comp measurable_fst).mul (hf.comp measurable_snd)))).mp
  filter_upwards [hall,hpr] with t ht hr
  filter_upwards [ht] with a ha
  change f a = (p t)⁻¹ * g (t,a) at ha
  rw [ha,← mul_assoc, ENNReal.mul_inv_cancel hr.1.ne' hr.2.ne,one_mul]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}
    {H : Ω → Form K} {n : ℕ}

theorem Regular.real {a : ℝ≥0∞} (h : Regular a) : 0 < a.toReal :=
  ENNReal.toReal_pos h.1.ne' h.2.ne

theorem Form.cont (F : Form K) : Continuous F.q := by
  unfold q
  fun_prop

theorem Form.ext_q {F G : Form K} (h : F.q =ᵐ[volume] G.q) : F = G := by
  have he := Measure.eq_of_ae_eq h F.cont G.cont
  have ha : F.a = G.a := by simpa [q] using congrFun he 0
  have hc : F.c = G.c := by rw [← F.curvature 0, ← G.curvature 0, he]
  have hb : F.b = G.b := by
    apply RCLike.ext
    · simpa using (show RCLike.re F.b + F.c * RCLike.re (0:K) =
        RCLike.re G.b + G.c * RCLike.re (0:K) by
        rw [← F.along_re,← G.along_re,he])
    simpa using (show RCLike.im F.b + F.c * RCLike.im (0:K) =
        RCLike.im G.b + G.c * RCLike.im (0:K) by
        rw [← F.along_im,← G.along_im,he])
  cases F
  cases G
  congr

structure Normalized (F : Form K) : Prop where
  det : F.det = 1
  pos : ∀ t, 0 < F.q t

structure Shapes (H : Ω → Form K) : Prop where
  a : Measurable (fun a => (H a).a)
  b : Measurable (fun a => (H a).b)
  c : Measurable (fun a => (H a).c)
  good : ∀ a, Normalized (H a)

def inverseQ (H : Ω → Form K) (n : ℕ) (x : K × Ω) :=
  ENNReal.ofReal (((H x.2).q x.1 ^ n)⁻¹)

theorem Shapes.meas (h : Shapes H) (n : ℕ) : Measurable (inverseQ H n) := by
  have ha : Measurable (fun x : K × Ω => (H x.2).a) := h.a.comp measurable_snd
  have hb : Measurable (fun x : K × Ω => (H x.2).b) := h.b.comp measurable_snd
  have hc : Measurable (fun x : K × Ω => (H x.2).c) := h.c.comp measurable_snd
  unfold inverseQ Form.q
  fun_prop

theorem Shapes.cont (h : Shapes H) (n : ℕ) (a : Ω) :
    Continuous (fun t => inverseQ H n (t,a)) :=
  ENNReal.continuous_ofReal.comp (((H a).cont.pow n).inv₀
    (fun t => (pow_pos ((h.good a).pos t) n).ne'))

theorem Shapes.reg (h : Shapes H) (n : ℕ) (t : K) (a : Ω) :
    Regular (inverseQ H n (t,a)) :=
  ⟨ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos ((h.good a).pos t) n)), ENNReal.ofReal_lt_top⟩

def root (n : ℕ) (a : ℝ≥0∞) := a.toReal ^ (n:ℝ)⁻¹

theorem root_pow (hn : n ≠ 0) (a : ℝ≥0∞) : root n a ^ n = a.toReal :=
  Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn

theorem Regular.root_pos {a : ℝ≥0∞} (h : Regular a) (n : ℕ) : 0 < root n a :=
  Real.rpow_pos_of_pos h.real _

theorem Shapes.root_eq (h : Shapes H) (hn : n ≠ 0) {a : Ω} {r s : ℝ≥0∞}
    (hr : Regular r) (hs : Regular s) {t : K} (he : inverseQ H n (t,a) = r * s) :
    ((H a).scale (root n s)).q t = root n r⁻¹ := by
  rw [Form.q_scale, ← pow_left_inj₀ (mul_pos (hs.root_pos n) ((h.good a).pos t)).le
    (hr.inv.root_pos _).le hn,mul_pow, root_pow hn,root_pow hn,ENNReal.toReal_inv]
  have hq := pow_pos ((h.good a).pos t) n
  have hv : ((H a).q t ^ n)⁻¹ = r.toReal * s.toReal := by
    rw [← ENNReal.toReal_mul,← he]
    exact (ENNReal.toReal_ofReal (inv_pos.mpr hq).le).symm
  apply (mul_left_cancel₀ hr.real.ne')
  rw [← mul_assoc,← hv,inv_mul_cancel₀ hq.ne',mul_inv_cancel₀ hr.real.ne']

theorem proportional_unique {F G : Form K} {a b : ℝ≥0∞} (ha : Regular a) (hb : Regular b)
    (hf : Normalized F) (hg : Normalized G) (hn : n ≠ 0)
    (h : (F.scale (root n a)).q =ᵐ[volume] (G.scale (root n b)).q) : a = b ∧ F = G := by
  have hs := Form.ext_q h
  have hd := congrArg Form.det hs
  rw [Form.det_scale,Form.det_scale,hf.det,hg.det,mul_one,mul_one,
    sq_eq_sq₀ (ha.root_pos _).le (hb.root_pos _).le] at hd
  refine ⟨?_,?_⟩
  · apply (ENNReal.toReal_eq_toReal_iff' ha.2.ne hb.2.ne).mp
    rw [← root_pow hn,← root_pow hn b,hd]
  apply Form.ext_q
  filter_upwards [h] with t ht
  rw [Form.q_scale,Form.q_scale,hd] at ht
  exact mul_left_cancel₀ (hb.root_pos n).ne' ht

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}
    {H : Ω → Form K} {n : ℕ}

def meanForm (m : Measure Ω) (H : Ω → Form K) : Form K :=
  ⟨∫ a, (H a).a ∂m,∫ a, (H a).b ∂m,∫ a, (H a).c ∂m⟩

def fitted (m : Measure Ω) (H : Ω → Form K) (d : ℝ≥0∞) (n : ℕ) : Form K :=
  (meanForm m H).scale (root (2*n) d⁻¹)

theorem fitted_meas {E : Type*} [MeasurableSpace E] (h : Shapes H)
    (κ : ProbabilityTheory.Kernel E Ω) {D : E → ℝ≥0∞} (hD : Measurable D) (n : ℕ) :
    Measurable (fun x : E × K => (fitted (κ x.1) H (D x.1) n).q x.2) := by
  have ha : Measurable (fun x : E × K => (meanForm (κ x.1) H).a) :=
    (h.a.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
  have hb : Measurable (fun x : E × K => (meanForm (κ x.1) H).b) :=
    (h.b.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
  have hc : Measurable (fun x : E × K => (meanForm (κ x.1) H).c) :=
    (h.c.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
  simp only [fitted,Form.q,root,Form.scale]
  fun_prop

theorem meanForm_eq [IsProbabilityMeasure m] {F : Form K}
    (he : ∀ᵐ a ∂m, H a = F) : meanForm m H = F := by
  have eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Form K → E) : ∫ a, f (H a) ∂m = f F := by
    rw [integral_congr_ae (g:=fun _ => f F) (he.mono fun a ha => congrArg f ha)]
    simp
  unfold meanForm
  rw [eq Form.a,eq Form.b,eq Form.c]

theorem gram_form [IsProbabilityMeasure m] (hn : n ≠ 0) (h : Shapes H)
    (hp : Measurable p) (hd : Regular d) (hpr : ∀ᵐ t ∂volume, Regular (p t))
    (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      d * (∫⁻ a, inverseQ H n (t,a) * inverseQ H n (u,a) ∂m) = p t * p u) :
    0 < (fitted m H d n).det ∧ (fitted m H d n).det ^ n = (d⁻¹).toReal ∧
      ∀ᵐ t ∂volume, (fitted m H d n).q t = root n (p t)⁻¹ := by
  obtain ⟨f,hf,h2,hg⟩ := proportional (h.meas n) hp hd (h.cont n) (h.reg n) hpr he
  have hall : ∀ᵐ a ∂m, ((H a).scale (root n (f a))).q =ᵐ[volume]
      fun t => root n (p t)⁻¹ := by
    filter_upwards [hg] with a ha
    filter_upwards [ha,hpr] with t ht hr
    exact h.root_eq hn hr (hf a) ht
  obtain ⟨a,ha⟩ := hall.exists
  have hh : ∀ᵐ b ∂m, f b = f a ∧ H b = H a :=
    hall.mono (fun b hb => proportional_unique (hf b) (hf a) (h.good b) (h.good a)
      hn (hb.trans ha.symm))
  have heq : f a * f a = d⁻¹ := by
    rw [lintegral_congr_ae (g:=fun _ => f a * f a)
      (hh.mono fun b hb => congrArg (fun x => x*x) hb.1)] at h2
    simpa using h2
  have hpn : 2*n ≠ 0 := by omega
  have hscale : root (2*n) d⁻¹ = root n (f a) := by
    apply (pow_left_inj₀ (hd.inv.root_pos _).le ((hf a).root_pos _).le hpn).mp
    rw [root_pow hpn,mul_comm 2,pow_mul,root_pow hn,sq,← ENNReal.toReal_mul,heq]
  rw [fitted,meanForm_eq (hh.mono fun b hb => hb.2),hscale]
  refine ⟨?_,?_,ha⟩
  · rw [Form.det_scale,(h.good a).det,mul_one]
    exact pow_pos ((hf a).root_pos n) _
  rw [Form.det_scale,(h.good a).det,mul_one,← pow_mul,hscale.symm,root_pow hpn]

end Erdos89.Pencil

end

/-!
# Independence of the two random graphs forces rigidity of the point density
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}

open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m]
    {g : K × Ω → ℝ≥0∞} {c : ℝ≥0∞}

variable [NeZero m] {H : Ω → Form K} {n : ℕ}

namespace IndependentLabels

variable (h : IndependentLabels m Z w (pairWeight (inverseQ H n) c))
include h

theorem point_density (hz : Nonflat (m.map Z)) (hH : Shapes H) (hn : n ≠ 0)
    (hc : Regular c) :
    ∃ F : Mat K → Form K, (∀ᵐ t ∂volume, RidgeAt F t) ∧
      (∀ᵐ z ∂volume, 0 < (F z).det) ∧
      ∀ᵐ z ∂volume, density (m.map Z) volume z = c.toReal⁻¹ / (F z).det ^ n := by
  let L := labels m Z w
  let D := fun z => (m.map Z).rnDeriv volume z * c
  let F := fun z => fitted (givenPoint Z m z) H (D z) n
  have hm : Measurable D := (Measure.measurable_rnDeriv ..).mul measurable_const
  have hL : IsFiniteMeasure L := h.finite
  have hall : ∀ᵐ z ∂volume, 0 < (F z).det ∧
      (F z).det ^ n = ((D z)⁻¹).toReal ∧
      ∀ᵐ t ∂volume, (F z).q t = root n (labelPDF L t z)⁻¹ := by
    filter_upwards [rn_regular (h.volume_class hz),label_regular (h.labels_class hz),
      h.conditional_gram hz (hH.meas n)] with z hr hp he
    exact gram_form (p:=fun t => labelPDF L t z) hn hH
      ((labelPDF_meas L).comp measurable_prodMk_right) (hr.mul hc) hp he
  refine ⟨F,?_,hall.mono (fun _ hz => hz.1),?_⟩
  · have he : ∀ᵐ t ∂volume, ∀ᵐ z ∂volume, (F z).q t = root n (labelPDF L t z)⁻¹ := by
      refine (Measure.ae_ae_comm (p:=fun z t =>
        (F z).q t = root n (labelPDF L t z)⁻¹) ?_).mp (hall.mono fun _ h => h.2.2)
      apply measurableSet_eq_fun (fitted_meas hH _ hm n)
      have : Measurable (fun x : Mat K × K => labelPDF L x.2 x.1) :=
        (labelPDF_meas L).comp measurable_swap
      unfold root
      fun_prop
    filter_upwards [he] with t ht
    exact ⟨fun y => root n (L.rnDeriv volume (t,y))⁻¹,ht⟩
  filter_upwards [hall] with z he
  rw [he.2.1,ENNReal.toReal_inv,div_inv_eq_mul]
  unfold density D
  rw [ENNReal.toReal_mul,mul_left_comm,inv_mul_cancel₀ hc.real.ne',mul_one]

theorem excluded (hz : Nonflat (m.map Z)) (hH : Shapes H) (hn : n ≠ 0)
    (hc : Regular c) {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Nontrivial U] [Nontrivial W] (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (hp : ∀ᵐ z ∂volume, density (m.map Z) volume z = l (A z).1 * r (A z).2) : False := by
  obtain ⟨F,hf,hd,he⟩ := h.point_density hz hH hn hc
  exact no_product hn (inv_pos.mpr hc.real) hf hd density_integrable he A hp

end IndependentLabels

end Erdos89.Pencil

end

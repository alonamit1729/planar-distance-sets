module

public import Erdos89.OffsetDensity

@[expose] public section

/-!
# Counting the tests needed to identify a conditional law
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}

open MeasurableSpace

def tests (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :=
  generateSetAlgebra (countableGeneratingSet X)

theorem tests_countable (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    (tests X).Countable := countable_generateSetAlgebra countable_countableGeneratingSet

theorem tests_generate (X : Type*) [m : MeasurableSpace X] [CountablyGenerated X] :
    generateFrom (tests X) = m := by
  rw [tests,generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]

theorem tests_meas [CountablyGenerated X] {A : Set X} (h : A ∈ tests X) : MeasurableSet A := by
  rw [← tests_generate X]
  exact measurableSet_generateFrom h

theorem tests_pi [CountablyGenerated X] : IsPiSystem (tests X) :=
  fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht

theorem tests_univ [CountablyGenerated X] : univ ∈ tests X :=
  isSetAlgebra_generateSetAlgebra.univ_mem

theorem tests_eq [CountablyGenerated X] {m n : Measure X} (hm : m univ ≠ ∞)
    (he : ∀ A ∈ tests X, m A = n A) : m = n :=
  Measure.ext_of_generateFrom_of_iUnion (tests X) (fun _ => univ)
    (tests_generate X).symm tests_pi (Set.iUnion_const _) (fun _ => tests_univ) (fun _ => hm) he

theorem tests_prod_eq [CountablyGenerated X] {m n : Measure (X × X)}
    (hm : m univ ≠ ∞)
    (he : ∀ A ∈ tests X, ∀ B ∈ tests X, m (A ×ˢ B) = n (A ×ˢ B)) : m = n := by
  have hs : IsCountablySpanning (tests X) := ⟨fun _ => univ,fun _ => tests_univ,Set.iUnion_const _⟩
  have hg := generateFrom_prod_eq hs hs
  rw [tests_generate] at hg
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) hg (tests_pi.prod tests_pi)
    (Set.iUnion_const _) _ (fun _ => hm)
  · intro s h
    obtain ⟨A,hA,B,hB,rfl⟩ := h
    exact he A hA B hB
  exact fun _ => ⟨univ,tests_univ,univ,tests_univ,univ_prod_univ⟩

theorem ae_measures_equal [CountablyGenerated Y] {M N : X → Measure Y}
    (hf : ∀ᵐ x ∂μ, M x univ ≠ ∞)
    (h : ∀ A, MeasurableSet A → ∀ᵐ x ∂μ, M x A = N x A) :
    M =ᵐ[μ] N := by
  have ht : ∀ᵐ x ∂μ, ∀ A ∈ tests Y, M x A = N x A :=
    (ae_ball_iff (tests_countable Y)).mpr fun _ ha => h _ (tests_meas ha)
  filter_upwards [hf,ht] with x hx ht
  exact tests_eq hx ht

theorem ae_prod_measures_equal [CountablyGenerated Y] {M N : X → Measure (Y × Y)}
    (hf : ∀ᵐ x ∂μ, M x univ ≠ ∞)
    (h : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      ∀ᵐ x ∂μ, M x (A ×ˢ B) = N x (A ×ˢ B)) :
    M =ᵐ[μ] N := by
  have ht : ∀ᵐ x ∂μ, ∀ A ∈ tests Y, ∀ B ∈ tests Y,
      M x (A ×ˢ B) = N x (A ×ˢ B) := by
    rw [ae_ball_iff (tests_countable Y)]
    intro A hA
    rw [ae_ball_iff (tests_countable Y)]
    exact fun _ hB => h _ (tests_meas hA) _ (tests_meas hB)
  filter_upwards [hf,ht] with x hx ht
  exact tests_prod_eq hx ht

end Erdos89.Pencil

end

/-!
# From independence of two labels to almost-everywhere independence
at a fixed pair of directions
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}

open MeasurableSpace

def Slices (μ : Measure X) (L : Measure (X × Y)) (A : X → Measure Y) : Prop :=
  ∀ s : Set Y, MeasurableSet s → Measurable (fun t => A t s) ∧
    ∀ U : Set X, MeasurableSet U → L (U ×ˢ s) = ∫⁻ t in U, A t s ∂μ

variable {L : Measure (X × Y)} {A : X → Measure Y}
    {B : X × X → Measure (Y × Y)}

theorem Slices.total (h : Slices μ L A) (s : Set Y) (hs : MeasurableSet s) :
    (∫⁻ t, A t s ∂μ) = L (univ ×ˢ s) := by
  simpa using ((h s hs).2 univ MeasurableSet.univ).symm

theorem Slices.finite [IsFiniteMeasure L] (h : Slices μ L A) :
    ∀ᵐ t ∂μ, IsFiniteMeasure (A t) := by
  have h' := ae_lt_top (μ:=μ) (h univ MeasurableSet.univ).1 (by
    rw [h.total _ MeasurableSet.univ]
    exact measure_ne_top _ _)
  exact h'.mono fun _ ht => ⟨ht⟩

def interleave (z : (X × Y) × (X × Y)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))

@[fun_prop] theorem interleave_meas :
    Measurable (interleave (X:=X) (Y:=Y)) := by unfold interleave; fun_prop

theorem Slices.rect [SFinite μ] [IsFiniteMeasure L] (h : Slices μ L A)
    (h' : Slices (μ.prod μ) ((L.prod L).map interleave) B)
    (s t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∀ᵐ x ∂μ.prod μ, A x.1 s * A x.2 t = B x (s ×ˢ t) := by
  have hm := (h s hs).1
  have hn := (h t ht).1
  have hh := (hm.comp measurable_fst).mul (hn.comp measurable_snd)
  apply ae_eq_of_setLIntegral_prod_eq (μ:=μ.prod μ) (f:=fun x => A x.1 s*A x.2 t)
    (g:=fun x => B x (s ×ˢ t)) hh.aemeasurable (h' _ (hs.prod ht)).1.aemeasurable
  · rw [lintegral_prod_mul hm.aemeasurable hn.aemeasurable,h.total s hs,h.total t ht]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  intro U hU V hV
  rw [← (h' _ (hs.prod ht)).2 _ (hU.prod hV),Measure.map_apply interleave_meas
    ((hU.prod hV).prod (hs.prod ht))]
  have he : interleave ⁻¹' ((U ×ˢ V) ×ˢ s ×ˢ t) = (U ×ˢ s) ×ˢ V ×ˢ t := by
    ext z
    simp only [mem_preimage,interleave,mem_prod]
    tauto
  rw [he,Measure.prod_prod,(h s hs).2 _ hU,(h t ht).2 _ hV,← Measure.prod_restrict]
  exact lintegral_prod_mul hm.aemeasurable hn.aemeasurable

theorem Slices.pairs [SFinite μ] [IsFiniteMeasure L] [CountablyGenerated Y]
    (h : Slices μ L A) (h' : Slices (μ.prod μ) ((L.prod L).map interleave) B) :
    ∀ᵐ x ∂μ.prod μ, (A x.1).prod (A x.2) = B x := by
  have hx : ∀ᵐ x ∂μ.prod μ, IsFiniteMeasure (A x.1) ∧ IsFiniteMeasure (A x.2) :=
    (Measure.quasiMeasurePreserving_fst.ae h.finite).and
      (Measure.quasiMeasurePreserving_snd.ae h.finite)
  refine ae_prod_measures_equal (M:=fun x : X × X => (A x.1).prod (A x.2)) (N:=B) ?_ ?_
  · filter_upwards [hx] with x hh
    obtain ⟨h₁,h₂⟩ := hh
    exact measure_ne_top _ _
  intro s hs t ht
  filter_upwards [hx,h.rect h' s t hs ht] with x hx he
  obtain ⟨h₁,h₂⟩ := hx
  exact (Measure.prod_prod ..).trans he

end Erdos89.Pencil

end

/-!
# Slices of a weighted image
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}


def slice (ρ : Measure Z) (g : X × Z → Y) (w : X × Z → ℝ≥0∞) (t : X) :=
  (ρ.withDensity (fun z => w (t,z))).map (fun z => g (t,z))

def labeled (μ : Measure X) (ρ : Measure Z) (g : X × Z → Y) (w : X × Z → ℝ≥0∞) :=
  ((μ.prod ρ).withDensity w).map (fun x => (x.1,g x))

variable {g : X × Z → Y} {w : X × Z → ℝ≥0∞}

theorem slice_eval (hg : Measurable g) (t : X) {s : Set Y} (hs : MeasurableSet s) :
    slice ρ g w t s = ∫⁻ z, (g ⁻¹' s).indicator w (t,z) ∂ρ := by
  have hm : Measurable (fun z => g (t,z)) := hg.comp measurable_prodMk_left
  rw [slice,Measure.map_apply hm hs,withDensity_apply _ (hm hs),← lintegral_indicator (hm hs)]
  rfl

theorem labeled_slices [SFinite μ] [SFinite ρ] (hg : Measurable g) (hw : Measurable w) :
    Slices μ (labeled μ ρ g w) (slice ρ g w) := by
  intro s hs
  have he : (fun t => slice ρ g w t s) =
      fun t => ∫⁻ z, (g ⁻¹' s).indicator w (t,z) ∂ρ := funext fun _ => slice_eval hg _ hs
  have hm := hw.indicator (hg hs)
  refine ⟨he.symm ▸ hm.lintegral_prod_right',?_⟩
  intro U hU
  have h : Measurable (fun x => (x.1,g x)) := measurable_fst.prodMk hg
  rw [labeled,Measure.map_apply h (hU.prod hs),withDensity_apply _ (h (hU.prod hs))]
  have he' : (fun x => (x.1,g x)) ⁻¹' (U ×ˢ s) = (g ⁻¹' s) ∩ (U ×ˢ univ) := by
    ext x
    simp [and_comm]
  rw [he',← Measure.restrict_restrict (hg hs),← lintegral_indicator (hg hs),
    setLIntegral_prod _ hm.aemeasurable]
  simp only [Measure.restrict_univ,slice_eval hg _ hs]

theorem Represents.weight {w : X → ℝ≥0∞}
    (hw : Measurable w) (hp : ∀ᵐ x ∂μ, w x ≠ 0) :
    Represents μ id (μ.withDensity w) := by
  intro p _
  exact ⟨fun h => (withDensity_absolutelyContinuous μ w).ae_le h,
    fun h => (withDensity_absolutelyContinuous' hw.aemeasurable hp).ae_le h⟩

theorem slice_rep (t : X) (hg : Measurable g) (hw : Measurable w)
    (hp : ∀ᵐ z ∂ρ, w (t,z) ≠ 0) :
    Represents ρ (fun z => g (t,z)) (slice ρ g w t) := by
  have hm : Measurable (fun z => g (t,z)) := hg.comp measurable_prodMk_left
  have h : Measurable (fun z => w (t,z)) := hw.comp measurable_prodMk_left
  exact (Represents.weight h hp).comp (Represents.map hm) hm

theorem Represents.transfer {f : X → Y} {m : Measure Y} (h : Represents μ f ν)
    (h' : Represents μ f m) : Represents ν id m :=
  fun p hp => (h p hp).symm.trans (h' p hp)

theorem Represents.to_map {f : X → Y} (h : Represents μ f ν)
    (hf : Measurable f) : Represents ν id (μ.map f) :=
  h.transfer (Represents.map hf)

theorem Represents.trans {f : X → Y} {m : Measure Y} (h : Represents μ f ν)
    (h' : Represents ν id m) : Represents μ f m :=
  fun p hp => (h p hp).trans (h' p hp)

end Erdos89.Pencil

end

/-!
# Graph labels in the limiting independence statement

A sample point can carry auxiliary randomness. The variable Z records
the matrix and the weights may depend on the entire sample.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}


def singleMap (Z : Ω → Mat K) (x : K × Ω) := normal x.1 (Z x.2)
def doubleMap (Z : Ω → Mat K) (x : Row K × Ω) :=
  offsets x.1.1 x.1.2 (Z x.2)

@[fun_prop] theorem single_meas (hz : Measurable Z) : Measurable (singleMap Z) := by
  unfold singleMap
  simp only [normal_apply]
  fun_prop

@[fun_prop] theorem double_meas (hz : Measurable Z) : Measurable (doubleMap Z) := by
  unfold doubleMap offsets
  simp only [normal_apply]
  fun_prop

def labels (m : Measure Ω) (Z : Ω → Mat K) (w : K × Ω → ℝ≥0∞) :=
  labeled volume m (singleMap Z) w

def singleSlice (m : Measure Ω) (Z : Ω → Mat K) (w : K × Ω → ℝ≥0∞) :=
  slice m (singleMap Z) w

def doubleSlice (m : Measure Ω) (Z : Ω → Mat K) (j : Row K × Ω → ℝ≥0∞) :=
  slice m (doubleMap Z) j

structure IndependentLabels (m : Measure Ω) (Z : Ω → Mat K) (w : K × Ω → ℝ≥0∞)
    (j : Row K × Ω → ℝ≥0∞) : Prop where
  point : Measurable Z
  one : Measurable w
  two : Measurable j
  nonzero : ∀ᵐ x ∂(volume : Measure K).prod m, w x ≠ 0
  nonzero₂ : ∀ᵐ x ∂(volume : Measure (Row K)).prod m, j x ≠ 0
  finite : IsFiniteMeasure (labels m Z w)
  product : labeled volume m (doubleMap Z) j =
    ((labels m Z w).prod (labels m Z w)).map interleave

namespace IndependentLabels

variable [IsFiniteMeasure m] (h : IndependentLabels m Z w j)
include h

theorem slices : Slices volume (labels m Z w) (singleSlice m Z w) :=
  labeled_slices (single_meas h.point) h.one

theorem cut :
    ∀ᵐ t ∂(volume : Measure (Row K)),
      (singleSlice m Z w t.1).prod (singleSlice m Z w t.2) = doubleSlice m Z j t := by
  have := h.finite
  apply h.slices.pairs
  rw [← h.product]
  exact labeled_slices (double_meas h.point) h.two

theorem marginal_class : ∀ᵐ t ∂volume, IsFiniteMeasure (singleSlice m Z w t) ∧
    Represents (singleSlice m Z w t) id (marginal (m.map Z) t) := by
  have := h.finite
  filter_upwards [h.slices.finite,Measure.ae_ae_of_ae_prod h.nonzero] with t ht he
  refine ⟨ht,?_⟩
  rw [marginal,Measure.map_map (normal_cont t).measurable h.point]
  exact (slice_rep t (single_meas h.point) h.one he).to_map
    ((normal_cont _).measurable.comp h.point)

theorem decoupled : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled (m.map Z) u v := by
  apply Measure.ae_ae_of_ae_prod (p:=fun x : Row K => Decoupled (m.map Z) x.1 x.2)
  filter_upwards [h.cut,Measure.ae_ae_of_ae_prod h.nonzero₂,
    Measure.quasiMeasurePreserving_fst.ae h.marginal_class,
    Measure.quasiMeasurePreserving_snd.ae h.marginal_class] with t ht hj hu hv
  obtain ⟨h₁,hu⟩ := hu
  obtain ⟨h₂,hv⟩ := hv
  have hs : Represents m (offsets t.1 t.2 ∘ Z) (doubleSlice m Z j t) :=
    slice_rep t (double_meas h.point) h.two hj
  rw [← ht] at hs
  have he := hs.trans (hu.prod hv measurable_id measurable_id)
  exact (Represents.map h.point).cancel he (offsets_cont _ _).measurable

theorem volume_class [NeZero m] (hz : Nonflat (m.map Z)) : Represents (m.map Z) id volume := by
  have : NeZero (m.map Z) := ⟨(Measure.map_ne_zero_iff h.point.aemeasurable).mpr (NeZero.ne _)⟩
  exact point_class hz h.decoupled

end IndependentLabels

end Erdos89.Pencil

end

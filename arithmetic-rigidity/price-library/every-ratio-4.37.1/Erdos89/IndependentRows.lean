module

public import Erdos89.LabelRigidity

@[expose] public section

/-!
# Independence forces complementarity even for a limit of varying projections
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} [IsFiniteMeasure μ]
    {A B : Mat K →ₗ[ℝ] Row K}

def Split (μ : Measure (Mat K)) (A B : Mat K →ₗ[ℝ] Row K) :=
  μ.map (A.prod B) = (μ.map A).prod (μ.map B)

theorem Split.surj (h : Split μ A B) (hμ : volume ≪ μ)
    (hA : Function.Surjective A) (hB : Function.Surjective B) :
    Function.Surjective (A.prod B) := by
  have ha := A.continuous_of_finiteDimensional
  have hb := B.continuous_of_finiteDimensional
  let S := (LinearMap.range (A.prod B) : Set (Mat K))
  have hS : IsClosed S := (LinearMap.range (A.prod B)).closed_of_finiteDimensional
  have hs : ∀ᵐ z ∂μ.map (A.prod B), z ∈ S := by
    apply (ae_map_iff (A.prod B).continuous_of_finiteDimensional.measurable.aemeasurable
      hS.measurableSet).mpr
    exact Eventually.of_forall fun z => ⟨z,rfl⟩
  unfold Split at h
  rw [h,Measure.map_prod_map _ _ ha.measurable hb.measurable] at hs
  have H : ∀ᵐ z ∂(volume : Measure (Mat K × Mat K)), Prod.map A B z ∈ S :=
    (hμ.prod hμ).ae_le (ae_of_ae_map (ha.prodMap hb).measurable.aemeasurable hs)
  have hc := (hS.preimage (ha.prodMap hb)).closure_eq
  rintro ⟨u,v⟩
  obtain ⟨x,rfl⟩ := hA u
  obtain ⟨y,rfl⟩ := hB v
  have hxy : (x,y) ∈ (Prod.map A B) ⁻¹' S := by
    rw [← hc]
    exact Measure.dense_of_ae H (x,y)
  exact hxy

def jacLinear (E : Mat K ≃ₗ[ℝ] Mat K) := ENNReal.ofReal |LinearMap.det E.symm.toLinearMap|

theorem linear_volume (E : Mat K ≃ₗ[ℝ] Mat K) :
    MeasurePreserving E volume (jacLinear E • volume) := by
  have hm := E.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply (show Measurable E from hm) hs]
  exact Measure.addHaar_preimage_linearEquiv _ E s

omit [IsFiniteMeasure μ] in
theorem Split.factors_ac (hμ : μ ≪ volume) (E : Mat K ≃ₗ[ℝ] Mat K)
    (he : E.toLinearMap = A.prod B) : μ.map A ≪ volume ∧ μ.map B ≪ volume := by
  have hm : μ.map E ≪ volume :=
    ((hμ.map (linear_volume E).measurable).trans (by
      rw [(linear_volume E).map_eq]
      exact Measure.smul_absolutelyContinuous))
  have hf := (hm.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  have hs := (hm.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  rw [Measure.map_map measurable_fst (linear_volume E).measurable] at hf
  rw [Measure.map_map measurable_snd (linear_volume E).measurable] at hs
  rw [show (E : Mat K → Mat K) = ⇑(A.prod B) from congrArg DFunLike.coe he] at hf hs
  exact ⟨hf,hs⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} [IsFiniteMeasure μ]
    {A B : Mat K →ₗ[ℝ] Row K}

theorem density_eq {E : Type*} [MeasurableSpace E] {m n : Measure E}
    [SigmaFinite m] [SigmaFinite n] (h : m ≪ n) :
    n.withDensity (m.rnDeriv n) = m := Measure.withDensity_rnDeriv_eq _ _ h

theorem linear_density (E : Mat K ≃ₗ[ℝ] Mat K) (hμ : μ ≪ volume)
    {f : Mat K → ℝ≥0∞} (hf : Measurable f) (hp : μ.map E = volume.withDensity f) :
    ∀ᵐ z ∂volume, μ.rnDeriv volume z = jacLinear E.symm * f (E z) := by
  have he := (linear_volume E).measurable
  have ht := pull_density (linear_volume E.symm) (hf.comp he)
  rw [show (f ∘ E) ∘ E.symm = f by ext1 z; simp,
    ← hp,Measure.map_map (linear_volume E.symm).measurable he,
    show (E.symm ∘ E) = id by ext1 z; simp,Measure.map_id,withDensity_smul_measure,
    ← withDensity_smul _ (hf.comp he)] at ht
  have hd := density_eq hμ
  exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv ..).aemeasurable
    (measurable_const.mul (hf.comp he)).aemeasurable).mp (hd.trans ht)

theorem Split.factor (h : Split μ A B) (hμ : Represents μ id volume)
    (hA : Function.Surjective A) (hB : Function.Surjective B) :
    ∃ (E : Mat K ≃+ Mat K) (l r : Row K → ℝ),
      ∀ᵐ z ∂volume, density μ volume z = l (E z).1 * r (E z).2 := by
  have hs := h.surj hμ.reverse.ac hA hB
  let E := LinearEquiv.ofBijective (A.prod B) ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  obtain ⟨ha,hb⟩ := Split.factors_ac (A:=A) (B:=B) hμ.ac E rfl
  have hp : μ.map E = volume.withDensity (fun z : Mat K =>
      (μ.map A).rnDeriv volume z.1 * (μ.map B).rnDeriv volume z.2) := by
    have e := prod_withDensity (μ:=volume) (ν:=volume)
      (Measure.measurable_rnDeriv (μ.map A) volume) (Measure.measurable_rnDeriv (μ.map B) volume)
    rw [density_eq ha,density_eq hb] at e
    exact Eq.trans h e
  refine ⟨E.toAddEquiv,fun u => (jacLinear E.symm).toReal * density (μ.map A) volume u,
    density (μ.map B) volume,?_⟩
  filter_upwards [linear_density E hμ.ac
    (show Measurable (fun z : Mat K =>
      (μ.map A).rnDeriv volume z.1 * (μ.map B).rnDeriv volume z.2) from
      ((Measure.measurable_rnDeriv ..).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv ..).comp measurable_snd)) hp] with z he
  unfold density
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {m : Measure Ω} [IsFiniteMeasure m] [NeZero m] {Z : Ω → Mat K}
    {w : K × Ω → ℝ≥0∞} {H : Ω → Form K} {n : ℕ} {c : ℝ≥0∞}

/-- The conclusion of the rigidity lemma needed for the entropy gap.
The two endpoint maps may be arbitrary real linear surjections, even for complex K. -/
theorem IndependentLabels.no_split
    (h : IndependentLabels m Z w (pairWeight (inverseQ H n) c))
    (hz : Nonflat (m.map Z)) (hH : Shapes H) (hn : n ≠ 0) (hc : Regular c)
    (hA : Function.Surjective A) (hB : Function.Surjective B) (hi : Split (m.map Z) A B) :
    False := by
  obtain ⟨E,l,r,he⟩ := hi.factor (h.volume_class hz) hA hB
  exact h.excluded hz hH hn hc E he

end Erdos89.Pencil

end

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Closed relations with at most one observable per fiber
The observable can forget some coordinates of a compact witness.
Only the observable needs to be independent of the base.
-/

public section

open Set

namespace MeasureTheory

/-- A product law with diffuse second marginal avoids a closed relation with
compact witnesses whose observable is unique on each designated fiber.
No measurability of the unobserved part of the witness is needed. -/
theorem ae_notMem_of_map_prod_subsingleton
    {Ω T W Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [MeasurableSpace T]
    [TopologicalSpace W] [CompactSpace W]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z]
    [OpensMeasurableSpace (T × Z)]
    {P : Measure Ω} {μ : Measure T} {ν : Measure Z} [NullSingletonClass ν]
    {t : Ω → T} {w : Ω → W} {f : W → Z} (hf : Continuous f)
    (hm : Measurable fun x => (t x, f (w x)))
    (hlaw : P.map (fun x => (t x, f (w x))) = μ.prod ν)
    {G : Set T} (hg : MeasurableSet G)
    {C : Set (T × W)} (hc : IsClosed C)
    (hu : ∀ a ∈ G, ∀ b b', (a,b) ∈ C → (a,b') ∈ C → f b = f b') :
    ∀ᵐ x ∂P, t x ∈ G → (t x, w x) ∉ C := by
  let D : Set ((T × Z) × W) := {p | (p.1.1, p.2) ∈ C ∧ f p.2 = p.1.2}
  have hd : IsClosed D :=
    (hc.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (isClosed_eq (hf.comp continuous_snd) continuous_fst.snd)
  let B := (Prod.fst ⁻¹' G : Set (T × Z)) ∩ (Prod.fst '' D)
  have hb : MeasurableSet B := (hg.preimage measurable_fst).inter
    (isClosedMap_fst_of_compactSpace _ hd).measurableSet
  have hzero : (μ.prod ν) B = 0 := by
    refine Measure.measure_prod_null_of_ae_null hb (ae_of_all μ fun a => ?_)
    change ν (Prod.mk a ⁻¹' B) = 0
    apply Set.Subsingleton.measure_zero
    rintro u ⟨ha,⟨⟨p,b⟩,hp,hpu⟩⟩ v ⟨_,⟨⟨q,b'⟩,hq,hqv⟩⟩
    change p = (a,u) at hpu
    change q = (a,v) at hqv
    subst p q
    exact hp.2.symm.trans ((hu a ha b b' hp.1 hq.1).trans hq.2)
  rw [← hlaw, Measure.map_apply hm hb] at hzero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
  exact fun hg' hc' => hx ⟨hg', ⟨((t x, f (w x)), w x), ⟨hc', rfl⟩, rfl⟩⟩

end MeasureTheory

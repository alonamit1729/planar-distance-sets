module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurable selection with a compact set of choices

A closed relation parameterized by a measurable map admits a measurable
selection if its target is compact and has finitely many continuous real
coordinates separating points. Minimize one coordinate at a time, retaining
all earlier minima as additional parameters in the closed relation.
-/

public section

open Set MeasureTheory

namespace MeasureTheory

variable {α P X ι : Type*} [MeasurableSpace α]
  [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
  [TopologicalSpace X] [CompactSpace X] {p : α → P} {S : Set (P × X)}

private theorem exists_measurable_min_coordinate (hs : IsClosed S)
    (hp : Measurable p) (h : ∀ a, ∃ x, (p a, x) ∈ S)
    {f : X → ℝ} (hf : Continuous f) :
    ∃ g : α → X, (∀ a, (p a, g a) ∈ S) ∧ Measurable (fun a => f (g a)) := by
  have he (a : α) : ∃ x ∈ {x | (p a, x) ∈ S}, IsMinOn f {x | (p a, x) ∈ S} x := by
    have hc : IsClosed {x | (p a, x) ∈ S} :=
      hs.preimage (continuous_const.prodMk continuous_id)
    exact hc.isCompact.exists_isMinOn (h a) hf.continuousOn
  choose g hg hmin using he
  refine ⟨g, hg, measurable_of_Iic fun r => ?_⟩
  let T : Set (P × X) := S ∩ {z | f z.2 ≤ r}
  have ht : IsClosed T := hs.inter (isClosed_le (hf.comp continuous_snd) continuous_const)
  have heq : (fun a => f (g a)) ⁻¹' Iic r = p ⁻¹' (Prod.fst '' T) := by
    ext a
    constructor
    · exact fun ha => ⟨(p a,g a), ⟨hg a,ha⟩, rfl⟩
    · rintro ⟨⟨q,x⟩, ⟨hx,hxr⟩, hq⟩
      change q = p a at hq
      subst q
      exact le_trans (hmin a (show x ∈ {x | (p a, x) ∈ S} from hx)) hxr
  rw [heq]
  exact hp (isClosedMap_fst_of_compactSpace T ht).measurableSet

variable [Finite ι]

private theorem exists_measurable_coordinates (hs : IsClosed S)
    (hp : Measurable p) (h : ∀ a, ∃ x, (p a, x) ∈ S)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) (s : Finset ι) :
    ∃ g : α → X, (∀ a, (p a, g a) ∈ S) ∧ ∀ i ∈ s, Measurable (fun a => f i (g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    choose g hg using h
    exact ⟨g, hg, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,hm⟩ := ih
    let q : α → P × (↥s → ℝ) := fun a => (p a, fun j => f j (g a))
    have hq : Measurable q := hp.prodMk (measurable_pi_iff.mpr fun j => hm _ j.property)
    let T : Set ((P × (↥s → ℝ)) × X) :=
      {z | (z.1.1,z.2) ∈ S} ∩ ⋂ j : ↥s, {z | f j z.2 = z.1.2 j}
    have ht : IsClosed T := by
      refine (hs.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter ?_
      exact isClosed_iInter fun j => isClosed_eq ((hf j).comp continuous_snd)
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
    have he (a) : ∃ x, (q a,x) ∈ T :=
      ⟨g a,hg a,mem_iInter.mpr fun _ => rfl⟩
    obtain ⟨g',hg',hm'⟩ := exists_measurable_min_coordinate ht hq he (hf i)
    refine ⟨g', fun a => (hg' a).1, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hm'
    · have heq : (fun a => f j (g' a)) = fun a => f j (g a) :=
        funext fun a => mem_iInter.mp (hg' a).2 ⟨j,hj⟩
      rw [heq]
      exact hm j hj

/-- Select measurably from the nonempty fibres of a closed relation on a
compact target with a finite separating family of real coordinates.
Only parameters in the range of the given measurable map need a witness. -/
theorem exists_measurable_selection_of_isClosed
    [MeasurableSpace X] [BorelSpace X]
    (hs : IsClosed S) (hp : Measurable p) (h : ∀ a, ∃ x, (p a, x) ∈ S)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hinj : Function.Injective fun x i => f i x) :
    ∃ g : α → X, Measurable g ∧ ∀ a, (p a,g a) ∈ S := by
  let := Fintype.ofFinite ι
  obtain ⟨g, hg, hm⟩ := exists_measurable_coordinates hs hp h f hf Finset.univ
  let F : X → ι → ℝ := fun x i => f i x
  have hc : Continuous F := continuous_pi hf
  have hm' : Measurable (F ∘ g) := measurable_pi_iff.mpr fun i => hm i (Finset.mem_univ _)
  refine ⟨g, measurable_of_isClosed fun C hC => ?_, hg⟩
  have heq : g ⁻¹' C = (F ∘ g) ⁻¹' (F '' C) := by
    rw [Set.preimage_comp, Set.preimage_image_eq _ hinj]
  rw [heq]
  exact hm' (hC.isCompact.image hc).isClosed.measurableSet

end MeasureTheory

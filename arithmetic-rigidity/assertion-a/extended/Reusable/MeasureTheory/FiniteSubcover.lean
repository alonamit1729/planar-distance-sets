module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Measurable choice from an open cover on a compact set

A finite subcover can be numbered so that the first index covering each
point is a measurable function. The original indexing type need not be
countable and carries no measurable structure.
-/

public section

open Set

/-- Choose measurably among finitely many members of an arbitrary open cover
of a compact set. The index is defined on the compact set itself, so the same
numbering and selector can be used with every measurable parameterization. -/
theorem IsCompact.exists_measurable_finite_subcover {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsCompact s)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : s ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (a : Fin n → ι) (g : s → Fin n), Measurable g ∧ ∀ x : s, x.val ∈ U (a (g x)) := by
  classical
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U ho hc
  let n := Fintype.card ↥t
  let e : ↥t ≃ Fin n := Fintype.equivFin ↥t
  let a (k : Fin n) := (e.symm k).val
  let P (x : s) (k : ℕ) := ∃ h : k < n, x.val ∈ U (a ⟨k, h⟩)
  have hP (x : s) : ∃ k, P x k := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht x.property)
    let k := e ⟨i, hi⟩
    refine ⟨k.val, k.isLt, ?_⟩
    simpa only [Fin.eta, k, a, Equiv.symm_apply_apply] using hx
  have hm (k : ℕ) : MeasurableSet {x | P x k} := by
    by_cases h : k < n
    · have eq : {x | P x k} = (Subtype.val : s → X) ⁻¹' U (a ⟨k, h⟩) := by
        ext x
        exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h, hx⟩⟩
      rw [eq]
      exact measurable_subtype_coe (ho _).measurableSet
    · simp [P, h]
  let g (x : s) : Fin n := ⟨Nat.find (hP x), (Nat.find_spec (hP x)).choose⟩
  refine ⟨n, a, g, measurable_to_countable' fun k => ?_, fun x => (Nat.find_spec (hP x)).choose_spec⟩
  have eq : g ⁻¹' {k} = (fun x => Nat.find (hP x)) ⁻¹' {k.val} := by
    ext x
    exact Fin.val_inj.symm
  rw [eq]
  exact (measurable_find hP hm) (measurableSet_singleton _)


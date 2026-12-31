module

public import Application.SliceEnvelope
import Reusable.Analysis.BoundedSupportFunction
import Reusable.MeasureTheory.FiniteSubcover

/-!
# Finite measurable choices for the slice envelope

Use a compact box containing the finite posterior simplex. Every admissible score gives
an open region on which it is within the requested tolerance. A finite
selection works for all measurable posterior laws simultaneously, even in
the presence of repeated directions or vanishing posterior coordinates.
-/

public section

open MeasureTheory Real Set

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [Fintype ι]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- A fixed finite family of admissible tests and transformations suffices to
approximate the envelope at every posterior. For any measurable posterior
process the choice of index can be made measurably. The matrix bound and
the determinant constraint hold exactly. -/
theorem exists_measurable_sliceSelection {D ε : ℝ} {u : ι → V} {W : Finset (Y → ℝ)}
    (hD : 1 ≤ D) (hu : ∀ i, ‖u i‖ = 1) (hne : W.Nonempty)
    (hw : ∀ w ∈ W, IsSliceTest w) (hε : 0 < ε) :
    ∃ (n : ℕ) (w : Fin n → Y → ℝ) (B : Fin n → Mat),
      (∀ k, w k ∈ W ∧ (B k).det = 1 ∧
        ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Ω → ι → ℝ),
        Measurable p → (∀ z i, 0 ≤ p z i) → (∀ z, ∑ i, p z i = 1) →
        ∃ g : Ω → Fin n, Measurable g ∧ ∀ z,
          let score := ∑ i, p z i * log (sliceC (u i) (w (g z) ∘ leftColumns (B (g z))))
          sliceEnvelope D u W (p z) - ε < score ∧ score ≤ sliceEnvelope D u W (p z) := by
  let S := sliceLogVectors D u W
  have hs : S.Nonempty := sliceLogVectors_nonempty hD hne
  obtain ⟨L, hb⟩ := sliceLogVectors_bounded (D := D) hu hne hw
  have he : Continuous (sliceEnvelope D u W) := Set.continuous_csSup_sum_mul hs hb
  let U (x : S) := {p : ι → ℝ | sliceEnvelope D u W p - ε < ∑ i, p i * x.val i}
  have ho (x : S) : IsOpen (U x) :=
    isOpen_lt (he.sub continuous_const)
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  let P := Icc (0 : ι → ℝ) (fun _ => 1)
  have hc : P ⊆ ⋃ x, U x := by
    intro p _
    have h := sub_lt_self (sliceEnvelope D u W p) hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (hs.image (fun x => ∑ i, p i * x i)) h
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hlt⟩
  obtain ⟨n, a, g, hm, hg⟩ := isCompact_Icc.exists_measurable_finite_subcover U ho hc
  have ha (k : Fin n) : ∃ w ∈ W, ∃ B : Mat, B.det = 1 ∧
      ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) ∧
      (a k).val = fun i => log (sliceC (u i) (w ∘ leftColumns B)) := (a k).property
  choose w hw' ht using ha
  choose B hB using ht
  refine ⟨n, w, B, fun k => ⟨hw' k, (hB k).1, (hB k).2.1⟩, ?_⟩
  intro Ω _ p hp hn h1
  have hP (z : Ω) : p z ∈ P := by
    refine ⟨hn z, fun i => ?_⟩
    exact (Finset.single_le_sum (f := p z) (fun k _ => hn z k) (Finset.mem_univ i)).trans_eq (h1 z)
  let q (z : Ω) : P := ⟨p z, hP z⟩
  have hq : Measurable q := hp.subtype_mk
  refine ⟨g ∘ q, hm.comp hq, ?_⟩
  intro z
  have h : sliceEnvelope D u W (p z) - ε < ∑ i, p z i * (a (g (q z))).val i := hg (q z)
  have h' := Set.le_csSup_sum_mul hs hb (p z) (a (g (q z))).property
  rw [(hB (g (q z))).2.2] at h h'
  exact ⟨h, h'⟩

end PriceEntropy


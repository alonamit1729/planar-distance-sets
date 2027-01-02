module

public import Mathlib

@[expose] public section

/-!
# Planar distinct distances

The segment set is ordered and excludes the diagonal. The distance set is its
image under the metric. All geometric and asymptotic statements use the actual
cardinality of the input finset.
-/

noncomputable section

open Filter Finset Asymptotics
open scoped Classical

namespace Erdos89

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Distances of nondegenerate ordered segments. -/
def distanceSet (P : Finset X) : Finset ℝ :=
  P.offDiag.image fun p => dist p.1 p.2

/-- The quantity D(P). -/
def distinctDistances (P : Finset X) : ℕ :=
  (distanceSet P).card

/-- The extremal function D(n), with the ambient space explicit. -/
def minimalDistinctDistances (X : Type*) [MetricSpace X] (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset X, P.card = n ∧ distinctDistances P = m}

/-- The asymptotic lower bound in Erdős problem 89. -/
def ErdosBound : Prop :=
  (fun n : ℕ => (n : ℝ) / (Real.log n).sqrt) =O[atTop]
    (fun n => (minimalDistinctDistances Plane n : ℝ))

/-- The matching upper bound by the square grid. -/
def GridBound : Prop :=
  (fun n => (minimalDistinctDistances Plane n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) / (Real.log n).sqrt)

/-- Direct uniform statement in the manuscript. -/
def PlanarBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset Plane, 2 ≤ P.card →
    c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ)

theorem mem_distanceSet {P : Finset X} {r : ℝ} :
    r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hp, e⟩ := mem_image.mp hr
    obtain ⟨hx,hy,h⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,h,e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩

theorem distanceSet_pos {P : Finset X} {r : ℝ} (h : r ∈ distanceSet P) : 0 < r := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_distanceSet.mp h
  exact dist_pos.mpr hne

theorem distanceSet_mono {P Q : Finset X} (h : Q ⊆ P) :
    distanceSet Q ⊆ distanceSet P := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hd
  exact mem_distanceSet.mpr ⟨x,h hx,y,h hy,hne,rfl⟩

theorem distinctDistances_mono {P Q : Finset X} (h : Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P :=
  card_le_card (distanceSet_mono h)

theorem distinctDistances_pos {P : Finset X} (h : 2 ≤ P.card) :
    0 < distinctDistances P := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  exact card_pos.mpr ⟨dist x y, mem_distanceSet.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩

theorem minimal_le (P : Finset X) :
    minimalDistinctDistances X P.card ≤ distinctDistances P :=
  Nat.sInf_le (s := {m : ℕ | ∃ Q : Finset X, Q.card = P.card ∧ distinctDistances Q = m})
    ⟨P,rfl,rfl⟩

theorem exists_minimal (X : Type*) [MetricSpace X] [Infinite X] (n : ℕ) :
    ∃ P : Finset X, P.card = n ∧ distinctDistances P = minimalDistinctDistances X n := by
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq X n
  exact Nat.sInf_mem (s := {m : ℕ | ∃ Q : Finset X, Q.card = n ∧ distinctDistances Q = m})
    ⟨_,P,hP,rfl⟩

theorem distanceSet_image_isometry [DecidableEq Y] {f : X → Y} (hf : Isometry f) (P : Finset X) :
    distanceSet (P.image f) = distanceSet P := by
  ext d
  simp only [mem_distanceSet]
  constructor
  · rintro ⟨a,ha,b,hb,h,e⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact ⟨x,hx,y,hy,fun hxy => h (congrArg _ hxy), (hf.dist_eq x y).symm.trans e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f hy, hf.injective.ne h,hf.dist_eq x y⟩

theorem distinctDistances_isometry [DecidableEq Y] {f : X → Y} (hf : Isometry f) (P : Finset X) :
    distinctDistances (P.image f) = distinctDistances P := by
  rw [distinctDistances, distanceSet_image_isometry hf]
  rfl

/-- Convenient coordinates for direct motions and conjugation. -/
abbrev toComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- Direct uniform statement in complex coordinates. -/
def ComplexBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
    c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ)

theorem planar_iff_complex : PlanarBound ↔ ComplexBound := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun P hp => ?_⟩
    have e := card_image_of_injective P toComplex.symm.injective
    have q := h (P.image toComplex.symm) (e.symm ▸ hp)
    rw [e] at q
    exact q.trans_eq (congrArg Nat.cast (distinctDistances_isometry toComplex.symm.isometry P))
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun P hp => ?_⟩
    have e := card_image_of_injective P toComplex.injective
    have q := h (P.image toComplex) (e.symm ▸ hp)
    rw [e] at q
    exact q.trans_eq (congrArg Nat.cast (distinctDistances_isometry toComplex.isometry P))

end Erdos89

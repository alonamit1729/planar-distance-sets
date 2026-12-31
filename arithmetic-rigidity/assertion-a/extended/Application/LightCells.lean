module

public import Application.WallVisits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retaining light cells of a point partition

Count actual components before merging any families of lines, since
separate components with the same lines could all contain points.
The total visits bound and the point cap allow discarding components
whose line count exceeds the desired scale.
-/

public section

open Finset
namespace PriceEntropy
open Wall

private theorem heavy_count {ι : Type*} (H : Finset ι) (m : ι → ℕ)
    {d M K : ℕ} (hd : 1 ≤ d)
    (hlarge : ∀ V ∈ H, 4*K*M < d^2 * m V)
    (hbound : ∀ V ∈ H, m V ≤ M)
    (ht : ∑ V ∈ H, m V ≤ (d+1)*M) :
    2 * H.card * K ≤ d^3 := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨V,hV⟩
  · simp
  have hM : 0 < M := by
    have hv := hlarge V hV
    have hv' := hbound V hV
    by_contra! h
    have : m V = 0 := Nat.eq_zero_of_le_zero (hv'.trans h)
    rw [this, mul_zero] at hv
    exact Nat.not_lt_zero _ hv
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  apply Nat.le_of_mul_le_mul_right _ hM
  calc
    _ = ∑ _ ∈ H, (4*K*M) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ V ∈ H, d^2 * m V := sum_le_sum fun W hW => (hlarge W hW).le
    _ = d^2 * ∑ V ∈ H, m V := (mul_sum _ _ _).symm
    _ ≤ d^2 * ((d+1)*M) := Nat.mul_le_mul_left _ ht
    _ ≤ d^2 * ((d+d)*M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hd _))
    _ = _ := by ring


/-- From a polynomial partition controlling points alone, select cells
having the required line cap. Outside a set of at most half of all sample
points, each off-wall point keeps all its incidences in a selected cell.
The restriction of the polynomial to a line may be identically zero. -/
theorem light_cells (L : Finset (ℂ × ℂ)) (P : Finset (ℂ × ℝ)) (d : ℕ) (hd : 1 ≤ d)
    (F : MvPolynomial (Fin 3) ℝ) (hf : F.totalDegree ≤ d)
    (cap : ∀ A : Finset (ℂ × ℝ), A ⊆ P →
      (∀ p ∈ A, MvPolynomial.eval (coord p) F ≠ 0) →
      (∀ p ∈ A, ∀ q ∈ A, q ∈ connectedComponentIn
        {x : ℂ × ℝ | MvPolynomial.eval (coord x) F ≠ 0} p) →
      d^3*A.card ≤ 36^3*P.card) :
    ∃ (U : Finset (Finset (ℂ × ℂ))) (R : Finset (ℂ × ℝ)),
      (∀ A ∈ U, (A.card:ℝ) ≤ (4*36^3:ℝ) * (L.card:ℝ) / (d:ℝ)^2) ∧
      (∑ A ∈ U, A.card) ≤ (d+1)*L.card ∧ 2*R.card ≤ P.card ∧
      ∀ p ∈ P, MvPolynomial.eval (coord p) F ≠ 0 → p ∉ R →
        ∃ A ∈ U, through L p ≤ through A p := by
  classical
  let S := {x : ℂ × ℝ | MvPolynomial.eval (coord x) F ≠ 0}
  let I := (P.filter fun p => p ∈ S).image (connectedComponentIn S)
  let J (V : Set (ℂ × ℝ)) := L.filter fun l => ∃ t, pt l t ∈ V
  have hsum : ∑ V ∈ I, (J V).card ≤ (d+1)*L.card := by
    calc
      _ = ∑ l ∈ L, (I.filter fun V => ∃ t, pt l t ∈ V).card := by
        simp only [J,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ L, (d+1) := by
        refine sum_le_sum fun l _ => le_trans (visit_bound l F _ id ?_) (Nat.add_le_add_right hf 1)
        intro V hV
        obtain ⟨hm, hl⟩ := mem_filter.mp hV
        obtain ⟨p, _, rfl⟩ := mem_image.mp hm
        exact ⟨p,rfl,hl⟩
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  let small (V : Set (ℂ × ℝ)) := d^2*(J V).card ≤ 4*36^3*L.card
  let H := I.filter fun V => ¬ small V
  have hh : 2 * H.card * 36^3 ≤ d^3 := by
    refine heavy_count H (fun V => (J V).card) (M := L.card) hd ?_ ?_
      ((sum_le_sum_of_subset (filter_subset _ _)).trans hsum)
    · exact fun V hV => lt_of_not_ge (mem_filter.mp hV).2
    · exact fun _ _ => card_filter_le _ _
  let Q (V : Set (ℂ × ℝ)) := P.filter fun p => p ∈ V
  let R := H.biUnion Q
  have hQ : ∀ V ∈ H, d^3 * (Q V).card ≤ 36^3 * P.card := by
    intro V hV
    obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hV).1
    refine cap _ (filter_subset _ _) ?_ ?_
    · exact fun _ hp => connectedComponentIn_subset S x (mem_filter.mp hp).2
    · intro p hp q hq
      rw [← connectedComponentIn_eq (mem_filter.mp hp).2]
      exact (mem_filter.mp hq).2
  refine ⟨(I.filter small).image J, R, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hA
    have hv : d^2*(J V).card ≤ 4*36^3*L.card := (mem_filter.mp hV).2
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hv
  · calc
      _ ≤ ∑ V ∈ I.filter small, (J V).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ _ := (sum_le_sum_of_subset (filter_subset _ _)).trans hsum
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < d^3 by positivity)
    calc
      _ = 2 * (d^3 * R.card) := by ring
      _ ≤ 2 * (d^3 * ∑ V ∈ H, (Q V).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ = 2 * (∑ V ∈ H, d^3 * (Q V).card) := by rw [mul_sum H]
      _ ≤ 2 * (∑ _ ∈ H, (36^3 * P.card)) := Nat.mul_le_mul_left _ (sum_le_sum hQ)
      _ = 2 * H.card * 36^3 * P.card := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hh
  · intro p hp hv hr
    have hi : connectedComponentIn S p ∈ I := mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hv⟩,rfl⟩
    have hl : small (connectedComponentIn S p) := by
      by_contra hn
      exact hr (mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨hi,hn⟩,
        mem_filter.mpr ⟨hp,mem_connectedComponentIn hv⟩⟩)
    refine ⟨J (connectedComponentIn S p), mem_image.mpr ⟨_,mem_filter.mpr ⟨hi,hl⟩,rfl⟩, ?_⟩
    apply card_le_card
    intro l h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm, p.2, ?_⟩, he⟩
    rw [show pt l p.2 = p from Prod.ext he.symm rfl]
    exact mem_connectedComponentIn hv

end PriceEntropy

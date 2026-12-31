module

public import Application.PlanarComparison
public import Reusable.InformationTheory.CellEntropy
public import Reusable.InformationTheory.EntropyContinuity
import Mathlib.Tactic.Linarith

/-!
# Transfer of uniform cell entropy to comparison endpoints

For Section 8 the uniform reference is restricted to a set of retained
points. Use the variation distances of the two endpoint laws on that
set and count only its occupied cell labels. The dependence penalty
is the mutual information of the two points, before taking labels.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {X ι Ω : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
  {s : Finset Ω} {p : Ω → ℝ} {S : Finset X}

private theorem single_uniform_transfer (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (b : Ω → X) (hb : ∀ i ∈ s, b i ∈ S) (cell : X → ι) :
    let m := fun x => ∑ i ∈ s with b i = x, p i
    let u := fun _ : X => (S.card : ℝ)⁻¹
    let t := (∑ x ∈ S, |m x - u x|) / 2
    finsetLabelEntropy S u cell -
      (-(t * log t) - (1-t) * log (1-t) + t * log (S.image cell).card) ≤
      finsetLabelEntropy univ m cell := by
  intro m u t
  have hm (x) (_ : x ∈ S) : 0 ≤ m x := sum_nonneg fun i hi => hp i (mem_filter.mp hi).1
  have hm₁ : ∑ x ∈ S, m x = 1 := (sum_fiberwise_of_maps_to hb p).trans hp₁
  have hn : 0 < (S.card : ℝ) := by
    refine Nat.cast_pos.mpr (card_pos.mpr ?_)
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hm₁
  have hu (x) (_ : x ∈ S) : 0 ≤ u x := (inv_pos.mpr hn).le
  have hu₁ : ∑ x ∈ S, u x = 1 := by
    unfold u
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have he : finsetLabelEntropy univ m cell = finsetLabelEntropy S m cell :=
    (finsetLabelEntropy_comp_eq b cell hp (fun _ _ _ => mem_univ _)).symm.trans
      (finsetLabelEntropy_comp_eq b cell hp (fun i hi _ => hb i hi))
  rw [he]
  have h := abs_finsetLabelEntropy_sub_le_tv cell hm hm₁ hu hu₁
    (cells := S.image cell) (fun _ hx _ => mem_image_of_mem cell hx)
  exact sub_le_comm.mpr (abs_sub_le_iff.mp h).2

/-- Endpoint entropy transfer from the uniform law on `S`. Both total
variation distances are half the sum of the absolute differences of
point probabilities on `S`. The two continuity losses use only the number
of distinct labels occurring on `S`. No independence of the endpoints is
assumed. -/
theorem endpoint_cell_entropy_transfer (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (a : Ω → X × X) (ha : ∀ i ∈ s, a i ∈ S ×ˢ S) (cell : X → ι) :
    let u := fun _ : X => (S.card : ℝ)⁻¹
    let tv := fun b : Ω → X => (∑ x ∈ S, |(∑ i ∈ s with b i = x, p i) - u x|) / 2
    let E := fun t => -(t * log t) - (1-t) * log (1-t) + t * log (S.image cell).card
    let w := fun z => ∑ i ∈ s with a i = z, p i
    2 * finsetLabelEntropy S u cell - E (tv (Prod.fst ∘ a)) - E (tv (Prod.snd ∘ a)) -
      finsetMutualInfo univ w ≤ finsetLabelEntropy s p (fun i => (cell (a i).1,cell (a i).2)) := by
  intro u tv E w
  have hw (z) : 0 ≤ w z := sum_nonneg fun i hi => hp i (mem_filter.mp hi).1
  have hf (i) (_ : i ∈ s) (_ : 0 < p i) : a i ∈ univ := mem_univ _
  have h := finsetLabelEntropy_add_le_pair_add_finsetMutualInfo hw cell cell
  dsimp only at h
  have h₁ := single_uniform_transfer hp hp₁ (Prod.fst ∘ a)
    (fun i hi => (mem_product.mp (ha i hi)).1) cell
  have h₂ := single_uniform_transfer hp hp₁ (Prod.snd ∘ a)
    (fun i hi => (mem_product.mp (ha i hi)).2) cell
  have h₃ := finsetLabelEntropy_comp_eq a (fun z => (cell z.1,cell z.2)) hp hf
  change _ ≤ finsetLabelEntropy s p ((fun z : X × X => (cell z.1,cell z.2)) ∘ a)
  rw [h₃]
  simp only [w, sum_label_mass_filter hp hf Prod.fst, sum_label_mass_filter hp hf Prod.snd] at h
  dsimp only [u,tv,E,w,Function.comp_apply] at h₁ h₂ ⊢
  linarith only [h,h₁,h₂]

local notation "Pairs" => ((X × X) × (X × X))

/-- The final pair-cell entropy lower bound for the first ordered match
in Section 8, with the mutual information term charged using (2.5).
The variation distances and uniform entropy refer to the retained set
`S`. The ambient incidence hypotheses still use all the points. -/
theorem planar_endpoint_entropy_transfer {z : X → ℂ} {s : Finset Pairs}
    {K C A : ℝ} {P : ↥s → ℝ}
    (hz : Function.Injective z) (hn : (2 : ℝ) ≤ Fintype.card X)
    (hc : ∀ q ∈ s, IsComparison z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ Fintype.card X / K)
    (hSS : SpatialBound C)
    (hp : ∀ i, 0 ≤ P i) (hp₁ : ∑ i, P i = 1)
    (hsq : ∑ i, P i ^ 2 ≤ exp A / ((Fintype.card X : ℝ) ^ 3 * log (2 * (Fintype.card X : ℝ))))
    (ha : 1 ≤ A) (hA : A ≤ log K / 6)
    (hL : 12 * log (2 * log (2 * (Fintype.card X : ℝ))) ≤ log K)
    (hS : ∀ i : ↥s, i.val.1 ∈ S ×ˢ S) (cell : X → ι) :
    let u := fun _ : X => (S.card : ℝ)⁻¹
    let tv := fun b : ↥s → X => (∑ x ∈ S, |(∑ i with b i = x, P i) - u x|) / 2
    let E := fun t => -(t * log t) - (1-t) * log (1-t) + t * log (S.image cell).card
    let D := (8 * C) ^ 2
    2 * finsetLabelEntropy S u cell - E (tv (fun i => i.val.1.1)) - E (tv (fun i => i.val.1.2)) -
      (4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)) * A ≤
        finsetLabelEntropy univ P (fun i => (cell i.val.1.1,cell i.val.1.2)) := by
  have h := planar_comparison_entropy hz hn hc hK hC hr hSS univ (by simp)
    hp hp₁ hsq ha hA hL
  have hI := h.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2
  exact (sub_le_sub_left hI _).trans
    (endpoint_cell_entropy_transfer (fun i _ => hp i) hp₁
      (fun i : ↥s => i.val.1) (fun i _ => hS i) cell)

end PriceEntropy

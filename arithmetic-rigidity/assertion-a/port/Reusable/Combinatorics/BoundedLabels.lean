module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Summing weights over sets of labels of bounded degree
-/

public section

namespace Finset

variable {I J K X Z 𝕜 : Type*} [DecidableEq I] [DecidableEq J]
  [DecidableEq K] [DecidableEq Z] [CommSemiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]

/-- Pulling back a nonnegative weight along a map with fibers of size
at most `b` increases the sum by a factor of at most `b`. -/
theorem sum_comp_le_mul_sum_of_card_filter_le {S : Finset X} {T : Finset I}
    {f : X → I} (h : Set.MapsTo f (S : Set X) (T : Set I))
    {b : 𝕜} (hb : ∀ i ∈ T, ((S.filter fun x => f x = i).card : 𝕜) ≤ b)
    (w : I → 𝕜) (hw : ∀ i ∈ T, 0 ≤ w i) :
    ∑ x ∈ S, w (f x) ≤ b * ∑ i ∈ T, w i := by
  rw [← sum_fiberwise_of_maps_to h (fun x => w (f x)),mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_congr rfl (g := fun _ => w i) (fun x hx => congrArg w (mem_filter.mp hx).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb i hi) (hw i hi)

/-- Labels distinguished by three coordinates with at most `b` second
coordinates per first and `c` thirds per pair. Each first-coordinate
weight is counted at most `b*c` times, regardless of the multiplicity
of a label in the original data. -/
theorem sum_image_le_of_coordinate_degrees (S : Finset X) (T : Finset I)
    (k : X → K) (f : K → I) (g : K → J) (p : K → Z)
    (hinj : Function.Injective fun u => (f u,g u,p u))
    (h : ∀ x ∈ S, f (k x) ∈ T) {b c : 𝕜} (hc : 0 ≤ c)
    (h₁ : ∀ i, (((S.filter fun x => f (k x) = i).image fun x => g (k x)).card : 𝕜) ≤ b)
    (h₂ : ∀ i j, (((S.filter fun x => f (k x) = i ∧ g (k x) = j).image
      fun x => p (k x)).card : 𝕜) ≤ c)
    (w : I → 𝕜) (hw : ∀ i ∈ T, 0 ≤ w i) :
    ∑ u ∈ S.image k, w (f u) ≤ b*c * ∑ i ∈ T, w i := by
  have hm : Set.MapsTo f (S.image k : Set K) (T : Set I) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact h x hx
  refine sum_comp_le_mul_sum_of_card_filter_le hm ?_ w hw
  intro i _
  let U := (S.image k).filter fun u => f u = i
  let V := (S.filter fun x => f (k x) = i).image fun x => g (k x)
  have hv : Set.MapsTo g (U : Set K) (V : Set J) := by
    intro u hu
    obtain ⟨hk,he⟩ := mem_filter.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩
  change (U.card : 𝕜) ≤ b*c
  rw [card_eq_sum_card_fiberwise hv,Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => c) fun j _ => ?_).trans ?_
  · refine le_trans (Nat.mono_cast (card_le_card_of_injOn p ?_ ?_)) (h₂ i j)
    · intro u hu
      obtain ⟨hi,hj⟩ := mem_filter.mp hu
      obtain ⟨hk,he⟩ := mem_filter.mp hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he,hj⟩,rfl⟩
    · intro u hu v hv' e
      obtain ⟨h₁u,h₂u⟩ := mem_filter.mp hu
      obtain ⟨h₁v,h₂v⟩ := mem_filter.mp hv'
      exact hinj (Prod.ext ((mem_filter.mp h₁u).2.trans (mem_filter.mp h₁v).2.symm)
        (Prod.ext (h₂u.trans h₂v.symm) e))
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h₁ i) hc

end Finset

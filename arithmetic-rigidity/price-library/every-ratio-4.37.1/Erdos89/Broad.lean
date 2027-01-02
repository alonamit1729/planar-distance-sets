module

public import Erdos89.Retention

@[expose] public section

/-!
# Popular sums in the retained set

We compare populations with the average population, so the estimates do
not require picking an extremal label.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

def broad (P : Finset ℂ) (T : ℝ) := (d.retain P T).image d.X
def width (P : Finset ℂ) (T : ℝ) := ((d.broad P T).card:ℝ)

def largeSums (P : Finset ℂ) (T : ℝ) :=
  ((d.U ×ˢ d.U).image d.total).filter
    fun s => (P.card:ℝ)^2 ≤ 4*T^28*d.width P T*d.conv s

theorem width_nonneg (P : Finset ℂ) (T : ℝ) : 0 ≤ d.width P T := Nat.cast_nonneg _

variable {d}

theorem retained_upper (hd : d.U ⊆ P) {x : ℂ} (hx : x ∈ d.retain P T) :
    d.width P T * d.sizeX (d.X x) ≤ T^16 * P.card := by
  rw [width,← nsmul_eq_mul,← sum_const]
  apply le_trans (b := T^16 * ((d.retain P T).card:ℝ))
  · rw [← retain_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact retained_ratio hx hy
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card ((d.retain_sub _ _).trans hd))) (by positivity)

theorem retained_lower (hn : P.card ≤ 4*(d.retain P T).card)
    {x : ℂ} (hx : x ∈ d.retain P T) :
    (P.card:ℝ) ≤ 4*T^16*d.width P T * d.sizeX (d.X x) := by
  have he : ((d.retain P T).card:ℝ) ≤ d.width P T * (T^16 * d.sizeX (d.X x)) := by
    rw [width,← nsmul_eq_mul,← sum_const,← retain_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact retained_ratio hy hx
  have h' : (P.card:ℝ) ≤ 4*((d.retain P T).card:ℝ) := by exact_mod_cast hn
  linarith

theorem largeSums_card (hd : d.U ⊆ P) (hn : 0 < P.card) :
    ((d.largeSums P T).card:ℝ) ≤ 4*T^28*d.width P T := by
  have hw := d.width_nonneg P T
  have h₁ : (∑ s ∈ d.largeSums P T, d.conv s) ≤ (P.card:ℝ)^2 := by
    have hh : (∑ s ∈ (d.U ×ˢ d.U).image d.total, d.conv s) = (d.U.card:ℝ)^2 := by
      unfold conv
      rw [freq_sum (fun _ h => mem_image_of_mem _ h),card_product,Nat.cast_mul,sq]
    apply le_trans (b := (d.U.card:ℝ)^2)
    · rw [← hh]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*T^28*d.width P T))
  rw [mul_sum]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

theorem largeSums_mem (hn : P.card ≤ 4*(d.retain P T).card)
    {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.neighbors P T x) :
    d.X x + d.X y ∈ d.largeSums P T := by
  have hp : (P.card:ℝ)*d.sizeX (d.X x) ≤ T^12*d.conv (d.X x+d.X y) :=
    (mem_filter.mp hy).2.2.2
  have hw := d.width_nonneg P T
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨d.retain_sub _ _ hx,(mem_filter.mp hy).1⟩,rfl⟩,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (retained_lower hn hx) (Nat.cast_nonneg P.card)
  have h₂ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*T^16*d.width P T by positivity)
  linarith

end Cells
end Erdos89

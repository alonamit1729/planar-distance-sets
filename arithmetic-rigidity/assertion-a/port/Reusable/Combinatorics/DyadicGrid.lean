module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Additive covering estimates for integer grids

The error in adding two grid labels is binary in each coordinate.
Recording the error permits direct injections without selecting separated
cells. The estimates hold at every positive integer scale.
-/

@[expose] public section

open Finset
open scoped Pointwise

variable {ι : Type*}

/-- Index of an integer point in the axis-aligned half-open grid of step
`s`, using Euclidean division also on the negative half-axis. -/
def Int.gridIndex (s : ℤ) (x : ι → ℤ) : ι → ℤ := fun i => x i / s

namespace Finset
variable [Fintype ι] [DecidableEq ι]

private theorem grid_carry {s : ℤ} (hs : 0 < s) (x y : ℤ) :
    (x+y)/s - x/s - y/s ∈ Icc (0 : ℤ) 1 := by
  have hl : x/s + y/s ≤ (x+y)/s := by
    rw [Int.le_ediv_iff_mul_le hs, add_mul]
    exact add_le_add (Int.ediv_mul_le x hs.ne') (Int.ediv_mul_le y hs.ne')
  have hu : (x+y)/s < (x/s + 1) + (y/s + 1) := by
    rw [Int.ediv_lt_iff_lt_mul hs,add_mul]
    exact add_lt_add (Int.lt_ediv_add_one_mul_self x hs) (Int.lt_ediv_add_one_mul_self y hs)
  rw [mem_Icc]
  omega

/-- The number of cells meeting `Y`, times the size of `X`, is at most
the number of cells meeting `X`, times the size of the sumset, times
two per coordinate. This also bounds occupancy when `X` lies in one cell. -/
theorem card_mul_card_image_gridIndex_le (X Y : Finset (ι → ℤ)) {s : ℤ} (hs : 0 < s) :
    let q := Int.gridIndex (ι := ι) s
    X.card * (Y.image q).card ≤ (X+Y).card * (X.image q).card * 2^Fintype.card ι := by
  classical
  intro q
  choose! f hf he using (fun u (hu : u ∈ Y.image q) => mem_image.mp hu)
  let C := Fintype.piFinset (fun _ : ι => Icc (0 : ℤ) 1)
  have hC : C.card = 2^Fintype.card ι := by
    unfold C
    rw [Fintype.card_piFinset]
    simp [Int.card_Icc]
  let p := fun a : (ι → ℤ) × (ι → ℤ) =>
    ((a.1 + f a.2, q a.1),q (a.1 + f a.2) - q a.1 - a.2)
  rw [← hC,← card_product,← card_product,← card_product]
  apply card_le_card_of_injOn p
  · rintro ⟨x,u⟩ h
    obtain ⟨hx,hu⟩ := mem_product.mp h
    refine mem_product.mpr ⟨mem_product.mpr
      ⟨add_mem_add hx (hf u hu),mem_image_of_mem _ hx⟩,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    change (x i + f u i)/s - x i/s - u i ∈ Icc (0 : ℤ) 1
    have hc := grid_carry hs (x i) (f u i)
    rw [show f u i/s = u i from congrFun (he u hu) i] at hc
    exact hc
  · rintro ⟨x,u⟩ _ ⟨y,v⟩ _ hab
    simp only [p,Prod.mk.injEq] at hab
    obtain ⟨⟨ha,hb⟩,hc⟩ := hab
    rw [ha,hb] at hc
    have huv := sub_right_injective hc
    subst v
    exact Prod.ext (add_right_cancel ha) rfl

omit [DecidableEq ι] in
private theorem bound_diff (X : Finset (ι → ℤ)) {K : ℝ} (hx : X.Nonempty)
    (hk : ((X-X).card : ℝ) ≤ K * X.card) (k l : ℕ) :
    ((X + (k • X - l • X)).card : ℝ) ≤ K^(k+1+l) * X.card := by
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  rw [add_comm,sub_add_eq_add_sub,← succ_nsmul]
  have hpr := NNRat.cast_mono (K := ℝ)
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hx X (k+1) l)
  have hpow (t : ℚ≥0) (n : ℕ) : ((t ^ n : ℚ≥0) : ℝ) = (t : ℝ) ^ n :=
    map_pow (NNRat.castHom ℝ) t n
  simp only [NNRat.cast_natCast, NNRat.cast_mul, hpow, NNRat.cast_div] at hpr
  exact hpr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (Nat.cast_nonneg _) hp.le) ((div_le_iff₀ hp).mpr hk) _) hp.le)

/-- The number of occupied cells of an iterated sum-difference set is
controlled at the same scale as the number occupied by the original set. -/
theorem card_gridIndex_nsmul_sub_le (X : Finset (ι → ℤ)) {s : ℤ} {K : ℝ}
    (hs : 0 < s) (hx : X.Nonempty) (hk : ((X-X).card : ℝ) ≤ K * X.card) (k l : ℕ) :
    let q := Int.gridIndex (ι := ι) s
    (((k • X - l • X).image q).card : ℝ) ≤
      K^(k+1+l) * (X.image q).card * 2^Fintype.card ι := by
  intro q
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  have hsum := bound_diff X hx hk k l
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_mul_card_image_gridIndex_le X (k • X - l • X) hs)
  push_cast at h
  apply (mul_le_mul_iff_right₀ hp).mp
  refine h.trans ?_
  calc
    _ ≤ K^(k+1+l) * X.card * (X.image q).card * 2^Fintype.card ι :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _))
        (pow_nonneg (by norm_num) _)
    _ = _ := by ring

/-- At most this many points of a small-difference set lie in one fixed
cell. The estimate applies to every subset of that cell. -/
theorem card_mul_card_image_gridIndex_le_of_constant (X A : Finset (ι → ℤ)) {s : ℤ} {K : ℝ}
    (hs : 0 < s) (hx : X.Nonempty) (hk : ((X-X).card : ℝ) ≤ K * X.card)
    (ha : A ⊆ X) {u : ι → ℤ} (hc : ∀ a ∈ A, Int.gridIndex s a = u) :
    (A.card : ℝ) * (X.image (Int.gridIndex s)).card ≤
      K^2 * X.card * 2^Fintype.card ι := by
  have hsum : ((X + X).card : ℝ) ≤ K^2 * X.card := by
    simpa only [one_nsmul,zero_smul,sub_zero] using bound_diff X hx hk 1 0
  have hA : (A.image (Int.gridIndex s)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha' b hb'
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ha'
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hb'
    exact (hc _ hx').trans (hc _ hy').symm
  have ht := card_mul_card_image_gridIndex_le A X hs
  have h := ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (card_le_card (add_subset_add_right ha)) hA))
  rw [Nat.mul_one] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hsum (pow_nonneg (by norm_num) _))

end Finset

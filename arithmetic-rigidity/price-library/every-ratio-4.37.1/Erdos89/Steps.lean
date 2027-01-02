module

public import Erdos89.GridLevels

@[expose] public section

/-!
# Separated samples from one side of a progression
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

def widthAt (v : Label) (j : Bool) : ℝ := |(v j:ℝ)|

def maxWidth (v : Label) : ℝ := max (widthAt v false) (widthAt v true)

theorem width_le (v : Label) (i : Bool) : widthAt v i ≤ maxWidth v := by
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _

theorem width_eq (v : Label) : ∃ i, widthAt v i = maxWidth v := by
  rcases le_total (widthAt v false) (widthAt v true) with h|h
  · exact ⟨true,(max_eq_right h).symm⟩
  exact ⟨false,(max_eq_left h).symm⟩

theorem maxWidth_one {v : Label} (hv : v ≠ 0) : 1 ≤ maxWidth v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  apply le_trans _ (width_le v i)
  change v i ≠ 0 at hi
  unfold widthAt
  exact_mod_cast (show (1:ℤ) ≤ |v i| from Int.one_le_abs hi)

variable {M n : ℕ} {v : Label}

def stride (M n : ℕ) := ⌈(M:ℝ)/n⌉₊
def step (M n : ℕ) (v : Label) (i : ℕ) := (i * stride M n) • v

theorem stride_scale (hn : 1 ≤ n) (hm : n ≤ M) :
    (M:ℝ) ≤ n * (stride M n:ℝ) ∧ n * (stride M n:ℝ) ≤ 2*M := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ M := by exact_mod_cast hm
  refine ⟨(div_le_iff₀' hp).mp (Nat.le_ceil _),?_⟩
  have hs : (stride M n:ℝ) < (M:ℝ)/n + 1 := Nat.ceil_lt_add_one (by positivity)
  have he := (lt_div_iff₀ hp).mp ((sub_lt_iff_lt_add.mpr hs) :
    (stride M n:ℝ)-1 < (M:ℝ)/n)
  linarith

theorem step_valid (hn : 1 ≤ n) (hm : n ≤ M) {i : ℕ} (hi : i ∈ range n) :
    i * stride M n ≤ 2*M := by
  have h := (stride_scale hn hm).2
  exact (Nat.mul_le_mul_right _ (mem_range.mp hi).le).trans (by exact_mod_cast h)

theorem step_dist (v : Label) (i j : ℕ) (t : Bool) :
    |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| =
      |((i:ℝ)-j)| * (stride M n:ℝ) * widthAt v t := by
  simp only [step,Pi.smul_apply,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,widthAt]
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (stride M n))]

theorem step_diam (hn : 1 ≤ n) (hm : n ≤ M) {i j : ℕ}
    (hi : i ∈ range n) (hj : j ∈ range n) (t : Bool) :
    |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| ≤ 2*M * maxWidth v := by
  rw [step_dist]
  have he : |(i:ℝ) - j| ≤ n := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j,
      Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le,Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hj).le]
  apply mul_le_mul _ (width_le _ _) (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (stride_scale hn hm).2

theorem step_sep (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0) {i j : ℕ} (he : i ≠ j) :
    ∃ t, (M:ℝ)*maxWidth v ≤ n * |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| := by
  obtain ⟨t,ht⟩ := width_eq v
  have hp : 1 ≤ |(i:ℝ)-j| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (show (i:ℤ) ≠ j by exact_mod_cast he))
  have h₁ := maxWidth_one hv
  refine ⟨t,?_⟩
  rw [step_dist,ht,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact (stride_scale hn hm).1.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity))

end Erdos89.Scale

module

public import Erdos89.PoorPairs

@[expose] public section

/-!
# Rectangular grids and bounds on the number of labels

Coordinates are already in units of the grid spacing. The estimates
apply as well to sums of two labels as to labels of individual points.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]


structure Axes (V ι : Type*) [NormedAddCommGroup V] where
  coord : ι → (V →+ ℝ)
  proj : ∀ i x, |coord i x| ≤ ‖x‖
  norm : ∀ x r, 0 ≤ r → (∀ i, |coord i x| ≤ r) → ‖x‖ ≤ 2*r

namespace Axes
variable (e : Axes V ι)

def plane : Axes ℂ Bool where
  coord i := if i then Complex.reCLM.toLinearMap.toAddMonoidHom
             else Complex.imCLM.toLinearMap.toAddMonoidHom
  proj i x := by cases i <;> first | exact Complex.abs_im_le_norm x | exact Complex.abs_re_le_norm x
  norm x r _ h := by
    have hr : |x.re| ≤ r := h true
    have hi : |x.im| ≤ r := h false
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

def realAxes (ι : Type*) [Fintype ι] : Axes (ι → ℝ) ι where
  coord i := AddMonoidHom.mk' (fun x => x i) (fun _ _ => rfl)
  proj i x := by simpa using norm_le_pi_norm x i
  norm x r hr h := (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*r)).mpr
    fun i => by have ht : |x i| ≤ r := h i; rw [Real.norm_eq_abs]; linarith

def cell (x : V) : ι → ℤ := fun i => ⌊e.coord i x⌋

omit [DecidableEq ι] [Fintype ι] in
theorem near {x y : V} (h : e.cell x = e.cell y) : ‖x-y‖ ≤ 2 := by
  apply (e.norm _ 1 zero_le_one ?_).trans_eq (mul_one _)
  intro i
  rw [map_sub,abs_le]
  have he : ⌊e.coord i x⌋ = ⌊e.coord i y⌋ := congrFun h i
  have h₁ := Int.lt_floor_add_one (e.coord i x)
  have h₂ := Int.floor_le (e.coord i x)
  rw [he] at h₁ h₂
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y)]

omit [DecidableEq ι] [Fintype ι] in
theorem gap (x y : V) (i : ι) : |((e.cell x i - e.cell y i:ℤ):ℝ)| ≤ ‖x-y‖ + 1 := by
  have ht := e.proj i (x-y)
  rw [map_sub,abs_le] at ht
  rw [Int.cast_sub,abs_le]
  unfold cell
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x)]

omit [DecidableEq ι] [Fintype ι] in
theorem sum_gap (x y z t : V) (i : ι) :
    |(((e.cell x+e.cell y) i - (e.cell z+e.cell t) i:ℤ):ℝ)| ≤ ‖x+y-(z+t)‖ + 2 := by
  have ht := e.proj i (x+y-(z+t))
  rw [map_sub,map_add,map_add,abs_le] at ht
  simp only [Int.cast_sub,Pi.add_apply,Int.cast_add,abs_le,cell]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x),
    Int.lt_floor_add_one (e.coord i z),Int.floor_le (e.coord i z),
    Int.lt_floor_add_one (e.coord i t),Int.floor_le (e.coord i t)]

end Axes

def gridCount (ι : Type*) [Fintype ι] (m : ℕ) : ℝ := (2*(m:ℝ)+1)^(Fintype.card ι)

theorem gridCount_one (ι : Type*) [Fintype ι] (m : ℕ) : 1 ≤ gridCount ι m :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])

theorem grid_card {A : Finset (ι → ℤ)} {m : ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
    (A.card:ℝ) ≤ gridCount ι m := by
  rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact zero_le_one.trans (gridCount_one _ _)
  let I := fun i => Icc (y i - (m:ℤ)) (y i + m)
  have hs : A ⊆ Fintype.piFinset I := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |x i-y i| ≤ (m:ℤ) := by exact_mod_cast h x hx y hy i
    have := abs_le.mp he
    apply mem_Icc.mpr
    omega
  have hc (i) : (I i).card = 2*m+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  apply (Nat.cast_le.mpr (card_le_card hs)).trans_eq
  rw [Fintype.card_piFinset]
  simp only [hc,prod_const,card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rfl

end Erdos89

module

public import Reusable.Order.GridOverlap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Real coordinates and grid differences on finite complex products

The domain has the sup norm and the codomain the Euclidean norm. The grid
estimate uses the individual real coordinates so its error is independent
of the dimension.
-/

@[expose] public section

namespace Complex

variable {ι : Type*} [Fintype ι]

/-- Split each complex coordinate into its real part at `false` and imaginary part at `true`. -/
noncomputable def piRealify : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℝ (ι × Bool) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun i => if i.2 then (x i.1).im else (x i.1).re
      invFun := fun v i => ⟨v (i, false), v (i, true)⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro v
        apply PiLp.ext
        rintro ⟨i, b⟩
        cases b <;> rfl
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨i, b⟩
        cases b <;> rfl
      map_smul' := by
        intro r x
        apply PiLp.ext
        rintro ⟨i, b⟩
        cases b <;> simp }

@[simp] theorem piRealify_apply_false (x : ι → ℂ) (i : ι) :
    piRealify x (i, false) = (x i).re := rfl

@[simp] theorem piRealify_apply_true (x : ι → ℂ) (i : ι) :
    piRealify x (i, true) = (x i).im := rfl

/-- Each real coordinate is bounded by the original sup norm. -/
theorem abs_piRealify_apply_le (x : ι → ℂ) (i : ι × Bool) : |piRealify x i| ≤ ‖x‖ := by
  rcases i with ⟨i, b⟩
  refine le_trans ?_ (norm_le_pi_norm x i)
  cases b
  · exact abs_re_le_norm _
  · exact abs_im_le_norm _

/-- An elementary dimension bound for the Euclidean norm of the real coordinates. -/
theorem norm_piRealify_le (x : ι → ℂ) :
    ‖piRealify x‖ ≤ (2 * (Fintype.card ι : ℝ)) * ‖x‖ := by
  classical
  let v := piRealify x
  have hsum : ∑ i, PiLp.single 2 (β := fun _ : ι × Bool => ℝ) i (v i) = v := by
    ext
    simp
  have hn := norm_sum_le Finset.univ (fun i =>
    PiLp.single 2 (β := fun _ : ι × Bool => ℝ) i (v i))
  rw [hsum] at hn
  simp only [PiLp.norm_single, Real.norm_eq_abs] at hn
  refine (hn.trans (Finset.sum_le_sum (fun i _ => abs_piRealify_apply_le x i))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_comm _ (2 : ℝ)]

private theorem norm_le_twice_of_abs_piRealify_le (x : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |piRealify x i| ≤ r) : ‖x‖ ≤ 2 * r := by
  rw [two_mul]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hr hr)).mpr fun i => ?_
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h (i, false)) (h (i, true)))

/-- Returning to the sup norm costs a factor at most two in every dimension. -/
theorem norm_le_piRealify (x : ι → ℂ) : ‖x‖ ≤ 2 * ‖piRealify x‖ := by
  refine norm_le_twice_of_abs_piRealify_le x (norm_nonneg _) fun i => ?_
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ i

open Real

/-- Equal differences of unit grid labels give an error of at most four
in the sup norm of the complex displacements. -/
theorem norm_sub_sub_le_of_gridIndex_sub_eq (x s y t : ι → ℂ)
    (he : gridIndex 0 1 (piRealify x) - gridIndex 0 1 (piRealify s) =
      gridIndex 0 1 (piRealify y) - gridIndex 0 1 (piRealify t)) :
    ‖(x - s) - (y - t)‖ ≤ 4 := by
  refine (norm_le_twice_of_abs_piRealify_le _ (by norm_num : (0 : ℝ) ≤ 2) ?_).trans_eq
    (by norm_num)
  intro i
  have hi := congrArg (fun n : ℤ => (n : ℝ)) (congrFun he i)
  simp only [Pi.sub_apply, gridIndex, Pi.zero_apply, sub_zero, div_one, Int.cast_sub] at hi
  simp only [map_sub, PiLp.sub_apply]
  apply abs_le.mpr
  constructor <;> linarith only [hi, Int.floor_le (piRealify x i), Int.floor_le (piRealify s i),
    Int.floor_le (piRealify y i), Int.floor_le (piRealify t i),
    Int.lt_floor_add_one (piRealify x i), Int.lt_floor_add_one (piRealify s i),
    Int.lt_floor_add_one (piRealify y i), Int.lt_floor_add_one (piRealify t i)]

end Complex

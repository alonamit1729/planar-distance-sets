module

public import Reusable.Order.GridOverlap
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting differences of grid labels

For pairs in two finite sets, a fixed label difference selects at
most one source label per target. In translated grids, small variation
of the actual displacement also bounds the number of such differences.
-/

public section

namespace Finset
variable {X Y G : Type*}

/-- A bound on source fibers implies a bound on the relative size of
every part of a product partitioned by the difference of the labels. -/
theorem card_filter_sub_label_le [AddGroup G] [DecidableEq G]
    (A : Finset X) (B : Finset Y) (f : X → G) (g : Y → G)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ((A.filter fun z => f z = f x).card : ℝ) ≤ r * A.card)
    (i : G) :
    (((A ×ˢ B).filter fun p => g p.2 - f p.1 = i).card : ℝ) ≤
      r * A.card * B.card := by
  rw [card_filter,sum_product,sum_comm,Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => r * (A.card : ℝ)) fun y _ => ?_).trans_eq ?_
  · dsimp only
    rw [← card_filter]
    by_cases ht : (A.filter fun z => g y - f z = i).Nonempty
    · obtain ⟨x,hx⟩ := ht
      obtain ⟨ha,he⟩ := mem_filter.mp hx
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h x ha)
      intro z hz
      obtain ⟨hb,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hb, sub_right_inj.mp (hz'.trans he.symm)⟩
    · rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
      positivity
  · rw [sum_const,nsmul_eq_mul,mul_comm]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For arbitrary origins, variation of the displacement by at most
`R` mesh units along each axis costs at most `(2R+6)^d` distinct
differences of labels. No separation of the points is needed. -/
theorem card_image_gridIndex_sub_le (A : Finset X) (x y : X → I → ℝ)
    (a b : I → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ i, |(y p i - x p i) - (y q i - x q i)| ≤ R * δ) :
    ((A.image fun p => Real.gridIndex b δ (y p) - Real.gridIndex a δ (x p)).card : ℝ)
      ≤ (2*R + 6)^Fintype.card I := by
  rcases A.eq_empty_or_nonempty with ha|⟨q,hq⟩
  · rw [ha,image_empty,card_empty,Nat.cast_zero]
    positivity
  let d (p : X) := Real.gridIndex b δ (y p) - Real.gridIndex a δ (x p)
  let z := fun p i => (d p i : ℝ) * δ
  have he (p) : Real.gridIndex 0 δ (z p) = d p := by
    ext i
    simp [Real.gridIndex,z,hδ.ne']
  have hbox (p) (hp : p ∈ A) (i : I) :
      z q i - (R+2)*δ ≤ z p i ∧ z p i ≤ z q i - (R+2)*δ + (2*R+4)*δ := by
    have hx (w : X) := (Real.gridIndex_eq_iff (a := a) (v := x w) hδ).mp rfl i
    have hy (w : X) := (Real.gridIndex_eq_iff (a := b) (v := y w) hδ).mp rfl i
    simp only [z,d,Pi.sub_apply,Int.cast_sub]
    constructor <;> linarith only [hx p,hy p,hx q,hy q,abs_le.mp (h p hp q hq i)]
  have hb := card_image_gridIndex_le A z 0 (fun i => z q i - (R+2)*δ)
    hδ (by positivity : 0 ≤ (2*R+4)*δ) hbox
  rw [mul_div_cancel_right₀ _ hδ.ne',show 2*R+4+2 = 2*R+6 by ring] at hb
  simp only [he] at hb
  exact hb

/-- The same estimate for a single grid, under a diameter bound. -/
theorem card_image_gridIndex_le_of_diam (A : Finset X) (x : X → I → ℝ)
    (a : I → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ i, |x p i - x q i| ≤ R * δ) :
    ((A.image fun p => Real.gridIndex a δ (x p)).card : ℝ) ≤ (2*R+2)^Fintype.card I := by
  rcases A.eq_empty_or_nonempty with ha|⟨q,hq⟩
  · rw [ha,image_empty,card_empty,Nat.cast_zero]
    positivity
  have hb := card_image_gridIndex_le A x a (fun i => x q i - R*δ)
    hδ (by positivity : 0 ≤ (2*R)*δ)
    (fun p hp i => by constructor <;> linarith only [abs_le.mp (h p hp q hq i)])
  rwa [mul_div_cancel_right₀ _ hδ.ne'] at hb

end Finset

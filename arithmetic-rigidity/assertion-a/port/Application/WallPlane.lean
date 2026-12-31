module

public import Application.WallPivot
public import Application.FlatAt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # A single plane assignment for the lines on a polynomial surface -/

@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial Finset

/-- The real linear functional represented by a normalized normal triple. -/
def normal (w : Fin 3 → ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := w 0 * p.1.re + w 1 * p.1.im + w 2 * p.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

private theorem normal_ne {w : Fin 3 → ℝ} {i : Fin 3} (h : w i ≠ 0) : normal w ≠ 0 := by
  intro he
  have e (x : ℂ × ℝ) := LinearMap.congr_fun he x
  apply h
  fin_cases i
  · simpa [normal] using e (1, 0)
  · simpa [normal] using e (Complex.I, 0)
  · simpa [normal] using e (0, 1)

/-- A line receives one plane label for the whole argument. Invalid labels,
including a zero normal, will be filtered out before the plane cap is used. -/
def label (w : ℂ × ℂ → Fin 3 → ℝ) (l : ℂ × ℂ) :
    ((ℂ × ℝ) →ₗ[ℝ] ℝ) × ℝ := (normal (w l), normal (w l) (l.1,0))

/-- Which labels actually certify membership of the entire line. -/
def Valid (w : ℂ × ℂ → Fin 3 → ℝ) (l : ℂ × ℂ) : Prop :=
  (label w l).1 ≠ 0 ∧ ∀ t, (label w l).1 (pt l t) = (label w l).2

private theorem normal_const (u : Fin 3 → ℝ) (l : ℂ × ℂ)
    (h : ∑ b, u b * dir l b = 0) (t : ℝ) :
    normal u (pt l t) = normal u (l.1,0) := by
  have e : normal u (pt l t) =
      normal u (l.1,0) + t * ∑ b, u b * dir l b := by
    simp [normal, pt, dir, coord, Fin.sum_univ_succ]
    ring
  rw [e, h, mul_zero, add_zero]


/-- Every surviving family of three or more lines at a wall point
has the same normalized normal and offset. Thus the whole family lies
in a single class of the fixed line partition, even at singularities of
the original surface. -/
theorem common_plane (G : ℕ → MvPolynomial (Fin 3) ℝ) (a : ℕ → Fin 3)
    (w : ℂ × ℂ → Fin 3 → ℝ) (p : ℂ × ℝ) (J : Finset (ℂ × ℂ))
    (hj : 3 ≤ J.card) (hp : ∀ l ∈ J, pt l p.2 = p)
    (hr : ∀ l ∈ J, Regular G a l (w l) p) :
    ∃ u, ∀ l ∈ J, Valid w l ∧ label w l = u := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨i,hi,_,he,_⟩ := hr k hk
  have hg (l) (hl : l ∈ J) : cut l (G i) = 0 := by
    obtain ⟨j,hj',h,_⟩ := hr l hl
    rwa [hi.unique hj']
  have hv := hi.2
  have ha : eval (coord p) (pderiv (a i) (G i)) ≠ 0 := by rwa [← he]
  have hw (l) (hl : l ∈ J) (b) :
      eval (coord p) (pderiv b (G i)) = w l b * eval (coord p) (G (i+1)) := by
    obtain ⟨j,hj',_,_,h⟩ := hr l hl
    obtain rfl := hi.unique hj'
    exact h (flat_at _ _ _ hj hp hg _ ha l hl) b
  refine ⟨(normal (w k), normal (w k) p), ?_⟩
  intro l hl
  have hwk : w l = w k := by
    funext b
    exact mul_right_cancel₀ hv ((hw l hl b).symm.trans (hw k hk b))
  have ht := tangent _ l p.2 (hg l hl)
  rw [hp _ hl] at ht
  have hz : ∑ b, w l b * dir l b = 0 := by
    apply mul_right_cancel₀ hv
    rw [zero_mul, ← ht, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [hw l hl b]
    ring
  constructor
  · refine ⟨normal_ne (i := a i) ?_, normal_const _ l hz⟩
    intro h
    apply ha
    rw [hw l hl (a i),h,zero_mul]
  · apply Prod.ext
    · exact congrArg normal hwk
    · change normal (w l) (l.1,0) = normal (w k) p
      rw [← normal_const _ l hz p.2, hp l hl, hwk]

end PriceEntropy.Wall

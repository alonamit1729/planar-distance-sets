module

public import Reusable.Analysis.ProjectedCluster
public import Reusable.LinearAlgebra.DiagonalWords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square counts along products of diagonal maps

The image of a large collection of occupied labels is required to
translate into the point sample under each generator. Label differences
need only be accurate when evaluated on the rows under test.
-/
public section
open scoped Pointwise
open Complex

namespace Finset

/-- A crowded disk gives a square-count bound for the initial row.
Each successive multiplier costs one factor determined by the label
doubling and by the fraction of labels having matched representatives. -/
theorem card_grid_diagonalWords_le {Y ι γ A : Type*}
    [Fintype ι] [Fintype γ] [AddCommGroup A] [DecidableEq A]
    (E : Finset Y) (l : Y → A) (z : Y → ι → ℂ) (u : γ → ι → ℂ)
    (a : ι → ℂ) {K B R : ℝ} (k : ℕ)
    (hne : E.Nonempty) (hk : 1 ≤ K) (hb : 1 ≤ B) (hr : 0 ≤ R)
    (hd : ((E.image l - E.image l).card:ℝ) ≤ K*(E.image l).card)
    (hinit : ∃ T ⊆ E, ((E.image l).card:ℝ) ≤ R*(T.image l).card ∧
      ∃ c : ℂ, ∀ x ∈ T, ‖a ⬝ᵥ z x-c‖ ≤ 2)
    (hm : ∀ j, ∃ T ⊆ E, ((E.image l).card:ℝ) ≤ B*(T.image l).card ∧
      ∃ t : ι → ℂ, ∀ x ∈ T, ∃ y ∈ E, z y = u j*z x+t)
    (herr : ∀ w ∈ diagonalWords u k,
      let f := fun x => (a*w) ⬝ᵥ z x
      ∀ x ∈ E, ∀ y ∈ E, ∀ s ∈ E, ∀ t ∈ E, l x-l s = l y-l t →
        ‖(f x-f s)-(f y-f t)‖ ≤ 4) :
    ∀ w ∈ diagonalWords u k,
      ((E.image fun x => Real.gridIndex 0 1 (planeCoords ((a*w) ⬝ᵥ z x))).card:ℝ) ≤
        (1600*K*R)*(1600*K*B)^k := by
  let X := E.image l
  let f := fun w x => (a*w) ⬝ᵥ z x
  let N := fun w => ((E.image fun x => Real.gridIndex 0 1 (planeCoords (f w x))).card:ℝ)
  have hx : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hne.image _))
  have hk' := zero_lt_one.trans_le hk
  have hc : 1 ≤ 1600*K*B :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hk) hb
  induction k with
  | zero =>
    intro w hw
    rw [diagonalWords,mem_singleton] at hw
    subst w
    obtain ⟨T,hT,hN,c,ht⟩ := hinit
    have hh := card_projected_cluster_le E T l (f 1) hT
      (herr 1 (one_mem_diagonalWords _ _)) c (by simpa only [f,mul_one] using ht)
    have hi : N 1 * (T.image l).card ≤ 1600*((X-X).card:ℝ) := by
      unfold N X
      exact_mod_cast hh
    rw [pow_zero,mul_one (1600*K*R)]
    apply le_of_mul_le_mul_right _ hx
    calc
      _ ≤ N 1 * (R*(T.image l).card) := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = N 1 * (T.image l).card * R := by ring
      _ ≤ 1600 * (K*X.card) * R := mul_le_mul_of_nonneg_right
        (hi.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) hr
      _ = _ := by ring
  | succ k ih =>
    have he (w) (hw : w ∈ diagonalWords u k) : w ∈ diagonalWords u (k+1) := by
      rw [diagonalWords]
      exact mem_union_left _ hw
    have hprev := ih (fun w hw => herr _ (he w hw))
    intro w hw
    rw [diagonalWords] at hw
    rcases mem_union.mp hw with hw|hw
    · exact (hprev w hw).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc (Nat.le_succ k)) (by positivity))
    obtain ⟨⟨v,j⟩,hv,rfl⟩ := mem_image.mp hw
    have hv' := (mem_product.mp hv).1
    have hvj : v*u j ∈ diagonalWords u (k+1) := by
      rw [diagonalWords]
      exact mem_union_right _ (mem_image.mpr ⟨(v,j),hv,rfl⟩)
    obtain ⟨T,hT,hN,t,ht⟩ := hm j
    have hh := card_projected_cluster_le_of_translate E T l (f (v*u j)) (f v)
      hT (herr _ hvj) (-((a*v) ⬝ᵥ t)) (by
        intro x hx'
        obtain ⟨y,hy,heq⟩ := ht _ hx'
        refine ⟨y,hy,?_⟩
        unfold f
        rw [heq,dotProduct_add,add_neg_cancel_right]
        simp only [dotProduct,Pi.mul_apply,mul_assoc])
    have hi : N (v*u j) * (T.image l).card ≤ 1600*((X-X).card:ℝ)*N v := by
      unfold N X
      exact_mod_cast hh
    apply le_of_mul_le_mul_right _ hx
    calc
      _ ≤ N (v*u j)*(B*(T.image l).card) := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = N (v*u j)*(T.image l).card*B := by ring
      _ ≤ 1600*(K*X.card)*((1600*K*R)*(1600*K*B)^k)*B :=
        mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hd (by norm_num)) (hprev v hv')
          (Nat.cast_nonneg _) (by positivity))) (zero_le_one.trans hb)
      _ = _ := by rw [pow_succ]; ring

end Finset

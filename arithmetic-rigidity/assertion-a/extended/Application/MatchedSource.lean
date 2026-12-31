module

public import Application.MatchedGrid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of rich motions to a shifted grid
-/

@[expose] public section

open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem corner_norm (o v : V) (T : ℝ) :
    ‖v - (o + scaledIndex T (gridIndex o (exp (-T)) v))‖ ≤ √d * exp (-T) := by
  let w := v - (o + scaledIndex T (gridIndex o (exp (-T)) v))
  have hi (k : Fin d) : ‖w k‖ ≤ exp (-T) := by
    have hu := (gridIndex_eq_iff (a := o.ofLp) (v := v.ofLp) (exp_pos (-T))).mp rfl k
    rw [Real.norm_eq_abs]
    change |v k - (o k + gridIndex o (exp (-T)) v k * exp (-T))| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith only [hu.2]
  change ‖w‖ ≤ _
  rw [EuclideanSpace.norm_eq]
  refine (sqrt_le_sqrt (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hi k) 2)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sqrt_mul (Nat.cast_nonneg _),
    sqrt_sq (exp_pos _).le]

private theorem matched_corners {ι : Type*} (S : Finset ι) (z : ι → V)
    (o : V) (T Q : ℝ) (M : V →L[ℝ] V) (b : V) (Y : Finset (ι × ι))
    (hM : ‖M‖ ≤ 3 * exp (Q ^ 4))
    (hp : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ S ∧ z p.2 = M (z p.1) + b) :
    let i := fun x => gridIndex o (exp (-T)) (z x)
    let X := S.image i
    let U := Y.image (fun p => i p.1)
    let P := X.image (scaledIndex T)
    let A := U.image (scaledIndex T)
    A.card = U.card ∧ A ⊆ P ∧
    (∀ u ∈ A, ∃ v ∈ P,
      ‖M u + (M o + b - o) - v‖ ≤ 10 * √d * exp (-T) * exp (Q ^ 4)) := by
  intro i X U P A
  refine ⟨card_image_of_injective _ ?_, image_mono (scaledIndex T) (show U ⊆ X from ?_), ?_⟩
  · intro x y h
    funext k
    have he : (x k : ℝ) * exp (-T) = (y k : ℝ) * exp (-T) :=
      congrArg (fun v : V => v k) h
    exact_mod_cast mul_right_cancel₀ (exp_pos _).ne' he
  · intro t ht
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem i (hp p hp').1
  intro t ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hw
  obtain ⟨_,hy,he⟩ := hp p hp'
  let a := scaledIndex T (i p.1)
  let c := scaledIndex T (i p.2)
  refine ⟨c,mem_image_of_mem _ (mem_image_of_mem i hy),?_⟩
  have hsub : M a + (M o + b - o) - c =
      (z p.2 - (o + c)) - M (z p.1 - (o + a)) := by
    rw [he,map_sub,map_add]
    abel
  change ‖M a + (M o + b - o) - c‖ ≤ _
  rw [hsub]
  have h1 : 1 ≤ exp (Q^4) := one_le_exp (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add (corner_norm o (z p.2) T)
    ((M.le_opNorm _).trans (mul_le_mul hM (corner_norm o (z p.1) T)
      (norm_nonneg _) (by positivity)))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ √d * exp (-T)), show 0 ≤ exp (Q ^ 4) * (√d * exp (-T)) by positivity]

/-- Derive both covers directly from two finite sets of actual matches
in the given coordinates. Count distinct occupied source cells for each
map, without a target degree assumption. The grid shift is arbitrary. -/
theorem thickGrid_covers_of_affine_pairs {ι : Type*} (S : Finset ι) (z : ι → V)
    (o : V) (T Q : ℝ) (M L : V →L[ℝ] V) (b c : V) (Y Z : Finset (ι × ι))
    (hQ : 100 ≤ Q) (hd₀ : 0 < d) (hd : (d : ℝ) ≤ 40 * Q^2) (hs : S.Nonempty)
    (hM : ‖M‖ ≤ 3 * exp (Q ^ 4)) (hL : ‖L‖ ≤ 3 * exp (Q ^ 4))
    (hD : ‖M-L‖ ≤ 1)
    (hp : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ S ∧ z p.2 = M (z p.1) + b)
    (hq : ∀ p ∈ Z, p.1 ∈ S ∧ p.2 ∈ S ∧ z p.2 = L (z p.1) + c) :
    let i := fun x => gridIndex o (exp (-T)) (z x)
    let X := S.image i
    let C := thickGrid X T
    ((X-X).card : ℝ) ≤ exp (Q^100/100) * X.card →
    (X.card : ℝ) ≤ exp (5 * Q^100) * (Y.image (fun p => i p.1)).card →
    (X.card : ℝ) ≤ exp (5 * Q^100) * (Z.image (fun p => i p.1)).card →
    ∃ A B : Finset V, (∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C) ∧
      (∀ x ∈ C, ∃ b ∈ B, (M-L) x - b ∈ C) ∧
      ((A.card ^ 2 * B.card : ℕ) : ℝ) ≤ exp (54 * Q^100) := by
  intro i X C hk hy hz
  let U := (Y.image fun p => i p.1).image (scaledIndex T)
  let W := (Z.image fun p => i p.1).image (scaledIndex T)
  obtain ⟨hu,ha,hm⟩ := matched_corners S z o T Q M b Y hM hp
  obtain ⟨hw,hb,hl⟩ := matched_corners S z o T Q L c Z hL hq
  have hu' : (X.card : ℝ) ≤ exp (5 * Q^100) * U.card := by unfold U; rw [hu]; exact hy
  have hw' : (X.card : ℝ) ≤ exp (5 * Q^100) * W.card := by unfold W; rw [hw]; exact hz
  have ne (P : Finset V) (h : (X.card : ℝ) ≤ exp (5 * Q^100) * P.card) : P.Nonempty := by
    have hx : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hs.image i))
    exact card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (hx.trans_le h) (exp_pos _).le))
  exact thickGrid_covers_of_matches X T U W M.toLinearMap L.toLinearMap
    (M o + b - o) (L o + c - o) hQ hd₀ hd hk (ne _ hu') (ne _ hw') ha hb hu' hw' hm hl
    (fun v => ((M-L).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hD))

end PriceEntropy

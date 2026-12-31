module

public import Application.ProgressionOrigin
public import Reusable.Analysis.ColoredWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long progressions from colored grid differences

Given the projection obstruction (8.4), a coloring with boundedly many
colors and a signed box condition yields a full-dimensional integer
progression in the doubled grid difference set. No covering of the grid
by a larger progression, short generators or contraction is needed.
-/

public section

open Finset Module Real WithLp
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin d → ℤ

private theorem color_radius {Q : ℝ} (hQ : 100 ≤ Q) :
    exp (-(Q ^ 5100)) + exp (-(Q ^ 5100)) < exp (-(Q ^ 5000)) / 2 := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h : 100 * Q ^ 5000 ≤ Q ^ 5100 := by
    apply (mul_le_mul_of_nonneg_right hQ (pow_nonneg (zero_le_one.trans hq) 5000)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hq (by decide)
  have hh : 4 < exp (Q ^ 5100 - Q ^ 5000) := by
    linarith only [h, one_le_pow₀ hq (n := 5000), add_one_le_exp (Q ^ 5100 - Q ^ 5000)]
  have he := mul_lt_mul_of_pos_right hh (exp_pos (-(Q ^ 5100)))
  rw [← exp_add, show Q ^ 5100 - Q ^ 5000 + -(Q ^ 5100) = -(Q ^ 5000) by ring] at he
  linarith only [he]

/-- Choose one pair of occupied labels of the same color for each real
coordinate. Their scaled differences give independent generators with
the width, size and containment bounds needed by the terminal Fourier
argument, for any common integer radius `N` between `d` and `2^b - 1`. -/
theorem exists_colored_progression (Z : Finset V) (o : V) {Q T : ℝ} {b N : ℕ}
    (c : I → Fin b → I) (hQ : 100 ≤ Q) (h : d + Q^5100 ≤ T) (hT : 8 ≤ T)
    (hd : d ≤ N) (hN : N < 2^b)
    (hz : ∀ v ∈ Z, ‖v‖ ≤ exp (T/2))
    (hX : ∀ v : V, ‖v‖ = 1 → ∀ S : Finset ℝ, (S.card : ℝ) ≤ exp (Q ^ 4000) →
      ∃ x ∈ Z, ∀ t ∈ S, exp (-(Q ^ 5000))/2 < |⟪v, x⟫ - t|) :
    let X := Z.image (fun v : V => gridIndex o (exp (-T)) v)
    let C := thickGrid X T
    ((X.image c).card : ℝ) ≤ exp (Q^4000) →
    (∀ (x y : Fin d → I) (n : Fin d → ℤ),
      (∀ i, x i ∈ X) → (∀ i, y i ∈ X) → (∀ i, c (x i) = c (y i)) →
      (∀ i, |n i| < (2 : ℤ)^b) → ∑ i, n i • (x i - y i) ∈ (2 : ℕ) • (X-X)) →
    ∃ β : Fin d → V, LinearIndependent ℝ β ∧
      (∀ i, (N : ℝ) * ‖β i‖ ≤ exp T) ∧
      (∀ u : V, ‖u‖ ≠ 0 → ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N : ℝ) * |⟪u, β i⟫|) ∧
      (∀ e : Fin d → ℤ, (∀ i, |e i| ≤ (N : ℤ)) → ∑ i, (e i : ℝ) • β i ∈ C + C) := by
  intro X C hc hbox
  have hclose (t) (ht : t ∈ Z) : ∃ x ∈ X, ‖t - (o + scaledIndex T x)‖ ≤ exp (-(Q ^ 5100)) :=
    ⟨_, mem_image_of_mem _ ht, corner_error o t h⟩
  have hwide (u : V) (hu : ‖u‖ = 1) (S : Finset ℝ) (hs : S.card ≤ (X.image c).card) :
      ∃ t ∈ Z, ∀ a ∈ S, exp (-(Q ^ 5100)) + exp (-(Q ^ 5100)) < |⟪u, t⟫ - a| := by
    obtain ⟨t,ht,ha⟩ := hX u hu S ((Nat.cast_le.mpr hs).trans hc)
    exact ⟨t, ht, fun a h' => (color_radius hQ).trans (ha a h')⟩
  obtain ⟨x,y,hxy,hli,hwidth⟩ := X.exists_wide_pairs_of_no_projected_cover Z (scaledIndex T) c o
    finrank_euclideanSpace_fin (exp_pos _) hclose hwide
  let β (i : Fin d) := scaledIndex T (x i) - scaledIndex T (y i)
  have hdiff := grid_diff Z o h hT hz
  let f : I →+ V :=
    { toFun := scaledIndex T
      map_zero' := by ext; simp [scaledIndex]
      map_add' := by intros; ext; simp [scaledIndex, add_mul] }
  have hsub (e : Fin d → ℤ) (he : ∀ i, |e i| ≤ (N : ℤ)) :
      ∃ p ∈ X-X, ∃ q ∈ X-X, ∑ i, (e i : ℝ) • β i = scaledIndex T p + scaledIndex T q := by
    have hr : (N : ℤ) < (2 : ℤ)^b := by exact_mod_cast hN
    have ht := hbox x y e (fun i => (hxy i).1) (fun i => (hxy i).2.1)
      (fun i => (hxy i).2.2) (fun i => (he i).trans_lt hr)
    rw [two_nsmul] at ht
    obtain ⟨p,hp,q,hq,heq⟩ := mem_add.mp ht
    refine ⟨p,hp,q,hq,?_⟩
    change ∑ i, (e i : ℝ) • (f (x i) - f (y i)) = f p + f q
    rw [← map_add, heq, map_sum]
    simp_rw [map_zsmul, map_sub, Int.cast_smul_eq_zsmul]
  refine ⟨β,hli,?_,?_,?_⟩
  · intro i
    let e (j : Fin d) : ℤ := if j = i then N else 0
    have he (j : Fin d) : |e j| ≤ (N : ℤ) := by
      unfold e
      split <;> simp
    obtain ⟨p,hp,q,hq,heq⟩ := hsub e he
    have hsum : ∑ j, (e j : ℝ) • β j = (N : ℝ) • β i := by
      rw [sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e,hj]
      · simp
    rw [hsum] at heq
    rw [← Real.norm_of_nonneg (Nat.cast_nonneg N), ← norm_smul, heq]
    exact (norm_add_le _ _).trans ((add_le_add (hdiff p hp).2 (hdiff q hq).2).trans_eq
      (add_halves _))
  · intro u hu
    have hp := (norm_nonneg u).lt_of_ne (Ne.symm hu)
    obtain ⟨i, hi⟩ := hwidth (‖u‖⁻¹ • u) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hu])
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
      ← mul_div_assoc, le_div_iff₀ hp] at hi
    exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (abs_nonneg _))⟩
  · intro e he
    obtain ⟨p,hp,q,hq,heq⟩ := hsub e he
    rw [heq]
    exact Set.add_mem_add (hdiff p hp).1 (hdiff q hq).1

end PriceEntropy

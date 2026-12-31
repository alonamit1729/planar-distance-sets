module

public import Application.LongProgression
public import Application.ProgressionWidth
public import Reusable.Order.GridOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the width bounds from a covering progression and (8.4)
-/

@[expose] public section

open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Scaled integer grid label. The origin is kept separate. -/
noncomputable def scaledIndex (T : ℝ) (b : Fin d → ℤ) : V :=
  toLp 2 fun k => (b k : ℝ) * exp (-T)

/-- The terminal grid spacing puts every point within the directional
error budget of its shifted lower corner. -/
theorem corner_error (o v : V) {Q T : ℝ} (h : d + Q^5100 ≤ T) :
    ‖v - (o + scaledIndex T (gridIndex o (exp (-T)) v))‖ ≤ exp (-(Q^5100)) := by
  let w := v - (o + scaledIndex T (gridIndex o (exp (-T)) v))
  have hsum : ∑ k, PiLp.single 2 (β := fun _ : Fin d => ℝ) k (w k) = w := by ext k; simp
  have hi (k : Fin d) : ‖PiLp.single 2 (β := fun _ : Fin d => ℝ) k (w k)‖ ≤ exp (-T) := by
    have hu := (gridIndex_eq_iff (a := o.ofLp) (v := v.ofLp) (exp_pos (-T))).mp rfl k
    rw [PiLp.norm_single,Real.norm_eq_abs]
    change |v k - (o k + gridIndex o (exp (-T)) v k * exp (-T))| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith only [hu.2]
  have hs := norm_sum_le univ (fun k => PiLp.single 2 (β := fun _ : Fin d => ℝ) k (w k))
  rw [hsum] at hs
  refine (hs.trans (sum_le_sum (fun k _ => hi k))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp d)) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [h]

/-- A difference of occupied labels, scaled to the terminal grid,
belongs to its thickening and has norm at most half the outer budget. -/
theorem grid_diff (Z : Finset V) (o : V) {Q T : ℝ} (h : d + Q^5100 ≤ T)
    (hT : 8 ≤ T) (hz : ∀ v ∈ Z, ‖v‖ ≤ exp (T/2)) :
    let X := Z.image (fun v : V => gridIndex o (exp (-T)) v)
    ∀ b ∈ X - X, scaledIndex T b ∈ thickGrid X T ∧ ‖scaledIndex T b‖ ≤ exp T / 2 := by
  intro X b hb
  constructor
  · refine ⟨b,hb,?_⟩
    change ‖scaledIndex T b - scaledIndex T b‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  have h' (a) (ha : a ∈ X) : ‖o + scaledIndex T a‖ ≤ 2 * exp (T/2) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have ht : exp (-(Q^5100)) ≤ exp (T/2) := exp_le_exp.mpr (by
      linarith only [hT,show 0 ≤ Q ^ 5100 by positivity])
    exact le_trans (norm_le_norm_sub_add _ x) (by
      rw [norm_sub_rev]
      linarith only [corner_error o x h,hz x hx,ht])
  obtain ⟨a,ha,b,hb₁,rfl⟩ := mem_sub.mp hb
  have he : scaledIndex T (a-b) = (o + scaledIndex T a) - (o + scaledIndex T b) := by
    ext i
    simp [scaledIndex,sub_mul]
  rw [he]
  have h8 : 8 ≤ exp (T/2) := by
    have h₃ : 3 ≤ exp (T/4) := by linarith only [hT,add_one_le_exp (T/4)]
    rw [show T/2 = T/4 + T/4 by ring,exp_add]
    nlinarith only [h₃]
  have h9 : 8 * exp (T/2) ≤ exp T := by
    refine (mul_le_mul_of_nonneg_right h8 (exp_pos _).le).trans_eq ?_
    rw [← exp_add,add_halves]
  exact (norm_sub_le _ _).trans (by linarith only [h' a ha,h' b hb₁,h9])

/-- Build the long-progression input of the discrete (8.8) proof.
Use (8.4) on the actual unrounded points. The generators can have
collisions and the reference grid can have an arbitrary shift. -/
theorem LongProgression.of_projected_obstruction (Z : Finset V) (o : V)
    {Q T M : ℝ} {k l m : ℕ} (D : V ≃L[ℝ] V) (A B : Finset V)
    (a : Fin m → V) (s : Fin l → ℕ) (γ : Fin l → V) (N : Fin k → ℕ) (β : Fin k → V)
    (hQ : 100 ≤ Q) (h : d + Q^5100 ≤ T) (hT : 8 ≤ T)
    (hz : ∀ v ∈ Z, ‖v‖ ≤ exp (T/2))
    (hX : ∀ v : V, ‖v‖ = 1 → ∀ S : Finset ℝ, (S.card : ℝ) ≤ exp (Q ^ 4000) →
      ∃ x ∈ Z, ∀ t ∈ S, exp (-(Q ^ 5000))/2 < |⟪v, x⟫ - t|)
    (hD : ‖D.toContinuousLinearMap‖ ≤ exp (-(Q^2000)))
    (hR : ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^2010))
    (ha : (m : ℝ) ≤ exp (Q ^ 700)) (hl : (l : ℝ) ≤ Q ^ 700) (hk : (k : ℝ) ≤ Q ^ 700)
    (hs : ∀ i, (s i : ℝ) ≤ exp (Q ^ 2200)) (hN : ∀ i, exp (Q ^ 2200) ≤ N i)
    (hn : ((A.card ^ 2 * B.card : ℕ) : ℝ) ≤ exp (M * Q ^ 100)) :
    let X := Z.image (fun v : V => gridIndex o (exp (-T)) v)
    let C := thickGrid X T
    (∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C) →
    (∀ x ∈ C, ∃ b ∈ B, D x - b ∈ C) →
    (∀ b ∈ X, ∃ y : Fin m, ∃ t : Fin l → ℤ, ∃ c : Fin k → ℝ,
      (∀ i, |t i| ≤ 2 * (s i : ℤ)) ∧ (∀ i, |c i| ≤ 2 * (N i : ℝ)) ∧
      scaledIndex T b = a y + (∑ i, (t i : ℝ) • γ i) + ∑ i, c i • β i) →
    (∀ e : Fin k → ℤ, (∀ i, |e i| ≤ N i) → ∃ b ∈ X - X, ∃ b' ∈ X - X,
      ∑ i, (e i : ℝ) • β i = scaledIndex T b + scaledIndex T b') →
    LongProgression X Q T M := by
  classical
  intro X C hA hB hcov hsub
  have hdiff := grid_diff Z o h hT hz
  refine ⟨k,N,β,D,A,B,hk,hD,hR,hN,?_,?_,?_,hA,hB,hn⟩
  · intro i
    let e (j : Fin k) : ℤ := if j = i then N j else 0
    have he (j : Fin k) : |e j| ≤ (N j : ℤ) := by
      unfold e
      split <;> simp
    obtain ⟨b,hb,b',hb',heq⟩ := hsub e he
    have hsum : ∑ j, (e j : ℝ) • β j = (N i : ℝ) • β i := by
      rw [sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e,hj]
      · simp
    rw [hsum] at heq
    rw [← Real.norm_of_nonneg (Nat.cast_nonneg (N i)),← norm_smul,heq]
    exact (norm_add_le _ _).trans ((add_le_add (hdiff b hb).2 (hdiff b' hb').2).trans_eq
      (add_halves _))
  · refine long_width_of_no_cover (Z : Set V) (fun y => o + a y) N β s γ hQ
      (by simpa using ha) (by simpa using hl) (by simpa using hk) hs ?_ hX
    intro x hx
    obtain ⟨y,t,c,ht,hc,he⟩ := hcov (gridIndex o (exp (-T)) x) (mem_image_of_mem _ hx)
    refine ⟨y,t,c,ht,hc,?_⟩
    have h₀ := corner_error o x h
    rwa [he,← add_assoc,← add_assoc] at h₀
  · intro e he
    obtain ⟨b,hb,b',hb',heq⟩ := hsub e he
    rw [heq]
    exact Set.add_mem_add (hdiff b hb).1 (hdiff b' hb').1

end PriceEntropy

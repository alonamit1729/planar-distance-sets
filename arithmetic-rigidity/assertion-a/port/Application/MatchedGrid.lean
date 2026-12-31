module

public import Application.ProgressionOrigin
public import Reusable.Combinatorics.AffineCovers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Deriving the one-step covers in §8.5 directly from rich approximate matches
-/

public section

open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem cover_exponent {Q ρ : ℝ} (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q^2)
    (hr : 0 < ρ) :
    (exp (Q ^ 100 / 100) * exp (5 * Q ^ 100)) ^ 4 *
      (exp (Q ^ 100 / 100)^9 * (1 + 4 * (2 * ρ + 8 * (ρ * exp (Q ^ 4))) / ρ)^d)^3 ≤
      exp (54 * Q ^ 100) := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h₁ : 41 ≤ exp (Q^4) := by
    linarith only [hQ,le_self_pow₀ hq (by decide : 4 ≠ 0),add_one_le_exp (Q^4)]
  have h₂ : 1 + 4 * (2 * ρ + 8 * (ρ * exp (Q ^ 4))) / ρ ≤ exp (2 * Q ^ 4) := by
    rw [show 1 + 4 * (2 * ρ + 8 * (ρ * exp (Q ^ 4))) / ρ = 9 + 32 * exp (Q^4) by
      field_simp; ring,two_mul,exp_add]
    nlinarith only [h₁]
  have h₃ : d * (2 * Q ^ 4) ≤ Q ^ 100 := by
    calc
      _ ≤ (40 * Q^2) * (2 * Q^4) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 80 * Q^6 := by ring
      _ ≤ Q * Q^6 := mul_le_mul_of_nonneg_right (by linarith only [hQ]) (by positivity)
      _ = Q^7 := by rw [pow_succ' Q 6]
      _ ≤ Q^100 := pow_le_pow_right₀ hq (by decide)
  have h₄ := (pow_le_pow_left₀ (by positivity) h₂ d).trans
    (show exp (2 * Q ^ 4) ^ d ≤ exp (Q^100) by rw [← exp_nat_mul,exp_le_exp]; exact h₃)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₄
      (by positivity : 0 ≤ exp (Q ^ 100 / 100)^9)) 3)
    (by positivity : 0 ≤ (exp (Q ^ 100 / 100) * exp (5 * Q ^ 100))^4)).trans ?_
  rw [← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [show 0 ≤ Q^100 by positivity]

private theorem scaled_diff (X : Finset (Fin d → ℤ)) (T : ℝ) :
    X.image (scaledIndex T) - X.image (scaledIndex T) = (X-X).image (scaledIndex T) := by
  have hs (a b : Fin d → ℤ) : scaledIndex T (a-b) = scaledIndex T a - scaledIndex T b := by
    ext i
    simp [scaledIndex,sub_mul]
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,sub_mem_sub ha hb,hs a b⟩
  · intro hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_sub.mp hb
    rw [hs]
    exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hc)

/-- The one-step covers required by the long progression construction.
The two source sets of matched corners may differ. Their images need
no lower cardinality bound and neither individual map needs an inverse. -/
theorem thickGrid_covers_of_matches (X : Finset (Fin d → ℤ)) (T : ℝ)
    (Y Z : Finset V) (M L : V →ₗ[ℝ] V) (b c : V) {Q : ℝ}
    (hQ : 100 ≤ Q) (hd₀ : 0 < d) (hd : (d : ℝ) ≤ 40 * Q^2)
    (hk : ((X-X).card : ℝ) ≤ exp (Q^100/100) * X.card) :
    let P := X.image (scaledIndex T)
    let ρ := 10 * √d * exp (-T)
    let C := thickGrid X T
    Y.Nonempty → Z.Nonempty → Y ⊆ P → Z ⊆ P →
    (X.card : ℝ) ≤ exp (5 * Q^100) * Y.card →
    (X.card : ℝ) ≤ exp (5 * Q^100) * Z.card →
    (∀ y ∈ Y, ∃ x ∈ P, ‖M y + b - x‖ ≤ ρ * exp (Q^4)) →
    (∀ z ∈ Z, ∃ x ∈ P, ‖L z + c - x‖ ≤ ρ * exp (Q^4)) →
    (∀ v, ‖(M-L) v‖ ≤ ‖v‖) →
    ∃ A B : Finset V, (∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C) ∧
      (∀ x ∈ C, ∃ b ∈ B, (M-L) x - b ∈ C) ∧
      ((A.card ^ 2 * B.card : ℕ) : ℝ) ≤ exp (54 * Q^100) := by
  classical
  intro P ρ C hY hZ hy hz h₁ h₂ hm hl hD
  have hp : P.card = X.card := by
    refine card_image_of_injective _ ?_
    intro x y h
    funext i
    have he : (x i : ℝ) * exp (-T) = (y i : ℝ) * exp (-T) :=
      congrArg (fun v : V => v i) h
    exact_mod_cast mul_right_cancel₀ (exp_pos _).ne' he
  have hi : ((P-P).card : ℝ) ≤ exp (Q^100/100) * P.card := by
    rw [hp,show P-P = _ from scaled_diff X T]
    exact (Nat.cast_le.mpr card_image_le).trans hk
  have hr : 0 < ρ := by unfold ρ; positivity
  have he : P.thickDifference ρ = C := by
    ext v
    change (∃ a ∈ P-P, ‖v-a‖ ≤ ρ) ↔ ∃ u ∈ X-X, ‖v - scaledIndex T u‖ ≤ ρ
    rw [show P-P = _ from scaled_diff X T]
    simp
  rw [← hp] at h₁ h₂
  obtain ⟨A,B,ha,hb,hc⟩ := exists_thickDifference_covers P Y Z M L b c hY hZ hy hz
    hi h₁ h₂ hr (by positivity : 0 ≤ ρ * exp (Q ^ 4)) hm hl hD
  rw [he] at ha hb
  exact ⟨A,B,ha,hb,hc.trans (by rw [finrank_euclideanSpace_fin]; exact cover_exponent hQ hd hr)⟩

end PriceEntropy

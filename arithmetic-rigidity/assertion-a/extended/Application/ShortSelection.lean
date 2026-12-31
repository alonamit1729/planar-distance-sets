module

public import Application.RotationBlockMixed
public import Reusable.Analysis.ProjectionNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a shorter-scale contraction by coding the multiplier tuple

Use the maximum norm on complex tuples. The same mesh works for each
coordinate and is counted in real dimension twice the number of coordinates.
-/

public section

open Real Finset Module
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

private theorem mesh_size_bound {H : ℝ} (hH : 1 ≤ H) (j : ℕ) :
    (1 + 4 * exp H / exp (-(2 * H))) ^ (j * 2) ≤ exp (30 * j * H) := by
  have h₁ : 1 ≤ exp (3 * H) := one_le_exp (by linarith only [hH])
  have h₂ : 5 ≤ exp (12 * H) := by linarith only [hH, add_one_le_exp (12 * H)]
  have h₃ : 1 + 4 * exp H / exp (-(2 * H)) ≤ exp (15 * H) := by
    rw [mul_div_assoc, ← exp_sub, show H - -(2 * H) = 3 * H by ring,
      show 15 * H = 12 * H + 3 * H by ring, exp_add]
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (exp_pos (3 * H)).le]
  refine (pow_le_pow_left₀ (by positivity) h₃ _).trans_eq ?_
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring

/-- One mesh for a finite list of original complex multipliers. Its
size depends only on the list length and the exponent controlling the
modulus and desired diameter, even when comparisons repeat a motion. -/
theorem exists_multiplier_mesh {ρ γ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    (motion : ρ → γ) (m : ι → γ → ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hm : ∀ i a, ‖m i (motion a)‖ ≤ exp H) :
    ∃ key : ρ → ρ, ((univ.image key).card : ℝ) ≤ exp (30 * Fintype.card ι * H) ∧
      ∀ a b, key a = key b → ∀ i,
        ‖m i (motion a) - m i (motion b)‖ ≤ exp (-(2 * H)) := by
  let x (a : ρ) : ι → ℂ := fun i => m i (motion a)
  have hx (a : ρ) : ‖x a‖ ≤ exp H :=
    (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr (fun i => hm i a)
  obtain ⟨key, hkey, _, hcell⟩ := Metric.exists_code_of_norm_le x (exp_pos _).le
    (exp_pos (-(2 * H))) hx
  have hdim : finrank ℝ (ι → ℂ) = Fintype.card ι * 2 := by
    simp only [finrank_pi_fintype, finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin,
      sum_const, card_univ, smul_eq_mul]
  rw [hdim] at hkey
  refine ⟨key, hkey.trans (mesh_size_bound hH _), ?_⟩
  intro a b he i
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist (x a) (x b) i).trans (hcell a b he)

/-- The shorter contraction estimate from prescribed-disk counts
on the comparison population. The map to the motion labels need not
be injective. Only multipliers of realized motions enter the bounds.
The same two comparisons furnish the map and its inverse estimates. -/
theorem exists_short_contraction {K : ℕ → Type} [∀ n, RCLike (K n)] {L : ℕ}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {ι Y γ : Type} [Fintype ι] [Nonempty ι]
    {W G R : ℝ} (motion : ρ → γ) (m : ι → γ → ℂ)
    (p : ∀ n, PointBlock (K n) Y γ W)
    (M N E : γ → TangentSum K L →L[ℝ] TangentSum K L)
    {A T : ℝ} {B : ℕ}
    (hW : 100 ≤ W) (hm : ∀ i a, ‖m i (motion a)‖ ≤ exp (W ^ 4))
    (hsize : exp (30 * Fintype.card ι * W ^ 300) * Fintype.card ι * B < (Fintype.card ρ : ℝ))
    (hcount : ∀ a : ρ, ∀ i,
      (univ.filter fun b => ‖m i (motion a) - m i (motion b)‖ < exp (-G)).card ≤ B)
    (hp : ∀ i : Fin L, MultiplierChart m W R (p i))
    (hG : 2 * W ^ 300 ≤ G) (hR : 2 * (G + 3) ≤ R) (hJ : G + 2 ≤ W ^ 310)
    (hA : G + 4 ≤ A / 2) (hT : G + 4 ≤ 10 * T)
    (hM : ∀ t, M t = comparisonSlope p L t + N t + E t)
    (hN : ∀ t, ‖N t‖ ≤ exp (-(A / 2))) (hE : ∀ t, ‖E t‖ ≤ exp (-(10 * T))) :
    ∃ a b : ρ, ∃ e : TangentSum K L ≃L[ℝ] TangentSum K L,
      e.toContinuousLinearMap = M (motion a) - M (motion b) ∧
      ‖M (motion a) - M (motion b)‖ ≤ exp (-(W ^ 300)) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ exp (W ^ 310) := by
  have hw : 1 ≤ W := by linarith only [hW]
  have hH : 3 ≤ W ^ 300 := le_trans (by linarith only [hW] : 3 ≤ W)
    (le_self_pow₀ hw (by decide))
  obtain ⟨key, hkey, hcell⟩ := exists_multiplier_mesh motion m (one_le_pow₀ hw (n := 300))
    (fun i a => (hm i a).trans (exp_le_exp.mpr (pow_le_pow_right₀ hw (by decide : 4 ≤ 300))))
  have hn : (univ.image key).card * (Fintype.card ι * B) < (univ : Finset ρ).card := by
    rw [card_univ, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) hsize
  obtain ⟨a, _, b, _, _, _, hgap⟩ := exists_separated_motions univ motion m key hn
    (fun a _ b _ he i => (hcell a b he i).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1 : ℝ) ≤ 2)))
    (fun a _ i => hcount a i)
  exact ⟨a,b,exists_contracting_difference_bound p (motion a) (motion b) M N E
    hH hG hJ hA hT hM hN hE (fun i => (hp i).gap _ _ hG hR hgap)⟩

end PriceEntropy

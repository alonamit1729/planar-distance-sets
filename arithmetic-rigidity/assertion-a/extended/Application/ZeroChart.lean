module

public import Application.ChartStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The empty prefix of the embedding list

The common-coordinate sample itself serves as the unique cell before
the first extension. The disk condition quantifies over an empty set
of unit rows.
-/

public section

open Finset Real
namespace PriceEntropy

/-- A zero-dimensional chart on any half-size sample satisfies all
the grid and action requirements, independently of the motion family. -/
theorem zero_chart_stage {Y ι : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y → ℂ) (L : ℝ) (J : Finset (ℂ × ℂ)) (V : ι → Y → ℂ) (r : ι → ↥J → ℂ)
    (S : Finset Y) (G : Finset ↥J) (idx : Fin 0 → ι)
    (hL : 1 ≤ L) (hw : 1 ≤ log L) (hn : 2 ≤ (Fintype.card Y:ℝ))
    (hs : (Fintype.card Y:ℝ) ≤ 2*S.card) : ChartStage z L J V r S G idx := by
  let f : Y → Fin 0 × Bool → ℤ := fun _ => 0
  have hS : S.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hn,hs]))
  have hX : (S.image f).card = 1 := by rw [image_const hS, card_singleton]
  have hF (i : Fin 0 × Bool → ℤ) : (S.filter fun y => f y = i) = S :=
    filter_true_of_mem fun _ _ => Subsingleton.elim _ _
  have hW : 1 ≤ (log L)^100 := one_le_pow₀ hw
  have he : 1 ≤ exp ((log L)^100/100) := one_le_exp (by positivity)
  have hl := zero_lt_one.trans_le hL
  have hz (x : Fin 0 → ℂ) : ‖x‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim _ _)
  refine ⟨S,f,Subset.refl _,hS.image f,?_,?_,?_,?_,ContinuousLinearEquiv.refl ℂ _,0,
    fun _ => 0,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hX, Nat.cast_one]
    exact one_le_exp (by positivity)
  · intro i _
    rw [hF, hX, Nat.cast_one, mul_one]
    exact (Nat.cast_le.mpr (card_le_univ S)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) he)
  · intro i _
    rw [hF, hX, Nat.cast_one, mul_one, neg_mul, exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _), mul_comm]
    exact hs.trans (mul_le_mul_of_nonneg_right (by
      linarith only [hW, add_one_le_exp (10*(log L)^100)]) (Nat.cast_nonneg _))
  · intro j _ i _
    exact le_trans (b := (1:ℝ)) (by exact_mod_cast card_le_one_of_subsingleton _) he
  · intro i
    exact Fin.elim0 i
  · intro x _
    rw [hz]
    exact zero_le_one
  · intro x y _
    rw [hz]
    positivity
  · intro g hg
    have hg₀ : g = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      rw [Subsingleton.elim x (0 : Fin 0 → ℂ), map_zero]
      rfl
    rw [hg₀, norm_zero] at hg
    exact (zero_ne_one hg).elim
  · intro j _
    rw [norm_zero]
    exact (exp_pos _).le
  · intro j _ x
    exact Subsingleton.elim _ _
  · intro j _
    exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩

end PriceEntropy

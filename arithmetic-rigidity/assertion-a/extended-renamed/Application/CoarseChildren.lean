module

public import Application.CoarseLine
public import Reusable.Combinatorics.DyadicParent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One system of parents and uniform child bounds for §6.2

The retained points and the parent scale are independent of the later
choice of the slope precision. All point counts include multiplicities.
-/

public section

open Real Filter Finset
open scoped Pointwise
namespace PriceEntropy

private theorem refinement_budget {C L : ℝ} {m : ℕ} (hL : 0 < L)
    (hw : 100 ≤ log L) (hC : 9*C ≤ log L)
    (hm : log L ^ 3 ≤ (m : ℝ)) :
    576 * (L^C)^9 ≤ exp (-(m:ℝ)/4) * exp (-(log L)^2) * (2:ℝ)^m := by
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_rpow hL,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_exp,log_pow]
  push_cast
  have h₁ : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hw₀ : 0 ≤ log L := by linarith only [hw]
  have h₂ := mul_self_le_mul_self (by norm_num) hw
  linarith only [h₂,hm,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 576),
    mul_le_mul_of_nonneg_right hw (sq_nonneg (log L)),
    mul_le_mul_of_nonneg_right hC hw₀,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m)]

private theorem child_cost {W K δ η a b p v z : ℝ}
    (hW : 0 ≤ W) (hη : 0 ≤ η)
    (ha : 0 < a) (hp : 0 < p) (hz : 0 ≤ z)
    (hc : 576 * K^9 ≤ η * δ * p)
    (hg : p * a ≤ K^6 * b * 4 * 9 * 4)
    (hu : z * b ≤ W * K * K^2 * 4)
    (hl : W * δ / a ≤ v) : z ≤ η * v := by
  have hl' := (div_le_iff₀ ha).mp hl
  apply (mul_le_mul_iff_left₀ (mul_pos hp ha)).mp
  calc
    z * (p*a) ≤ z * (K^6 * b * 4 * 9 * 4) := mul_le_mul_of_nonneg_left hg hz
    _ = z*b * (K^6 * 144) := by ring
    _ ≤ W*K*K^2*4 * (K^6 * 144) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = W * (576*K^9) := by ring
    _ ≤ W * (η * δ * p) := mul_le_mul_of_nonneg_left hc hW
    _ = η * p * (W * δ) := by ring
    _ ≤ η * p * (v * a) := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = η * v * (p*a) := by ring

private theorem refines {L : ℝ} {m M : ℕ} (hL : 1 ≤ L) (hM : 0 < M)
    (hm : (m : ℝ) ≤ L^(19/1000:ℝ)) (hs : L^(1/40:ℝ) ≤ log M) : 2^m ≤ M := by
  have hx : (m : ℝ) * log 2 ≤ log M := by
    refine (mul_le_of_le_one_right (Nat.cast_nonneg m)
      (by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])).trans ?_
    exact hm.trans ((rpow_le_rpow_of_exponent_le hL (by norm_num)).trans hs)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity) (by positivity),log_pow]
  exact hx

/-- At the coarse label exponent 0.08, the population and small
difference hypotheses alone give one family of retained parents and
the child estimate simultaneously for every prescribed integer depth.
The underlying points need not have distinct labels. -/
theorem eventually_coarse_children (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {α : Type*} [DecidableEq α] (E : Finset α) (z : α → Fin 2 → ℤ)
      (n : ℝ), let X := E.image z
      E.Nonempty → 0 ≤ n →
      |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
      ((X-X).card : ℝ) ≤ L ^ C * X.card →
      (∀ u ∈ X, ((E.filter fun x => z x = u).card : ℝ) * X.card ≤ n * L^C) →
      ∃ D : ℕ, ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ n * exp (-(log L)^2) ∧
        ∀ m : ℕ, log L ^ 3 ≤ (m : ℝ) → (m : ℝ) ≤ L^(19/1000:ℝ) → m ≤ D ∧
        ∀ x ∈ A, ((A.filter fun y => Int.gridIndex (2^(D-m)) (z y) =
            Int.gridIndex (2^(D-m)) (z x)).card : ℝ) ≤
          exp (-(m:ℝ)/4) * (A.filter fun y => Int.gridIndex (2^D) (z y) =
            Int.gridIndex (2^D) (z x)).card := by
  filter_upwards [eventually_coarse_line C, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max 100 (9*C)))] with L h hL hW
  intro α _ E z n X hE hn hs hk hf
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨v,hv,M,hM,hl⟩ := h X hs hk
  have hm : 1 < M := by
    have hp := lt_of_lt_of_le (rpow_pos_of_pos hL₀ (1/40 : ℝ)) hM
    by_contra! he
    rcases Nat.eq_zero_or_pos M with he'|he'
    · simp [he'] at hp
    have h1 : M = 1 := by omega
    simp [h1] at hp
  obtain ⟨D,hD⟩ := exists_gridIndex_parent X (hE.image z) hk v hv hm hl
  let q := Int.gridIndex (ι := Fin 2) (2^D)
  let f := q ∘ z
  let a : ℝ := (X.image q).card
  have hq : E.image f = X.image q := image_image.symm
  have ha : 0 < a := Nat.cast_pos.mpr (card_pos.mpr ((hE.image z).image q))
  let τ := n * exp (-(log L)^2) / a
  obtain ⟨A,hA,he,hp⟩ := exists_subset_large_fibers E f
    (by unfold τ; positivity : 0 ≤ τ)
  refine ⟨D,A,hA,he.trans ?_,?_⟩
  · rw [hq]
    exact le_of_eq (mul_div_cancel₀ _ ha.ne')
  intro m hm' hms
  obtain ⟨hmd,hg⟩ := hD m (refines hL (by omega) hms hM)
  rw [Fintype.card_fin] at hg
  rw [show (2:ℝ)^2 = 4 by norm_num,show (3:ℝ)^2 = 9 by norm_num] at hg
  refine ⟨hmd,fun x hx => ?_⟩
  let u := Int.gridIndex (2^(D-m)) (z x)
  let Y := E.filter fun y => Int.gridIndex (2^(D-m)) (z y) = u
  have hu := card_gridFiber_mul_le E z (s := 2^(D-m)) (by positivity) hE
    (by positivity : 0 ≤ n * L^C) u hk hf
  rw [Fintype.card_fin,show (2:ℝ)^2 = 4 by norm_num] at hu
  have hsub : (A.filter fun y => Int.gridIndex (2^(D-m)) (z y) = u) ⊆ Y :=
    filter_subset_filter _ hA
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  exact child_cost hn (exp_pos _).le ha (by positivity) (Nat.cast_nonneg _)
    (refinement_budget hL₀ ((le_max_left _ _).trans hW)
      ((le_max_right _ _).trans hW) hm') hg hu (hp x hx)

end PriceEntropy

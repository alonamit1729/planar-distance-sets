module

public import Reusable.Analysis.GridLogCount
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Application.CoordinateSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform grid counts in the degree obstruction

Start from the point norm bound in §8.3. Both regimes of §8 give the
required initial label cost and last-level log cardinality. Rounding
the terminal scale also gives the required overlap with the reference
cells. The shifts of the two grids may be unrelated.
-/

public section

namespace PriceEntropy
open Filter Real Finset Module

private theorem initial_count_cost {M d r A Q : ℝ} (hM : 6400 ≤ M)
    (hd : d ≤ 4 * r) (hr : r ≤ 10 * Q ^ 2) (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hd₀ : 0 ≤ d) :
    d * (log 4 + (10 * r * A + 0)) ≤ M * (Q ^ 100 + Q ^ 4 * A) := by
  have hr' : 10 * r ≤ 100 * Q ^ 2 := by linarith only [hr]
  have h₁ : log 4 + (10 * r * A + 0) ≤ 3 + 100 * Q ^ 2 * A := by
    linarith only [mul_le_mul_of_nonneg_right hr' hA,
      log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have h₂ : d ≤ 40 * Q ^ 2 := by linarith only [hd,hr]
  calc
    _ ≤ 40 * Q ^ 2 * (3 + 100 * Q ^ 2 * A) :=
      (mul_le_mul_of_nonneg_left h₁ hd₀).trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = 120 * Q ^ 2 + 4000 * (Q ^ 4 * A) := by ring
    _ ≤ 6400 * (Q ^ 100 + Q ^ 4 * A) := by
      linarith only [pow_le_pow_right₀ hQ (show 2 ≤ 100 by decide),
        sq_nonneg Q, show 0 ≤ Q ^ 4 * A by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)

private theorem overlap_cost {M d r J Q : ℝ} (hM : 6400 ≤ M)
    (hd : d ≤ 4 * r) (hr : r ≤ 10 * Q ^ 2) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (hJ' : J ≤ 2 * Q ^ 12) :
    d * (2 * J + log 3) ≤ M * Q ^ 100 := by
  have h₁ : 2 * J + log 3 ≤ 8 * Q ^ 12 := by
    linarith only [hJ,hJ',log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h₂ : d ≤ 40 * Q ^ 2 := by linarith only [hd,hr]
  calc
    _ ≤ 40 * Q ^ 2 * (8 * Q ^ 12) :=
      mul_le_mul h₂ h₁ (by linarith only [hJ, log_nonneg (by norm_num : (1 : ℝ) ≤ 3)])
        (by positivity)
    _ = 320 * Q ^ 14 := by ring
    _ ≤ _ := mul_le_mul (by linarith only [hM]) (pow_le_pow_right₀ hQ (by decide))
      (by positivity) (by linarith only [hM])

private theorem last_count_cost {L d r A J T t : ℝ} (hL : 1 ≤ L)
    (hsmall : 200 * log L ^ 2 ≤ L ^ (1/2000 : ℝ))
    (hd : d ≤ 4 * r) (hr : r ≤ 10 * log L ^ 2)
    (hT : t ≤ T) (hJ : 1 ≤ J) (ht : 2 * J ≤ T)
    (hsize : 10 * r * A ≤ T) (hT' : T ≤ L ^ (1/1000 : ℝ)) (hd₀ : 0 ≤ d) :
    d * (log 4 + (10 * r * A + t)) ≤ L ^ (3/2000 : ℝ) := by
  have h₁ : log 4 + (10 * r * A + t) ≤ 5 * T := by
    linarith only [hsize,hT,hJ,ht, log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have h₂ : d * 5 ≤ 200 * log L ^ 2 := by linarith only [hd,hr]
  calc
    _ ≤ d * (5 * T) := mul_le_mul_of_nonneg_left h₁ hd₀
    _ = d * 5 * T := (mul_assoc ..).symm
    _ ≤ L ^ (1/2000 : ℝ) * L ^ (1/1000 : ℝ) :=
      mul_le_mul (h₂.trans hsmall) hT' (by linarith only [hJ,ht])
        (rpow_nonneg (zero_le_one.trans hL) _)
    _ = _ := by
      rw [← rpow_add (zero_lt_one.trans_le hL)]
      norm_num

/-- Three of the numerical inputs to the degree contradiction for actual
endpoint coordinates. The threshold is independent of the set, the frame
and both shifts. The count lower bound and the occupancy cap in the
reference grid are separate inputs. -/
theorem eventually_degree_point_counts (M : ℝ) (hM : 6400 ≤ M) :
    ∀ᶠ L₀ : ℝ in atTop, let Q := log L₀
      ∀ {r : ℕ} {Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] (S : Finset Y) (z : Y → E)
        (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
        (o a : Fin (finrank ℝ E) → ℝ) (steps : ℕ) {T A J : ℝ},
        (finrank ℝ E : ℝ) ≤ 4 * r → (r : ℝ) ≤ 10 * Q ^ 2 → 1 ≤ J → J ≤ 2 * Q ^ 12 →
        2 * steps * J ≤ T → T ≤ 2 * ((steps : ℝ) + 1) * J →
        ((A = L₀ ^ (3/10000 : ℝ) ∧ T = L₀ ^ (1/1000 : ℝ)) ∨
          (A = Q ^ 3000 ∧ T = L₀ ^ (1/20000 : ℝ))) →
        (∀ x ∈ S, ‖z x‖ ≤ exp (10 * r * A)) →
        let level := fun (h : ℕ) x => gridIndex o (exp (-(2 * (h : ℝ) * J))) (e (z x))
        let cell := fun x => gridIndex a (exp (-T)) (e (z x))
        (∀ b, (((S.filter fun x => level steps x = b).image cell).card : ℝ) ≤ exp (M * Q ^ 100)) ∧
        log ((S.image (level 0)).card : ℝ) ≤ M * (Q ^ 100 + Q ^ 4 * A) ∧
        log ((S.image (level steps)).card : ℝ) ≤ L₀ ^ (3/2000 : ℝ) := by
  have ho := isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/2000)
  have h₂ : (0 : ℝ) < 200 := by norm_num
  filter_upwards [eventually_coordinate_size, eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), ho.bound (inv_pos.mpr h₂)]
    with L₀ hsize hL hQ h
  intro Q r Y E _ _ _ S z e o a steps T A J hd hr hJ hJ' hT hT' hc hz level cell
  have hsmall : 200 * log L₀ ^ 2 ≤ L₀ ^ (1/2000 : ℝ) := by
    rw [rpow_natCast, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hL) _)] at h
    exact (le_inv_mul_iff₀ h₂).mp h
  have hA : 0 ≤ A := by
    rcases hc with (⟨rfl,_⟩ | ⟨rfl,_⟩)
    · exact rpow_nonneg (zero_le_one.trans hL) _
    · exact pow_nonneg (zero_le_one.trans hQ) _
  have hT₀ : T ≤ L₀ ^ (1/1000 : ℝ) := by
    rcases hc with (⟨_,rfl⟩ | ⟨_,rfl⟩)
    · exact le_rfl
    · exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  obtain ⟨h₁,hs,_,_,_,ht⟩ := hsize r (Q ^ 12) A T hr le_rfl
    (by linarith only [show 0 ≤ Q ^ 12 by positivity]) hc
  let v (x : Y) := (e (z x)).ofLp
  have hv (x : Y) (hx : x ∈ S) (i) : |v x i| ≤ exp (10 * r * A) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (e (z x)) i).trans ((e.norm_map _).le.trans (hz x hx))
  have hj := zero_le_one.trans hJ
  have hb (j : ℕ) : log ((S.image (level j)).card : ℝ) ≤
      (finrank ℝ E : ℝ) * (log 4 + (10 * r * A + 2 * j * J)) := by
    simpa only [Fintype.card_fin] using log_card_image_gridIndex_le S v o
      (T := 2 * j * J) (by positivity) hv
  refine ⟨fun b => ?_, ?_, (hb steps).trans
    (last_count_cost hL hsmall hd hr hT h₁ ht hs hT₀ (Nat.cast_nonneg _))⟩
  · have hratio : exp (-(2 * steps * J)) / exp (-T) ≤ exp (2 * J) := by
      rw [← exp_sub, exp_le_exp]
      linarith only [hT']
    refine (card_image_gridIndex_filter_le S v a o (exp_pos (-T))
      (exp_pos (-(2 * steps * J))) b).trans ?_
    rw [Fintype.card_fin]
    refine le_trans ?_ (exp_le_exp.mpr (overlap_cost hM hd hr hQ hJ hJ'))
    rw [exp_nat_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 3)]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [hratio,one_le_exp (by linarith only [hj] : 0 ≤ 2 * J)]) _
  · have hh := hb 0
    rw [Nat.cast_zero, mul_zero, zero_mul] at hh
    exact hh.trans (initial_count_cost hM hd hr hQ hA (Nat.cast_nonneg _))

end PriceEntropy


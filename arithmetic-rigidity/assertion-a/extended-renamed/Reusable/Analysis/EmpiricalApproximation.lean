module

public import Reusable.Analysis.EmpiricalTail
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical approximation of a discrete convolution, uniformly over translates

For a uniform finite sample, count the places in the support of the convolution
where the empirical error exceeds a prescribed threshold. Controlling that
count once gives a simultaneous bound for the sum of errors on every translate.
-/

public section
open scoped Pointwise
open Real

namespace Finset

private theorem half_le_card_filter_of_small_sum {α : Type*} [Fintype α] (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) {u : ℝ} (hu : 0 < u)
    (ht : 2 * (∑ x, g x) ≤ u * Fintype.card α) :
    Fintype.card α ≤ 2 * (univ.filter fun x => g x ≤ u).card := by
  let B := univ.filter fun x => ¬g x ≤ u
  have hb : (B.card : ℝ) * u ≤ ∑ x, g x := by
    calc
      _ = ∑ _x ∈ B, u := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, g x :=
        sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)
  have hB : 2 * B.card ≤ Fintype.card α := by
    have h : (2 * B.card : ℝ) ≤ Fintype.card α :=
      le_of_mul_le_mul_right (by linarith only [hb, ht]) hu
    exact_mod_cast h
  have he : (univ.filter fun x => g x ≤ u).card + B.card = Fintype.card α :=
    (card_filter_add_card_filter_not (fun x => g x ≤ u)).trans card_univ
  omega

private theorem frac_in_unit {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a, f a) / (Fintype.card α : ℝ) ∧
      (∑ a, f a) / (Fintype.card α : ℝ) ≤ 1 := by
  have hp : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨div_nonneg (sum_nonneg fun a _ => (hf a).1) hp.le, (div_le_one hp).mpr ?_⟩
  exact (sum_le_sum fun a _ => (hf a).2).trans_eq (by
    rw [sum_const, nsmul_eq_mul, card_univ, mul_one])

private theorem empirical_error_count {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    let μ := (∑ u, f u) / (Fintype.card α : ℝ)
    ((univ.filter (fun a : Fin s → α => ε < |μ - (∑ i, f (a i)) / (s : ℝ)|)).card : ℝ) ≤
      2 * exp (-((s : ℝ) * ε^2 / 8)) * Fintype.card (Fin s → α) := by
  intro μ
  have hμ : 0 ≤ μ ∧ μ ≤ 1 := frac_in_unit f hf
  have hb (a) : |μ - f a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hμ.1, hμ.2, (hf a).1, (hf a).2]
  have hz : ∑ a, (μ - f a) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold μ
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne', sub_self]
  have h := Fintype.card_large_empirical_mean_le (fun a => μ - f a) hb hz hs he he'
  simp_rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ (show (s : ℝ) ≠ 0 from (Nat.cast_pos.mpr hs).ne')] at h
  exact h

/-- For at least half of all samples of `s` elements of `X` taken with replacement,
the empirical convolution with the indicator of `S` approximates the uniform
convolution in total absolute error on every translate of `X` simultaneously.
The sample-size condition depends on the expansion ratio of `X + S` over `X`. -/
theorem exists_many_empirical_approximations {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X S : Finset G) (hx : X.Nonempty) {s : ℕ} (hs : 0 < s)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : 4 * exp (-((s : ℝ) * ε^2 / 8)) * (X + S).card ≤ ε * X.card) :
    ∃ A : Finset (Fin s → X), Fintype.card (Fin s → X) ≤ 2 * A.card ∧
      ∀ a ∈ A, ∀ b : G, (∑ x ∈ X,
        |((∑ u : X, if x + b - (u : G) ∈ S then (1 : ℝ) else 0) / (X.card : ℝ)) -
          ((∑ i, if x + b - (a i : G) ∈ S then (1 : ℝ) else 0) / (s : ℝ))|) ≤
            2 * ε * X.card := by
  have : Nonempty X := hx.coe_sort
  let f (t : G) (u : X) := if t - (u : G) ∈ S then (1 : ℝ) else 0
  let μ (t : G) := (∑ u, f t u) / (X.card : ℝ)
  let R (a : Fin s → X) (t : G) := |μ t - (∑ i, f t (a i)) / (s : ℝ)|
  let B (a : Fin s → X) := (X + S).filter fun t => ε < R a t
  have hf (t : G) (u : X) : 0 ≤ f t u ∧ f t u ≤ 1 := by
    unfold f
    split <;> simp
  have htail (t : G) : ((univ.filter fun a => ε < R a t).card : ℝ) ≤
      2 * exp (-((s : ℝ) * ε^2 / 8)) * Fintype.card (Fin s → X) := by
    have h := empirical_error_count (f t) (hf t) hs he he'
    rw [Fintype.card_coe] at h
    exact h
  have htotal : 2 * (∑ a, ((B a).card : ℝ)) ≤
      ε * X.card * Fintype.card (Fin s → X) := by
    have hh : (∑ a, ((B a).card : ℝ)) = ∑ t ∈ X + S,
        ((univ.filter fun a => ε < R a t).card : ℝ) := by
      unfold B
      simp_rw [← sum_boole]
      rw [sum_comm]
    rw [hh]
    calc
      _ ≤ 2 * ∑ _t ∈ X + S,
          2 * exp (-((s : ℝ) * ε^2 / 8)) * Fintype.card (Fin s → X) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => htail t) (by positivity)
      _ = 4 * exp (-((s : ℝ) * ε^2 / 8)) * (X + S).card * Fintype.card (Fin s → X) := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _)
  have hε : 0 < ε * X.card := mul_pos he (Nat.cast_pos.mpr (card_pos.mpr hx))
  refine ⟨_, half_le_card_filter_of_small_sum (fun a => ((B a).card : ℝ))
    (fun _ => Nat.cast_nonneg _) hε htotal, ?_⟩
  intro a ha b
  have hb : ((B a).card : ℝ) ≤ ε * X.card := (mem_filter.mp ha).2
  have h1 (t) : R a t ≤ 1 := by
    have hμ := frac_in_unit (f t) (hf t)
    rw [Fintype.card_coe] at hμ
    have : NeZero s := ⟨hs.ne'⟩
    have hn := frac_in_unit (fun i => f t (a i)) (fun i => hf t (a i))
    rw [Fintype.card_fin] at hn
    unfold R μ
    rw [abs_le]
    constructor <;> linarith only [hμ.1, hμ.2, hn.1, hn.2]
  have hz (t : G) (ht : t ∉ X + S) : R a t = 0 := by
    have h (u : X) : f t u = 0 := by
      refine ite_eq_right fun hmem => ht ?_
      exact mem_add.mpr ⟨u, u.property, t - u, hmem, add_sub_cancel _ _⟩
    simp [R, μ, h]
  have hbound (t : G) : R a t ≤ ε + (if t ∈ B a then 1 else 0) := by
    split
    · exact (h1 t).trans (le_add_of_nonneg_left he.le)
    next h =>
      rw [add_zero]
      by_cases ht : t ∈ X + S
      · exact le_of_not_gt fun hbad => h (mem_filter.mpr ⟨ht,hbad⟩)
      · exact (hz t ht).le.trans he.le
  have hc : (X.filter fun x => x + b ∈ B a).card ≤ (B a).card :=
    card_le_card_of_injOn (fun x => x + b) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => add_right_cancel h)
  change (∑ x ∈ X, R a (x+b)) ≤ _
  refine (sum_le_sum fun x _ => hbound (x+b)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
  linarith only [hb, show ((X.filter fun x => x + b ∈ B a).card : ℝ) ≤ (B a).card
    from Nat.cast_le.mpr hc]

end Finset

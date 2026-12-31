module

public import Application.PlanarComparison
public import Reusable.Combinatorics.WeightedFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Occupied source cells under a restriction of a motion

The one-system estimate at the end of §5.4, used in §§7 and 8.
The repeated-pair sum and the per-cell populations are computed **before**
passing to a subsample. Singleton fibers contribute at most the full number
of matches to the second moment, so `X.card ≤ k` suffices.
-/

public section

open Finset Real Filter

namespace PriceEntropy

private theorem source_cell_factor {h : ℝ} (hh : 1 ≤ h) :
    exp (h/100) * (1 + exp (h/100) * exp h) ≤ exp (3*h) := by
  have ht : 1 ≤ exp (h/100) * exp h := by
    rw [← exp_add, one_le_exp_iff]
    linarith only [hh]
  have he : 2 ≤ exp h := (show 2 ≤ h + 1 by linarith only [hh]).trans (add_one_le_exp h)
  calc
    _ ≤ exp (h/100) * (2 * (exp (h/100) * exp h)) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (exp_pos _).le
    _ ≤ exp (h/100) * (exp h * (exp (h/100) * exp h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith only [hh]

private theorem source_cell_algebra {h k x r : ℝ} (hh : 1 ≤ h)
    (hx : 0 < x) (hxk : x ≤ k) (hr : 0 ≤ r)
    (ht : (k * exp (-h))^2 ≤ r * exp (h/100) *
      (k + k^2 * (exp (h/100) / x) * exp h)) :
    x ≤ exp (5*h) * r := by
  have hk := hx.trans_le hxk
  apply le_of_mul_le_mul_left _ (show 0 < (k * exp (-h))^2 by positivity)
  calc
    _ ≤ r * exp (h/100) * (k + k^2 * (exp (h/100) / x) * exp h) * x :=
      mul_le_mul_of_nonneg_right ht hx.le
    _ = r * exp (h/100) * (k * x + k^2 * exp (h/100) * exp h) := by field_simp
    _ ≤ r * exp (h/100) * (k * k + k^2 * exp (h/100) * exp h) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hxk hk.le) _)
        (by positivity)
    _ = r * k^2 * (exp (h/100) * (1 + exp (h/100) * exp h)) := by ring
    _ ≤ r * k^2 * exp (3*h) :=
      mul_le_mul_of_nonneg_left (source_cell_factor hh) (by positivity)
    _ = (k * exp (-h))^2 * (exp (5*h) * r) := by
      rw [show (3 : ℝ)*h = -h + -h + 5*h by ring, exp_add, exp_add]
      ring

/-- A subsample of a relation on one set of cells occupies many source cells.
Here `M` is the full relation, `E` the set for computing the weighted sum and
`D` any subsequent restriction. Only a bound on the forward degree is used. -/
theorem many_source_cells {Y G : Type*} [DecidableEq Y] [DecidableEq G]
    (n h : ℝ) (M : Finset (Y × Y)) (E : Finset Y) (D : Finset (Y × Y)) (cell : Y → G) :
    let k : ℝ := M.card
    let X := E.image cell
    let R := M ∩ (E ×ˢ E)
    let f := fun p : Y × Y => (cell p.1, cell p.2)
    let U := R.image f
    let l := fun i => (R.filter fun p => f p = i).card
    let μ := fun i => ((E.filter fun p => cell p = i).card : ℝ)/n
    0 < n → 1 ≤ h → D ⊆ R → (X.card : ℝ) ≤ k →
    (∀ i ∈ X, μ i * X.card ≤ exp (h/100)) →
    (∀ i ∈ X, ((U.filter fun v => v.1 = i).card : ℝ) ≤ exp (h/100)) →
    (∑ v ∈ U with 2 ≤ l v, (l v : ℝ)^2 / (k^2 * √(μ v.1 * μ v.2))) ≤ exp h →
    k * exp (-h) ≤ D.card →
    (X.card : ℝ) ≤ exp (5*h) * (D.image fun v => cell v.1).card := by
  intro k X R f U l μ hn hh hD hxk hμ hb hA hd
  rcases X.eq_empty_or_nonempty with he|hne
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hx : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hk := hx.trans_le hxk
  have huv : ∀ v ∈ U, v.1 ∈ X ∧ v.2 ∈ X := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    have he := mem_product.mp (mem_inter.mp hp).2
    exact ⟨mem_image_of_mem _ he.1, mem_image_of_mem _ he.2⟩
  have hm (i : G) (hi : i ∈ X) : 0 < μ i ∧ μ i ≤ exp (h/100) / X.card := by
    refine ⟨div_pos (Nat.cast_pos.mpr (card_pos.mpr ?_)) hn, (le_div_iff₀ hx).mpr (hμ i hi)⟩
    obtain ⟨p, hp, he⟩ := mem_image.mp hi
    exact ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  let w := fun v : G × G => k^2 * √(μ v.1 * μ v.2)
  have hw : ∀ v ∈ U, 0 < w v ∧ w v ≤ k^2 * (exp (h/100) / X.card) := by
    intro v hv
    obtain ⟨hi,hj⟩ := huv v hv
    obtain ⟨hi₀,hi'⟩ := hm _ hi
    obtain ⟨hj₀,hj'⟩ := hm _ hj
    refine ⟨mul_pos (sq_pos_of_pos hk) (sqrt_pos.mpr (mul_pos hi₀ hj₀)),
      mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (sq_nonneg _)⟩
    rw [sq]
    exact mul_le_mul hi' hj' hj₀.le (hi₀.le.trans hi')
  have hdeg : ∀ i ∈ U.image Prod.fst, ((U.filter fun v => v.1 = i).card : ℝ) ≤ exp (h/100) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact hb _ (huv _ hv).1
  have ht := card_sq_le_image_card_mul_of_fiber_weight hD f Prod.fst w hw hdeg
  apply source_cell_algebra hh hx hxk (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hd 2).trans (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr (card_le_card inter_subset_left))
      (mul_le_mul_of_nonneg_left hA (by positivity))) (by positivity)

/-- The one-system source cell bound with the motion and scale parameters of
the simultaneous grid construction. All lower bounds on `L` are uniform. -/
theorem eventually_many_source_cells :
    ∀ᶠ L : ℝ in atTop, let h := (log L)^100
    ∀ {Y G : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq G]
      (n : ℝ) (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (j : ↥(motionLabels x s))
      (E S : Finset Y) (cell : Y → G),
    let k : ℝ := (allMatches x j).card
    let X := E.image cell
    let R := allMatches x j ∩ (E ×ˢ E)
    let D := allMatches x j ∩ (S ×ˢ S)
    let f := fun p : Y × Y => (cell p.1, cell p.2)
    let U := R.image f
    let l := fun i => (R.filter fun p => f p = i).card
    let μ := fun i => ((E.filter fun p => cell p = i).card : ℝ)/n
    0 < n → S ⊆ E → exp (L^(15/100 : ℝ)) ≤ k →
    (X.card : ℝ) ≤ exp (L^(15/10000 : ℝ)) →
    (∀ i ∈ X, μ i * X.card ≤ exp (h/100)) →
    (∀ i ∈ X, ((U.filter fun v => v.1 = i).card : ℝ) ≤ exp (h/100)) →
    (∑ v ∈ U with 2 ≤ l v, (l v : ℝ)^2 / (k^2 * √(μ v.1 * μ v.2))) ≤ exp h →
    k * exp (-h) ≤ D.card →
    (X.card : ℝ) ≤ exp (5*h) * (D.image fun v => cell v.1).card := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with L hL hW
  intro h Y G _ _ _ n x s j E S cell k X R D f U l μ hn hSE hk hX
  exact many_source_cells n h (allMatches x j) E D cell hn (one_le_pow₀ hW)
    (inter_subset_inter Subset.rfl (product_subset_product hSE hSE))
    (hX.trans ((exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hL (by norm_num))).trans hk))

end PriceEntropy

module

public import Application.MarkedPartition
import Reusable.Analysis.RelativeGrid
import Reusable.Combinatorics.HeavyCenters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing prescribed ratios in §6.4

A fixed label on possible first matches can approximate a motion multiplier
only rarely. The second match is unrestricted within the retained set. Heavy
parts use the disk estimate there. Light parts use the mixed moment with
the full motion multiplicity.
-/

public section
open Real Filter Finset
namespace PriceEntropy

/-- Uniform estimate for arbitrary labels of first matches. The parameter
`ε` can be chosen after fixing `L`. Only the relative radius in the
concentration hypothesis changes. -/
theorem eventually_ratio_test {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype γ] [DecidableEq γ] (M F N : γ → Finset (Y × Y))
      (T : Finset γ) (u : γ → ℂ) (r : Y × Y → ℂ) (ε : ℝ),
      let n := (Fintype.card Y : ℝ)
      L = log (2*n) → 0 < ε → ε ≤ 1 →
      MiddleGeometry M T n (exp (L^(3/20:ℝ))) C →
      (∀ g, F g ⊆ M g) → (∀ g, N g ⊆ F g) →
      (∀ g, ∀ p ∈ N g, u g ≠ 0 ∧ r p ≠ 0 ∧ ‖r p - u g‖ ≤ ε/128 * ‖u g‖) →
      (∀ c : ℂ, c ≠ 0 →
        (∑ g with ‖u g/c-1‖ ≤ ε, ((F g).card:ℝ)^2) ≤ n^3 * exp (-100*(log L)^3)) →
      ∑ g, ((N g).card:ℝ) * ((F g).card:ℝ) ≤ (10^6*C^3+1)*n^3 := by
  filter_upwards [eventually_ge_atTop (exp 1), MiddleGeometry.eventually_marked_mixed_moment C hC]
    with L hl hm
  intro Y γ _ _ _ _ M F N T u r ε n hL he he' h hF hN hr hd
  have h1 : 1 ≤ L := one_le_exp (by norm_num) |>.trans hl
  have hp := zero_lt_one.trans_le h1
  have hn : 0 < n := zero_lt_two.trans_le h.size
  have hh : L^40 * exp (-100*(log L)^3) ≤ 1 := by
    have hlog : 1 ≤ log L := (le_log_iff_exp_le hp).mpr hl
    conv_lhs => lhs; lhs; rw [← exp_log hp]
    rw [← exp_nat_mul, ← exp_add, exp_le_one_iff]
    norm_num
    nlinarith only [hlog, show log L ≤ (log L)^3 from le_self_pow₀ hlog (by decide)]
  let E := univ.filter fun p => r p ≠ 0
  let f := fun p => Complex.relativeGrid ε (r p)
  refine (sum_prod_le_of_light_heavy E M N F f (R := L^40) (B := 10^6*C^3*n^3/L^9)
    (D := n^3 * exp (-100*(log L)^3)) (by positivity) (by positivity) ?_ hN hF ?_ ?_).trans ?_
  · intro g p hp'
    exact mem_inter.mpr ⟨hF g (hN g hp'),mem_filter.mpr ⟨mem_univ _,(hr g p hp').2.1⟩⟩
  · intro E' _ hE
    refine hm n M (fun g => N g ∩ E') T E' f hL h
      (fun g => inter_subset_inter (fun _ ha => hF g (hN g ha)) (Subset.refl _)) ?_ ?_
    · intro i
      refine (hE i).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have ht := Nat.cast_le (α := ℝ) |>.mpr (card_le_univ E)
      simpa only [Fintype.card_prod,Nat.cast_mul,sq,n] using ht
    · intro g
      rcases (N g ∩ E').eq_empty_or_nonempty with ht|⟨p,hp'⟩
      · simp [ht]
      exact (Complex.card_image_relativeGrid_le (N g ∩ E') r he he' (hr g p (mem_inter.mp hp').1).1
        (fun q hq => (hr g q (mem_inter.mp hq).1).2.2)).trans (by decide)
  · intro i hi
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hi
    have hc := (mem_filter.mp hp').2
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (hd _ hc)
    intro g hg
    obtain ⟨q,hq,heq⟩ := mem_image.mp (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _, Complex.norm_div_sub_one_le_of_relativeGrid_eq
      he he' (hr g q hq).1 hc (hr g q hq).2.2 heq⟩
  · rw [add_mul,one_mul]
    have h0 := zero_le_one.trans hC
    refine add_le_add (div_le_self (by positivity) (one_le_pow₀ h1)) ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) hh

end PriceEntropy

module

public import Reusable.Combinatorics.FirstCrossingBand
public import Reusable.Combinatorics.HeavyMatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mass band at the first light level in §6.2

The input is the heavy-endpoint comparison test on ordered source pairs
at each level separately. Only the failures at the selected level are
charged. The resulting cells are whole fibers of the original population.
-/

public section
open Finset MatchMass
namespace PriceEntropy

variable {Y I : Type*} [Fintype Y] [DecidableEq I]
local notation "n" => (Fintype.card Y : ℝ)

/-- In a four-child hierarchy, retain entire cells of mass between
`v/(100*T)` and `v*T`. Both the mass bounds and the loss refer to the
full population, including all points missing from the retained set. -/
theorem first_crossing_band (f : ℕ → Y → I) {h : ℕ} {v T ε : ℝ}
    (hn : 0 < n) (hv : 1/n < v) (hv' : v ≤ 1) (hT : 1 ≤ T)
    (h₀ : ∀ x y, f 0 x = f 0 y) (hh : Function.Injective (f h))
    (hc : ∀ j < h, ∀ i ∈ univ.image (f j),
      ((univ.filter fun x => f j x = i).image (f (j+1))).card ≤ 4)
    (hbad : ∀ j ≤ h,
      let μ i := ((univ.filter fun x => f j x = i).card : ℝ) / n
      ((univ.filter fun p : Y × Y =>
        HeavyMismatch T (v/100) (μ (f j p.1)) (μ (f j p.2))).card : ℝ) ≤ ε * n^2) :
    ∃ J ≤ h, ∃ E : Finset Y, n - E.card ≤ 4*ε*n ∧
      (∀ y, f J y ∈ E.image (f J) → y ∈ E) ∧
      (∀ i ∈ E.image (f J),
        let m := ((E.filter fun y => f J y = i).card : ℝ) / n
        v/(100*T) ≤ m ∧ m ≤ v*T) ∧
      ((E.image (f J)).card : ℝ) ≤ 100*T/v := by
  let μ (j : ℕ) i := ((univ.filter fun x => f j x = i).card : ℝ) / n
  let B (j : ℕ) := univ.filter fun p : Y × Y =>
    HeavyMismatch T (v/100) (μ j (f j p.1)) (μ j (f j p.2))
  have hp : 0 < v := (one_div_pos.mpr hn).trans hv
  have hstep : v/100 ≤ v*T :=
    (show v/100 ≤ v by linarith only [hp]).trans (le_mul_of_one_le_right hp.le hT)
  have h := exists_first_crossing_band univ f B (h := h) (b := 4) (ε := ε)
    (by rwa [card_univ]) (by rwa [card_univ]) hv' (by positivity) (by linarith only [hp])
    (zero_lt_one.trans_le hT) hstep (fun x _ y _ => h₀ x y) hh.injOn
    (fun j hj i hi => by exact_mod_cast hc j hj i hi) (fun j hj => by
      rw [card_univ]
      exact hbad j hj) (by
        simp only [card_univ]
        intro j _ x _ y _ hw hr
        exact mem_filter.mpr ⟨mem_univ _,hw,hr⟩)
  simp only [card_univ] at h
  obtain ⟨J,hJ,E,_,hl,hf,hm,hcard⟩ := h
  have he (y) := hf y (mem_univ y)
  refine ⟨J,hJ,E,hl,he,?_,hcard.trans_eq ?_⟩
  · intro i hi
    have hs : (E.filter fun y => f J y = i) = (univ.filter fun y => f J y = i) := by
      refine Subset.antisymm (filter_subset_filter _ (subset_univ _)) ?_
      intro y hy
      have heq := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨he y (heq.symm ▸ hi),heq⟩
    dsimp only
    rw [hs,← div_div]
    exact hm i hi
  · rw [div_div_eq_mul_div,mul_comm]

end PriceEntropy

module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Support functions of uniformly bounded sets of coefficient vectors

The difference between two support values is bounded by the common
coordinate bound times the sum of the absolute coordinate differences.
The coefficient set need not be closed or finite.
-/

public section

namespace Set

variable {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} {L : ℝ}

private theorem abs_sum_mul_le_of_mem (hb : ∀ x ∈ s, ∀ i, |x i| ≤ L) (p : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ s) :
    |∑ i, p i * x i| ≤ (∑ i, |p i|) * L := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x hx i) (abs_nonneg _)

/-- Each vector in a uniformly bounded set gives a lower bound on its support function. -/
theorem le_csSup_sum_mul (hs : s.Nonempty) {L : ℝ} (hb : ∀ x ∈ s, ∀ i, |x i| ≤ L)
    (p : ι → ℝ) {x : ι → ℝ} (hx : x ∈ s) :
    ∑ i, p i * x i ≤ sSup ((fun x : ι → ℝ => ∑ i, p i * x i) '' s) := by
  have h : BddAbove ((fun x : ι → ℝ => ∑ i, p i * x i) '' s) := by
    refine ⟨(∑ i, |p i|) * L, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (le_abs_self _).trans (abs_sum_mul_le_of_mem hb p hy)
  exact (isLUB_csSup (hs.image _) h).1 (mem_image_of_mem _ hx)

/-- On a probability vector the support function is bounded in absolute
value by the common coordinate bound. -/
theorem abs_csSup_sum_mul_le (hs : s.Nonempty) {L : ℝ} (hb : ∀ x ∈ s, ∀ i, |x i| ≤ L)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    |sSup ((fun x : ι → ℝ => ∑ i, p i * x i) '' s)| ≤ L := by
  have h (x) (hx : x ∈ s) : -L ≤ ∑ i, p i * x i ∧ ∑ i, p i * x i ≤ L := by
    apply abs_le.mp
    simpa only [abs_of_nonneg (hp _), h1, one_mul] using abs_sum_mul_le_of_mem hb p hx
  refine abs_le.mpr ⟨?_, csSup_le (hs.image _) ?_⟩
  · obtain ⟨x, hx⟩ := hs
    exact (h x hx).1.trans (le_csSup_sum_mul ⟨x, hx⟩ hb p hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x hx).2

/-- A nonempty uniformly bounded family of finite-coordinate linear
functionals has a continuous pointwise supremum. -/
theorem continuous_csSup_sum_mul (hs : s.Nonempty) {L : ℝ} (hb : ∀ x ∈ s, ∀ i, |x i| ≤ L) :
    Continuous (fun p : ι → ℝ => sSup ((fun x : ι → ℝ => ∑ i, p i * x i) '' s)) := by
  let F := fun p : ι → ℝ => sSup ((fun x : ι → ℝ => ∑ i, p i * x i) '' s)
  have hd (p q : ι → ℝ) : F p - F q ≤ (∑ i, |p i - q i|) * L := by
    refine sub_le_iff_le_add.mpr (csSup_le (hs.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    apply le_trans _ (add_le_add_right (le_csSup_sum_mul hs hb q hx) _)
    apply sub_le_iff_le_add.mp
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    exact (le_abs_self _).trans (abs_sum_mul_le_of_mem hb (p - q) hx)
  change Continuous F
  apply continuous_iff_continuousAt.mpr
  intro q
  have h : Continuous (fun p : ι → ℝ => (∑ i, |p i - q i|) * L) :=
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs).mul
      continuous_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun p => dist_nonneg)
    (g := fun p => (∑ i, |p i - q i|) * L) (fun p => ?_) ?_
  · rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hd p q, by simpa only [abs_sub_comm _ (p _)] using hd q p⟩
  · simpa using h.tendsto q

end Set

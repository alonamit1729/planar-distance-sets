module

public import Reusable.InformationTheory.ScalingData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of a capped symmetric diagonal scaling

Minimize the smooth scaling cost in logarithmic coordinates on a closed box.
The row constraint follows from the sign of the one-sided derivative in the
decreasing direction. At the lower endpoint the bound on the kernel gives
the row constraint directly. The increasing direction gives saturation
at every coordinate below the upper cap.
-/

public section

open Real Filter Topology Finset

namespace InformationTheory

private theorem deriv_sign {a b x d : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Set.Icc a b) (hm : ∀ y ∈ Set.Icc a b, f x ≤ f y)
    (hd : HasDerivAt f d x) :
    (a < x → d ≤ 0) ∧ (x < b → 0 ≤ d) := by
  constructor
  · intro h
    apply le_of_tendsto hd.tendsto_slope_zero_left
    filter_upwards [Icc_mem_nhdsLT (sub_neg.mpr h)] with t ht
    have htx := hm (x + t) ⟨by linarith only [ht.1], by linarith only [ht.2, hx.2]⟩
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2) (sub_nonneg.mpr htx)
  · intro h
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [Icc_mem_nhdsGT (sub_pos.mpr h)] with t ht
    have htx := hm (x + t) ⟨by linarith only [ht.1, hx.1], by linarith only [ht.2]⟩
    exact mul_nonneg (inv_nonneg.mpr ht.1) (sub_nonneg.mpr htx)

variable {ι : Type*} [Fintype ι] {D : ℝ} {p : ι → ℝ} {k : ι → ι → ℝ}

omit [Fintype ι] in
private theorem deriv_update [DecidableEq ι] (x : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t => Function.update x i t j) (if j = i then 1 else 0) (x i) := by
  by_cases h : j = i
  · subst j
    simpa using hasDerivAt_id' (x i)
  · simpa [Function.update_of_ne h, h] using hasDerivAt_const (x i) (x j)

private theorem deriv_scalingCost [DecidableEq ι] (p : ι → ℝ)
    (hs : ∀ i j, k i j = k j i) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => scalingCost p k (Function.update x i t))
      (2 * ((∑ j, scaledPair p k x i j) - p i)) (x i) := by
  let b := fun j l => scaledPair p k x j l
  have hb (j l : ι) : b j l = b l j := by
    dsimp only [b, scaledPair]
    rw [hs j l, add_comm (x j)]
    ring
  have hentry (j l : ι) :
      HasDerivAt (fun t => scaledPair p k (Function.update x i t) j l)
        ((if j = i then b j l else 0) + (if l = i then b j l else 0)) (x i) := by
    have h := ((deriv_update x i j).add (deriv_update x i l)).exp.mul_const (k j l * p j * p l)
    unfold b scaledPair
    simp only [Pi.add_apply, Function.update_eq_self] at h
    convert h using 1
    split_ifs <;> ring
  have hsum := HasDerivAt.fun_sum (u := univ) fun j _ =>
    HasDerivAt.fun_sum (u := univ) fun l _ => hentry j l
  have hlin := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (deriv_update x i j).const_mul (p j)
  have h := (hsum.sub_const 1).sub (hlin.const_mul 2)
  convert h using 1
  · rfl
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun j l => if j = i then b j l else 0)]
  simp only [sum_ite_eq', mem_univ, ite_true, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl (fun j _ => hb j i)]
  dsimp [b]
  ring

private theorem row_at_lower (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hk : ∀ i j, 0 ≤ k i j) (hk1 : ∀ i j, k i j ≤ 1)
    {x : ι → ℝ} (hu : ∀ j, x j ≤ D) (i : ι) (hi : x i = -D) :
    ∑ j, scaledPair p k x i j ≤ p i := by
  calc
    _ ≤ ∑ j, p i * p j := by
      refine sum_le_sum fun j _ => ?_
      have he : exp (x i + x j) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hi, hu j])
      unfold scaledPair
      rw [mul_assoc (k i j), ← mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (hp i) (hp j))
        ((mul_le_of_le_one_left (hk i j) he).trans (hk1 i j))
    _ = _ := by rw [← mul_sum, h1, mul_one]

/-- A finite symmetric kernel with entries in the unit interval admits
a symmetric diagonal scaling with row capacities given by the probability
vector. A row can be strictly below capacity only at the upper scaling cap.
The logarithms of the multipliers can all be taken in the interval from
the negative of the cap to the cap, even when some weights vanish. -/
theorem exists_capped_scaling (hD : 0 ≤ D) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hk : ∀ i j, 0 ≤ k i j) (hk1 : ∀ i j, k i j ≤ 1) (hs : ∀ i j, k i j = k j i) :
    ∃ x : ι → ℝ, CappedScaling D p k x := by
  classical
  let box : Set (ι → ℝ) := Set.Icc (fun _ => -D) (fun _ => D)
  have hn : box.Nonempty := ⟨0, fun _ => neg_nonpos.mpr hD, fun _ => hD⟩
  have hc : Continuous (scalingCost p k) := by
    unfold scalingCost scaledPair
    fun_prop
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  have hv (i : ι) (t : ℝ) (ht : t ∈ Set.Icc (-D) D) :
      scalingCost p k (Function.update x i (x i)) ≤ scalingCost p k (Function.update x i t) := by
    rw [Function.update_eq_self]
    apply isMinOn_iff.mp hm
    constructor
    · intro j
      by_cases hj : j = i
      · simpa [hj] using ht.1
      · simpa [hj] using hx.1 j
    · intro j
      by_cases hj : j = i
      · simpa [hj] using ht.2
      · simpa [hj] using hx.2 j
  have hd (i) := deriv_sign ⟨hx.1 i, hx.2 i⟩ (hv i) (deriv_scalingCost p hs x i)
  have hrow (i) : ∑ j, scaledPair p k x i j ≤ p i := by
    rcases (hx.1 i).eq_or_lt with he|hlt
    · exact row_at_lower hp h1 hk hk1 hx.2 i he.symm
    · linarith only [(hd i).1 hlt]
  refine ⟨x, hx.1, hx.2, hrow, fun i hi => le_antisymm (hrow i) ?_⟩
  linarith only [(hd i).2 hi]

end InformationTheory

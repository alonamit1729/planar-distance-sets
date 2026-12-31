module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Simultaneous balancing of subset marginals

On each edge of a finite family, tilt a positive mass on the d-subsets
by the product of common vertex weights. The proof uses coordinate descent
on a bounded potential and requires no compactness.
-/

@[expose] public noncomputable section
namespace Finset.SubsetWeight
open Real
variable {ι κ : Type*} [DecidableEq ι]

/-- Partition function of a multiplicatively tilted subset law. -/
def mass (s : Finset ι) (d : ℕ) (c : Finset ι → ℝ) (w : ι → ℝ) :=
  ∑ B ∈ s.powersetCard d, c B * ∏ j ∈ B, w j

/-- Marginal inclusion probability in the tilted law. -/
def marginal (s : Finset ι) (d : ℕ) (c : Finset ι → ℝ) (w : ι → ℝ) (i : ι) :=
  (∑ B ∈ s.powersetCard d with i ∈ B, c B * ∏ j ∈ B, w j) / mass s d c w

private def cost (s : Finset ι) (d : ℕ) (c : Finset ι → ℝ) (w : ι → ℝ) :=
  2 * log (mass s d c w) - ∑ j ∈ s, log (w j)

variable {s : Finset ι} {d : ℕ} {c : Finset ι → ℝ} {w : ι → ℝ}

omit [DecidableEq ι] in
/-- Positivity of a tilted partition function. -/
theorem mass_pos (hd : d ≤ s.card) (hc : ∀ B ∈ s.powersetCard d, 0 < c B)
    (hw : ∀ j, 0 < w j) : 0 < mass s d c w := by
  obtain ⟨B,hB,e⟩ := exists_subset_card_eq hd
  exact sum_pos (fun A hA => mul_pos (hc A hA) (prod_pos fun j _ => hw j))
    ⟨B,mem_powersetCard.mpr ⟨hB,e⟩⟩

private theorem lower_bound (hd : 2*d ≤ s.card) (hc : ∀ B ∈ s.powersetCard d, 0 < c B) :
    ∃ a : ℝ, ∀ u : ι → ℝ, (∀ i, 0 < u i ∧ u i ≤ 1) → a ≤ cost s d c u := by
  obtain ⟨B,hB,e⟩ := exists_subset_card_eq (show d ≤ s.card by omega)
  obtain ⟨C,hC,f⟩ := exists_subset_card_eq
    (show d ≤ (s \ B).card by rw [card_sdiff_of_subset hB,e]; omega)
  refine ⟨log (c B) + log (c C), ?_⟩
  intro u hu
  have aux (A : Finset ι) (hs : A ⊆ s) (he : A.card = d) :
      log (c A) + ∑ i ∈ A, log (u i) ≤ log (mass s d c u) := by
    have ha := mem_powersetCard.mpr ⟨hs,he⟩
    rw [← log_prod (fun i _ => (hu i).1.ne'), ← log_mul (hc A ha).ne'
      (prod_pos fun i _ => (hu i).1).ne']
    exact log_le_log (mul_pos (hc A ha) (prod_pos fun i _ => (hu i).1))
      (single_le_sum (f:=fun X => c X * ∏ j ∈ X, u j)
        (fun X h => (mul_pos (hc X h) (prod_pos fun i _ => (hu i).1)).le) ha)
  have hn : (∑ i ∈ (s \ B) \ C, log (u i)) ≤ 0 :=
    sum_nonpos fun i _ => log_nonpos (hu i).1.le (hu i).2
  unfold cost
  rw [← sum_sdiff hB, ← sum_sdiff hC]
  linarith only [aux B hB e, aux C (hC.trans sdiff_subset) f, hn]

private def reduce (w : ι → ℝ) (i : ι) : ι → ℝ := Function.update w i (w i / 4)

private theorem reduce_pos (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (i j : ι) :
    0 < reduce w i j ∧ reduce w i j ≤ 1 := by
  unfold reduce
  by_cases h : j = i
  · rw [h,Function.update_self]
    constructor <;> linarith [(hw i).1,(hw i).2]
  rw [Function.update_of_ne h]
  exact hw j

private theorem mass_reduce (s : Finset ι) (d : ℕ) (c : Finset ι → ℝ) (w : ι → ℝ) (i : ι) :
    mass s d c (reduce w i) = mass s d c w -
      3/4 * ∑ B ∈ s.powersetCard d with i ∈ B, c B * ∏ j ∈ B, w j := by
  unfold mass reduce
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : i ∈ B
  · rw [ite_eq_left h,prod_update_of_mem h,sdiff_singleton_eq_erase,← mul_prod_erase B w h]
    ring
  rw [ite_eq_right h, prod_update_of_notMem h, mul_zero, sub_zero]

private theorem cost_reduce (hd : d ≤ s.card) (hc : ∀ B ∈ s.powersetCard d, 0 < c B)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (i : ι) :
    cost s d c (reduce w i) - cost s d c w ≤
      if i ∈ s then 2 - 3 * marginal s d c w i else 0 := by
  have hp := mass_pos hd hc (fun j => (hw j).1)
  have hq := mass_pos hd hc (fun j => (reduce_pos hw i j).1)
  unfold cost
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    have hlog : (∑ j ∈ s, log (reduce w i j)) = (∑ j ∈ s, log (w j)) - log 4 := by
      rw [← add_sum_erase _ _ hi,← add_sum_erase s (fun j => log (w j)) hi]
      have e : (∑ j ∈ s.erase i, log (reduce w i j)) = ∑ j ∈ s.erase i, log (w j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [reduce,Function.update_of_ne (mem_erase.mp hj).1]
      rw [e, reduce,Function.update_self,log_div (hw i).1.ne' (by norm_num)]
      ring
    have h := log_le_sub_one_of_pos (div_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hq) hp)
    rw [log_div (by positivity) hp.ne',log_mul (by norm_num) hq.ne'] at h
    have e : 2 * mass s d c (reduce w i) / mass s d c w = 2 - 3/2 * marginal s d c w i := by
      rw [mass_reduce,marginal]
      field_simp
      ring
    rw [e] at h
    rw [hlog,show log 4 = 2*log 2 by
      rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]; ring]
    linarith only [h]
  · rw [ite_eq_right hi,mass_reduce]
    have e : (s.powersetCard d).filter (fun B => i ∈ B) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun B h h' => hi ((mem_powersetCard.mp h).1 h'))
    have f : (∑ j ∈ s, log (reduce w i j)) = ∑ j ∈ s, log (w j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [reduce,Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rw [e,sum_empty,mul_zero,sub_zero,f,sub_self]

/-- Positive masses on fixed-size subsets can all be tilted by one vector
of weights so the load at any vertex is at most three quarters of its degree. -/
theorem exists_balanced (L : Finset κ) (S : κ → Finset ι) (d : ℕ)
    (c : κ → Finset ι → ℝ) (hd : ∀ l ∈ L, 2*d ≤ (S l).card)
    (hc : ∀ l ∈ L, ∀ B ∈ (S l).powersetCard d, 0 < c l B) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i,
      (∑ l ∈ L with i ∈ S l, marginal (S l) d (c l) w i) ≤
        3/4 * ((L.filter fun l => i ∈ S l).card : ℝ) := by
  classical
  let f := fun u => ∑ l ∈ L, cost (S l) d (c l) u
  let M := {z : ℝ | ∃ u : ι → ℝ, (∀ i, 0 < u i ∧ u i ≤ 1) ∧ z = f u}
  have hn : M.Nonempty := ⟨f (fun _ => 1), fun _ => 1, by simp, rfl⟩
  have hb : BddBelow M := by
    have suff (l : κ) : ∃ a : ℝ, ∀ u : ι → ℝ, (∀ i, 0 < u i ∧ u i ≤ 1) →
        l ∈ L → a ≤ cost (S l) d (c l) u := by
      by_cases hl : l ∈ L
      · obtain ⟨a,ha⟩ := lower_bound (hd l hl) (hc l hl)
        exact ⟨a,fun u hu _ => ha u hu⟩
      exact ⟨0,fun _ _ h => False.elim (hl h)⟩
    refine ⟨∑ l ∈ L, (suff l).choose, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact sum_le_sum fun l hl => (suff l).choose_spec u hu hl
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn
    (show sInf M < sInf M + 1/4 by linarith)
  refine ⟨w, fun i => (hw i).1, fun i => ?_⟩
  have hlo := csInf_le hb (show f (reduce w i) ∈ M from ⟨_,reduce_pos hw i,rfl⟩)
  have hu : f (reduce w i) - f w ≤
      ∑ l ∈ L with i ∈ S l, (2 - 3 * marginal (S l) d (c l) w i) := by
    unfold f
    rw [← sum_sub_distrib,sum_filter]
    refine sum_le_sum fun l hl => cost_reduce ?_ (hc l hl) hw i
    have := hd l hl
    omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul, ← mul_sum] at hu
  rcases (L.filter fun l => i ∈ S l).eq_empty_or_nonempty with h|h
  · rw [h]; simp
  have ht : (1:ℝ) ≤ (L.filter fun l => i ∈ S l).card := by exact_mod_cast card_pos.mpr h
  linarith only [he,hlo,hu,ht]

end Finset.SubsetWeight

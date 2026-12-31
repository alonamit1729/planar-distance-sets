module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous regular segments for the starting family in §7.1 -/

public section
open Finset Real
namespace PriceEntropy

/-- The exceptional set of ordered pairs is symmetric and fixed before
further restrictions of `P`. Each multiplier between regular differences
lies in the same logarithmic range, in either target order. -/
theorem exists_regular_segments {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
    (P : Finset Y) (V : ι → Y → ℂ) {h : ℝ} (hh : 1 ≤ h)
    (hv : ∀ i, ∀ x ∈ P, ‖V i x‖ ≤ exp (1035*h))
    (hpop : ∀ i, ∀ c : ℂ, ((P.filter fun x => ‖V i x-c‖ ≤ exp (-1035*h)).card : ℝ) ≤
      (Fintype.card Y : ℝ) * exp (-h)) :
    ∃ D : Finset (Y × Y), (D.card : ℝ) ≤ Fintype.card ι * (Fintype.card Y : ℝ)^2 * exp (-h) ∧
      (∀ a b, (a,b) ∉ D → (b,a) ∉ D) ∧
      (∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ D → ∀ i, exp (-1035*h) ≤ ‖V i x - V i y‖) ∧
      ∀ x ∈ P, ∀ y ∈ P, ∀ a ∈ P, ∀ b ∈ P, (x,y) ∉ D → (a,b) ∉ D →
        ∀ i, ∀ u : ℂ, V i a - V i b = u * (V i x - V i y) →
          u ≠ 0 ∧ |log ‖u‖| ≤ 2071*h := by
  let B := fun i => (P ×ˢ P).filter fun p => ‖V i p.1 - V i p.2‖ < exp (-1035*h)
  let D := univ.biUnion B
  have hgap (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hd : (x,y) ∉ D) (i : ι) :
      exp (-1035*h) ≤ ‖V i x - V i y‖ := by
    exact le_of_not_gt fun he => hd (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,he⟩⟩)
  refine ⟨D, ?_, ?_, hgap, ?_⟩
  · have hcount (i : ι) : ((B i).card : ℝ) ≤ (Fintype.card Y : ℝ)^2 * exp (-h) := by
      unfold B
      rw [card_filter,sum_product,sum_comm,Nat.cast_sum]
      refine (sum_le_sum (g := fun _ => (Fintype.card Y : ℝ) * exp (-h)) fun y _ => ?_).trans ?_
      · dsimp only
        rw [← card_filter]
        refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hpop i (V i y))
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.le⟩
      · rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ P)) (by positivity)
    refine (Nat.cast_le.mpr (card_biUnion_le (s := univ) (t := B))).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum fun i _ => hcount i).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc])
  · intro a b hab hba
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hba
    obtain ⟨hmem,he⟩ := mem_filter.mp hb
    obtain ⟨hb,ha⟩ := mem_product.mp hmem
    exact hab (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,hb⟩,(norm_sub_rev (V i a) (V i b)).trans_lt he⟩⟩)
  intro x hx y hy a ha b hb hxy hab i u he
  have hlog (s) (hs : s ∈ P) (t) (ht : t ∈ P) (hd : (s,t) ∉ D) :
      0 < ‖V i s - V i t‖ ∧ -1035*h ≤ log ‖V i s - V i t‖ ∧ log ‖V i s - V i t‖ ≤ 1036*h := by
    have hl := hgap s hs t ht hd i
    have hp := (exp_pos _).trans_le hl
    refine ⟨hp,(le_log_iff_exp_le hp).mpr hl,(log_le_iff_le_exp hp).mpr ?_⟩
    calc
      _ ≤ exp (1035*h) + exp (1035*h) :=
        (norm_sub_le _ _).trans (add_le_add (hv i s hs) (hv i t ht))
      _ ≤ exp h * exp (1035*h) := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hh,add_one_le_exp h]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; linarith
  obtain ⟨hp,hlo,hhi⟩ := hlog x hx y hy hxy
  obtain ⟨hp',hlo',hhi'⟩ := hlog a ha b hb hab
  have hu : u ≠ 0 := by
    intro hu
    rw [he,hu,zero_mul,norm_zero] at hp'
    exact lt_irrefl _ hp'
  have hm := congrArg (fun z : ℂ => log ‖z‖) he
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hu) hp.ne'] at hm
  exact ⟨hu,abs_le.mpr ⟨by linarith only [hm,hhi,hlo'],by linarith only [hm,hlo,hhi']⟩⟩

end PriceEntropy

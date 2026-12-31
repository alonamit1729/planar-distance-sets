module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second moment from a two-term tail estimate -/

public section
namespace Finset

variable {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {s : Finset ι} {x : ι → R} {A B M t : R}

private theorem sum_sq_excess_of_tail (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < t)
    (hm : t ≤ M) (hx : ∀ i ∈ s, t ≤ x i ∧ x i ≤ M)
    (htail : ∀ r ≥ t, ((s.filter fun i => r ≤ x i).card:R) ≤ A/r^3+B/r) :
    ∑ i ∈ s, (x i^2-t^2) ≤ 2*A/t+2*B*(M-t) := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      have := sub_nonneg.mpr hm
      positivity
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image x hs
    obtain ⟨htv,hvm⟩ := hx i hi
    have hv := ht.trans_le htv
    have hrec := ih (s.erase i) (erase_ssubset hi) hv hvm
      (fun j hj => ⟨hmin j (mem_of_mem_erase hj),(hx j (mem_of_mem_erase hj)).2⟩)
      (fun r hr => (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ (erase_subset i s)))).trans (htail r (htv.trans hr)))
    have he : ∑ j ∈ s, (x j^2-x i^2) ≤ 2*A/x i+2*B*(M-x i) := by
      rw [← sum_erase_add _ _ hi,sub_self,add_zero]
      exact hrec
    have hc := htail (x i) htv
    rw [filter_true_of_mem hmin] at hc
    have hv' : 0 ≤ x i^2-t^2 := sub_nonneg.mpr (pow_le_pow_left₀ ht.le htv _)
    have ha' : A/(x i)^3 * (x i^2-t^2) ≤ 2*A/t-2*A/x i := by
      field_simp
      nlinarith only [mul_nonneg (mul_nonneg ha (sq_nonneg (x i-t))) (show 0 ≤ 2*x i+t by positivity)]
    have hb' : B/x i * (x i^2-t^2) ≤ 2*B*(x i-t) := by
      field_simp
      nlinarith only [mul_nonneg hb (sq_nonneg (x i-t))]
    have hcost := mul_le_mul_of_nonneg_right hc hv'
    rw [add_mul] at hcost
    rw [show (∑ j ∈ s, (x j^2-t^2)) =
      (∑ j ∈ s, (x j^2-x i^2)) + (s.card:R)*(x i^2-t^2) by
      rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring]
    linarith only [he,hcost,ha',hb']

/-- An inverse-cube plus inverse-linear bound on level counts controls
the second moment above a cutoff, without an additional logarithm. -/
theorem sum_sq_le_of_cubic_linear_tail (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : 0 < t) (hm : 0 ≤ M) (hx : ∀ i ∈ s, t ≤ x i ∧ x i ≤ M)
    (htail : ∀ r ≥ t, ((s.filter fun i => r ≤ x i).card:R) ≤ A/r^3+B/r) :
    ∑ i ∈ s, x i^2 ≤ 3*A/t+2*B*M := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · rw [sum_empty]; positivity
  have he := sum_sq_excess_of_tail ha hb ht ((hx i hi).1.trans (hx i hi).2) hx htail
  have h := htail t le_rfl
  rw [filter_true_of_mem (fun j hj => (hx j hj).1)] at h
  have hc := (mul_le_mul_of_nonneg_right h (sq_nonneg t)).trans_eq
    (show (A/t^3+B/t)*t^2 = A/t+B*t by field_simp)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  rw [mul_div_assoc] at he ⊢
  linarith only [hc,he,mul_nonneg hb ht.le]

end Finset

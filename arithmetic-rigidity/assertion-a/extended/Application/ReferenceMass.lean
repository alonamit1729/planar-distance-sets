module

public import Application.ReferenceWitness
public import Application.RegularComparisonMass
import Application.RegularComparisonRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reference-law retention in §§8.1 and 8.4

The tests need only small mass in the original law, even when the
test events overlap each other or the discarded comparison set.
-/

public section
open Finset Real Filter
namespace PriceEntropy

private theorem test_mass {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
    (z : Y → ℂ) (R s : Finset ((Y × Y) × (Y × Y))) (T : ι → Finset ((Y × Y) × (Y × Y)))
    {η : ℝ} (hR : R ⊆ allComparisons z) (hs : s ⊆ R)
    (hT : ∀ i, T i ⊆ allComparisons z ∧ ∑ q ∈ T i, uniformSegmentWeight z q ≤ η)
    (hmiss : ∀ q ∈ R, q ∉ s → ∃ i, q ∈ T i) :
    (∑ q ∈ R, uniformSegmentWeight z q) - ∑ q ∈ s, uniformSegmentWeight z q ≤
      Fintype.card ι * η := by
  classical
  rw [← sum_sdiff_eq_sub hs]
  have he : ∑ q ∈ R \ s, uniformSegmentWeight z q ≤
      ∑ q ∈ R \ s, ∑ i, if q ∈ T i then uniformSegmentWeight z q else 0 := by
    apply sum_le_sum
    intro q hq
    have hp := uniformSegmentWeight_pos z q (hR (mem_sdiff.mp hq).1)
    obtain ⟨i,hi⟩ := hmiss q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2
    have hh (i : ι) (_ : i ∈ univ) : 0 ≤ if q ∈ T i then uniformSegmentWeight z q else 0 :=
      ite_nonneg hp.le le_rfl
    exact (ite_eq_left hi).symm.trans_le (single_le_sum hh (mem_univ i))
  rw [sum_comm] at he
  refine he.trans ((sum_le_sum (g := fun _ => η) fun i _ => ?_).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))
  rw [← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hq => (mem_filter.mp hq).2)
    (fun q hq _ => (uniformSegmentWeight_pos z q ((hT i).1 hq)).le)).trans (hT i).2

/-- If the point loss is at most `M L⁻ᵖ` and every additional test costs
at most `L⁻⁰·⁰⁰⁶`, the joint loss is bounded by `(8M+6)L⁻ᵖ`.
Both the pre-grid exponent 0.005 and final exponent 0.0025 are allowed. -/
theorem eventually_reference_mass {A M p : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hp : 0 < p) (hp' : p ≤ 1/200) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
      (z : Y → ℂ) (S : Finset Y) (D : Finset (Y × Y))
      (U s : Finset ((Y × Y) × (Y × Y))) (T : ι → Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → (Fintype.card ι:ℝ) ≤ 40*(log L)^2 →
      n - S.card ≤ M*(n/L^p) → (D.card:ℝ) ≤ n^2/L^(1/100:ℝ) →
      (U.card:ℝ) ≤ A * L^(4/25:ℝ) * n^3 →
      s ⊆ regularComparisons z S D U →
      (∀ i, T i ⊆ allComparisons z ∧ ∑ q ∈ T i, uniformSegmentWeight z q ≤ 1/L^(3/500:ℝ)) →
      (∀ q ∈ regularComparisons z S D U, q ∉ s → ∃ i, q ∈ T i) →
      n ≤ 2*S.card ∧ 1/2 ≤ ∑ q ∈ s, uniformSegmentWeight z q ∧
      1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ (8*M+6)/L^p := by
  have ho := isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/1000)
  filter_upwards [eventually_regular_comparison_rate hA, eventually_ge_atTop (1:ℝ),
    ho.bound (by norm_num : (0:ℝ) < 1/40),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (2*(8*M+6)))]
    with L hrate hl hsmall hlarge
  intro Y ι _ _ _ z S D U s T n hL hn hz hd hr hS hD hU hs hT hmiss
  have h₀ := zero_lt_one.trans_le hl
  have hn₀ := zero_lt_two.trans_le hn
  have htest := test_mass z (regularComparisons z S D U) s T (filter_subset _ _) hs hT hmiss
  have hb : (Fintype.card ι:ℝ)*(1/L^(3/500:ℝ)) ≤ 1/L^p := by
    rw [rpow_natCast,norm_of_nonneg (sq_nonneg _),
      norm_of_nonneg (rpow_nonneg h₀.le _)] at hsmall
    have he : (Fintype.card ι:ℝ) ≤ L^(1/1000:ℝ) := by linarith only [hr,hsmall]
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L^p)).trans ?_
    rw [← rpow_add h₀]
    exact rpow_le_rpow_of_exponent_le hl (by linarith only [hp'])
  have hu := (hrate (r := 0) (p := n) (d := 0) hn le_rfl (by positivity)
    le_rfl (Nat.cast_nonneg _) (by simp) (by simp) hU).2.1
  simp only [sub_self,mul_zero,zero_div,zero_add] at hu
  have hu' := hu.trans (one_div_le_one_div_of_le (by positivity)
    (rpow_le_rpow_of_exponent_le hl (by linarith only [hp'] : p ≤ 1/20)))
  have hd' := hD.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (rpow_le_rpow_of_exponent_le hl (by linarith only [hp'] : p ≤ 1/100)))
  have hm := regular_comparison_mass hz hn (by rw [← hL]; exact hd) S D U
  rw [← hL] at hm
  have hreg : 1 - ∑ q ∈ regularComparisons z S D U, uniformSegmentWeight z q ≤
      (8*M+5)/L^p := by
    refine hm.trans ((add_le_add (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) hn₀.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num))
        (sq_nonneg _))) hu').trans_eq ?_)
    change 8*(M*(n/L^p))/n + 4*(n^2/L^p)/n^2 + 1/L^p = _
    field_simp
    ring
  have htotal : 1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ (8*M+6)/L^p := by
    rw [show 8*M+6=(8*M+5)+1 by ring,add_div]
    exact (le_of_eq (by ring)).trans (add_le_add hreg (htest.trans hb))
  have hc : (8*M+6)/L^p ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change 2*(8*M+6) ≤ L^p at hlarge
    linarith only [hlarge]
  refine ⟨?_,by linarith only [hc,htotal],htotal⟩
  have hh : M*(n/L^p) ≤ n/2 := by
    rw [← mul_div_assoc,mul_comm M, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (by linarith only [hM] : M ≤ 8*M+6) (by positivity)).trans hc) hn₀.le).trans_eq ?_
    ring
  linarith only [hS,hh]

end PriceEntropy

module

public import Application.UniformSegments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Application.EmbeddingAgreement
import Application.GraphFromIncidence
import Application.IncidenceScale
import Reusable.Analysis.CollinearDistances
import Reusable.Combinatorics.ComplexIncidence
import Reusable.Combinatorics.CubicLinearTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segments removed by the line cutoff in Price §28

The map `z ↦ (z, conj z)` takes each real line in the plane to a subset of a
complex graph line. This treats vertical lines and all other directions together.
The largest line has at most one more point than the number of positive distances.
-/

@[expose] public noncomputable section

open Finset Real Classical
open scoped ComplexConjugate

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] {x : Y → ℂ}

/-- Point indices on the real affine line through the segment endpoints.
For coincident endpoints the parametrization gives the singleton point. -/
def segmentLine (x : Y → ℂ) (s : Y × Y) : Finset Y :=
  univ.filter fun i => ∃ t : ℝ, x i = t • (x s.2 - x s.1) + x s.1

/-- The line condition in the weight of a segment in §28. -/
def lineGood (x : Y → ℂ) (s : Y × Y) : Prop :=
  ((segmentLine x s).card : ℝ) ≤ log (2 * (Fintype.card Y : ℝ)) ^ (17/100 : ℝ)

/-- Distances from an endpoint of the collinear sample are all distinct. -/
theorem segmentLine_card_le (hx : Function.Injective x) (s : Y × Y) :
    (segmentLine x s).card ≤ (segmentLengths x).card + 1 := by
  let S := (segmentLine x s).image x
  have hs : S.Nonempty :=
    image_nonempty.mpr ⟨s.1, mem_filter.mpr ⟨mem_univ _, 0, by simp⟩⟩
  have hc : Collinear ℝ (S : Set ℂ) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨x s.1, x s.2 - x s.1, ?_⟩
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  obtain ⟨p, hp, hi⟩ := exists_injOn_dist_of_collinear hs hc
  have hsub : S.image (dist p) ⊆ insert 0 (segmentLengths x) := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    intro d hd
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    by_cases h : j = i
    · rw [h, dist_self]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_segmentLengths.mpr ⟨j, i, h, (dist_eq_norm _ _).symm⟩)
  have h := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_image_of_injOn hi, show S.card = _ from card_image_of_injective _ hx] at h
  exact h

private def lineLabel (x : Y → ℂ) (s : Y × Y) : ℂ × ℂ :=
  let d := x s.2 - x s.1
  let m := conj d / d
  (m, -(m * x s.1) + conj (x s.1))

private def linePoints (x : Y → ℂ) (a : ℂ × ℂ) :=
  univ.filter fun i => conj (x i) = a.1 * x i + a.2

private theorem linePoints_eq (hx : Function.Injective x) {s : Y × Y}
    (hs : s ∈ orderedSegments Y) : linePoints x (lineLabel x s) = segmentLine x s := by
  let d := x s.2 - x s.1
  have hd : d ≠ 0 := sub_ne_zero.mpr (hx.ne (mem_offDiag.mp hs).2.2.symm)
  have hd' := (map_ne_zero (starRingEnd ℂ)).mpr hd
  ext i
  let u := x i - x s.1
  have hq : conj u = conj d / d * u ↔ conj (u/d) = u/d := by
    rw [map_div₀, div_eq_iff hd', div_mul_eq_mul_div, mul_comm (conj d),
      ← div_mul_eq_mul_div]
  simp only [linePoints, segmentLine, mem_filter, mem_univ, true_and]
  change conj (x i) = conj d / d * x i + (-(conj d / d * x s.1) + conj (x s.1)) ↔ _
  rw [← add_assoc, ← sub_eq_add_neg, ← mul_sub, ← sub_eq_iff_eq_add, ← map_sub, hq]
  constructor
  · intro h
    refine ⟨(u/d).re, ?_⟩
    change x i = (u/d).re • d + x s.1
    rw [Complex.real_smul, Complex.conj_eq_iff_re.mp h, div_mul_cancel₀ _ hd, sub_add_cancel]
  · rintro ⟨t, ht⟩
    have hu : u / d = (t : ℂ) := by
      change (x i - x s.1) / d = _
      rw [ht, add_sub_cancel_right, Complex.real_smul, mul_div_cancel_right₀ _ hd]
    rw [hu, Complex.conj_ofReal]

private theorem endpoints_mem_segmentLine (x : Y → ℂ) (s : Y × Y) :
    s.1 ∈ segmentLine x s ∧ s.2 ∈ segmentLine x s :=
  ⟨mem_filter.mpr ⟨mem_univ _, 0, by simp⟩, mem_filter.mpr ⟨mem_univ _, 1, by simp⟩⟩

private theorem count_excluded_lines (hx : Function.Injective x) :
    let n : ℝ := Fintype.card Y
    let C : ℝ := (4 * 32)^3
    let t := max 2 (log (2 * n) ^ (17/100 : ℝ))
    (((orderedSegments Y).filter fun s => ¬ lineGood x s).card : ℝ) ≤
      3 * (C * n^2) / t + 2 * (C * n) * ((segmentLengths x).card + 1) := by
  intro n C t
  let U := (orderedSegments Y).filter fun s => ¬ lineGood x s
  let A := U.image (lineLabel x)
  let k (a : ℂ × ℂ) := ((linePoints x a).card : ℝ)
  have hsub : U ⊆ A.biUnion fun a => linePoints x a ×ˢ linePoints x a := by
    intro s hs
    refine mem_biUnion.mpr ⟨_, mem_image_of_mem (lineLabel x) hs, ?_⟩
    rw [linePoints_eq hx (mem_filter.mp hs).1]
    exact mem_product.mpr (endpoints_mem_segmentLine x s)
  have hk (a) (ha : a ∈ A) : t ≤ k a ∧ k a ≤ (segmentLengths x).card + 1 := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    obtain ⟨hs, hbad⟩ := mem_filter.mp hs
    obtain ⟨h₁, h₂⟩ := endpoints_mem_segmentLine x s
    have htwo : 2 ≤ (segmentLine x s).card :=
      one_lt_card.mpr ⟨_, h₁, _, h₂, (mem_offDiag.mp hs).2.2⟩
    unfold k
    rw [linePoints_eq hx hs]
    exact ⟨max_le (by exact_mod_cast htwo) (le_of_not_ge hbad),
      by exact_mod_cast segmentLine_card_le hx s⟩
  have ht : 2 ≤ t := le_max_left _ _
  have htail (r : ℝ) (hr : t ≤ r) :
      ((A.filter fun a => r ≤ k a).card : ℝ) ≤ C * n^2 / r^3 + C * n / r := by
    have hg : ComplexGraphIncidence 32 := Complex.graph_incidence_le
    exact hg.rich (by norm_num) x (fun i => conj (x i)) hx (A.filter fun a => r ≤ k a)
      r (ht.trans hr) (fun _ h => (mem_filter.mp h).2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsum := sum_sq_le_of_cubic_linear_tail (s := A) (x := k)
    (by positivity : 0 ≤ C * n^2) (by positivity : 0 ≤ C * n) (zero_lt_two.trans_le ht)
    (by positivity : (0 : ℝ) ≤ (segmentLengths x).card + 1) hk htail
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  simpa only [Nat.cast_sum, card_product, Nat.cast_mul, k, sq] using hsum

/-- The ordered segments excluded by the real-line cutoff in (28.3) number
at most an absolute constant times `n² / L^(17/100)`. -/
theorem excluded_lines : ∃ C : ℝ, 1 ≤ C ∧ ∀ {Y : Type*} [Fintype Y] (x : Y → ℂ),
    Function.Injective x → 2 ≤ (Fintype.card Y : ℝ) →
    ((segmentLengths x).card : ℝ) ≤ (Fintype.card Y : ℝ) / √(log (2 * (Fintype.card Y : ℝ))) →
    (((orderedSegments Y).filter fun s => ¬ lineGood x s).card : ℝ) ≤
      C * (Fintype.card Y : ℝ)^2 * log (2 * (Fintype.card Y : ℝ)) ^ (-(17/100) : ℝ) := by
  let B : ℝ := (4 * 32)^3
  refine ⟨7 * B, by unfold B; norm_num, ?_⟩
  intro Y _ x hx hn hd
  let n : ℝ := Fintype.card Y
  let L := log (2 * n)
  let t := L ^ (17/100 : ℝ)
  have hn₀ : 0 < n := zero_lt_two.trans_le hn
  have hL : 1 ≤ L := one_le_log_twice hn
  have ht : 0 < t := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have htL : t ≤ √L := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLn : √L ≤ n := by
    rw [sqrt_le_left hn₀.le]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by nlinarith only [sq_nonneg (n-1)])
  have hD : (segmentLengths x).card + (1 : ℝ) ≤ 2 * (n / t) := by
    rw [two_mul]
    exact add_le_add (hd.trans (div_le_div_of_nonneg_left hn₀.le ht htL))
      ((le_div_iff₀ ht).mpr (by rw [one_mul]; exact htL.trans hLn))
  have hB : 0 ≤ B := by unfold B; positivity
  apply (count_excluded_lines hx).trans
  refine (add_le_add (div_le_div_of_nonneg_left (by positivity) ht (le_max_right 2 t))
    (mul_le_mul_of_nonneg_left hD (by positivity))).trans_eq ?_
  rw [Real.rpow_neg (zero_le_one.trans hL)]
  change 3 * (B * n^2) / t + 2 * (B * n) * (2 * (n / t)) = 7 * B * n^2 * t⁻¹
  ring

/-- Version for each fixed distance coefficient G ≥ 1, including 10. -/
theorem excluded_lines_fixed {G : ℝ} (hG : 1 ≤ G) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {Y : Type*} [Fintype Y] (x : Y → ℂ),
    Function.Injective x → 2 ≤ (Fintype.card Y : ℝ) →
    ((segmentLengths x).card : ℝ) ≤ G * (Fintype.card Y : ℝ) / √(log (2 * (Fintype.card Y : ℝ))) →
    (((orderedSegments Y).filter fun s => ¬ lineGood x s).card : ℝ) ≤
      C * (Fintype.card Y : ℝ)^2 * log (2 * (Fintype.card Y : ℝ)) ^ (-(17/100) : ℝ) := by
  let B : ℝ := (4 * 32)^3
  refine ⟨(3+2*(G+1)) * B, by unfold B; linarith only [hG], ?_⟩
  intro Y _ x hx hn hd
  let n : ℝ := Fintype.card Y
  let L := log (2 * n)
  let t := L ^ (17/100 : ℝ)
  have hn₀ : 0 < n := zero_lt_two.trans_le hn
  have hL : 1 ≤ L := one_le_log_twice hn
  have ht : 0 < t := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have htL : t ≤ √L := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLn : √L ≤ n := by
    rw [sqrt_le_left hn₀.le]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by nlinarith only [sq_nonneg (n-1)])
  have hD : (segmentLengths x).card + (1 : ℝ) ≤ (G+1) * (n / t) := by
    rw [add_mul, one_mul, ← mul_div_assoc]
    exact add_le_add (hd.trans (div_le_div_of_nonneg_left
      (mul_nonneg (zero_le_one.trans hG) hn₀.le) ht htL))
      ((le_div_iff₀ ht).mpr (by rw [one_mul]; exact htL.trans hLn))
  have hB : 0 ≤ B := by unfold B; positivity
  apply (count_excluded_lines hx).trans
  refine (add_le_add (div_le_div_of_nonneg_left (by positivity) ht (le_max_right 2 t))
    (mul_le_mul_of_nonneg_left hD (by positivity))).trans_eq ?_
  rw [Real.rpow_neg (zero_le_one.trans hL)]
  change 3 * (B * n^2) / t + 2 * (B * n) * ((G+1) * (n / t)) = (3+2*(G+1)) * B * n^2 * t⁻¹
  ring

end PriceEntropy

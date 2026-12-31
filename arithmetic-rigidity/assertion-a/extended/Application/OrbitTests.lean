module

public import Application.ReferenceMass
import Application.RegularComparisonRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The strict and complementary orbit tests of §8.1

Test the field secant quotient before restricting the point population.
A sign-invariant score applies simultaneously to both target orders.
Possible scores include the deviation of the modulus from one, the
absolute imaginary part, and zero for a coordinate requiring no test.
-/

public section
open Finset Real Filter
namespace PriceEntropy

variable {Y F : Type*} [Field F]

/-- The multiplier on a comparison in a chosen embedding of the point
field. Its arguments are a pair of matches. -/
@[expose] noncomputable def embeddedRatio (σ : F →+* ℂ) (y : Y → F)
    (q : (Y × Y) × (Y × Y)) :=
  σ ((y q.2.2 - y q.1.2)/(y q.2.1 - y q.1.1))

/-- The ratio at a motion label need not be recomputed in each embedding. -/
theorem embeddedRatio_eq (φ σ : F →+* ℂ) (y : Y → F)
    {q : (Y × Y) × (Y × Y)} {a : F} (ha : φ a = (directMotion (φ ∘ y) q).1) :
    embeddedRatio σ y q = σ a := by
  apply congrArg σ
  apply φ.injective
  rw [ha,map_div₀,map_sub,map_sub]
  rfl

/-- Every test of mass strictly above the §8.1 cutoff has a witness
in the initial regular family. This is used separately for the two
scores of a separated orbit before any additional restrictions. -/
theorem exists_strict_test_witness [Fintype Y] [DecidableEq Y]
    (φ σ : F →+* ℂ) (y : Y → F) (score : ℂ → ℝ)
    (R : Finset ((Y × Y) × (Y × Y))) {J : Finset (ℂ × ℂ)}
    (a : ↥J → F) (G : Finset ↥J) (δ η : ℝ)
    (ha : ∀ j, φ (a j) = j.val.1) (hn : 2 ≤ (Fintype.card Y:ℝ))
    (hr : R ⊆ allComparisons (φ ∘ y))
    (hcov : ∀ q ∈ R, ∃ j ∈ G, j.val = directMotion (φ ∘ y) q)
    (hm : 1 - ∑ q ∈ R, uniformSegmentWeight (φ ∘ y) q ≤ η)
    (ht : η < ∑ q ∈ allComparisons (φ ∘ y) with δ < score (embeddedRatio σ y q),
      uniformSegmentWeight (φ ∘ y) q) :
    ∃ q ∈ R, ∃ j ∈ G, j.val = directMotion (φ ∘ y) q ∧ δ < score (σ (a j)) := by
  classical
  let z := φ ∘ y
  let T := (allComparisons z).filter fun q => δ < score (embeddedRatio σ y q)
  have h : ¬ T ⊆ allComparisons z \ R := by
    intro he
    have hh := sum_le_sum_of_subset_of_nonneg (f := uniformSegmentWeight z) he
      (fun q hq _ => (uniformSegmentWeight_pos z q (mem_sdiff.mp hq).1).le)
    rw [sum_sdiff_eq_sub hr,sum_uniformSegmentWeight z hn] at hh
    exact ht.not_ge (hh.trans hm)
  obtain ⟨q,hq,hq'⟩ := not_subset.mp h
  have hmem : q ∈ R := by
    by_contra hs
    exact hq' (mem_sdiff.mpr ⟨(mem_filter.mp hq).1,hs⟩)
  obtain ⟨j,hj,he⟩ := hcov q hmem
  refine ⟨q,hmem,j,hj,he,?_⟩
  rw [← embeddedRatio_eq φ σ y (q := q) (a := a j) (by rw [ha,he])]
  exact (mem_filter.mp hq).2

set_option maxHeartbeats 800000 in
/-- Apply any collection of sign-invariant tests with individual
failure mass at most `L^(-0.006)`. The resulting event retains both
orders, loses at most `14 L^(-0.005)` and includes a common square-gap
witness for every selected embedding. The result also transports
the strict test on *any* score to the earlier regular family. -/
theorem eventually_orbit_tests {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y F I : Type*} [Field F] [Fintype Y] [DecidableEq Y] [Fintype I]
      (φ : F →+* ℂ) (σ : I → F →+* ℂ) (y : Y → F) (V : I → Y → ℂ)
      (P S : Finset Y) (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let z := φ ∘ y
      let n := (Fintype.card Y:ℝ)
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      let R := regularComparisons z S D U
      let δ := exp (-(L^(1/10000:ℝ)))
      let η := 1/L^(3/500:ℝ)
      ∀ (a : ↥J → F) (G : Finset ↥J) (score : I → ℂ → ℝ),
      let u := fun i j => σ i (a j)
      let bad := fun i => (allComparisons z).filter fun q => δ < score i (embeddedRatio (σ i) y q)
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → (Fintype.card I:ℝ) ≤ 40*(log L)^2 →
      n - S.card ≤ n/L^(1/100:ℝ) → (D.card:ℝ) ≤ n^2/L^(1/100:ℝ) →
      (U.card:ℝ) ≤ B * L^(4/25:ℝ) * n^3 →
      (∀ j, φ (a j) = j.val.1) → CommonCoordinates z L J V u P → S ⊆ P →
      (∀ q ∈ R, ∃ j ∈ G, ∃ j' ∈ G, j.val = directMotion z q ∧
        j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
        ∀ i, u i j' = -u i j) →
      (∀ i w, score i (-w) = score i w) →
      (∀ i, ∑ q ∈ bad i, uniformSegmentWeight z q ≤ η) →
      (∀ i (f : ℂ → ℝ), η < ∑ q ∈ allComparisons z with δ < f (embeddedRatio (σ i) y q),
        uniformSegmentWeight z q →
        ∃ q ∈ R, ∃ j ∈ G, j.val = directMotion z q ∧ δ < f (u i j)) ∧
      ∃ s ⊆ R, ∃ G' ⊆ G,
        (∀ q ∈ R, q ∉ s → ∃ i, q ∈ bad i) ∧
        1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) ∧
        (∀ j ∈ G', ∀ i, score i (u i j) ≤ δ) ∧
        (∀ q ∈ s, ∃ j ∈ G', ∃ j' ∈ G', j.val = directMotion z q ∧
          j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
          ∀ i, u i j' = -u i j) ∧
        ∃ q ∈ s, ∃ j ∈ G', j.val = directMotion z q ∧
          ∀ i, exp (-(log L)^500) ≤ ‖(u i j)^2 - 1‖ := by
  classical
  filter_upwards [eventually_reference_mass hB (M := 1) zero_le_one
      (show (0:ℝ) < 1/200 by norm_num) le_rfl,
    eventually_reference_witness, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (40:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/250)).eventually
      (eventually_ge_atTop 13),
    eventually_regular_comparison_rate hB] with L hm hw hl hh hη hc
  intro Y F I _ _ _ _ φ σ y V P S D U z n J R δ η a G score u bad
    hL hn hz hd hi hS hD hU ha hcoord hs hcov hneg ht
  have h₀ := zero_lt_one.trans_le hl
  have hn₀ := zero_lt_two.trans_le hn
  constructor
  · have hu := (hc (r := 0) (p := n) (d := 0) hn le_rfl (by positivity)
      le_rfl (Nat.cast_nonneg _) (by simp) (by simp) hU).2.1
    simp only [sub_self,mul_zero,zero_div,zero_add] at hu
    have hu' := hu.trans (one_div_le_one_div_of_le (by positivity)
      (rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ)/100 ≤ 1/20)))
    have hsign := regular_comparison_mass hz hn (by rw [← hL]; exact hd) S D U
    rw [← hL] at hsign
    have hreg : 1 - ∑ q ∈ R, uniformSegmentWeight z q ≤ η := by
      refine hsign.trans ((add_le_add (add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) hn₀.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num))
          (sq_nonneg _))) hu').trans ?_)
      change 8*(n/L^(1/100:ℝ))/n + 4*(n^2/L^(1/100:ℝ))/n^2 + 1/L^(1/100:ℝ) ≤ _
      refine le_trans (b := 13/L^(1/100:ℝ)) (by apply le_of_eq; field_simp; ring) ?_
      unfold η
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      refine (mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ L^(3/500:ℝ))).trans ?_
      rw [← rpow_add h₀]
      exact rpow_le_rpow_of_exponent_le hl (by norm_num)
    intro i f h
    refine exists_strict_test_witness φ (σ i) y f R a G δ η ha hn (filter_subset _ _) ?_ hreg h
    intro q hq
    obtain ⟨j,hj,_,_,he,_⟩ := hcov q hq
    exact ⟨j,hj,he⟩
  let s := R.filter fun q => ∀ i, q ∉ bad i
  let G' := G.filter fun j => ∀ i, score i (u i j) ≤ δ
  have hsub : s ⊆ R := filter_subset _ _
  have hmiss (q) (hq : q ∈ R) (he : q ∉ s) : ∃ i, q ∈ bad i := by
    by_contra! hh
    exact he (mem_filter.mpr ⟨hq,hh⟩)
  have hsmall : n - S.card ≤ 1*(n/L^(1/200:ℝ)) := by
    rw [one_mul]
    exact hS.trans (div_le_div_of_nonneg_left hn₀.le (by positivity)
      (rpow_le_rpow_of_exponent_le hl (by norm_num)))
  obtain ⟨_,hmass,hloss⟩ := hm z S D U s bad hL hn hz hd hi hsmall hD hU hsub
    (fun i => ⟨filter_subset _ _,ht i⟩) hmiss
  have hpass (q) (hq : q ∈ s) : ∃ j ∈ G', ∃ j' ∈ G', j.val = directMotion z q ∧
      j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
      ∀ i, u i j' = -u i j := by
    obtain ⟨j,hj,j',hj',he,he',hsign⟩ := hcov q (hsub hq)
    have hgood (i : I) : score i (u i j) ≤ δ := by
      by_contra! h
      have hratio : embeddedRatio (σ i) y q = u i j :=
        embeddedRatio_eq φ (σ i) y (a := a j) (by rw [ha,he])
      apply (mem_filter.mp hq).2 i
      exact mem_filter.mpr ⟨(mem_filter.mp (hsub hq)).1,by rw [hratio]; exact h⟩
    refine ⟨j,mem_filter.mpr ⟨hj,hgood⟩,j',mem_filter.mpr ⟨hj',?_⟩,he,he',hsign⟩
    intro i
    rw [hsign,hneg]
    exact hgood i
  refine ⟨s,hsub,G',filter_subset _ _,hmiss,by rw [show (8:ℝ)*1+6=14 by norm_num] at hloss; exact hloss,
    fun _ h => (mem_filter.mp h).2,hpass,?_⟩
  have hr : (Fintype.card I:ℝ) ≤ (log L)^10 := by
    refine hi.trans ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_)
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [hh]) (by decide)
  refine hw z V P S D U s u G' hL hn hz hd hr hcoord hs hsub hmass ?_
  intro q hq
  obtain ⟨j,hj,_,_,he,_⟩ := hpass q hq
  exact ⟨j,hj,he⟩

end PriceEntropy

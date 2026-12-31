module

public import Application.BoxThinCell
public import Application.ComparisonEnds
import Application.CellCrossEnergy
import Application.BoxLossRates
import Reusable.Analysis.DiskPairCover
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing pairs in a fractional ideal box

The fixed factor one half in the separation radius lets us use a covering by
overlapping disks, with no regularity requirement on the point distribution.
-/

public section
open Real Finset Module Filter
open scoped nonZeroDivisors
namespace PriceEntropy
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

/-- Uniform in the field, ideal, radii and finite sample. From the whole-square
lower count of §28 and the rich-motion input, extract a comparison set with
the §29 entropy budget, both middle orders, and simultaneous separation
on both segments in every embedding. -/
theorem eventually_retained_box_comparisons {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ q : ℝ in atTop, ∀ {R K Y : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K] [Fintype Y] [DecidableEq Y]
    (x : Y → ℂ) (z : Y → K) (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let H := L^(3/20:ℝ)
    2 ≤ n → q^(100000000:ℕ) ≤ L^(1/1000:ℝ) → (finrank ℚ K:ℝ) ≤ q →
    Function.Injective x → RichMotionBound x C → Function.Injective z → I ≠ 0 →
    (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp q * (I.absNorm:ℝ) →
    (∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp q ∧ (m:K)*z i ∈ I) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    n^3*L / exp (60000000*log q) ≤ ((allComparisons x).card:ℝ) →
    4 ≤ q ∧ 1 ≤ log q ∧ q^41 ≤ L^(2/25:ℝ) ∧
    ∃ s ⊆ allComparisons x, n^3*L ≤ (s.card:ℝ) * exp (60000001*log q) ∧
      (∀ p ∈ s, directMotion x p ∈ middleMotions x (exp H) ∧
        directMotion x ((p.1.1,p.2.2),(p.2.1,p.1.2)) ∈ middleMotions x (exp H)) ∧
      ∀ p ∈ s, ∀ σ : K →ₐ[ℚ] ℂ,
        exp (-(q^3))*ρ σ/2 < ‖σ (z p.1.1) - σ (z p.2.1)‖ ∧
        exp (-(q^3))*ρ σ/2 < ‖σ (z p.1.2) - σ (z p.2.2)‖ := by
  classical
  filter_upwards [eventually_box_loss_rates hC] with q hrate
  intro R K Y _ _ _ _ _ _ _ _ _ _ _ x z I ρ n L H hn hT hdq hx hrich hz hI hρ
    hvol hden hpt hcount
  obtain ⟨hq,hen,hV,hH,hl,hloss⟩ := hrate n hn hT
  let δ := exp ((-(q^3)+5*q^2)/2)
  let B := 200*C*(1+2*log (n/2))*n^3*δ
  have hbad (σ : K →ₐ[ℚ] ℂ) :
      ∃ U : Finset ((Y × Y) × (Y × Y)), (U.card:ℝ) ≤ B ∧
        ∀ p ∈ allComparisons x, p ∉ U →
          exp (-(q^3))*ρ σ/2 < ‖σ (z p.1.1) - σ (z p.2.1)‖ ∧
          exp (-(q^3))*ρ σ/2 < ‖σ (z p.1.2) - σ (z p.2.2)‖ := by
    obtain ⟨A,v,hv,hsum,hcov⟩ := exists_ball_pair_cover (fun i => σ (z i))
      (mul_pos (exp_pos (-(q^3))) (hρ σ))
    have hsize (i) (hi : i ∈ A) : ((v i).card:ℝ) ≤ n*δ^2 := by
      have he : δ^2 = exp (-(q^3)+5*q^2) := by
        unfold δ
        rw [← Real.exp_nat_mul]
        push_cast
        congr 1
        ring
      rw [he]
      exact card_thin_box_cell z I ρ hq hdq hen hz hI hρ hvol hden hpt σ _ _ (hv i hi)
    obtain ⟨U,hU,hu⟩ := card_cell_comparisons hC hx hn hrich A v (exp_pos _).le hsize
      (hsum.trans (mul_le_mul_of_nonneg_right
        (by norm_num [Complex.finrank_real_complex]) (Nat.cast_nonneg _)))
    refine ⟨U,hU,fun p hp hpU => ⟨lt_of_not_ge fun e => ?_,lt_of_not_ge fun e => ?_⟩⟩
    · obtain ⟨i,hi,h⟩ := hcov _ _ e
      exact (hu p hp hpU i hi).1 h
    · obtain ⟨i,hi,h⟩ := hcov _ _ e
      exact (hu p hp hpU i hi).2 h
  choose U hu hgood using hbad
  have hB : 0 ≤ B := by
    have h₀ := log_nonneg (show 1 ≤ n/2 by linarith only [hn])
    have hn₀ : 0 < n := by linarith only [hn]
    unfold B δ
    positivity
  have hsum : ((univ.biUnion U).card:ℝ) ≤ q*B := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun i _ => hu i)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, AlgHom.card]
    exact mul_le_mul_of_nonneg_right hdq hB
  obtain ⟨D,hD,hmid⟩ := comparison_ends hC hH hn hx hrich
  let E := D ∪ univ.biUnion U
  let s := allComparisons x \ E
  have hsub : s ⊆ allComparisons x := sdiff_subset
  have hnot (p) (hp : p ∈ s) : p ∉ D ∧ p ∉ univ.biUnion U :=
    not_or.mp (mt mem_union.mpr (mem_sdiff.mp hp).2)
  refine ⟨hq,hl,hV,s,hsub,?_,fun p hp => hmid p (hsub hp) (hnot p hp).1,?_⟩
  · have h1 : ((allComparisons x).card:ℝ) ≤ (s.card:ℝ) + (E.card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := allComparisons x) (t := E))
    have h2 : (E.card:ℝ) ≤ (D.card:ℝ) + ((univ.biUnion U).card:ℝ) := by
      exact_mod_cast card_union_le D (univ.biUnion U)
    rw [← div_le_iff₀ (exp_pos _)]
    change 12*C*H*n^3 + q*B + n^3*L / exp (60000001*log q) ≤ _ at hloss
    change (D.card:ℝ) ≤ 12*C*H*n^3 at hD
    linarith only [h1,h2,hD,hsum,hloss,hcount]
  · intro p hp σ
    exact hgood σ p (hsub hp) (fun e => (hnot p hp).2 (mem_biUnion.mpr ⟨σ,mem_univ _,e⟩))

end PriceEntropy

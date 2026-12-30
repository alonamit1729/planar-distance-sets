import Application.CountMiddle
import Application.PointPartition
import Application.JetCover
import Application.EqualCapIncidence
import Application.SpatialSummation
import Application.TwoRichQuadricBound
import Application.RichMotionEnergy
import Application.ComparisonEnds
import Application.UniformSegments
import Reusable.Combinatorics.ComplexIncidence
import Reusable.InformationTheory.UniformFiberPairs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# A check on the part of PriceEntropy24 that builds without `Application/RestoreStage.lean`

Written by Claude, 30 December 2026. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The first two theorems only compose declarations of the archive. They say that the archive proves
the Guth–Katz bound for rich motions, and the bound for pairs of segments of equal length, with an
absolute constant and no incidence hypothesis. The third adds the Cauchy–Schwarz step and states
the distinct distances theorem for finite subsets of the plane.
-/

open PriceEntropy Finset InformationTheory

/-- The Guth–Katz tail for direct planar motions with an absolute constant: for every finite
planar set, every subset `A` and every `r ≥ 2`, at most `C |A|³ / r²` direct isometries carry
`r` or more points of `A` to points of `A`. -/
theorem replay_rich_motions :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Function.Injective z → RichMotionBound z C := by
  obtain ⟨K, hk, two⟩ := Wall.equal_cap_two_rich
  have hb : (1:ℝ) ≤ 32 := by norm_num
  have g : ComplexGraphIncidence 32 := Complex.graph_incidence_le
  obtain ⟨hd, mid⟩ := point_richCellCover.middle (by decide) hb g (by norm_num)
  have hss := mid.spatial hd g hb
  have htwo := two.spatial hk
  refine ⟨_, ?_, fun z hz => htwo.richMotionBound hz (by nlinarith only [hb, hd]) hss⟩
  positivity

/-- The Guth–Katz bound for the number of pairs of ordered segments of equal length. -/
theorem replay_segment_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Function.Injective z → 2 ≤ (Fintype.card Y : ℝ) → ∀ A : Finset Y,
      ((sameFiberPairs A.offDiag A.offDiag (segmentLength z)).card : ℝ) ≤
        C * (1 + 2 * Real.log ((Fintype.card Y : ℝ) / 2)) * A.card^3 := by
  obtain ⟨C, hC, h⟩ := replay_rich_motions
  exact ⟨C, hC, fun z hz hn A => (h z hz).segment_energy hz hn hC A⟩

/-- The two ways of counting distances agree. The proof is that of the private lemma
`segmentLengths_coe` in `Application/NormalizeSample.lean` of the archive. -/
theorem segmentLengths_coe' (P : Finset ℂ) :
    segmentLengths (fun x : ↥P => (x:ℂ)) = P.offDiag.image (fun s => dist s.1 s.2) := by
  ext d
  rw [mem_segmentLengths, mem_image]
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨(y,x),mem_offDiag.mpr ⟨y.property,x.property,fun he => h (Subtype.ext he.symm)⟩,
      dist_eq_norm _ _⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
    exact ⟨⟨y,hy⟩,⟨x,hx⟩,fun he => hxy (congrArg Subtype.val he.symm),
      (dist_eq_norm x y).symm⟩

/-- The distinct distances theorem of Guth and Katz: `n ≥ 2` points of the plane determine at
least `c n / (1 + 2 log (n/2))` distinct distances, with an absolute constant `c > 0`. -/
theorem replay_distinct_distances :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
      c * P.card / (1 + 2 * Real.log ((P.card:ℝ) / 2)) ≤
        ((P.offDiag.image (fun s => dist s.1 s.2)).card : ℝ) := by
  obtain ⟨C, hC, h⟩ := replay_segment_energy
  refine ⟨1/(4*(C+1)), by positivity, fun P hP => ?_⟩
  classical
  have hz : Function.Injective (fun x : ↥P => (x:ℂ)) := Subtype.val_injective
  have hcard : (Fintype.card ↥P : ℝ) = P.card := by simp
  have hn2 : (2:ℝ) ≤ P.card := by exact_mod_cast hP
  have hQ := h (fun x : ↥P => (x:ℂ)) hz (by rw [hcard]; exact hn2) (univ : Finset ↥P)
  rw [card_univ, hcard] at hQ
  have hm : ((orderedSegments ↥P).card : ℝ) = P.card * ((P.card:ℝ) - 1) := by
    rw [card_orderedSegments, hcard]
  have hSne : (orderedSegments ↥P).Nonempty := by
    rw [← card_pos]
    have : (0:ℝ) < ((orderedSegments ↥P).card : ℝ) := by rw [hm]; nlinarith
    exact_mod_cast this
  have h1 := sum_uniformFiberWeight ℝ (segmentLength (fun x : ↥P => (x:ℂ))) hSne
  have h2 := sum_sq_uniformFiberWeight ℝ (segmentLength (fun x : ↥P => (x:ℂ)))
    (orderedSegments ↥P)
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := sameFiberPairs (orderedSegments ↥P) (orderedSegments ↥P)
      (segmentLength (fun x : ↥P => (x:ℂ))))
    (f := fun q => uniformFiberWeight ℝ (orderedSegments ↥P)
      (segmentLength (fun x : ↥P => (x:ℂ))) q)
  rw [h1, h2, hm] at hcs
  have hD : ((orderedSegments ↥P).image (segmentLength (fun x : ↥P => (x:ℂ)))).card =
      (P.offDiag.image (fun s => dist s.1 s.2)).card := by
    rw [← segmentLengths_coe' P]; rfl
  rw [hD] at hcs
  -- notation
  set n : ℝ := (P.card:ℝ) with hn
  set D : ℝ := ((P.offDiag.image (fun s => dist s.1 s.2)).card : ℝ) with hDdef
  set Q : ℝ := ((sameFiberPairs (orderedSegments ↥P) (orderedSegments ↥P)
      (segmentLength (fun x : ↥P => (x:ℂ)))).card : ℝ) with hQdef
  set ℓ : ℝ := 1 + 2 * Real.log (n / 2) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    have : 0 ≤ Real.log (n / 2) := Real.log_nonneg (by linarith)
    linarith
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hQle : Q ≤ C * ℓ * n^3 := hQ
  have hmpos : 0 < n * (n - 1) := by nlinarith
  -- Cauchy–Schwarz: (n(n-1))² ≤ Q D
  have hmain : (n * (n - 1))^2 ≤ Q * D := by
    have h3 : (1:ℝ)^2 ≤ Q * (D / (n * (n - 1))^2) := hcs
    rw [one_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
    linarith
  have hlow : n^4 / 4 ≤ (n * (n - 1))^2 := by
    have : n / 2 ≤ n - 1 := by linarith
    have h5 : n * (n / 2) ≤ n * (n - 1) := mul_le_mul_of_nonneg_left this (by linarith)
    have h6 : 0 ≤ n * (n / 2) := by positivity
    calc n^4 / 4 = (n * (n / 2))^2 := by ring
      _ ≤ (n * (n - 1))^2 := pow_le_pow_left₀ h6 h5 2
  have hup : Q * D ≤ (C + 1) * ℓ * n^3 * D := by
    have : Q ≤ (C + 1) * ℓ * n^3 := by
      have : 0 ≤ ℓ * n^3 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hD0
  have hfin : n^4 / 4 ≤ (C + 1) * ℓ * n^3 * D := hlow.trans (hmain.trans hup)
  have hn3 : 0 < n^3 := by positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ℓ)]
  have hC1 : 0 < C + 1 := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  -- goal: n ≤ D * ℓ * (4 * (C+1))
  have : n * n^3 ≤ (D * ℓ * (4 * (C + 1))) * n^3 := by nlinarith
  exact le_of_mul_le_mul_right this hn3

#check @replay_rich_motions
#check @replay_distinct_distances
#print axioms replay_rich_motions
#print axioms replay_segment_energy
#print axioms replay_distinct_distances
#print axioms PriceEntropy.Wall.equal_cap_two_rich
#print axioms PriceEntropy.point_richCellCover
#print axioms PriceEntropy.comparison_ends
#print axioms Complex.graph_incidence_le

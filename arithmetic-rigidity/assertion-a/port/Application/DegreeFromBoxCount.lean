module

public import Application.BoxDegreeIdeal
public import Application.TwoRichQuadricBound
import Application.BoxEmbeddings
import Application.BoxNonreal
import Application.BoxMotions
import Application.BoxRetained
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Degree of a specified fractional ideal box from the whole-square count

This is the implication of Price §29 from the count in §28. The conclusion
concerns the original field, even if the coordinates lie in a proper subfield.
No discriminant or conjugate-radius symmetry enters once the count is given.
-/

public section
open Real Finset Module Filter
open scoped nonZeroDivisors
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 6500000

/-- Uniform logarithmic degree bound from two spatial incidence estimates and
the §28 lower count. The threshold and constant precede the choice of field,
embedding, ideal, radii and sample. The sample is already in box coordinates. -/
theorem degree_of_box_count {C D : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C) (two : SpatialTwoRichBound D) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ q : ℝ in atTop,
    ∀ {R K Y : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K] [Fintype Y] [DecidableEq Y]
    (ι : K →ₐ[ℚ] ℂ) (τ : K ≃ₐ[ℚ] K) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    (∀ a, ι (τ a) = star (ι a)) → 2 ≤ n →
    q^(100000000:ℕ) ≤ L^(1/1000:ℝ) → (finrank ℚ K:ℝ) ≤ q →
    Function.Injective z → I ≠ 0 → (∀ σ, 0 < ρ σ) →
    (∏ σ, ρ σ) ≤ n * exp q * (I.absNorm:ℝ) →
    (∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp q ∧ (m:K)*z i ∈ I) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    n^3*L / exp (60000000*log q) ≤ ((allComparisons (fun i => ι (z i))).card:ℝ) →
    (finrank ℚ K:ℝ) ≤ H * log q := by
  classical
  let : ∀ f, RCLike (boxScalar f) := boxRCLike
  obtain ⟨H,hH,hdegree⟩ := box_degree_of_ideal boxScalar
    (by norm_num : (320:ℝ) ≤ 60000001) hC spatial
  have hE : 0 ≤ max (D+1) 1 * (8*C)^2 :=
    mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (10000:ℝ),
    eventually_retained_box_comparisons hE] with q hHq hq hretain
  intro R K Y _ _ _ _ _ _ _ _ _ _ _ ι τ z I ρ n L hτ hn hT hdq hz hI hρ hvol hden hpt hc
  let x := fun i => ι (z i)
  have hx : Function.Injective x := (show Function.Injective ι from ι.injective).comp hz
  obtain ⟨hq₀,hl,hV,s,hs,hcard,hmid,hsep⟩ := hretain x z I ρ hn hT hdq hx
    (two.richMotionBound hx hC spatial) hz hI hρ hvol hden hpt hc
  have hne : ∃ a, τ a ≠ a := by
    obtain ⟨i,hi⟩ := nonreal_of_box_count x hx hq₀ hn hT hc
    exact ⟨z i,fun e => hi ((hτ (z i)).symm.trans (congrArg ι e))⟩
  obtain ⟨a,b,ha,hlog,hact⟩ := box_motions ι τ hτ x z hx (fun _ => rfl) ρ hρ hpt hq₀ s hs hsep
  obtain ⟨r,hr,hrq,f,p,t,hdim,hpoint,hdom,hmap⟩ :=
    exists_box_embedding_blocks ι τ hτ hne z ρ hρ hpt hq hdq a b ha hlog
  let : NeZero r := ⟨hr.ne'⟩
  have hq₁ : 1 ≤ q := by linarith only [hq₀]
  let T : BoxParameters 60000001 :=
    { n := Fintype.card Y
      r := r
      q := q
      J := q^12
      A := 60000001*log q
      q_ge := hq₁
      V_le := hV
      r_pos := hr
      r_le := by nlinarith only [hq₁,hrq]
      J_ge := le_rfl
      J_le := by linarith only [one_le_pow₀ hq₁ (n := 12)]
      A_ge := by linarith only [hl]
      A_le := le_rfl }
  have hy : 0 < Fintype.card Y := Nat.cast_pos (α := ℝ) |>.mp
    (show 0 < n by linarith only [hn])
  exact hdegree T hHq f x s p t z I ρ hy rfl hx
    (fun u hu => (mem_allComparisons hx).mp (hs hu))
    (fun u hu => (mem_filter.mp (hmid u hu).1).2) hcard hpoint
    (fun j v hv => hmap j v.1 v.2 (hact j v hv)) hdim hdq hz hI hvol hden hdom

end PriceEntropy

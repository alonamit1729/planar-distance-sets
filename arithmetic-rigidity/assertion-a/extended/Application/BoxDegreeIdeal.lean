module

public import Application.BoxArithmetic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A degree bound from box arithmetic and a retained comparison set

This is the terminal implication of §29. The size threshold is independent
of the number field, fractional ideal, radii, embedding order and sample.
The comparison count and realization of the blocks remain explicit inputs.
-/

public section
open Real Finset Module
open scoped nonZeroDivisors
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 4000000

/-- Once the box delivers the comparison data and the normalized point
blocks, the degree of the given field is logarithmic in the box parameter.
No packing, entropy or comparison between the degree and block count is
needed as a separate bound. -/
theorem box_degree_of_ideal {M C : ℝ} {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] (hM : 320 ≤ M) (hC : 1 ≤ C)
    (spatial : SpatialBound C) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ t : BoxParameters M, H ≤ t.q →
      let : NeZero t.r := ⟨Nat.ne_of_gt t.r_pos⟩
      ∀ (f : Fin t.r → F) {Y : Type} [Fintype Y] [DecidableEq Y]
        (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y)))
        (blocks : ∀ u : Fin t.r, PointBlock (K (f u)) Y ↥(motionLabels x s) t.q),
      let k := fun n => K (f (blockIndex t.r n))
      let p := fun n => blocks (blockIndex t.r n)
      let dim := Module.finrank ℝ (TangentSum k t.r)
      ∀ (b : ↥(motionLabels x s) → TangentSum k t.r)
        {R L : Type*} [CommRing R] [IsDedekindDomain R]
        [Module.Free ℤ R] [Module.Finite ℤ R] [Field L] [Algebra R L] [IsFractionRing R L]
        [Algebra ℚ L] [Module.Finite ℚ L]
        (z : Y → L) (I : FractionalIdeal R⁰ L) (ρ : (L →ₐ[ℚ] ℂ) → ℝ),
      0 < t.n → Fintype.card Y = t.n → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (t.n : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (t.n : ℝ) / k₀) →
      (t.n : ℝ) ^ 3 * log (2 * t.n) ≤ s.card * exp t.A →
      (∀ y, ‖pointPrefix p t.r y‖ ≤ exp (t.q ^ 12)) →
      (∀ j, ∀ v ∈ allMatches x j, pointPrefix p t.r v.2 =
        comparisonSlope p t.r j (pointPrefix p t.r v.1) + b j) →
      dim = finrank ℚ L → (finrank ℚ L:ℝ) ≤ t.q →
      Function.Injective z → I ≠ 0 →
      (∏ σ, ρ σ) ≤ (t.n:ℝ) * exp t.q * (I.absNorm:ℝ) →
      (∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp t.q ∧ (m:L)*z i ∈ I) →
      (∀ i j, ∀ σ : L →ₐ[ℚ] ℂ,
        ‖σ (z i) - σ (z j)‖ ≤ ‖pointPrefix p t.r i - pointPrefix p t.r j‖ * ρ σ) →
      (finrank ℚ L:ℝ) ≤ H * log t.q := by
  classical
  obtain ⟨H,hH,hbound⟩ := box_affine_le_log K hM hC spatial
  refine ⟨4*H,by linarith only [hH],?_⟩
  intro t hq _ f Y _ _ x s blocks k p dim b R L _ _ _ _ _ _ _ _ _ z I ρ
    hn hcard hx hc hk hrich hz hact heq hdq hinj hI hvol hden hdom
  let e := (stdOrthonormalBasis ℝ (TangentSum k t.r)).repr
  have hcell := box_cell_mass_of_fractional_ideal (pointPrefix p t.r) e 0
    (by linarith only [hM] : 5 ≤ M) (by linarith only [hH,hq] : 4 ≤ t.q)
    (by rw [hcard]; exact_mod_cast Nat.succ_le_of_lt hn) (by rw [hcard]; exact t.V_le)
    z I ρ heq hdq hinj hI (by rw [hcard]; exact hvol) hden hdom
  have hr := hbound t (by linarith only [hH,hq]) f x s blocks e 0 b
    hn hcard hx hc hk hrich hz hact hcell
  rw [← heq,mul_assoc]
  exact (point_dimension_le k t.r).trans (mul_le_mul_of_nonneg_left hr (by norm_num))

end PriceEntropy

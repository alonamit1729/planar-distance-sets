module

public import Application.PackedPrefix
import Mathlib.Tactic.Linarith

/-!
# Uniform support and size bounds at one fixed list index

After the strict gap is obtained, one may use the very same list even
as the number of blocks goes to infinity and the linear cap grows.
-/

@[expose] public section

open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

/-- The untransformed weight obeys the three bounds required in the
geometric comparison, with its normalization in raw coordinates. -/
def PackedTest {k : Type} [RCLike k] (Q : ℝ) (w : BlockPair k → ℝ) : Prop :=
  IsSliceTest w ∧
  (∀ z : WithLp 2 (BlockPair k), w z.ofLp ≤ exp Q) ∧
  (∀ z : WithLp 2 (BlockPair k), w z.ofLp ≠ 0 → ‖z‖ ≤ exp Q) ∧
  (∀ z z' : WithLp 2 (BlockPair k), |w z.ofLp - w z'.ofLp| ≤ exp Q * ‖z-z'‖)

/-- A fixed list is valid at all sufficiently large geometric scales
simultaneously for the finite collection of fields. This includes the
two inequalities required of the truncation and determinant parameters. -/
theorem eventually_packed_tests {F : Type} [Fintype F] {K : F → Type} [∀ f, RCLike (K f)]
    {W : ∀ f, ℕ → Finset (BlockPair (K f) → ℝ)} (hW : ∀ f, SliceLists (W f)) (N : ℕ) :
    ∀ᶠ Q : ℝ in atTop, 4096 ≤ Q ∧ (N : ℝ) ≤ Q ^ 6 ∧ Q ^ 4 - Q ^ 6 ≤ -(N : ℝ) ∧
      ∀ f, ∀ w ∈ W f N, PackedTest Q w := by
  have he : ∀ᶠ Q : ℝ in atTop, ∀ f, ∀ w ∈ W f N, PackedTest Q w := by
    refine eventually_all.mpr fun f => (eventually_all_finite (W f N).finite_toSet).mpr ?_
    intro w hw
    have hh := (hW f).valid N w hw
    exact hh.packed_bounds.mono fun _ h => ⟨hh.toIsSliceTest,h⟩
  filter_upwards [eventually_ge_atTop 4096,eventually_ge_atTop (N : ℝ),he] with Q hQ hn hh
  have h : 1 ≤ Q := by linarith
  have h₁ : Q ≤ Q ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h (show 1 ≤ 4 by decide))
  have h₂ : 2 ≤ Q ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Q ^ 4 by positivity)
  rw [← pow_add] at h₃
  norm_num at h₃
  exact ⟨hQ,by linarith,by linarith,hh⟩

end PriceEntropy

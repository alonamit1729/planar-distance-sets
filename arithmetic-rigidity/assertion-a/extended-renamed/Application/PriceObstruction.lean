module
public import Application.GraphObstruction
public import Application.PriceDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The affine graph obstruction and normalized degree without incidence premises -/

public section
open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 7000000


/-- The spatial estimate used to extract and compare motion laws. -/
theorem exists_spatial_bound : ∃ C : ℝ, 1 ≤ C ∧ SpatialBound C := by
  have g : ComplexGraphIncidence 32 := Complex.graph_incidence_le
  have hb : (1:ℝ) ≤ 32 := by norm_num
  obtain ⟨hd,mid⟩ := point_richCellCover.middle (by decide) hb g (by norm_num)
  exact ⟨_, by nlinarith only [hd], mid.spatial hd g hb⟩

/-- The cubical version of Proposition 4.1. A sublinear entropy deficit
is impossible even without the coarse-boundary probability estimate. -/
theorem cubical_obstruction {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C₀ : ℝ} (C₁ : ℝ)
    (h₀ : 0 ≤ C₀)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ} {Q V J A : ι → ℝ}
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hVL : ∀ᶠ i in l, V i ≤ log (2 * (n i : ℝ)) ^ (2 / 25 : ℝ))
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hJ : ∀ᶠ i in l, Q i ^ 12 ≤ J i)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ))
    {ε : ι → ℝ} (hε : ε =o[l] fun i => (r i : ℝ)) :
    ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (d : ↥s → ℝ)
      (S : Finset Y) (group : ↥s → Λ) (m : ℕ)
      (p : ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      ∀ (fine : ↥s → Fin (Module.finrank ℝ (Past k (r i))) → Fin (m ^ 2)),
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      (∀ a, 0 < d a) → ∑ a, d a = 1 →
      (∑ a, d a ^ 2 ≤ exp (A i) / ((n i : ℝ) ^ 3 * log (2 * (n i : ℝ)))) →

      CubicalLayout (K := k) (fun n => p (blockIndex (r i) n)) (r i) (J i) (V i)
        C₀ C₁ (labelOf x) (fun a => a.val) (allMatches x) S group m fine →
      ε i < 4 * (Module.finrank ℝ (TangentSum k (r i)) : ℝ) * J i -
        (-(∑ a, d a * log ((∑ b with group b = group a ∧ fine b = fine a, d b) /
          ∑ b with group b = group a, d b))) := by
  obtain ⟨C,hC,spatial⟩ := exists_spatial_bound
  exact affine_graph_obstruction K C₁ hC h₀ spatial hQ ha hV hVL hr hJ hA hε

open scoped ComplexConjugate

/-- The stronger normalized conclusion of §8 for the field generated
by the sample itself. The normalized points include both zero and one. -/
theorem normalized_degree_nine_twentieths :
    ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Fintype.card Y = n → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      let F := Subfield.closure (Set.range z)
      (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (Module.finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  obtain ⟨C,hC,spatial⟩ := exists_spatial_bound
  obtain ⟨D,hD,two⟩ := Wall.equal_cap_two_rich
  have g : ComplexGraphIncidence 32 := Complex.graph_incidence_le
  exact normalized_degree_of_incidence hC spatial (two.spatial hD) (by positivity)
    (g.rich (by norm_num))

theorem normalized_degree :
    ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Fintype.card Y = n → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n / √(log (2*(n:ℝ))) →
      let F := Subfield.closure (Set.range z)
      (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (Module.finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  have tend : Tendsto (fun n : ℕ => log (2*(n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [normalized_degree_nine_twentieths, tend.eventually_ge_atTop 1] with n h hL
  have hc : (n:ℝ) / √(log (2*(n:ℝ))) ≤ n / (log (2*(n:ℝ)))^(9/20:ℝ) := by
    rw [sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
      (rpow_le_rpow_of_exponent_le hL (by norm_num))
  intro Y _ _ z hcY hi h0 h1 hd
  exact h z hcY hi h0 h1 (hd.trans hc)

end PriceEntropy

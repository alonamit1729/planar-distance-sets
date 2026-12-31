module

public import Application.ChainEntropy
public import Application.DegreeRate
public import Application.SegmentVariation
import Mathlib.Tactic.Linarith

/-!
# The entropy contradiction of §8.7 for a conditioned segment law

This uses the last level of grids on a uniform point of the retained set.
The costs of conditioning, initial cells and the common direction label
are charged once, regardless of the number of levels.
-/

public section
open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 8000000


private theorem degree_balance {m r δ H d J U T a b e c A : ℝ}
    (hvol : 2 * m * J ≤ T) (hd : 0 ≤ d)
    (hl : 2 * U - (4 + e) - c * A ≤ H)
    (hu : m * (r * δ) + H < m * (4 * d * J) + 2 * a + b)
    (hr : 2 * (d * T - U) + 2 * a + b + e + 4 + c * A ≤ m * (r * δ)) :
    False := by linarith only [hl, hu, hr, mul_le_mul_of_nonneg_left hvol hd]

/-- For the squared log-log rank regime, no chain of layouts coming
from a high-mass event can have both high terminal uniform entropy and
small aggregate losses. No premise about the comparison entropy or
boundary effects is used. The predicted degree and the construction of
the chain from embeddings are separate issues. -/
theorem degree_grid_obstruction {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C C₀ : ℝ} (C₁ : ℝ)
    (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (spatial : SpatialBound C)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ} {J : ι → ℝ}
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hr₀ : ∀ᶠ i in l, log (log (2 * (n i : ℝ))) ^ 2 ≤ r i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * log (log (2 * (n i : ℝ))) ^ 2)
    (hJ : ∀ᶠ i in l, log (log (2 * (n i : ℝ))) ^ 12 ≤ J i)
    (hJ' : ∀ᶠ i in l, J i ≤ 2 * log (log (2 * (n i : ℝ))) ^ 12) :
    let L₀ i := log (2 * (n i : ℝ))
    let Q i := log (L₀ i)
    let V i := L₀ i ^ (2/25 : ℝ)
    ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y W : Type} {L Λ : ℕ → Type} [Fintype Y] [DecidableEq Y]
      [DecidableEq W] [∀ j, DecidableEq (L j)]
      [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (level : ∀ j, Y → L j) (side : ↥s → W) (group : ∀ j, ↥s → Λ j)
      (m steps : ℕ) (T : ℝ)
      (p : ℕ → ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      ∀ (fine : ℕ → ↥s → Fin (Module.finrank ℝ (Past k (r i))) → Fin (m ^ 2)),
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      ((segmentLengths x).card : ℝ) ≤ (n i : ℝ) / ((L₀ i)^(9/20:ℝ)) →
      1 / 2 ≤ ∑ q ∈ s, uniformSegmentWeight x q →
      0 < steps → 2 * steps * J i ≤ T → T ≤ 2 * ((steps : ℝ) + 1) * J i →
      (∀ j < steps, ∀ a b, let y h (v : ↥s) := (level h v.val.1.1, level h v.val.1.2)
        (group j a = group j b ↔ y j a = y j b ∧ side a = side b) ∧
        (group j a = group j b ∧ fine j a = fine j b ↔
          y (j+1) a = y (j+1) b ∧ side a = side b)) →
      (∀ j < steps, Nonempty (CubicalLayout (K := k) (fun n => p j (blockIndex (r i) n))
        (r i) (J i) (V i) C₀ C₁ (labelOf x) (fun a => a.val) (allMatches x)
        S (group j) m (fine j))) →
      let dim := Module.finrank ℝ (TangentSum k (r i))
      let U := finsetLabelEntropy S (fun _ => (S.card : ℝ)⁻¹) (level steps)
      let w := ∑ q ∈ s, uniformSegmentWeight x q
      T / (Q i ^ 12) <
        2 * (dim * T - U) + 2 * log ((S.image (level 0)).card : ℝ) +
        log ((univ.image side).card : ℝ) +
        2 * (1 - w) * log ((S.image (level steps)).card : ℝ) := by
  classical
  intro L₀ Q V
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hq : Tendsto Q l atTop := tendsto_log_atTop.comp hl
  obtain ⟨hv,ho⟩ := degree_scales hl hr₀
  have ha : ∀ᶠ i in l, 1 ≤ 2 * Q i := by
    filter_upwards [hq.eventually (eventually_ge_atTop 1)] with i hi
    linarith
  have hvl : ∀ᶠ i in l, V i ≤ log (2 * (n i : ℝ)) ^ (2 / 25 : ℝ) :=
    Eventually.of_forall fun _ => le_rfl
  obtain ⟨δ,hδ,hg⟩ := planar_chain_gap K C₁ hC h₀ spatial hq ha hv hvl hr hJ ho
  let D := (8 * C) ^ 2
  let c := 4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)
  filter_upwards [hg, eventually_obstruction_scale C hq ha hv hvl hr ho, hr₀, hJ',
    hq.eventually (eventually_degree_rate c hδ), hl.eventually (eventually_ge_atTop 16)]
    with i hi hsc hri hji rate hL
  intro _ f Y W L Λ _ _ _ _ _ _ x s S level side group m steps T p k
    fine hcard hx hc hk hs hdist hm hsteps hT hT' hcode P dim U w
  obtain ⟨_,hk₁,_,_,ha₂,hll⟩ := hsc
  have hL' : 16 ≤ log (2 * (Fintype.card Y : ℝ)) := by rw [hcard]; exact hL
  have hdist' : ((segmentLengths x).card : ℝ) ≤ (Fintype.card Y : ℝ) /
      ((log (2 * (Fintype.card Y : ℝ)))^(9/20:ℝ)) := by rw [hcard]; exact hdist
  obtain ⟨hd,hd₁,hsq,_⟩ := conditionedSegmentLaw_budget hx hL' hdist' hc hm
  rw [hcard] at hsq
  have hu := hi f x s (conditionedSegmentLaw x s) S level side group m steps p fine
    hcard hx hc hk hs hd hd₁ hsq hsteps hcode P
  by_contra! he
  have hb := rate steps (r i) (J i) T _ hsteps hri hji hT' he
  have hlo := conditionedSegmentLaw_cell_entropy (S := S) hx hL' hdist' hc hm
    hk₁ hC (by rw [hcard]; exact hk) spatial (by rw [hcard]; exact ha₂)
    (by rw [hcard]; exact hll) (fun a => (hs a).1) (level steps)
  rw [hcard] at hlo
  exact degree_balance hT (Nat.cast_nonneg dim) hlo hu hb

end PriceEntropy


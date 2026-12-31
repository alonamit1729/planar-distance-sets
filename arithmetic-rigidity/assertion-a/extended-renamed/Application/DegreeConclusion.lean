module

public import Application.DegreeGrid
public import Application.DegreeTerminal
public import Application.DegreeChoices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The contradiction of §8 from comparison mass, counts and geometry
-/

public section
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 8000000


private theorem exclusion_error {L M w N : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hw : 1 - w ≤ M / L ^ (1 / 400 : ℝ)) (hN : N ≤ L ^ (3 / 2000 : ℝ)) (h₀ : 0 ≤ N) :
    (1 - w) * N ≤ M := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hv : 0 < L ^ (1/400 : ℝ) := rpow_pos_of_pos hl _
  exact (mul_le_mul hw (hN.trans (rpow_le_rpow_of_exponent_le hL (by norm_num)))
    h₀ (div_nonneg (zero_le_one.trans hM) hv.le)).trans_eq (div_mul_cancel₀ M hv.ne')

private theorem combine_degree_errors {loss : ℕ} {X U d T q M A N R Z : ℝ}
    (hM : 1 ≤ M) (hT : 0 ≤ T) (hq : 1 ≤ q) (hA : 0 ≤ A)
    (hu : X - q ^ 100 / 100 - log 2 - M * q ^ 100 ≤ U)
    (hx : d * T - T / q ^ loss ≤ X)
    (hn : N ≤ M * (q ^ 100 + q ^ 4 * A)) (hr : R ≤ M * q ^ 100)
    (hz : Z ≤ M) :
    2 * (d * T - U) + 2 * N + R + 2 * Z ≤
      16 * M * (T / q ^ loss + q ^ 100 + q ^ 4 * A + 1) := by
  have hM' := zero_le_one.trans hM
  have hq' := zero_le_one.trans hq
  have h₁ := le_mul_of_one_le_left (by positivity : 0 ≤ T / q ^ loss) hM
  have h₂ := le_mul_of_one_le_left (pow_nonneg hq' 100) hM
  linarith only [hu,hx,hn,hr,hz,hM,h₁,h₂,log_le_self (by norm_num : (0 : ℝ) ≤ 2),
    show 0 ≤ M * q ^ 4 * A by positivity,show 0 ≤ q ^ 100 by positivity,
    show 0 ≤ T / q ^ loss by positivity]

/-- The final contradiction at either scale of §8. The only entropy-related
inputs are counts, including the large terminal image, and retained mass.
In particular the last-level partition can be shifted independently of
the reference partition, subject to the stated overlap bound. The
loss exponent for the terminal grid can be any integer at least 13. -/
theorem no_degree_layout_of_exponent {loss : ℕ} (hloss : 13 ≤ loss)
    {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C C₀ : ℝ} (C₁ : ℝ)
    (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (spatial : SpatialBound C)
    (M : ℝ) (hM : 1 ≤ M)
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
      {Y W Z : Type} [DecidableEq Z] {L Λ : ℕ → Type} [Fintype Y] [DecidableEq Y]
      [DecidableEq W] [∀ j, DecidableEq (L j)]
      [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (cell : Y → Z) (level : ∀ j, Y → L j) (side : ↥s → W) (group : ∀ j, ↥s → Λ j)
      (m steps : ℕ) (T A : ℝ)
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
      ((A = L₀ i ^ (3/10000 : ℝ) ∧ T = L₀ i ^ (1/1000 : ℝ)) ∨
        (A = Q i ^ 3000 ∧ T = L₀ i ^ (1/20000 : ℝ))) →
      (n i : ℝ) ≤ 2 * (S.card : ℝ) →
      (∀ a ∈ S.image cell, ((S.filter fun y => cell y = a).card : ℝ) ≤
        n i * exp (Q i ^ 100 / 100) / (S.image cell).card) →
      dim * T - T / Q i ^ loss ≤ log ((S.image cell).card : ℝ) →
      (∀ a, (((S.filter fun y => level steps y = a).image cell).card : ℝ) ≤
        exp (M * Q i ^ 100)) →
      log ((S.image (level 0)).card : ℝ) ≤ M * (Q i ^ 100 + Q i ^ 4 * A) →
      log ((univ.image side).card : ℝ) ≤ M * Q i ^ 100 →
      log ((S.image (level steps)).card : ℝ) ≤ L₀ i ^ (3/2000 : ℝ) →
      1 - (∑ q ∈ s, uniformSegmentWeight x q) ≤ M / L₀ i ^ (1/400 : ℝ) → False := by
  classical
  intro L₀ Q V
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hq : Tendsto Q l atTop := tendsto_log_atTop.comp hl
  have h := degree_grid_obstruction K C₁ hC h₀ spatial hn hr₀ hr hJ hJ'
  filter_upwards [h,hl.eventually (eventually_degree_choices_of_exponent hloss (16*M) (by linarith)),
    hl.eventually (eventually_ge_atTop 1), hq.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_gt_atTop 0)] with i hi hi' hli hqi hni
  intro _ f Y W Z _ L Λ _ _ _ _ _ _ x s S cell level side group m steps T A p k
    fine hcard hx hc hk hs hdist hm hsteps hT hT' hcode P dim hchoice hS hcount
    hX hover hN hR hlast hw
  have hg := hi f x s S level side group m steps T p fine hcard hx hc hk hs hdist hm
    hsteps hT hT' hcode P
  have hnS : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < S.card by
    linarith only [hni,hS]))
  have he := degree_terminal_entropy (B := M * Q i ^ 100) (H := Q i ^ 100 / 100)
    (n := n i) cell (level steps) hnS hS hcount hover
  have hv := exclusion_error hli hM hw hlast
    (log_nonneg (Nat.one_le_cast.mpr (card_pos.mpr (hnS.image (level steps)))))
  have hl₀ := zero_le_one.trans hli
  have hq₀ := zero_le_one.trans hqi
  have hAT : 0 ≤ A ∧ 0 ≤ T := by
    rcases hchoice with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> constructor <;> positivity
  have hh := combine_degree_errors hM hAT.2 hqi hAT.1 he hX hN hR hv
  rw [← mul_assoc 2 (1 - ∑ q ∈ s, uniformSegmentWeight x q)] at hh
  exact hg.not_ge (hh.trans (hi' A T hchoice))

/-- The final contradiction at either scale of §8. The only entropy-related
inputs are counts, including the large terminal image, and retained mass.
In particular the last-level partition can be shifted independently of
the reference partition, subject to the stated overlap bound. -/
theorem no_degree_layout {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C C₀ : ℝ} (C₁ : ℝ)
    (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (spatial : SpatialBound C)
    (M : ℝ) (hM : 1 ≤ M)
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
      {Y W Z : Type} [DecidableEq Z] {L Λ : ℕ → Type} [Fintype Y] [DecidableEq Y]
      [DecidableEq W] [∀ j, DecidableEq (L j)]
      [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (cell : Y → Z) (level : ∀ j, Y → L j) (side : ↥s → W) (group : ∀ j, ↥s → Λ j)
      (m steps : ℕ) (T A : ℝ)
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
      ((A = L₀ i ^ (3/10000 : ℝ) ∧ T = L₀ i ^ (1/1000 : ℝ)) ∨
        (A = Q i ^ 3000 ∧ T = L₀ i ^ (1/20000 : ℝ))) →
      (n i : ℝ) ≤ 2 * (S.card : ℝ) →
      (∀ a ∈ S.image cell, ((S.filter fun y => cell y = a).card : ℝ) ≤
        n i * exp (Q i ^ 100 / 100) / (S.image cell).card) →
      dim * T - T / Q i ^ 1200 ≤ log ((S.image cell).card : ℝ) →
      (∀ a, (((S.filter fun y => level steps y = a).image cell).card : ℝ) ≤
        exp (M * Q i ^ 100)) →
      log ((S.image (level 0)).card : ℝ) ≤ M * (Q i ^ 100 + Q i ^ 4 * A) →
      log ((univ.image side).card : ℝ) ≤ M * Q i ^ 100 →
      log ((S.image (level steps)).card : ℝ) ≤ L₀ i ^ (3/2000 : ℝ) →
      1 - (∑ q ∈ s, uniformSegmentWeight x q) ≤ M / L₀ i ^ (1/400 : ℝ) → False :=
  no_degree_layout_of_exponent (by decide : 13 ≤ 1200) K C₁ hC h₀ spatial M hM hn hr₀ hr hJ hJ'

end PriceEntropy

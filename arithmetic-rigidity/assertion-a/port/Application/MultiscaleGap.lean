module

public import Application.PlanarAffineGap
public import Application.CubicalLayout
public import Application.GridTelescope
import Mathlib.Tactic.Linarith

/-!
# Multiscale concentration forced by planar affine graphs

A single uniform point is tested against a terminal reference partition.
No entropy estimates, choice of a shift or boundary conditions are assumed.
The intermediate point maps may vary with the scale.
-/

public section
open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 7000000


/-- On a realizable tower the cost of the initial and direction codes,
terminal multiplicity and comparison loss together exceed a fixed
positive amount per block per step. Here the reference cells and the
last grid cells need only satisfy a covering relation on the point set. -/
theorem planar_multiscale_gap {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C C₀ : ℝ} (C₁ : ℝ)
    (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (spatial : SpatialBound C)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ} {Q V J A : ι → ℝ}
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hVL : ∀ᶠ i in l, V i ≤ log (2 * (n i : ℝ)) ^ (2 / 25 : ℝ))
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hJ : ∀ᶠ i in l, Q i ^ 12 ≤ J i)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y Z W : Type} {L Λ : ℕ → Type} [Fintype Y] [DecidableEq Y]
      [DecidableEq Z] [DecidableEq W] [∀ j, DecidableEq (L j)]
      [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (d : ↥s → ℝ) (S : Finset Y)
      (cell : Y → Z) (level : ∀ j, Y → L j) (side : ↥s → W) (group : ∀ j, ↥s → Λ j)
      (m steps : ℕ) (T E B : ℝ)
      (p : ℕ → ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      let dim := Module.finrank ℝ (TangentSum k (r i))
      ∀ (fine : ℕ → ↥s → Fin (Module.finrank ℝ (Past k (r i))) → Fin (m ^ 2)),
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      (∀ a, 0 < d a) → ∑ a, d a = 1 →
      (∑ a, d a ^ 2 ≤ exp (A i) / ((n i : ℝ) ^ 3 * log (2 * (n i : ℝ)))) →

      0 < steps → 2 * steps * J i ≤ T →
      (∀ a, ((univ.filter fun y => cell y = a).card : ℝ) / Fintype.card Y ≤
        exp (-(dim : ℝ) * T + E)) →
      (∀ a, (((univ.filter fun y => level steps y = a).image cell).card : ℝ) ≤ exp B) →
      (∀ j < steps, ∀ a b, let y h (v : ↥s) := (level h v.val.1.1, level h v.val.1.2)
        (group j a = group j b ↔ y j a = y j b ∧ side a = side b) ∧
        (group j a = group j b ∧ fine j a = fine j b ↔
          y (j+1) a = y (j+1) b ∧ side a = side b)) →
      (∀ j < steps, Nonempty (CubicalLayout (K := k) (fun n => p j (blockIndex (r i) n))
        (r i) (J i) (V i) C₀ C₁ (labelOf x) (fun a => a.val) (allMatches x)
        S (group j) m (fine j))) →
      let D := (8 * C) ^ 2
      let c := 4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)
      (steps : ℝ) * ((r i : ℝ) * δ) <
        2 * log ((univ.image (level 0)).card : ℝ) + log ((univ.image side).card : ℝ) +
        2 * E + 2 * B + c * A i := by
  classical
  obtain ⟨δ,hδ,H⟩ := planar_affine_gap K hC h₀ spatial hQ ha hV hVL hr hJ hA
  refine ⟨δ,hδ,?_⟩
  filter_upwards [H,hr,hQ.eventually (eventually_ge_atTop (2*C₁)),
    hQ.eventually (eventually_ge_atTop 1), eventually_obstruction_scale C hQ ha hV hVL hr hA]
    with i hi hri hqi hq1 hscale
  intro _ f Y Z W L Λ _ _ _ _ _ _ _ x s d S cell level side group m steps T E B p k dim
    fine hcard hx hc hk hs hd hd₁ hsq hsteps hT hmax hcover hcode P
  have h₁ : C₁ ≤ exp (Q i ^ 8) / 2 := by
    have hpow : Q i ≤ Q i ^ 8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 8 by decide)
    linarith only [hqi,hpow,add_one_le_exp (Q i ^ 8)]
  obtain ⟨hn,hk₁,_,ha₁,ha₂,hl⟩ := hscale
  have hdim : Module.finrank ℝ (Past k (r i)) = 2 * dim := paired_dimension k (r i)
  have hcount (j : ℕ) (hj : j < steps) :
      (Fintype.card (Fin (Module.finrank ℝ (Past k (r i))) → Fin (m ^ 2)) : ℝ) =
        (exp (J i) ^ (2*dim)) ^ 2 := by
    obtain ⟨Pj⟩ := P j hj
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,
      hdim,Pj.width]
    exact pow_right_comm _ _ _
  rw [← hcard] at hn hk₁ ha₂ hl hk hsq
  obtain ⟨_,j,hj,_,hupper⟩ := NestedGrid.planar_grid_step (d := dim) (P := d)
    hsteps hT hx hn hc hk₁ hC hk spatial (fun a => (hd a).le) hd₁ hsq ha₁ ha₂ hl
    cell level hmax hcover side group fine hcount (fun j hj a b _ _ => hcode j hj a b)
  obtain ⟨Pj⟩ := P j hj
  obtain ⟨⟨R⟩,_⟩ := Pj.realize hri h₁ hd
  rw [hcard] at hk hsq
  have hlow := hi (fun n => f (blockIndex (r i) n)) x s d S _ _ _ hcard hx hc hk hs hd hd₁ hsq R
  rw [← hdim] at hupper
  intro D c
  rw [mul_comm]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hsteps)).mp (hlow.trans_le hupper)

end PriceEntropy


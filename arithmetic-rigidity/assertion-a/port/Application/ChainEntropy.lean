module

public import Application.PlanarAffineGap
public import Application.CubicalLayout
public import Application.GridTelescope
import Mathlib.Tactic.Linarith

/-!
# Accumulating the deficit over a whole chain of paired point grids
-/

public section
open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 7000000


/-- The endpoint-pair entropy at the last level of nested grids falls short
of the volume budget by at least a fixed amount per step per block, after
paying once for the initial cells and direction labels. -/
theorem planar_chain_gap {F : Type} [Fintype F] [Nonempty F]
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
      {Y W : Type} {L Λ : ℕ → Type} [Fintype Y] [DecidableEq Y]
      [DecidableEq W] [∀ j, DecidableEq (L j)]
      [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (d : ↥s → ℝ) (S : Finset Y)
      (level : ∀ j, Y → L j) (side : ↥s → W) (group : ∀ j, ↥s → Λ j)
      (m steps : ℕ)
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
      (∀ a, 0 < d a) → ∑ a, d a = 1 →
      (∑ a, d a ^ 2 ≤ exp (A i) / ((n i : ℝ) ^ 3 * log (2 * (n i : ℝ)))) →
      0 < steps →
      (∀ j < steps, ∀ a b, let y h (v : ↥s) := (level h v.val.1.1, level h v.val.1.2)
        (group j a = group j b ↔ y j a = y j b ∧ side a = side b) ∧
        (group j a = group j b ∧ fine j a = fine j b ↔
          y (j+1) a = y (j+1) b ∧ side a = side b)) →
      (∀ j < steps, Nonempty (CubicalLayout (K := k) (fun n => p j (blockIndex (r i) n))
        (r i) (J i) (V i) C₀ C₁ (labelOf x) (fun a => a.val) (allMatches x)
        S (group j) m (fine j))) →
      let dim := Module.finrank ℝ (TangentSum k (r i))
      let y := fun v : ↥s => (level steps v.val.1.1, level steps v.val.1.2)
      (steps : ℝ) * ((r i : ℝ) * δ) + finsetLabelEntropy univ d y <
        steps * (4 * (dim : ℝ) * J i) + 2 * log ((S.image (level 0)).card : ℝ) +
        log ((univ.image side).card : ℝ) := by
  classical
  obtain ⟨δ,hδ,H⟩ := planar_affine_gap K hC h₀ spatial hQ ha hV hVL hr hJ hA
  refine ⟨δ,hδ,?_⟩
  filter_upwards [H,hr,hQ.eventually (eventually_ge_atTop (2*C₁)),
    hQ.eventually (eventually_ge_atTop 1)]
    with i hi hri hqi hq1
  intro _ f Y W L Λ _ _ _ _ _ _ x s d S level side group m steps p k
    fine hcard hx hc hk hs hd hd₁ hsq hsteps hcode P
  have h₁ : C₁ ≤ exp (Q i ^ 8) / 2 := by
    have hpow : Q i ≤ Q i ^ 8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 8 by decide)
    linarith only [hqi,hpow,add_one_le_exp (Q i ^ 8)]
  intro dim y
  let Ypair (j : ℕ) (v : ↥s) := (level j v.val.1.1, level j v.val.1.2)
  let I := Fin (Module.finrank ℝ (Past k (r i))) → Fin (m ^ 2)
  have hw : ∀ a ∈ univ, 0 ≤ d a := fun a _ => (hd a).le
  have ht := NestedGrid.deficit_telescope (m := steps) (Module.finrank ℝ (Past k (r i))) (J i)
    hw hd₁ Ypair side (fun j => (univ : Finset (Λ j × I)))
    (fun j a => (group j a, fine j a)) (fun _ => Prod.fst) (fun _ _ _ _ _ => mem_univ _) (by
      intro j hj a _ _ b _ _
      obtain ⟨hc',hf'⟩ := hcode j hj a b
      rw [Prod.mk.injEq]
      exact ⟨hf',hc'⟩)
  obtain ⟨j,hj,_,hupper⟩ := ht.2.2 hsteps
  obtain ⟨Pj⟩ := P j hj
  obtain ⟨⟨R⟩,_⟩ := Pj.realize hri h₁ hd
  have hlow := hi (fun n => f (blockIndex (r i) n)) x s d S _ _ _ hcard hx hc hk hs hd hd₁ hsq R
  have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hsteps)).mp (hlow.trans_le hupper)
  have h₀' : finsetLabelEntropy univ d (Ypair 0) ≤ 2 * log ((S.image (level 0)).card : ℝ) := by
    rw [two_mul]
    apply (finsetLabelEntropy_pair_le hw hd₁ (fun i => level 0 i.val.1.1)
      (fun i => level 0 i.val.1.2)).trans
    exact add_le_add
      (finsetLabelEntropy_le_log_card hw hd₁ fun a _ _ =>
        mem_image_of_mem _ (mem_product.mp (hs a).1).1)
      (finsetLabelEntropy_le_log_card hw hd₁ fun a _ _ =>
        mem_image_of_mem _ (mem_product.mp (hs a).1).2)
  have hs' : finsetLabelEntropy univ d side ≤ log ((univ.image side).card : ℝ) :=
    finsetLabelEntropy_le_log_card hw hd₁ (fun a h _ => mem_image_of_mem _ h)
  rw [paired_dimension, Nat.cast_mul, Nat.cast_ofNat] at hh
  change _ + finsetLabelEntropy univ d (Ypair steps) <
    steps * (4 * (Module.finrank ℝ (TangentSum k (r i)) : ℝ) * J i) + _ + _
  linarith only [hh,h₀',hs']

end PriceEntropy


module

public import Application.MultiscaleGap
public import Application.BoxGridRate
public import Reusable.Analysis.UniformRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic bound on the number of affine blocks at the scales of §29

The arithmetic construction, sieve and spatial incidence theorem remain
external inputs. Only geometric, counting and probability hypotheses appear
in the definition of a realization.
-/

@[expose] public section
open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 8000000


/-- Numerical parameters in the box argument, with a common upper
constant for the comparison and counting costs. -/
structure BoxParameters (M : ℝ) where
  n : ℕ
  r : ℕ
  q : ℝ
  J : ℝ
  A : ℝ
  q_ge : 1 ≤ q
  V_le : q ^ 41 ≤ log (2 * (n : ℝ)) ^ (2 / 25 : ℝ)
  r_pos : 1 ≤ r
  r_le : (r : ℝ) ≤ 10 * q ^ 2
  J_ge : q ^ 12 ≤ J
  J_le : J ≤ 2 * q ^ 12
  A_ge : 1 ≤ A
  A_le : A ≤ M * log q

variable {M : ℝ} {F : Type} (K : F → Type) [∀ f, RCLike (K f)]

/-- A box realization supplies a planar comparison law, a nested family
of cubical layouts at the complete steps, a direction code and bounds
on the point counts at the terminal scale. The coordinate maps may vary
between steps. No degree or conditional entropy bound is assumed. -/
def BoxParameters.Realizable (t : BoxParameters M) (C₀ C₁ : ℝ) : Prop :=
  let : NeZero t.r := ⟨Nat.ne_of_gt t.r_pos⟩
  ∃ (f : Fin t.r → F) (Y Z W : Type) (L Λ : ℕ → Type) (fy : Fintype Y)
    (dy : DecidableEq Y) (dz : DecidableEq Z) (dw : DecidableEq W)
    (dl : ∀ j, DecidableEq (L j)) (fl : ∀ j, Fintype (Λ j)) (dg : ∀ j, DecidableEq (Λ j)),
    let := fy
    let := dy
    let := dz
    let := dw
    let := dl
    let := fl
    let := dg
    ∃
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (d : ↥s → ℝ) (S : Finset Y)
      (cell : Y → Z) (level : ∀ j, Y → L j) (side : ↥s → W) (group : ∀ j, ↥s → Λ j)
      (m steps : ℕ) (E B : ℝ)
      (p : ℕ → ∀ b : Fin t.r, PointBlock (K (f b)) Y ↥(motionLabels x s) t.q),
      let k := fun n => K (f (blockIndex t.r n))
      let dim := Module.finrank ℝ (TangentSum k t.r)
      ∃ (fine : ℕ → ↥s → Fin (Module.finrank ℝ (Past k t.r)) → Fin (m ^ 2)),
      Fintype.card Y = t.n ∧ Function.Injective x ∧
      (∀ q ∈ s, IsComparison x q) ∧
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (t.n : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (t.n : ℝ) / k₀) ∧
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) ∧
      (∀ a, 0 < d a) ∧ ∑ a, d a = 1 ∧
      (∑ a, d a ^ 2 ≤ exp (t.A) / ((t.n : ℝ) ^ 3 * log (2 * (t.n : ℝ)))) ∧
      2 * steps * t.J ≤ t.q ^ 40 ∧ t.q ^ 40 ≤ 2 * ((steps : ℝ) + 1) * t.J ∧
      (∀ a, ((univ.filter fun y => cell y = a).card : ℝ) / Fintype.card Y ≤
        exp (-(dim : ℝ) * t.q ^ 40 + E)) ∧
      (∀ a, (((univ.filter fun y => level steps y = a).image cell).card : ℝ) ≤ exp B) ∧
      (∀ j < steps, ∀ a b, let y h (v : ↥s) := (level h v.val.1.1, level h v.val.1.2)
        (group j a = group j b ↔ y j a = y j b ∧ side a = side b) ∧
        (group j a = group j b ∧ fine j a = fine j b ↔
          y (j+1) a = y (j+1) b ∧ side a = side b)) ∧
      (∀ j < steps, Nonempty (CubicalLayout (K := k) (fun n => p j (blockIndex t.r n))
        t.r t.J (t.q ^ 41) C₀ C₁ (labelOf x) (fun a => a.val) (allMatches x)
        S (group j) m (fine j))) ∧
      log ((univ.image (level 0)).card : ℝ) ≤ M * t.r * t.J ∧
      log ((univ.image side).card : ℝ) ≤ M * t.r * t.J ∧
      E ≤ M * t.q ^ 2 ∧ B ≤ M * t.r * t.J

variable [Fintype F] [Nonempty F] {C C₀ : ℝ}

/-- At the scales of §29, every such family has at most a constant
times log q blocks. The constant and cutoff are uniform over all point
sets, field words, grids, scale choices and planar comparison laws. -/
theorem box_blocks_le_log (hM : 1 ≤ M) (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (C₁ : ℝ)
    (spatial : SpatialBound C) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ t : BoxParameters M, H ≤ t.q →
      t.Realizable K C₀ C₁ → (t.r : ℝ) ≤ H * log t.q := by
  have uniform := exists_uniform_cutoff_of_isLittleO (fun t : BoxParameters M => t.q)
    (fun t => t.A + log (t.q ^ 41)) (fun t => (t.r : ℝ))
    (fun t => ¬ t.Realizable K C₀ C₁)
  have hseq : ∀ x : ℝ → BoxParameters M, Tendsto (fun i => (x i).q) atTop atTop →
      (fun i => (x i).A + log ((x i).q ^ 41)) =o[atTop] (fun i => ((x i).r : ℝ)) →
      ∀ᶠ i in atTop, ¬ (x i).Realizable K C₀ C₁ := by
    intro x hq ho
    obtain ⟨δ,hδ,hg⟩ := planar_multiscale_gap K C₁ hC h₀ spatial
      (V := fun i => (x i).q ^ 41) (n := fun i => (x i).n) (A := fun i => (x i).A)
      (r := fun i => (x i).r) (J := fun i => (x i).J) hq
      (Eventually.of_forall fun i => (x i).A_ge)
      (Eventually.of_forall fun i => pow_le_pow_right₀ (x i).q_ge (by decide : 30 ≤ 41))
      (Eventually.of_forall fun i => (x i).V_le)
      (Eventually.of_forall fun i => (x i).r_le)
      (Eventually.of_forall fun i => (x i).J_ge) ho
    let D := (8 * C) ^ 2
    let c := 4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)
    filter_upwards [hg,hq.eventually (eventually_box_grid_rate c M hM hδ)] with i hi hi'
    intro hdata
    obtain ⟨f,Y,Z,W,L,Λ,fy,dy,dz,dw,dl,fl,dg,hdata⟩ := hdata
    let := fy
    let := dy
    let := dz
    let := dw
    let := dl
    let := fl
    let := dg
    let t := x i
    let : NeZero (x i).r := ⟨Nat.ne_of_gt t.r_pos⟩
    obtain ⟨z,s,d,S,cell,level,side,group,m,steps,E,B,p,fine,hcard,hx,hc,hk,hs,hd,hd₁,hsq,
      hT,hT',hmax,hcover,hcode,P,hN,hS,hE,hB⟩ := hdata
    obtain ⟨hu,hpos⟩ := hi' steps t.r t.J t.A _ _ E B t.r_pos t.J_ge t.J_le hT'
      t.A_le t.A_ge hN hS hE hB
    exact (hi f z s d S cell level side group m steps (t.q ^ 40) E B p fine
      hcard hx hc hk hs hd hd₁ hsq hpos hT hmax hcover hcode P).not_ge hu
  obtain ⟨H,hH,h⟩ := uniform hseq
  have hH₀ : 0 ≤ H := by linarith
  have hle : H ≤ H * (M + 41) := le_mul_of_one_le_right hH₀ (by linarith)
  refine ⟨H * (M + 41),hH.trans hle,?_⟩
  intro t hq ht
  have hl := log_nonneg t.q_ge
  have hb : (t.r : ℝ) ≤ H * (t.A + log (t.q ^ 41)) := by
    have hn : 0 ≤ t.A + log (t.q ^ 41) :=
      add_nonneg (zero_le_one.trans t.A_ge) (log_nonneg (one_le_pow₀ t.q_ge))
    have hw := le_of_not_gt fun h' => h t (hle.trans hq) h' ht
    rwa [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg hn] at hw
  refine hb.trans ?_
  rw [mul_assoc,log_pow]
  apply mul_le_mul_of_nonneg_left _ hH₀
  push_cast
  linarith only [t.A_le]

end PriceEntropy


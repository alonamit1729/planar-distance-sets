module

public import Application.DegreeConclusion
public import Application.CompleteSteps
public import Application.CoordinateSize
public import Application.DegreePointCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The last contradiction of §8 directly from (8.2), counts and retention

No grid, label code, incidence geometry, entropy, predictor or rounding
data are required beyond the reference grid of (8.3) and a lower bound on its
size. The weaker variant of (8.8) with loss exponent 150 is sufficient.
-/

public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 12000000


private theorem side_cost {r : ℕ} {Q J M : ℝ} (hQ : 1 ≤ Q) (hM : 6400 ≤ M)
    (hr : (r : ℝ) ≤ 10 * Q ^ 2) (hJ : 1 ≤ J) (hj : J ≤ 2 * Q ^ 12) :
    320 * r * J ≤ M * Q ^ 100 := by
  calc
    _ ≤ 320 * (10 * Q ^ 2) * (2 * Q ^ 12) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hj (by linarith) (by positivity)
    _ = 6400 * Q ^ 14 := by ring
    _ ≤ M * Q ^ 100 := mul_le_mul hM (pow_le_pow_right₀ hQ (by decide)) (by positivity)
      (by linarith)

/-- The retained data of §8.3–6 at either scale cannot coexist for
large n. Construct every step of the entropy argument on the supplied
coordinates. A terminal count with error `T / Q^150` is enough,
including for arbitrarily shifted terminal grids. -/
theorem no_degree_affine_short {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C)
    (M : ℝ) (hM : 6400 ≤ M)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ}
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hr₀ : ∀ᶠ i in l, log (log (2 * (n i : ℝ))) ^ 2 ≤ r i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * log (log (2 * (n i : ℝ))) ^ 2) :
    let L₀ i := log (2 * (n i : ℝ))
    let Q i := log (L₀ i)
    ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y : Type} [Fintype Y] [DecidableEq Y]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (T A : ℝ)
      (blocks : ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      let p := fun n => blocks (blockIndex (r i) n)
      let dim := Module.finrank ℝ (TangentSum k (r i))
      ∀ (e : TangentSum k (r i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) (a : Fin dim → ℝ)
        (N E : ↥(motionLabels x s) → TangentSum k (r i) →L[ℝ] TangentSum k (r i))
        (b : ↥(motionLabels x s) → TangentSum k (r i)),
      let cell y := gridIndex a (exp (-T)) (e (pointPrefix p (r i) y))
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      ((segmentLengths x).card : ℝ) ≤ (n i : ℝ) / ((L₀ i)^(9/20:ℝ)) →
      (∀ y ∈ S, ‖pointPrefix p (r i) y‖ ≤ exp (10 * r i * A)) →
      (∀ j, ∀ v ∈ allMatches x j ∩ (S ×ˢ S), pointPrefix p (r i) v.2 =
        (comparisonSlope p (r i) j + N j + E j) (pointPrefix p (r i) v.1) + b j) →
      (∀ j (u h : Fin (r i)), u ≤ h → ∀ v, N j (PiLp.single 2 h v) u = 0) →
      (∀ j, ‖N j‖ ≤ exp (-A / 2)) → (∀ j, ‖E j‖ ≤ exp (-10 * T)) →
      ((A = L₀ i ^ (3/10000 : ℝ) ∧ T = L₀ i ^ (1/1000 : ℝ)) ∨
        (A = Q i ^ 3000 ∧ T = L₀ i ^ (1/20000 : ℝ))) →
      (n i : ℝ) ≤ 2 * (S.card : ℝ) →
      (∀ a ∈ S.image cell, ((S.filter fun y => cell y = a).card : ℝ) ≤
        n i * exp (Q i ^ 100 / 100) / (S.image cell).card) →
      dim * T - T / Q i ^ 150 ≤ log ((S.image cell).card : ℝ) →
      1 - (∑ q ∈ s, uniformSegmentWeight x q) ≤ M / L₀ i ^ (1/400 : ℝ) → False := by
  classical
  intro L₀ Q
  let J i := gridScale (Q i)
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hq : Tendsto Q l atTop := tendsto_log_atTop.comp hl
  have hQ := hq.eventually (eventually_ge_atTop 1)
  have ha := no_degree_layout_of_exponent (by decide : 13 ≤ 150) K 3 hC (zero_le_one : (0 : ℝ) ≤ 1) spatial M
    (by linarith only [hM]) (J := J) hn hr₀ hr
    (hQ.mono fun i hi => (gridScale_bounds hi).1)
    (hQ.mono fun i hi => (gridScale_bounds hi).2.1)
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/400) |>.comp hl).eventually
    (eventually_ge_atTop (2*M))
  filter_upwards [ha,hr,hQ,hlarge,hl.eventually eventually_coordinate_size,
      hl.eventually (eventually_degree_point_counts M hM)] with i hi hri hqi hli hsize hcount
  intro _ f Y _ _ x s S T A blocks k p dim e a N E b cell hcard hx hc hk hs hd
    hz hact hN hn' he hchoice hs' hf hX hw
  obtain ⟨hj,hj',hm⟩ := gridScale_bounds hqi
  obtain ⟨hJ,hA,hV,hp,he',ht⟩ := hsize (r i) (J i) A T hri hj hj' hchoice
  obtain ⟨steps,hpos,hT,hT'⟩ := exists_complete_steps hJ ht
  let m := ⌈exp (Q i^12)⌉₊
  have hmatch (v : ↥s) : v.val.1 ∈ allMatches x (labelOf x v) ∩ (S ×ˢ S) :=
    mem_inter.mpr ⟨(directMotion_spec hx (hc _ v.property)).2.1,(hs v).1⟩
  obtain ⟨Λ,fl,dl,side,group,fine,hside,hcode,P⟩ := exists_lower_tower p
    (labelOf x) (fun v : ↥s => v.val) (allMatches x) S e a N E b hJ hm hT hV
    (fun y hy => (hz y hy).trans (exp_le_exp.mpr hA)) hmatch hact hN
    (fun j => (add_le_add (hn' j) (he j)).trans hp)
    (fun j => (mul_le_mul_of_nonneg_right (he j) (exp_pos _).le).trans he')
  let := fl
  let := dl
  obtain ⟨hover,hini,hlast⟩ := hcount S (pointPrefix p (r i)) e a a steps
    (point_dimension_le k (r i)) hri hJ hj' hT hT' hchoice hz
  have hw' : M / L₀ i ^ (1/400 : ℝ) ≤ 1/2 := by
    change 2 * M ≤ L₀ i ^ (1/400 : ℝ) at hli
    exact (div_le_iff₀ (by linarith only [hli,hM] : 0 < L₀ i ^ (1/400 : ℝ))).mpr
      (by linarith only [hli])
  exact hi f x s S cell (pointCell p (r i) e a (J i)) side group m steps T A
    (fun j u => (blocks u).rescale (zoom (J i) j)) fine hcard hx hc hk hs hd
    (by linarith only [hw,hw']) hpos hT hT' (fun j _ => hcode j) P hchoice hs' hf hX
    hover hini (hside.trans (side_cost hqi hM hri hJ hj')) hlast hw

/-- The retained data of §8.3–6 at either scale cannot coexist for
large n. Construct every step of the entropy argument on the supplied
coordinates. The shift of the terminal grid can be arbitrary. -/
theorem no_degree_affine {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C)
    (M : ℝ) (hM : 6400 ≤ M)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ}
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hr₀ : ∀ᶠ i in l, log (log (2 * (n i : ℝ))) ^ 2 ≤ r i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * log (log (2 * (n i : ℝ))) ^ 2) :
    let L₀ i := log (2 * (n i : ℝ))
    let Q i := log (L₀ i)
    ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y : Type} [Fintype Y] [DecidableEq Y]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (T A : ℝ)
      (blocks : ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      let p := fun n => blocks (blockIndex (r i) n)
      let dim := Module.finrank ℝ (TangentSum k (r i))
      ∀ (e : TangentSum k (r i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) (a : Fin dim → ℝ)
        (N E : ↥(motionLabels x s) → TangentSum k (r i) →L[ℝ] TangentSum k (r i))
        (b : ↥(motionLabels x s) → TangentSum k (r i)),
      let cell y := gridIndex a (exp (-T)) (e (pointPrefix p (r i) y))
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      ((segmentLengths x).card : ℝ) ≤ (n i : ℝ) / ((L₀ i)^(9/20:ℝ)) →
      (∀ y ∈ S, ‖pointPrefix p (r i) y‖ ≤ exp (10 * r i * A)) →
      (∀ j, ∀ v ∈ allMatches x j ∩ (S ×ˢ S), pointPrefix p (r i) v.2 =
        (comparisonSlope p (r i) j + N j + E j) (pointPrefix p (r i) v.1) + b j) →
      (∀ j (u h : Fin (r i)), u ≤ h → ∀ v, N j (PiLp.single 2 h v) u = 0) →
      (∀ j, ‖N j‖ ≤ exp (-A / 2)) → (∀ j, ‖E j‖ ≤ exp (-10 * T)) →
      ((A = L₀ i ^ (3/10000 : ℝ) ∧ T = L₀ i ^ (1/1000 : ℝ)) ∨
        (A = Q i ^ 3000 ∧ T = L₀ i ^ (1/20000 : ℝ))) →
      (n i : ℝ) ≤ 2 * (S.card : ℝ) →
      (∀ a ∈ S.image cell, ((S.filter fun y => cell y = a).card : ℝ) ≤
        n i * exp (Q i ^ 100 / 100) / (S.image cell).card) →
      dim * T - T / Q i ^ 1200 ≤ log ((S.image cell).card : ℝ) →
      1 - (∑ q ∈ s, uniformSegmentWeight x q) ≤ M / L₀ i ^ (1/400 : ℝ) → False := by
  intro L₀ Q
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hq : Tendsto Q l atTop := tendsto_log_atTop.comp hl
  filter_upwards [no_degree_affine_short K hC spatial M hM hn hr₀ hr,
      hl.eventually (eventually_ge_atTop 1), hq.eventually (eventually_ge_atTop 1)]
      with i hi hli hqi
  intro _ f Y _ _ x s S T A blocks k p dim e a N E b cell hcard hx hc hk hs hd
    hz hact hN hn' he hchoice hs' hf hX hw
  have hT : 0 ≤ T := by
    have hL := zero_le_one.trans hli
    rcases hchoice with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> positivity
  have hdiv : T / Q i ^ 1200 ≤ T / Q i ^ 150 :=
    div_le_div_of_nonneg_left hT (pow_pos (zero_lt_one.trans_le hqi) _)
      (pow_le_pow_right₀ hqi (by decide))
  exact hi f x s S T A blocks e a N E b hcard hx hc hk hs hd hz hact hN hn' he
    hchoice hs' hf ((sub_le_sub_left hdiv _).trans hX) hw

end PriceEntropy

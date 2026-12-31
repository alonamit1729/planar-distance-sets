module

public import Application.DegreeAffine
public import Application.MatchedTerminal
public import Application.TerminalBudget
public import Application.DiskBudget
public import Application.SlopeDisks
public import Application.ShortSelection
public import Application.ForwardDegree
public import Application.TerminalPopulation
public import Application.RetainedMatches
import Mathlib.Tactic.FieldSimp
public import Application.ComparisonNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# From the projected and slope bounds of §§6,8 to the contradiction
-/

public section
open InformationTheory MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 10000000

open scoped Pointwise RealInnerProductSpace

/-- Contradiction from the two possible block scales. The slope bound is imposed on
actual motions weighted by the square of the restricted match count. The common length energy
bound is required for subsets of the planar configuration. No matched-source
count, auxiliary mesh, contracting pair, additive progression,
covering estimate or lower bound for the terminal grid is assumed. -/
theorem no_degree_of_slope_bound {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C)
    (C₀ M : ℝ) (hM : 6400 ≤ M)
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
      ∀ {I : Type} [Fintype I] [Nonempty I] (m : I → ↥(motionLabels x s) → ℂ),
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
      ((S.image cell - S.image cell).card : ℝ) ≤ exp (Q i ^ 100 / 100) * (S.image cell).card →
      (∀ v : EuclideanSpace ℝ (Fin dim), ‖v‖ = 1 → ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (Q i ^ 4000) →
        ∃ y ∈ S, ∀ t ∈ U, exp (-(Q i ^ 5000))/2 < |⟪v, e (pointPrefix p (r i) y)⟫ - t|) →
      (∀ A : Finset Y,
        ((sameFiberPairs A.offDiag A.offDiag (segmentLength x)).card:ℝ) ≤ L₀ i^2 * A.card^3) →
      (Fintype.card I:ℝ) ≤ 40 * Q i ^ 2 →
      (∀ t j, exp (-(Q i ^ 4)) ≤ ‖m t j‖ ∧ ‖m t j‖ ≤ exp (Q i ^ 4)) →
      (∀ t H, Q i^3 ≤ H → H ≤ L₀ i^(1/100 : ℝ) → ∀ u : ℂ, u ≠ 0 →
        (∑ j with ‖m t j / u - 1‖ ≤ exp (-(C₀ * H)), ((allMatches x j ∩ (S ×ˢ S)).card:ℝ)^2)
          ≤ (n i:ℝ)^3 * exp (-(100 * H))) →
      (∀ j : Fin (r i), MultiplierChart m (Q i) (L₀ i ^ (1/10000 : ℝ)) (p j)) →
      1 - (∑ q ∈ s, uniformSegmentWeight x q) ≤ M / L₀ i ^ (1/400 : ℝ) → False := by
  classical
  intro L₀ Q
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [no_degree_affine_short K hC spatial M hM hn hr₀ hr,
    hl.eventually eventually_matched_grid_size, hl.eventually (eventually_terminal_budget (2*M)),
    hl.eventually (eventually_slope_disk_count C₀), hr, hn.eventually (eventually_ge_atTop 2)] with i hi hsize hb hsl hri hni
  intro _ f Y _ _ x s S T A blocks k p dim e a N E b cell I _ _ m hcard hx hc hk hs hd
    hz hact hN hn' he hchoice hs' hf hX hproj henergy hj hm hslopes hp hw
  change (r i : ℝ) ≤ 10 * Q i ^ 2 at hri
  obtain ⟨hl',hQ,hhalf,hR,ht⟩ := hb
  change 100 ≤ Q i at hQ
  change 2*M / L₀ i ^ (1 / 400 : ℝ) ≤ 1/2 at hhalf
  obtain ⟨htl,htu,hdimT,h8,hA,hT,hzT⟩ := ht (r i) A T hri hchoice
  have hdim : (dim : ℝ) ≤ 40 * Q i ^ 2 := by
    have hb : (dim : ℝ) ≤ 4 * r i := point_dimension_le k (r i)
    linarith only [hri,hb]
  have hpos : 0 < dim := Module.finrank_pos
  have hS : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < S.card by
    linarith only [hni,hs']))
  have hcount (t) := hsl (n i) x s S (m t) (Nat.cast_nonneg _) hx hc hs
    (fun j => (hm t j).1) (hslopes t)
  have hQ₁ : 1 ≤ Q i := by linarith only [hQ]
  have hG : 2 * Q i^300 ≤ Q i^308 := by
    calc
      _ ≤ Q i * Q i^300 := mul_le_mul_of_nonneg_right (by linarith only [hQ]) (by positivity)
      _ = Q i ^ 301 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hQ₁ (by decide)
  have hJ : Q i^308 + 2 ≤ Q i^310 := by
    calc
      _ ≤ 3 * Q i^308 := by linarith only [one_le_pow₀ hQ₁ (n:=308)]
      _ ≤ Q i * Q i^308 := mul_le_mul_of_nonneg_right (by linarith only [hQ]) (by positivity)
      _ = Q i ^ 309 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hQ₁ (by decide)
  let F := fun j => comparisonSlope p (r i) j + N j + E j
  have hn'' (j) : ‖N j‖ ≤ exp (-(A/2)) := by rw [← neg_div]; exact hn' j
  have he' (j) : ‖E j‖ ≤ exp (-(10*T)) := by rw [← neg_mul]; exact he j
  have hF (j) : ‖F j‖ ≤ 3 * exp (Q i^4) := by
    have hu : 0 ≤ Q i ^ 4 := by positivity
    have hq : 0 ≤ Q i ^ 308 := by positivity
    change Q i ^ 308 + 4 ≤ A / 2 at hA
    have h₁ := (hn'' j).trans (exp_le_exp.mpr (show -(A/2) ≤ Q i^4 by linarith only [hA,hq,hu]))
    have h₂ := (he' j).trans (exp_le_exp.mpr (show -(10*T) ≤ Q i^4 by linarith only [h8,hu]))
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_comparisonSlope_le p (r i) j) h₁)) h₂).trans
        (by change exp (Q i^4) + exp (Q i^4) + exp (Q i^4) ≤ _; linarith))
  let Y' := fun j : ↥(motionLabels x s) => allMatches x j ∩ (S ×ˢ S)
  have hy (j) (w) (hw' : w ∈ Y' j) : w.1 ∈ S ∧ w.2 ∈ S ∧
      pointPrefix p (r i) w.2 = F j (pointPrefix p (r i) w.1) + b j := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_inter.mp hw').2
    exact ⟨h₁,h₂,hact j w hw'⟩
  have hl₁ : 1 ≤ L₀ i := by change 65537 ≤ L₀ i at hl'; linarith only [hl']
  have hqty : 3/4 ≤ ∑ q ∈ s, uniformSegmentWeight x q := by
    rw [mul_div_assoc] at hhalf
    linarith only [hw,hhalf]
  have hcX := terminal_population S (pointPrefix p (r i)) e a hS hl₁ hdim hQ
    h8 hdimT htu (fun y hy => (hz y hy).trans (exp_le_exp.mpr hzT))
  have hK (j : ↥(motionLabels x s)) : ((S.image cell).card:ℝ) ≤ (allMatches x j).card := by
    apply hcX.trans
    obtain ⟨q,hq,heq⟩ := mem_image.mp j.property
    unfold allMatches
    rw [← heq]
    exact (hk q hq).1
  have hμ (i' : Fin dim → ℤ) (hi' : i' ∈ S.image cell) :
      (((S.filter fun y => cell y = i').card:ℝ) / n i) * (S.image cell).card ≤
        exp (Q i ^ 100 / 100) := by
    have h₁ : 0 < ((S.image cell).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hS.image _))
    have h₂ : 0 < (n i:ℝ) := by linarith only [hni]
    rw [div_mul_eq_mul_div,div_le_iff₀ h₂,mul_comm _ (n i:ℝ)]
    exact (le_div_iff₀ h₁).mp (hf i' hi')
  have hdeg j := forward_degree (Y' j) (pointPrefix p (r i)) e (toLp 2 a) T
    (F j) (b j) hQ hdim (hF j) (hact j)
  have hLid : log (2 * (Fintype.card Y : ℝ)) = L₀ i := by rw [hcard]
  have hret := exists_rich_comparisons S cell (K:=L₀ i^2) (by rw [hcard]; exact hni)
    (by rw [hLid]; exact hl') (by rw [hLid]; exact one_le_pow₀ hQ₁)
    (sq_nonneg _) (by rw [hLid]; exact terminal_removal_cost (zero_lt_one.trans_le hl₁) hQ)
    hx hc hs hqty (by rw [hcard]; exact hd)
    (by simpa only [orderedSegments,card_univ] using henergy univ)
  rw [hLid] at hret
  obtain ⟨d,hds,hmd,hrich⟩ := hret hK (fun _ _ => henergy _)
    (fun i' hi' => by rw [hcard]; exact hμ i' hi') (fun j i' _ => hdeg j i')
  let inc (a : ↥d) : ↥s := ⟨a.val,hds a.property⟩
  have hcost := disk_budget hcard hx hni (fun q hq => hc q (hds hq)) hd hmd hl' hQ hj
  let motion := fun a : ↥d => labelOf x (inc a)
  have hnum (a : ↥d) (t : I) :
      (univ.filter fun b : ↥d =>
        ‖m t (motion a) - m t (motion b)‖ < exp (-(Q i ^ 308))).card ≤
        ⌊(n i:ℝ)^3 * exp (-(Q i ^ 304))⌋₊ := by
    apply le_trans _ (Nat.le_floor (hcount t (inc a)))
    exact card_le_card_of_injOn inc
      (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥s => z.val) h))
  obtain ⟨u,v,D,hD,hU,hI⟩ := exists_short_contraction motion m p F N E hQ
    (fun t a => (hm t _).2) hcost hnum hp hG hR hJ hA hT (fun _ => rfl) hn'' he'
  let j := labelOf x (inc u)
  let t := labelOf x (inc v)
  have hbox := hsize S (pointPrefix p (r i)) e (toLp 2 a) (F j) (F t) (b j) (b t) (Y' j) (Y' t)
    D (T:=T) hpos hdim htl htu (by
      change 40 * Q i^2 + Q i^5100 ≤ T at hdimT
      change (dim:ℝ) + Q i^5100 ≤ T
      linarith only [hdim,hdimT]) h8 hS (fun y hy => (hz y hy).trans (exp_le_exp.mpr hzT))
    hX hproj (hF j) (hF t) hD hU hI (hy j) (hy t) (hrich (inc u) u.property) (hrich (inc v) v.property)
  exact hi f x s S T A blocks e a N E b hcard hx hc hk hs hd hz hact hN hn' he hchoice
    hs' hf hbox hw

end PriceEntropy

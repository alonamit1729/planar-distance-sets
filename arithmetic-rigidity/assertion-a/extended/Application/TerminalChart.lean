module

public import Application.DegreeCoordinates
public import Application.OrbitRealization
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Terminal contradiction in a single chart

The threshold is uniform over the block count in the prescribed range. The
comparison labels retain their actual motions, so all assignments coincide on
the realized family. The cell bound uses the full population and the projection
test is stated for unit functionals.
-/

public section

open InformationTheory Real Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000

private theorem point_blocks_of_chart {I J K Y γ : Type} [RCLike K] {r : ℕ} [NeZero r]
    {u : I → J → ℂ} {G : Finset J} {W Q : ℝ} {d : Fin r → J → BlockCol K →L[ℝ] BlockCol K}
    (hc : ChartRealization u G W Q d)
    (v : Y → PiLp 2 (fun _ : Fin r => BlockCol K)) (ψ : γ → J) (hψ : ∀ j, ψ j ∈ G)
    (R : γ → PiLp 2 (fun _ : Fin r => BlockCol K) →L[ℝ] PiLp 2 (fun _ : Fin r => BlockCol K))
    (hR : ∀ j x i, R j x i = d i (ψ j) (x i)) :
    ∃ b : Fin r → PointBlock K Y γ W,
      let p := fun n => b (blockIndex r n)
      pointPrefix (K := fun _ => K) p r = v ∧
      comparisonSlope (K := fun _ => K) p r = R ∧
      ∀ i : Fin r, MultiplierChart (fun t j => u t (ψ j)) W Q (p i) := by
  choose b hb hd hm using fun i => hc ψ hψ i (fun y => v y i)
  refine ⟨b, ?_, ?_, ?_⟩
  · funext y
    apply PiLp.ext
    intro i
    change (b (blockIndex r i.val)).point y = v y i
    rw [blockIndex_val, hb]
  · funext j
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    change (b (blockIndex r i.val)).comparisonMap j (x i) = R j x i
    rw [blockIndex_val,hd,hR]
  · intro i
    change MultiplierChart _ W Q (b (blockIndex r i.val))
    rw [blockIndex_val]
    exact hm i

/-- Terminal contradiction for a homogeneous family of realized comparison blocks.
The field is fixed before taking the threshold. The block count, finite sample,
comparison event, chart and grid shift may all vary after the threshold. -/
theorem eventually_no_terminal_chart (K : Type) [RCLike K] {C : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C)
    {C₂ B M : ℝ} (hTwo : SpatialTwoRichBound C₂)
    (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      let L := log (2*(n:ℝ))
      let W := log L
      ∀ r : ℕ, W^2 ≤ (r:ℝ) → (r:ℝ) ≤ 10*W^2 →
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (z : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y) (T A : ℝ),
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      let H := PiLp 2 (fun _ : Fin r => BlockCol K)
      let dim := Module.finrank ℝ H
      ∀ {I : Type} [Fintype I] [Nonempty I] (u : I → ↥J → ℂ) (G : Finset ↥J)
        (V : I → Y → ℂ) (P : Finset Y) (D : Finset (Y × Y))
        (U : Finset ((Y × Y) × (Y × Y))) (bad : I → Finset ((Y × Y) × (Y × Y)))
        (v : Y → H) (d : Fin r → ↥J → BlockCol K →L[ℝ] BlockCol K)
        (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) (a : Fin dim → ℝ),
      let cell y := gridIndex a (exp (-T)) (e (v y))
      Fintype.card Y = n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ (n:ℝ)/(L^(9/20:ℝ)) →
      (Fintype.card I:ℝ) ≤ 40*W^2 →
      CommonCoordinates z L J V u P → S ⊆ P →
      (n:ℝ) - S.card ≤ M * ((n:ℝ)/L^(1/400:ℝ)) →
      (D.card:ℝ) ≤ (n:ℝ)^2/L^(1/100:ℝ) →
      (U.card:ℝ) ≤ B*L^(4/25:ℝ)*(n:ℝ)^3 →
      s ⊆ regularComparisons z S D U →
      (∀ t, bad t ⊆ allComparisons z ∧ ∑ q ∈ bad t, uniformSegmentWeight z q
        ≤ 1/L^(3/500:ℝ)) →
      (∀ q ∈ regularComparisons z S D U, q ∉ s → ∃ t, q ∈ bad t) →
      (∀ j ∈ G, ∀ t, u t j ≠ 0 ∧ |log ‖u t j‖| ≤ 2071*W^3) →
      (∀ q ∈ s, ∃ j ∈ G, j.val = directMotion z q) →
      ChartRealization u G W (L^(1/10000:ℝ)) d →
      (∀ y ∈ S, ‖v y‖ ≤ exp (10*r*A)) →
      (∀ j ∈ G, ∃ (R N E : H →L[ℝ] H) (b : H),
        (∀ x i, R x i = d i j (x i)) ∧
        (∀ p ∈ directMatches z j.val.1 j.val.2, v p.2 = (R+N+E) (v p.1) + b) ∧
        (∀ i h : Fin r, i ≤ h → ∀ w, N (PiLp.single 2 h w) i = 0) ∧
        ‖N‖ ≤ exp (-A/2) ∧ ‖E‖ ≤ exp (-10*T)) →
      ((A = L^(3/10000:ℝ) ∧ T = L^(1/1000:ℝ)) ∨
        (A = W^3000 ∧ T = L^(1/20000:ℝ))) →
      (∀ c ∈ S.image cell, ((S.filter fun y => cell y = c).card:ℝ)*(S.image cell).card ≤
        n*exp (W^100/100)) →
      ((S.image cell - S.image cell).card:ℝ) ≤ exp (W^100/100)*(S.image cell).card →
      (∀ f : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ, ‖f‖ = 1 → ∀ U : Finset ℝ,
        (U.card:ℝ) ≤ exp (W^4000) → ∃ y ∈ S, ∀ t ∈ U, exp (-(W^5000))/2 < |f (e (v y))-t|) →
      False := by
  classical
  let w (n : ℕ) := log (log (2*(n:ℝ)))
  let good := {i : ℕ × ℕ | w i.1 ^ 2 ≤ (i.2:ℝ) ∧ (i.2:ℝ) ≤ 10 * w i.1 ^ 2}
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 good
  have h₀ : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun i : ℕ × ℕ => (i.1:ℝ)) l atTop :=
    h₀.comp (tendsto_comap.mono_left inf_le_left)
  have hw : Tendsto w atTop atTop := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (h₀.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have hg : ∀ᶠ i in l, i ∈ good := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have h := no_degree_of_common_coordinates (fun _ : Unit => K) hC spatial hTwo hB hM
    (n := Prod.fst) (r := Prod.snd) hn (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2)
  filter_upwards [eventually_comap.mp (eventually_inf_principal.mp h),
    hw.eventually (eventually_gt_atTop 0)] with n hc hw₀
  intro L W r hr₀ hr Y _ _ z s S T A J H dim I _ _ u G V P D U bad v d e a cell
    hcard hz hd hj hcoord hS hsize hD hU hsub hbad hmiss hlog hcov
    hchart hpoint hact hchoice hf hX hproj
  have hr' : 0 < r := (Nat.cast_pos (α := ℝ)).mp ((pow_pos hw₀ 2).trans_le hr₀)
  let : NeZero r := ⟨hr'.ne'⟩
  have hi := hc (n,r) rfl ⟨hr₀,hr⟩ L W rfl rfl
  obtain ⟨ψ,hψ⟩ := exists_realized_labels hcov
  choose R N E b hR ha hN hn' he' using fun j => hact (ψ j) (hψ j).1
  obtain ⟨blocks,hp,hs,hm⟩ := point_blocks_of_chart hchart v ψ (fun j => (hψ j).1) R hR
  refine hi (fun _ => ()) z s S T A blocks e a N E b u G V P D U bad
    hcard hz hd hj hcoord hS hsize hD hU hsub hbad hmiss hlog hcov
    ?_ ?_ hN hn' he' hchoice ?_ ?_ ?_ ?_
  · rw [hp]
    exact hpoint
  · rw [hp,hs]
    intro j p hmem
    apply ha j p
    rw [(hψ j).2]
    exact (mem_inter.mp hmem).1
  · rw [hp]
    intro c hc'
    have hcpos : 0 < ((S.image cell).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨c,hc'⟩)
    exact (le_div_iff₀ hcpos).mpr (hf c hc')
  · rw [hp]
    exact hX
  · rw [hp]
    intro x hx
    exact hproj (innerSL ℝ x) ((innerSL_apply_norm ℝ x).trans hx)
  · intro φ hφ
    have : φ = ψ := funext fun j => Subtype.ext ((hφ j).2.trans (hψ j).2.symm)
    subst φ
    exact hm

end PriceEntropy

module

public import Application.ScaledGrid
public import Application.TerminalChart
public import Application.TwoRichQuadricBound
import Application.ScaledMatches
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the real flag with the two comparison orders

The scaled grid and the affine obstruction use the same orthonormal
coordinates. Restrict the comparison family after discarding cells,
keeping the original exceptional events and their original weights.
-/

public section
open Finset Real Filter
open scoped ComplexConjugate Pointwise
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

/-- Contradiction for the scaled chart from §§8.2–8.3. No cell, projection,
entropy or passing-pair estimates are assumed on the final point family. -/
theorem eventually_no_scaled_flag (K : Type) [RCLike K] {B D₀ : ℝ}
    (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {Y F E : Type} [Fintype Y] [DecidableEq Y] [Field F]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d r : ℕ}
      (z : Y → ℂ) (P S : Finset Y) (D : Finset (Y × Y)) (U s : Finset ((Y × Y) × (Y × Y)))
      (V : Fin d → Y → ℂ) (bad : Fin d → Finset ((Y × Y) × (Y × Y)))
      (σ : Fin d ↪ (F →+* ℂ)) (t : E →ₗ[ℝ] (Fin d → ℂ)) (w : Y → E) (A T : ℝ),
      let L := log (2*(n:ℝ))
      let W := log L
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (a : ↥J → F) (G : Finset ↥J) (diag : Fin r → ↥J → BlockCol K →L[ℝ] BlockCol K),
      let u := fun i j => σ i (a j)
      Fintype.card Y = n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ (n:ℝ)/(L^(9/20:ℝ)) →
      1 ≤ Fintype.card (Fin d) → (Fintype.card (Fin d):ℝ) ≤ 40*W^2 →
      Module.finrank ℝ E = d → CommonCoordinates z L J V u P → S ⊆ P →
      (n:ℝ)-S.card ≤ (n:ℝ)/L^(1/100:ℝ) →
      (D.card:ℝ) ≤ (n:ℝ)^2/L^(1/100:ℝ) →
      (U.card:ℝ) ≤ (12*(max (D₀+1) 1 * (8*B)^2)+3)*L^(4/25:ℝ)*(n:ℝ)^3 →
      (∀ i, bad i ⊆ allComparisons z ∧ ∑ q ∈ bad i, uniformSegmentWeight z q ≤ 1/L^(3/500:ℝ)) →
      s ⊆ regularComparisons z S D U →
      (∀ q ∈ regularComparisons z S D U, q ∉ s → ∃ i, q ∈ bad i) →
      1 - ∑ q ∈ s, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) →
      (∀ q ∈ s, ∃ j ∈ G, ∃ j' ∈ G, j.val = directMotion z q ∧
        j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, u i j' = -u i j) →
      (∀ j ∈ G, ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*W^3) →
      Function.Injective t → (∀ i, ∃ j, ∀ x, t x j = conj (t x i)) →
      (∃ c b : Fin d → ℂ, ∀ x, t (w x) = c * (fun i => V i x) + b) →
      (∀ x ∈ S, ‖w x‖ ≤ 2*√(d:ℝ)) →
      (∀ f : E →L[ℝ] ℝ, ‖f‖ = 1 → ∀ c : ℝ,
        ((S.filter fun x => |f (w x)-c| ≤ exp (-(W^400))).card:ℝ) ≤ n*exp (-(W^200))) →
      (∀ j ∈ G, ∃ (N : E →L[ℝ] E) (b : E), ‖N‖ ≤ exp (2*W^400) ∧
        (∀ x i, t (N x) i = u i j * t x i) ∧
        ∀ p ∈ directMatches z j.val.1 j.val.2, w p.2 = N (w p.1) + b) →
      W^2 ≤ (r:ℝ) → (r:ℝ) ≤ 10*W^2 →
      ((A = L^(3/10000:ℝ) ∧ T = L^(1/1000:ℝ)) ∨ (A = W^3000 ∧ T = L^(1/20000:ℝ))) →
      ScaledFlag t σ a G L A T diag → ChartRealization u G W (L^(1/10000:ℝ)) diag → False := by
  let C := max (D₀+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (le_max_of_le_right zero_le_one) (sq_nonneg _)
  have hB' : 0 ≤ 12*C+3 := by positivity
  have hM : 0 ≤ 1+8*(1+√(14+2*√(8*C+1))) := by positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (2*(n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (hn.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [hl.eventually (eventually_scaled_grid hC),
    eventually_no_terminal_chart K hb hss htwo hB' hM,
    (tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 10000),
    hn.eventually (eventually_ge_atTop 2)] with n hgrid hterm hlarge hn₂
  intro Y F E _ _ _ _ _ d r z P S D U s V bad σ t w A T L W J a G diag u
    hcard hz hd hm hsize hdim hco hS hloss hD hU hbad hs hmiss hmass hcov hlog hi
    hconj hcoord hw hslab hact hr₀ hr hchoice hflag hrealize
  subst n
  obtain ⟨c,b,htw⟩ := hcoord
  obtain ⟨hTlo,hThi,hT10,R,hR,hpt,hop⟩ := hflag
  let H := PiLp 2 (fun _ : Fin r => BlockCol K)
  have heq : Module.finrank ℝ H = d := R.toLinearEquiv.finrank_eq.symm.trans hdim
  clear hdim
  subst d
  let e := (stdOrthonormalBasis ℝ H).repr
  let f := R.trans e.toContinuousLinearEquiv
  have hef (x : E) : ‖f x‖ = ‖R x‖ := e.norm_map _
  have hsz := hsize
  rw [Fintype.card_fin] at hsz
  have hpoint (y) (hy : y ∈ S) : ‖R (w y)‖ ≤ exp (10*r*A) :=
    hpt _ ((hw y hy).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsz) (by norm_num)))
  have hwide : 40 * W^2 ≤ W^10 := by
    have hW : 10000 ≤ W := hlarge
    calc
      _ ≤ W * W^2 := mul_le_mul_of_nonneg_right (le_trans (by norm_num) hW) (sq_nonneg _)
      _ = W^3 := by ring
      _ ≤ W^10 := pow_le_pow_right₀ (le_trans (by norm_num) hW) (by norm_num)
  have hQ : s ⊆ allComparisons z := hs.trans (filter_subset _ _)
  have hends : ∀ q ∈ s, (q.1.1,q.2.1) ∈ S ×ˢ S ∧ (q.1.2,q.2.2) ∈ S ×ˢ S := by
    intro q hq
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp (hs hq)
    exact ⟨(mem_sdiff.mp h₁).1,(mem_sdiff.mp h₂).1⟩
  have hg := htwo.richMotionBound hz hb hss
  have hgrid' := hgrid z V P S w f 0 T s u G rfl hn₂ hz hg hd hm (hsize.trans hwide)
    hco hS hloss hQ hmass hends hcov (fun j hj i => (hlog j hj i).2) hTlo hThi
    (fun y hy => (hef _).le.trans ((hpoint y hy).trans (exp_le_exp.mpr hT10))) t c b hi
    hconj htw (fun x => (hR x).trans_eq (hef x).symm)
  have hgrid'' := hgrid' (fun j hj => by
    obtain ⟨N,b₀,hN,hdiag,hmoves⟩ := hact j hj
    obtain ⟨P₀,B₀,H₀,_,hRN,_,_,_,hM',hinv⟩ := hop j hj N hN hdiag
    exact exists_scaled_matches z S w j.val W e R N (P₀+B₀+H₀) t (fun i => u i j) b₀
      hRN hM' hinv hdiag hmoves) hslab
  obtain ⟨S',hS',hloss',_,hdoub,_,_,hupper,hproj⟩ := hgrid''
  let s' := s ∩ regularComparisons z S' D U
  have hmono : regularComparisons z S' D U ⊆ regularComparisons z S D U := by
    intro q hq
    obtain ⟨hq,h₁,h₂,h₃⟩ := mem_filter.mp hq
    have hss' : (S' ×ˢ S') \ D ⊆ (S ×ˢ S) \ D :=
      sdiff_subset_sdiff (product_subset_product hS' hS') (Subset.refl _)
    exact mem_filter.mpr ⟨hq,hss' h₁,hss' h₂,h₃⟩
  let : Nonempty (Fin (Module.finrank ℝ H)) := Fintype.card_pos_iff.mp hm
  refine hterm r hr₀ hr z s' S' T A u G V P D U bad (fun y => R (w y)) diag e 0
    rfl hz hd hsize hco (hS'.trans hS) hloss' hD hU (inter_subset_right) hbad ?_ hlog
    ?_ hrealize (fun y hy => hpoint y (hS' hy)) ?_ hchoice hupper hdoub hproj
  · intro q hq hnq
    exact hmiss q (hmono hq) (fun h => hnq (mem_inter.mpr ⟨h,hq⟩))
  · intro q hq
    obtain ⟨j,hj,_,_,he,_⟩ := hcov q (mem_inter.mp hq).1
    exact ⟨j,hj,he⟩
  · intro j hj
    obtain ⟨N,b₀,hN,hdiag,hmoves⟩ := hact j hj
    obtain ⟨P₀,B₀,H₀,hP,hRN,htr,hB₀,hH₀,_⟩ := hop j hj N hN hdiag
    refine ⟨P₀,B₀,H₀,R b₀,hP,?_,htr,hB₀,hH₀⟩
    intro p hp
    rw [hmoves p hp,map_add,hRN]

end PriceEntropy

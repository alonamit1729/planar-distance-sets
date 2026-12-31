module

public import Application.PopularComplex
public import Application.PopularRemoval
public import Application.TerminalBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From admissible comparisons and a mass band to terminal grid data

This is the retuned version of (6.3), with exponent 2/25. The scale of
the grid and the angular ranges may depend on the configuration. The
threshold in the logarithmic variable is uniform in these choices.
-/
public section
open scoped Pointwise
open Finset Real Filter
open Complex (planeCoords)
namespace PriceEntropy

/-- From the occupied-cell band at a selected scale to the data needed
for the prescribed-slope theorem. The initial loss and the comparison
exceptions are separate. No label count or sumset input is required. -/
theorem eventually_terminal_grid_of_band {C F A : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ τ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ]
      [DecidableEq γ] [Fintype τ] (S : Finset Y) (z Z : Y → ℂ) (o : Fin 2 → ℝ)
      (δ : ℝ) (u v r w : γ → ℂ) (sys : γ → τ) (ρ : τ → ℂ)
      (Q U : Finset ((Y × Y) × (Y × Y))) (D : Finset (Y × Y))
      (a a' : ((Y × Y) × (Y × Y)) → γ),
      let n := (Fintype.card Y : ℝ)
      let K := exp (L^(3/20:ℝ))
      let V := L^(2/25:ℝ)
      let f := fun y => gridIndex o δ (planeCoords (Z y))
      let M := fun j => directMatches z (u j) (v j)
      let N := fun j => M j ∩ (S ×ˢ S)
      let c := 1 + 22 * (100*(F+2))
      L = log (2*n) → 2 ≤ n → Function.Injective z → Function.Injective Z →
      RichMotionBound z C → ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      n ≤ 2 * S.card → 0 < δ →
      (∀ i ∈ S.image f, let m := ((S.filter fun y => f y = i).card : ℝ) / n
        exp (-V)/(100*L^F) ≤ m ∧ m ≤ exp (-V)*L^F) →
      (∀ j, ‖u j‖ = 1) → Function.Injective (fun j => (u j,v j)) →
      (∀ j, K ≤ ((M j).card : ℝ)) → (Fintype.card τ : ℝ) ≤ L^F →
      (∀ j, 1 ≤ ‖r j / ρ (sys j)‖ ∧ ‖r j / ρ (sys j)‖ ≤ 2) →
      (∀ j, ∀ p ∈ N j, Z p.2 = r j * Z p.1 + w j) →
      Q ⊆ allComparisons z → (∀ q ∈ Q, sys (a' q) = sys (a q)) →
      (∀ q ∈ Q, q.1 ∈ M (a q) ∧ q.2 ∈ M (a q)) →
      (∀ q ∈ Q, (q.1.1,q.2.2) ∈ M (a' q) ∧ (q.2.1,q.1.2) ∈ M (a' q)) →
      (D.card : ℝ) ≤ (A/L^(3/20:ℝ))*n^2 → (U.card : ℝ) ≤ A*L^(3/20:ℝ)*n^3 →
      (∀ q ∈ allComparisons z, (q.1.1,q.2.1) ∈ (S ×ˢ S) \ D →
        (q.1.2,q.2.2) ∈ (S ×ˢ S) \ D → q ∈ Q ∪ U) →
      ∃ E ⊆ S, (S.card : ℝ) - E.card ≤ 8 * ((A + 1 + √(A + (8*C+1))) / L^(3/20:ℝ)) * n ∧
        E.Nonempty ∧ (∀ y ∈ S, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        |log X.card - V| ≤ c * log L ∧
        ((X-X).card : ℝ) ≤ L^c * X.card ∧
        ∀ i ∈ X, ((E.filter fun y => f y = i).card : ℝ) * X.card ≤ n * L^c := by
  filter_upwards [eventually_ge_atTop (32400:ℝ), eventually_ge_atTop (3*C),
    eventually_band_size F hF, eventually_popular_removal_of_count hC hA] with L hl hc hsz hrm
  intro Y γ τ _ _ _ _ _ S z Z o δ u v r w sys ρ Q U D a a' n K V f M N c hL hn hz hZ hGK hd
    hhalf hδ hband hu hinj hk hsysCount hr ha hQ hsys hD hD' hsmall hcost hcover
  have hl' : 1 ≤ L := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl'
  have hn' : 0 < n := by linarith only [hn]
  have hK : 2 ≤ K := by
    have h : 1 ≤ L^(3/20:ℝ) := one_le_rpow hl' (by norm_num)
    exact le_trans (by linarith : 2 ≤ L^(3/20:ℝ) + 1) (add_one_le_exp _)
  obtain ⟨hsize,hlog⟩ := terminal_counts_of_band S f hn' (Nat.cast_le.mpr (card_le_univ S))
    (by linarith : 100 ≤ L) hband
  let P := 100 * (F + 2)
  let T := L^P
  have hP : 0 ≤ P := by unfold P; positivity
  have ht : 1 ≤ T := one_le_rpow hl' hP
  have hB := one_le_rpow hl' hF
  have hT : (10 * log (2*n) * L^F * 324)^100 ≤ T := by
    rw [← hL]
    have h₀ : 10 * L * L^F * 324 ≤ L^(F+2 : ℝ) := by
      rw [rpow_add hl₀, rpow_two]
      have h₁ := mul_le_mul_of_nonneg_right (show 3240 ≤ L by linarith only [hl])
        (show 0 ≤ L * L^F by positivity)
      linarith only [h₁]
    refine (pow_le_pow_left₀ (by positivity) h₀ 100).trans_eq ?_
    rw [← rpow_mul_natCast hl₀.le]
    unfold T P
    norm_num [mul_comm]
  let Q₀ := Q.filter fun q => (q.1.1,q.2.1) ∈ S ×ˢ S ∧ (q.1.2,q.2.2) ∈ S ×ˢ S
  have hQ₀ : Q₀ ⊆ allComparisons z := (filter_subset _ _).trans hQ
  have hd₁ (q) (h : q ∈ Q₀) : q.1 ∈ N (a q) ∧ q.2 ∈ N (a q) := by
    simp only [Q₀, mem_filter, mem_product] at h
    simp only [N, mem_inter, mem_product]
    exact ⟨⟨(hD q h.1).1,h.2.1.1,h.2.2.1⟩,⟨(hD q h.1).2,h.2.1.2,h.2.2.2⟩⟩
  have hd₂ (q) (h : q ∈ Q₀) : (q.1.1,q.2.2) ∈ N (a' q) ∧ (q.2.1,q.1.2) ∈ N (a' q) := by
    simp only [Q₀, mem_filter, mem_product] at h
    simp only [N, mem_inter, mem_product]
    exact ⟨⟨(hD' q h.1).1,h.2.1.1,h.2.2.2⟩,⟨(hD' q h.1).2,h.2.1.2,h.2.2.1⟩⟩
  have hv := popular_complex_comparisons S Q₀ a a' sys Z o r w ρ hδ hZ hQ₀ hr hz hn
    (hl'.trans_eq hL) (hc.trans_eq hL) hC hGK hK hu hinj hk hB hsysCount hT
    (fun q h => hsys q (mem_filter.mp h).1)
    ((mul_le_mul_of_nonneg_left hsize (by norm_num)).trans hsz) ha hd₁ hd₂
  have hcov (q) (h : q ∈ allComparisons z) (hx : (q.1.1,q.2.1) ∈ (S ×ˢ S) \ D)
      (hy : (q.1.2,q.2.2) ∈ (S ×ˢ S) \ D) : q ∈ Q₀ ∪ U := by
    rcases mem_union.mp (hcover q h hx hy) with hq|hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)
    · exact mem_union_right _ hq
  obtain ⟨E,hE,hloss,hbig,hfull,hsub,hpop⟩ := hrm z S f Q₀ U D T hL hz hn hd hhalf
    (zero_lt_one.trans_le ht) hQ₀ hv hsmall hcost hcov
  have he : n ≤ 4 * E.card := by
    have h' : (S.card : ℝ) ≤ 2 * E.card := by exact_mod_cast hbig
    linarith only [hhalf,h']
  have hne : E.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (by linarith only [he,hn']))
  have htc : 4 * T^22 ≤ L^c := by
    unfold c
    rw [rpow_add hl₀,rpow_one,mul_comm 22]
    apply mul_le_mul (by linarith only [hl] : (4:ℝ) ≤ L) _ (by positivity) hl₀.le
    simpa using (rpow_mul_natCast hl₀.le P 22).symm.le
  refine ⟨E,hE,hloss,hne,hfull,(hlog E hE he).trans
    (mul_le_mul_of_nonneg_right ?_ (log_nonneg hl')),hsub.trans
      (mul_le_mul_of_nonneg_right htc (Nat.cast_nonneg _)),?_⟩
  · unfold c
    linarith only [hF]
  intro i hi
  rw [mul_comm]
  refine (hpop i hi).2.trans ?_
  rw [mul_comm n]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ ht (by decide : 4 ≤ 22)).trans ?_) hn'.le
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans htc

end PriceEntropy

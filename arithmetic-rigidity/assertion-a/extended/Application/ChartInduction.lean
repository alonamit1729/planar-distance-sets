module

public import Application.WideIncrement
import Application.ZeroChart
import Application.ChartBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous chart induction

The input list can be restricted in any order. All calls to the two
extension estimates are made at the same exception coefficient, fixed
before the sample and dimension. The charges are measured relative to
the original sample size, including when only part of a step has run.
-/

public section
open Finset Real Filter
namespace PriceEntropy
universe u

set_option maxHeartbeats 3600000 in
/-- Normalize every chosen prefix, with cumulative losses and two-order
coverage. The threshold is uniform over all lengths and sublists. -/
theorem eventually_chart_induction {A B D₀ C : ℝ}
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hss : SpatialBound B) (htwo : SpatialTwoRichBound D₀)
    (hc : 0 ≤ C) (hst : ComplexGraphLineBound.{u} C) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {Y : Type u} {ι F : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [Field F]
        (φ : F →+* ℂ) (y : Y → F) (σ : ι → F →+* ℂ),
      let z := φ ∘ y
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (a t : ↥J → F) (b : ι → ℂ) (d : ι → ℝ) (P : Finset Y)
        (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))) (G : Finset ↥J),
      let V := fun i x => (σ i (y x)-b i)/(d i:ℂ)
      let r := fun i j => σ i (a j)
      L = log (2*n) → 2 ≤ n → Function.Injective y → Function.Injective σ →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      Subfield.closure (Set.range y) = ⊤ → 0 ∈ Set.range z → 1 ∈ Set.range z →
      (∀ j, φ (a j) = j.val.1 ∧ φ (t j) = j.val.2) →
      (∀ i, 0 < d i) → CommonCoordinates z L J V r P →
      (∀ j ∈ G, ∀ i, r i j ≠ 0 ∧ |log ‖r i j‖| ≤ 2071*W^3) →
      (Fintype.card ι:ℝ) ≤ W^10 →
      (D.card:ℝ) ≤ Fintype.card ι*n^2*exp (-W^3) →
      (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 → ChartCoverage z J r D P U G →
      ∀ {m : ℕ} (idx : Fin m → ι), Function.Injective idx →
      ∃ S ⊆ P, ∃ G' ⊆ G, ∃ U' : Finset ((Y × Y) × (Y × Y)),
        n-S.card ≤ n/L^(1/100:ℝ) ∧ (U'.card:ℝ) ≤ (A+1)*L^(4/25:ℝ)*n^3 ∧
        ChartCoverage z J r D S U' G' ∧ ChartStage z L J V r S G' idx := by
  have ha' : 0 ≤ A+1 := by positivity
  filter_upwards [eventually_wide_increment ha' hb hss htwo hc hst,
    eventually_restore_stage ha' hb hss htwo, eventually_chart_budget,
    eventually_ge_atTop (1:ℝ)] with L hext hrestore hbud h₁
  intro Y ι F _ _ _ _ φ y σ z n W J a t b d P D U G V r hL hn hy hσ hd hgen h0 h1
    hat hpos hco hlog hr hD hU hcov
  have hz : Function.Injective z := φ.injective.comp hy
  have hn₀ : 0 ≤ n := zero_le_two.trans hn
  let k := (Fintype.card ι:ℝ)
  let δ := n/L^(3/100:ℝ) + (n/L^(7/50:ℝ) + n/L^(3/200:ℝ) + n*exp (-10*W^100))
  have h₀ := zero_lt_one.trans_le h₁
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨hw,hW,hdsmall,hu,hloss,hsmall⟩ := hbud n k hn₀ (Nat.cast_nonneg _) hr
  have keep {x w : ℝ} (hw' : w ≤ k) (hx : (P.card:ℝ)-x ≤ w*δ) :
      n-x ≤ n/L^(1/100:ℝ) ∧ 7*n ≤ 8*x ∧ n ≤ 2*x := by
    have h : n-x ≤ n/L^(1/100:ℝ) :=
      calc
        n-x = (n-P.card) + (P.card-x) := by ring
        _ ≤ k*(n/L^(3/50:ℝ)) + k*δ :=
          add_le_add hco.loss (hx.trans (mul_le_mul_of_nonneg_right hw' hδ))
        _ ≤ _ := hloss
    exact ⟨h,by linarith only [h,hsmall],by linarith only [h,hsmall,hn₀]⟩
  have reserve {x w : ℝ} (hw' : w ≤ k) (hx : x ≤ U.card + 4*w*n^3) :
      x ≤ (A+1)*L^(4/25:ℝ)*n^3 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 4)) (pow_nonneg hn₀ 3)
    linarith only [hx,h,hu,hU]
  have induction_claim (m : ℕ) (idx : Fin m → ι) (hinj : Function.Injective idx) :
      ∃ S ⊆ P, ∃ G' ⊆ G, ∃ U' : Finset ((Y × Y) × (Y × Y)),
        (P.card:ℝ)-S.card ≤ m*δ ∧ (U'.card:ℝ) ≤ U.card + 4*m*n^3 ∧
        ChartCoverage z J r D S U' G' ∧ ChartStage z L J V r S G' idx := by
    induction m with
    | zero =>
      have hp := (keep (x := P.card) (w := 0) (Nat.cast_nonneg _) (by simp)).2.2
      exact ⟨P,Subset.refl _,G,Subset.refl _,U,by simp,by simp,hcov,
        zero_chart_stage z L J V r P G idx h₁ hw hn hp⟩
    | succ m ih =>
      have hmk : m+1 ≤ Fintype.card ι := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective idx hinj
      have hmk' : (m:ℝ)+1 ≤ k := by unfold k; exact_mod_cast hmk
      have hmk₀ : (m:ℝ) ≤ k := by linarith only [hmk']
      obtain ⟨S,hs,G₀,hg₀,U₀,hs₀,hu₀,hcov₀,hstage⟩ :=
        ih (fun i => idx i.castSucc) (hinj.comp (Fin.castSucc_injective m))
      have hlog₀ (j) (hj : j ∈ G₀) := hlog j (hg₀ hj)
      obtain ⟨S₁,hsub,G₁,hg₁,U₁,hs₁,hu₁,hcov₁,hwide⟩ :=
        hext φ y σ a t b d P D U₀ G₀ hL hn hy hσ hd hgen h0 h1 hat hpos hco
          hlog₀ hW (hD.trans hdsmall) (reserve hmk₀ hu₀) idx hinj S hs
          (keep hmk₀ hs₀).2.2 hcov₀ hstage
      have hb₁ : (P.card:ℝ)-S₁.card ≤ (m+1:ℝ)*δ := by
        have hrest : n/L^(3/100:ℝ) ≤ δ := by
          unfold δ
          exact le_add_of_nonneg_right (by positivity)
        linarith only [hs₀,hs₁,hrest]
      have hb₂ : (U₁.card:ℝ) ≤ U.card + 4*((m:ℝ)+1)*n^3 := by
        linarith only [hu₀,hu₁,pow_nonneg hn₀ 3]
      obtain ⟨S₂,hsub₂,G₂,hg₂,U₂,hs₂,hu₂,hcov₂,hstage₂⟩ :=
        hrestore z V P S₁ D U₁ r G₁ idx hL hn hz hd (Nat.succ_pos _) hmk hr hco
          (hsub.trans hs) (keep hmk' hb₁).2.1 hD (reserve hmk' hb₂)
          (fun j hj => hlog₀ j (hg₁ hj)) hcov₁ hwide
      refine ⟨S₂,hsub₂.trans (hsub.trans hs),G₂,hg₂.trans (hg₁.trans hg₀),U₂,
        ?_,?_,hcov₂,hstage₂⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        linarith only [hs₀,hs₁,hs₂,show δ = n/L^(3/100:ℝ) +
          (n/L^(7/50:ℝ) + n/L^(3/200:ℝ) + n*exp (-10*W^100)) from rfl]
      · rw [Nat.cast_succ]
        linarith only [hu₀,hu₁,hu₂]
  intro m idx hinj
  obtain ⟨S,hs,G',hg,U',hp,hu',hc',hstage⟩ := induction_claim m idx hinj
  have hmk : (m:ℝ) ≤ k := by
    have h := Fintype.card_le_of_injective idx hinj
    rw [Fintype.card_fin] at h
    exact Nat.cast_le.mpr h
  exact ⟨S,hs,G',hg,U',(keep hmk hp).1,reserve hmk hu',hc',hstage⟩

end PriceEntropy

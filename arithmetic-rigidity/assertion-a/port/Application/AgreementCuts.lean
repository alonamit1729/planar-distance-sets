module

public import Application.EmbeddingAgreement
public import Application.ZeroWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Supplying the exceptional sets in the zero-width argument -/
public section
open Finset Real Filter
namespace PriceEntropy
universe u

private theorem eventually_agreement_budget {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ L^(1/10:ℝ) ∧ L^(1/10:ℝ) ≤ L^(4/25:ℝ) ∧
      ∀ n d : ℝ, 0 ≤ n → d ≤ n/√L →
        n^2/L^(1/10:ℝ) + (3*C*n^2/L^(1/10:ℝ) + 4*C*n*d) ≤ n^2/L^(2/25:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).eventually
      (eventually_ge_atTop (1+7*C))] with L hl ht hc'
  have hl' := zero_lt_one.trans_le hl
  refine ⟨ht,rpow_le_rpow_of_exponent_le hl (by norm_num),?_⟩
  intro n d hn hd
  have hd' : d ≤ n/L^(1/10:ℝ) := hd.trans (div_le_div_of_nonneg_left hn
    (by positivity) (by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hl (by norm_num)))
  have hc'' : 1+7*C ≤ L^(1/50:ℝ) := hc'
  calc
    _ ≤ n^2/L^(1/10:ℝ) + (3*C*n^2/L^(1/10:ℝ) + 4*C*n*(n/L^(1/10:ℝ))) :=
      add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' (by positivity)))
    _ = (1+7*C)*(n^2/L^(1/10:ℝ)) := by ring
    _ ≤ L^(1/50:ℝ)*(n^2/L^(1/10:ℝ)) := mul_le_mul_of_nonneg_right hc'' (by positivity)
    _ = _ := by
      rw [show (1/10:ℝ) = 1/50+2/25 by norm_num,rpow_add hl']
      field_simp

set_option maxHeartbeats 600000 in
/-- A normalized generating sample supplies exactly the two exceptional
sets needed at one index of the zero-width proof, conditional on complex
point-line incidence. The original cuts `D,U` are included. -/
theorem eventually_agreement_cuts {C : ℝ} (hc : 0 ≤ C) (hST : ComplexGraphLineBound.{u} C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type u} {F γ : Type*} [Fintype Y] [DecidableEq Y] [Field F]
      (e σ τ : F →+* ℂ) (p : Y → F) (a : γ → F) (m : γ → ℂ × ℂ)
      (S : Finset Y) (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))) (A : ℝ),
      let z := e ∘ p
      let n := (Fintype.card Y:ℝ)
      Subfield.closure (Set.range p) = ⊤ → σ ≠ τ → Function.Injective z →
      0 ∈ Set.range z → 1 ∈ Set.range z → (∀ j, e (a j) = (m j).1) →
      ((segmentLengths z).card:ℝ) ≤ n/√L →
      (D.card:ℝ) ≤ n^2/L^(1/10:ℝ) → (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      ∃ D' U', ((D ∪ D').card : ℝ) ≤ n^2/L^(2/25:ℝ) ∧
        ((U ∪ U').card : ℝ) ≤ (A+1)*L^(4/25:ℝ)*n^3 ∧
        ∀ q ∈ regularComparisons z S D' ∅, ∀ j,
          m j = directMotion z q → σ (a j) = τ (a j) → q ∈ U' := by
  filter_upwards [eventually_agreement_budget hc] with L hb
  intro Y F γ _ _ _ e σ τ p a m S D U A z n hgen hne hz h₀ h₁ ha hd hD hU
  obtain ⟨hj,hj',hbud⟩ := hb
  obtain ⟨D',U',hd',hu',he⟩ := embedding_agreement_exceptions hc hST e σ τ p
    (segmentLengths z) hgen hne hz h₀ h₁ (fun i j hij =>
      (mem_segmentLengths (z:=z)).mpr ⟨j,i,hij.symm,rfl⟩) hj
  refine ⟨D',U',?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le D D')).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add hD hd').trans (hbud n _ (by positivity) hd)
  · refine (Nat.cast_le.mpr (card_union_le U U')).trans ?_
    rw [Nat.cast_add,add_mul,one_mul,add_mul]
    exact add_le_add hU (hu'.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hj' (by positivity)))
  intro q hq j hm heq
  obtain ⟨hq',_,ht,_⟩ := mem_filter.mp hq
  obtain ⟨hs,hℓ⟩ := (mem_allComparisons hz).mp hq'
  have hk : q.1.2 ≠ q.2.2 := by
    intro h
    rw [h,sub_self,norm_zero] at hℓ
    exact hs (hz (sub_eq_zero.mp (norm_eq_zero.mp hℓ)).symm)
  refine he q.1.1 q.2.1 q.1.2 q.2.2 hs hk hℓ.symm ?_ (mem_sdiff.mp ht).2
  have eq : a j = (p q.2.2-p q.1.2)/(p q.2.1-p q.1.1) := by
    apply e.injective
    rw [ha,hm,map_div₀,map_sub,map_sub]
    rfl
  rwa [← eq]

end PriceEntropy

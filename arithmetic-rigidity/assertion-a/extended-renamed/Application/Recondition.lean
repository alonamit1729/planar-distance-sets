module

public import Application.ReconditionRates
public import Application.AnisotropicGrid
public import Reusable.Analysis.TriangularNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Reconditioning in §7.3 without a maximum determinant argument

An amplified projection at every bad row has small diameter after a
controlled deletion on the fixed set. The triangular replacement lemma
gives a single normalization. The cells here are still those of the
original chart.
-/

public section
open Finset Filter Real
namespace PriceEntropy

variable {m : ℕ}
local notation "Vₘ" => (Fin m → ℂ)

private theorem small_chart_cell {W : ℝ} (hW : 100 ≤ W)
    (A : Vₘ ≃L[ℂ] Vₘ) (ha : ‖A.toContinuousLinearMap‖ ≤ exp (20*W^400))
    (x y : Vₘ) (he : Complex.expGrid (gridWeights W m) x = Complex.expGrid (gridWeights W m) y) :
    ‖A x-A y‖ ≤ exp (-(W^400))/2 := by
  have he' := Complex.norm_sub_sub_le_of_expGrid_sub_eq (gridWeights W m)
    gridWeights_lower x y y y (by rw [he])
  rw [sub_self,sub_zero] at he'
  rw [← map_sub]
  refine (A.toContinuousLinearMap.le_opNorm _).trans ((mul_le_mul ha he'
    (norm_nonneg _) (exp_pos _).le).trans ?_)
  have hw : 1 ≤ W := by linarith only [hW]
  have hh : 100*W^400 ≤ W^650 := by
    refine (mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ W^400)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hw (by decide)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),← mul_assoc,← exp_add,mul_assoc,
    show (4:ℝ)*2 = 8 by norm_num,← exp_log (by norm_num : (0:ℝ)<8),← exp_add]
  exact exp_le_exp.mpr (by linarith only [hh,one_le_pow₀ (n := 400) hw, log_le_self (by norm_num : (0:ℝ) ≤ 8)])

set_option maxHeartbeats 1300000 in
/-- The input diameter condition is needed only on subsets of the original
grid extraction. The resulting coordinates have sup norm at most one. -/
theorem eventually_recondition :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} {m : ℕ} (n : ℝ) (E : Finset Y) (v : Y → Fin m → ℂ),
      let W := log L
      let R := W^400
      let H := W^200
      let l := fun x => Complex.expGrid (gridWeights W m) (v x)
      0 < n → 3*n ≤ 4*E.card → 1 ≤ m → (m:ℝ) ≤ W^10 →
      (∀ x ∈ E, ‖v x‖ ≤ exp (10*R)) →
      (∀ S ⊆ E, n ≤ 2*S.card → ∀ f : (Fin m → ℂ) →L[ℂ] ℂ, ‖f‖ = 1 →
        ∃ x ∈ S, ∃ y ∈ S, exp (-20*R) ≤ ‖f (v x)-f (v y)‖) →
      (∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ ≤ exp (W^600) → ∀ d : ℂ,
        n*exp (-H) ≤ ((E.filter fun x => ‖g (v x)-d‖ ≤ 1).card:ℝ) →
        ∃ E' ⊆ E, (E.card:ℝ)-E'.card ≤ n/L^(1/50:ℝ) ∧
          ∀ x ∈ E', ∀ y ∈ E', ‖g (v x) - g (v y)‖ ≤ exp (W^300)) →
      ∃ S ⊆ E, (E.card:ℝ)-S.card ≤ n/L^(3/200:ℝ) ∧
        ∃ (T : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ)) (c : Fin m → ℂ),
          let w := fun x => T (v x)+c
          (∀ i j, i < j → T (Pi.single j 1) i = 0) ∧
          ‖T.toContinuousLinearMap‖ ≤ exp (20*R) ∧
          (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
          (∀ x y, l x = l y → ‖w x-w y‖ ≤ exp (-R)/2) ∧
          ∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ = 1 → ∀ d : ℂ,
            ((S.filter fun x => ‖g (w x)-d‖ ≤ exp (-R)).card:ℝ) ≤ n*exp (-H) := by
  filter_upwards [eventually_recondition_rates, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with L hr hL hlog
  intro Y m n E v W R H l hn hsize hm hm' hv hwidth hproj
  obtain ⟨_,hB,hC,_,hscale,hgain,hgrowth,hrate,hlarge⟩ := hr m hm hm'
  let N := ⌈W^82⌉₊
  let b := 2*exp (10*R)
  have hlog' : m * (log b + log (exp (20*R))) < N * log (exp (W^330)) := by
    unfold b
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
    exact lt_of_eq_of_lt (by ring : _ = 30*(m:ℝ)*R + (m:ℝ)*log 2) hgrowth
  have hcost : (N:ℝ) * (n / L^(1/50:ℝ)) ≤ n/L^(3/200:ℝ) := by
    rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrate hn.le
  have hl := hcost.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hlarge)
  have h₁ : ∀ x ∈ E, ∀ y ∈ E, ‖v x-v y‖ ≤ b := by
    intro x hx y hy
    exact (norm_sub_le _ _).trans ((add_le_add (hv x hx) (hv y hy)).trans_eq (two_mul _).symm)
  have h₂ : ∀ S ⊆ E, (E.card:ℝ) - S.card ≤ N*(n/L^(1/50:ℝ)) →
      ∀ f : (Fin m → ℂ) →L[ℂ] ℂ, ‖f‖ = 1 →
        ∃ x ∈ S, ∃ y ∈ S, 1 ≤ exp (20*R) * ‖f (v x - v y)‖ := by
    intro S hS hs f hf
    obtain ⟨x,hx,y,hy,h⟩ := hwidth S hS (by linarith only [hn,hsize,hs,hl]) f hf
    refine ⟨x,hx,y,hy,?_⟩
    rw [map_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos (20*R)).le)
    rw [← exp_add,show 20*R + -20*R = 0 by ring,exp_zero]
  have h₃ : ∀ f : (Fin m → ℂ) →L[ℂ] ℂ, ‖f‖ ≤ exp R * exp (20*R) → ∀ d : ℂ,
      n*exp (-H) < ((E.filter fun x => ‖f (v x)-d‖ ≤ 1).card:ℝ) →
      ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ n/L^(1/50:ℝ) ∧
        ∀ x ∈ P, ∀ y ∈ P, ‖f (v x)-f (v y)‖ ≤ exp R * exp (W^300-R) := by
    rw [← exp_add R (W^300-R),show R + (W^300-R) = W^300 by ring]
    exact fun f hf d h => hproj f (hf.trans hscale) d h.le
  obtain ⟨S,hs,hloss,T,htri,hT,hdiam,hdisks⟩ := exists_triangular_normalization E v
    (show 0 < b by unfold b; positivity) (exp_pos (20*R)) (exp_pos R) hB hC
    (show 0 ≤ n / L^(1/50:ℝ) by positivity) hlog' hgain h₁ h₂ h₃
  obtain ⟨y,hy⟩ : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (by linarith only [hsize,hloss,hl,hn]))
  refine ⟨S,hs,hloss.trans hcost,T,-T (v y),htri,hT,?_,?_,?_⟩
  · intro x hx
    change ‖T (v x) + -T (v y)‖ ≤ 1
    rw [← sub_eq_add_neg,← map_sub]
    exact hdiam x hx y hy
  · intro x t he
    rw [add_sub_add_right_eq_sub]
    exact small_chart_cell hlog T hT _ _ he
  · intro g hg d
    rw [exp_neg]
    apply le_trans _ (hdisks g hg (d+g (T (v y))))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [map_add,map_neg,← sub_eq_add_neg,sub_sub] at he
    exact mem_filter.mpr ⟨hx,by rw [add_comm d]; exact he⟩

end PriceEntropy

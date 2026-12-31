module

public import Application.GridBox
public import Application.MatchedSource
public import Application.ShortProgression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Terminal grid size from a pair of rich affine maps

Conjugate both maps and their contracting difference by the same isometry.
The assumptions concern only the original matched pairs, a small difference
set and the nonconcentration of the original points in projections.
-/
public section
open Finset Real Filter WithLp
open scoped Pointwise RealInnerProductSpace
namespace PriceEntropy

set_option maxHeartbeats 2000000

/-- A lower bound sufficient for the terminal entropy test. The grid
shift is arbitrary. Neither a progression nor additive covers are inputs. -/
theorem eventually_matched_grid_size :
    ∀ᶠ L : ℝ in atTop, let Q := log L
    ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
      (S : Finset ι) (z : ι → E) (e : E ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (o : (EuclideanSpace ℝ (Fin d)))
      (M P : E →L[ℝ] E) (b c : E) (Y Z : Finset (ι × ι))
      (D : E ≃L[ℝ] E) {T : ℝ},
      let j := fun x => gridIndex o (exp (-T)) (e (z x))
      let X := S.image j
      0 < d → (d:ℝ) ≤ 40 * Q^2 → L ^ (1/20000 : ℝ) ≤ T → T ≤ L ^ (1/1000 : ℝ) →
      d + Q^5100 ≤ T → 8 ≤ T →
      S.Nonempty → (∀ x ∈ S, ‖z x‖ ≤ exp (T/2)) →
      ((X-X).card : ℝ) ≤ exp (Q^100/100) * X.card →
      (∀ v : (EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 → ∀ A : Finset ℝ, (A.card : ℝ) ≤ exp (Q ^ 4000) →
        ∃ x ∈ S, ∀ t ∈ A, exp (-(Q ^ 5000))/2 < |⟪v, e (z x)⟫ - t|) →
      ‖M‖ ≤ 3 * exp (Q^4) → ‖P‖ ≤ 3 * exp (Q^4) →
      D.toContinuousLinearMap = M-P →
      ‖M-P‖ ≤ exp (-(Q^300)) → ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^310) →
      (∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ S ∧ z p.2 = M (z p.1) + b) →
      (∀ p ∈ Z, p.1 ∈ S ∧ p.2 ∈ S ∧ z p.2 = P (z p.1) + c) →
      (X.card : ℝ) ≤ exp (5 * Q^100) * (Y.image fun p => j p.1).card →
      (X.card : ℝ) ≤ exp (5 * Q^100) * (Z.image fun p => j p.1).card →
      d * T - T / Q^150 ≤ log (X.card : ℝ) := by
  classical
  filter_upwards [eventually_short_grid_size 54 (by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ))] with L hsize hQ
  intro Q d E _ _ ι S z e o M P b c Y Z D T j X hd hd' ht hT hT' h8 hs hz hk hX hM hP hD hU hI
    hy hw hY hZ
  let f := fun x => e (z x)
  have hp (t : (EuclideanSpace ℝ (Fin d))) (ht' : t ∈ S.image f) : ‖t‖ ≤ exp (T/2) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    exact (e.norm_map _).trans_le (hz x hx)
  have hn (v : (EuclideanSpace ℝ (Fin d))) (hv : ‖v‖ = 1) (A : Finset ℝ) (ha : (A.card:ℝ) ≤ exp (Q^4000)) :
      ∃ x ∈ S.image f, ∀ t ∈ A, exp (-(Q^5000))/2 < |⟪v,x⟫ - t| := by
    obtain ⟨x,hx,he⟩ := hX v hv A ha
    exact ⟨_, mem_image_of_mem f hx,he⟩
  have hbox := exists_grid_box (S.image f) o hd hd' (hs.image _) hQ hT' h8 hp hn
  dsimp only at hbox
  rw [image_image] at hbox
  obtain ⟨N,hN,β,_,hβ,hl,hg⟩ := hbox hk
  let conj := fun F : E →L[ℝ] E => e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (F.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hc (F : E →L[ℝ] E) : ‖conj F‖ ≤ ‖F‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖e (F (e.symm v))‖ ≤ _
    rw [e.norm_map]
    exact (F.le_opNorm _).trans_eq (by rw [e.symm.norm_map])
  let D' := (e.symm.toContinuousLinearEquiv.trans D).trans e.toContinuousLinearEquiv
  have hE : D'.toContinuousLinearMap = conj M - conj P := by
    ext v : 1
    change e (D.toContinuousLinearMap (e.symm v)) = e (M (e.symm v)) - e (P (e.symm v))
    rw [hD,sub_apply,map_sub]
  have hd'₁ : ‖conj M - conj P‖ ≤ exp (-(Q^300)) := by
    rw [← hE]
    exact (hc D.toContinuousLinearMap).trans (by rw [hD]; exact hU)
  have he (F : E →L[ℝ] E) (a : E) (R : Finset (ι × ι))
      (h : ∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ S ∧ z p.2 = F (z p.1) + a) :
      ∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ S ∧ f p.2 = conj F (f p.1) + e a := by
    intro p hp'
    obtain ⟨h₁,h₂,h₃⟩ := h p hp'
    refine ⟨h₁,h₂,?_⟩
    change e (z p.2) = e (F (e.symm (e (z p.1)))) + e a
    rw [h₃,map_add,e.symm_apply_apply]
  obtain ⟨A,B,hA,hB,hc'⟩ := thickGrid_covers_of_affine_pairs S f o T Q (conj M) (conj P)
    (e b) (e c) Y Z hQ hd hd' hs ((hc M).trans hM) ((hc P).trans hP)
    (hd'₁.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    (he _ _ _ hy) (he _ _ _ hw) hk hY hZ
  rw [← hE] at hB
  exact hsize X D' (fun _ => N) β A B hd hd' ht hT (hs.image _) hk
    (hE.symm ▸ hd'₁) ((hc D.symm.toContinuousLinearMap).trans hI)
    (fun _ => hN) hβ hl hg hA hB hc'

end PriceEntropy

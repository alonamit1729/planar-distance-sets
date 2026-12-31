module

public import Application.GaussianHistory

/-!
# Consecutive Gaussian histories

The extension of a packed prefix by one pair gives exactly the next
prefix score. No Jacobian is lost, including for the empty prefix.
-/

public section
open MeasureTheory Real Finset InformationTheory WithLp
namespace PriceEntropy
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000
variable {K : ℕ → Type*} [∀ n, RCLike (K n)]
local notation "V" n:max => EuclideanSpace (K n) (Fin 2)
local notation "Y" n:max => (V n) × (V n)

/-- Exact telescope in the coordinates of `gaussian_prefix_step`, for both
the full family and each motion fibre. This change-of-variables identity
also holds for totalized integrals. Integrability of the actual likelihoods
is a separate issue in the single-step inequality. -/
theorem gaussian_prefix_telescope {α : Type*} (N : ℕ) (w : α → ℝ) (s : Finset α)
    (z : ∀ n, α → (Y n)) {σ : ℝ} (hs : 0 < σ) :
    let Z n i := piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val) (fun t => z t.val i)
    let h n i (x : PiLp 2 (fun i : Fin n => WithLp 2 (Y i.val))) := gaussianDifference σ (x,Z n i)
    let k' n i (x : (PiLp 2 (fun i : Fin n => WithLp 2 (Y i.val))) × Y n) :=
      h n i x.1 * gaussianColumns σ (z n i) x.2
    (∑ n ∈ range N, (prefixScore s w (k' n) - prefixScore s w (h n))) = prefixScore s w (h N) := by
  intro Z h k'
  let B := fun n => Y n
  let e := fun n => piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val)
  let : ∀ n, SigmaFinite (volume : Measure (B n)) := fun n => by unfold B; infer_instance
  have he (n : ℕ) : MeasurePreserving (e n) volume volume :=
    volume_preserving_piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val)
  have hg (n) (i : α) (x : ∀ t : Fin n, Y t.val) :
      h n i (e n x) = ∏ t : Fin n, gaussianColumns σ (z t.val i) (x t) :=
    radialGaussian_piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val)
      x (fun t => z t.val i) hs
  have heq (n : ℕ) : prefixScore s w (k' n) = prefixScore s w (h (n+1)) := by
    let q := (e n).prodCongr (MeasurableEquiv.refl (B n))
    have hq : MeasurePreserving q volume volume := (he n).prod (MeasurePreserving.id (volume : Measure (B n)))
    have ha : MeasurePreserving (appendObs B n) volume volume :=
      append_measure (fun i => (volume : Measure (B i))) n
    have hf (x : (∀ i : Fin n, B i.val) × B n) (i : α) :
        k' n i (q x) = h (n+1) i (e (n+1) (appendObs B n x)) := by
      change h n i (e n x.1) * gaussianColumns σ (z n i) x.2 = _
      have ht : appendObs B n x = Fin.snoc (α := fun i => B i.val) x.1 x.2 := rfl
      rw [hg,hg,ht, Fin.prod_univ_castSucc (fun t : Fin (n+1) =>
        gaussianColumns σ (z t.val i) (Fin.snoc (α := fun i => B i.val) x.1 x.2 t))]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    unfold prefixScore
    dsimp only
    rw [← hq.integral_comp', ← (he (n+1)).integral_comp', ← ha.integral_comp']
    simp only [mixtureDensity,hf]
    rfl
  have hz : prefixScore s w (h 0) = 0 := by
    unfold prefixScore
    dsimp only
    rw [← (he 0).integral_comp']
    by_cases h0 : (∑ i ∈ s, w i) = 0
    · simp [mixtureDensity,hg,h0]
    · simp [mixtureDensity,hg,div_self h0]
  simp_rw [heq]
  rw [sum_range_sub (fun n => prefixScore s w (h n)), hz, sub_zero]

end PriceEntropy

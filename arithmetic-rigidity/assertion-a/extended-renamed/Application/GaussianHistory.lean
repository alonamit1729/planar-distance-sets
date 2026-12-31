module

public import Application.GaussianEndpointSum
public import Application.GaussianPrefix
public import Reusable.MeasureTheory.GaussianProduct

/-!
# Endpoint information on Hilbert-space histories

The history channel in the prefix increment and the product likelihoods
in the cumulative divergence bound give the same integrals under packing.
The two reference priors are chosen once across the full sequence.
-/

public section

open MeasureTheory Real Finset InformationTheory WithLp

namespace PriceEntropy

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private theorem posterior_properties {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {w : α → ℝ} {k : α → Ω → ℝ}
    (hw : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1)
    (hm : ∀ i, Measurable (k i)) (hp : ∀ i x, 0 < k i x) :
    let p := mixturePosterior univ w k
    Measurable p ∧ (∀ x i, 0 < p x i) ∧ (∀ x, ∑ i, p x i = 1) := by
  intro p
  have hn : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hw₁
    exact zero_ne_one hw₁
  have hd (x) : 0 < mixtureDensity univ w k x :=
    sum_pos (fun i _ => mul_pos (hw i) (hp i x)) hn
  have he : Measurable (mixtureDensity univ w k) :=
    measurable_fun_sum _ fun i _ => measurable_const.mul (hm i)
  refine ⟨Measurable.of_eval (fun i => (measurable_const.mul (hm i)).div he),
    fun x i => div_pos (mul_pos (hw i) (hp i x)) (hd x),?_⟩
  intro x
  unfold p mixturePosterior
  rw [← sum_div]
  exact div_self (hd x).ne'

variable {K : ℕ → Type*} [∀ n, RCLike (K n)]
local notation "V" n:max => EuclideanSpace (K n) (Fin 2)
local notation "Y" n:max => (V n) × (V n)


/-- With a positive finite prior, one can choose measurable, strictly
positive endpoint reference weights for the Gaussian prefix inequality
such that the sum of charges under the Euclidean history laws is at most
the single discrete mutual information. -/
theorem gaussian_history_budget
    {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (w : α → ℝ) (a : α → ι × κ) (hw : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1)
    (z : ∀ n, α → (Y n)) (X C : ∀ n, (Y n) →ₗ[ℝ] V n)
    (ξ : ∀ n, ι → V n) (χ : ∀ n, κ → V n)
    (hx : ∀ n i, X n (z n i) = ξ n (a i).1) (hc : ∀ n i, C n (z n i) = χ n (a i).2)
    (ho : ∀ n y, ‖X n y‖ ^ 2 + ‖C n y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    {σ : ℝ} (hs : 0 < σ) :
    let Z n i := piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val) (fun t => z t.val i)
    let h n i (x : PiLp 2 (fun i : Fin n => WithLp 2 (Y i.val))) := gaussianDifference σ (x,Z n i)
    let μ n := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ w (h n) x))
    let p n := mixturePosterior univ w (h n)
    ∃ (v r : ∀ n, PiLp 2 (fun i : Fin n => WithLp 2 (Y i.val)) → α → ℝ),
      (∀ n, Measurable (v n) ∧ (∀ x i, 0 < v n x i) ∧ (∀ x, ∑ i, v n x i = 1)) ∧
      (∀ n, Measurable (r n) ∧ (∀ x i, 0 < r n x i) ∧ (∀ x, ∑ i, r n x i = 1)) ∧
      let P n x (y : Y n) := ∑ i, p n x i * gaussianColumns σ (z n i) y
      let L n x y := ∑ i, v n x i * gaussianColumn σ (X n (z n i)) (X n y)
      let R n x y := ∑ i, r n x i * gaussianColumn σ (C n (z n i)) (C n y)
      let I n x := ∫ y, P n x y * log (P n x y / (L n x y * R n x y))
      (∑ n ∈ range N, ∫ x, I n x ∂μ n) ≤
        finsetMutualInfo univ (fun b => ∑ i with a i = b, w i) := by
  intro Z h μ p
  let e := fun n => piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val)
  let f n i (y : Y n) := gaussianColumn σ (X n (z n i)) (X n y)
  let g n i (y : Y n) := gaussianColumn σ (C n (z n i)) (C n y)
  let k n i (x : ∀ t : Fin n, (Y t.val)) := ∏ t : Fin n, f t.val i (x t)
  let l n i (x : ∀ t : Fin n, (Y t.val)) := ∏ t : Fin n, g t.val i (x t)
  let v n := mixturePosterior univ w (fun i x => k n i ((e n).symm x))
  let r n := mixturePosterior univ w (fun i x => l n i ((e n).symm x))
  refine ⟨v,r,?_,?_,?_⟩
  · intro n
    apply posterior_properties hw hw₁
    · intro i
      refine Finset.measurable_fun_prod _ fun t _ => ?_
      exact (measurable_gaussianColumn σ _).comp
        ((X t.val).continuous_of_finiteDimensional.measurable.comp
          ((measurable_pi_apply t).comp (e n).symm.measurable))
    · exact fun i x => prod_pos fun _ _ => gaussianColumn_pos hs _ _
  · intro n
    apply posterior_properties hw hw₁
    · intro i
      refine Finset.measurable_fun_prod _ fun t _ => ?_
      exact (measurable_gaussianColumn σ _).comp
        ((C t.val).continuous_of_finiteDimensional.measurable.comp
          ((measurable_pi_apply t).comp (e n).symm.measurable))
    · exact fun i x => prod_pos fun _ _ => gaussianColumn_pos hs _ _
  intro P L R I
  have hg (n) (i : α) (x : ∀ t : Fin n, Y t.val) :
      h n i (e n x) = k n i x * l n i x := by
    have hj : h n i (e n x) = ∏ t : Fin n, gaussianColumns σ (z t.val i) (x t) :=
      radialGaussian_piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val) x (fun t => z t.val i) hs
    rw [hj]
    simp_rw [gaussianColumns_endpoints (ho _), Finset.prod_mul_distrib]
    rfl
  have H := gaussian_predictive_endpoint_budget (N := N) w a (fun i => (hw i).le)
    hw₁ z X C ξ χ hx hc ho hs
  refine le_trans (le_of_eq (sum_congr rfl ?_)) H.2
  intro n _
  have hd : Measurable (mixtureDensity univ w (h n)) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((gaussianDifference_measurable σ).comp (measurable_id.prodMk measurable_const))
  have hn (x) : 0 ≤ mixtureDensity univ w (h n) x :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (gaussianDifference_nonneg hs _)
  have hmp : MeasurePreserving (e n)
      (Measure.pi fun i : Fin n => (volume : Measure (Y i.val))) volume :=
    volume_preserving_piProdL2 (fun i : Fin n => V i.val) (fun i : Fin n => V i.val)
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  simp only [I,P,L,R,p,v,r,mixturePosterior,mixtureDensity,hg, MeasurableEquiv.symm_apply_apply]
  rfl

end PriceEntropy

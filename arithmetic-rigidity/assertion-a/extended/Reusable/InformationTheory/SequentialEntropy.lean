module

public import Reusable.InformationTheory.MixtureEntropyChain
public import Reusable.InformationTheory.SequentialProduct
import Reusable.MeasureTheory.EntropyMixture

/-!
# Sequential entropy for finite mixtures of product densities

After observing a prefix, update the full prior and evaluate one
subfamily's contribution using its posterior mass. Summing these
contributions gives the log likelihood of the product mixture restricted
to that subfamily, with its original mass retained as an outside weight.
-/

public section

open MeasureTheory Finset Real

namespace InformationTheory

/-- Chain rule on finite histories of observations with varying spaces.
For any nonempty subfamily `s` of `u`, the sum of posterior contributions
through time `N` equals the integrated log score of the restricted mixture,
normalized inside the logarithm by its mass `m`. The summands use the full
posterior and the full observation density. All integrability follows from
the individual channel assumptions. The weights need not sum to one. -/
theorem sum_product_predictive_entropy
    {α : Type*} {s u : Finset α} {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    (ν : ∀ n, Measure (B n)) [∀ n, SigmaFinite (ν n)] {N : ℕ}
    (w : α → ℝ) (f : ∀ n, α → B n → ℝ)
    (hs : s.Nonempty) (hsub : s ⊆ u) (hw : ∀ i ∈ u, 0 < w i)
    (hf : ∀ n < N, ∀ i ∈ u, ∀ y, 0 < f n i y)
    (h₁ : ∀ n < N, ∀ i ∈ s, (∫ y, f n i y ∂ν n) = 1)
    (hlog : ∀ n < N, ∀ i ∈ s, Integrable (fun y => f n i y * log (f n i y)) (ν n)) :
    let ρ n := Measure.pi fun i : Fin n => ν i.val
    let k n i (x : ∀ t : Fin n, B t.val) := ∏ t : Fin n, f t.val i (x t)
    let P n := mixtureDensity u w (k n)
    let F n := mixtureDensity s w (k n)
    let m := ∑ i ∈ s, w i
    let p n := mixturePosterior u w (k n)
    let q n x := mixtureDensity s (p n x) (f n)
    let r n x := ∑ i ∈ s, p n x i
    let C n x y := q n x y * log (q n x y / r n x)
    let cost n x := P n x * ∫ y, C n x y ∂ν n
    (∀ n ≤ N, Integrable (fun x => F n x * log (F n x / m)) (ρ n)) ∧
    (∀ n < N, ∀ x, Integrable (C n x) (ν n)) ∧
    (∀ n < N, Integrable (cost n) (ρ n)) ∧
    (∑ n ∈ range N, ∫ x, cost n x ∂ρ n) = ∫ x, F N x * log (F N x / m) ∂ρ N := by
  intro ρ k P F m p q r C cost
  let : ∀ n, SFinite (ρ n) := fun n => by unfold ρ; infer_instance
  let : IsProbabilityMeasure (ρ 0) := ⟨Measure.pi_empty_univ _⟩
  have ha n (i : α) z : k (n+1) i (appendObs B n z) = k n i z.1 * f n i z.2 := by
    have h : appendObs B n z = Fin.snoc (α := fun i => B i.val) z.1 z.2 := rfl
    rw [h]
    unfold k
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  have hpos (n : ℕ) (hn : n ≤ N) i (hi : i ∈ u) (x : ∀ t : Fin n, B t.val) : 0 < k n i x :=
    prod_pos fun t _ => hf t.val (t.isLt.trans_le hn) i hi (x t)
  have hk n (hn : n ≤ N) i (hi : i ∈ s) :
      (∫ x, k n i x ∂ρ n) = 1 ∧ Integrable (fun x => k n i x * log (k n i x)) (ρ n) := by
    induction n with
    | zero =>
      have he : ∀ x, k 0 i x = 1 := by simp [k]
      simp [he]
    | succ n ih =>
      have hlt : n < N := hn
      obtain ⟨hi₁, hil⟩ := ih hlt.le
      have hfi := h₁ n hlt i hi
      constructor
      · rw [← (append_measure ν n).integral_comp' (k (n+1) i)]
        simp only [ha]
        rw [integral_prod_mul (k n i) (f n i), hfi, mul_one]
        exact hi₁
      · apply ((append_measure ν n).integrable_comp_emb (appendObs B n).measurableEmbedding).mp
        simp only [Function.comp_def, ha]
        exact integrable_mul_log_mul_prod (integrable_of_integral_eq_one hi₁)
          (integrable_of_integral_eq_one hfi) hil (hlog n hlt i hi)
  let E n x := F n x * log (F n x / m)
  let L n := ∫ x, E n x ∂ρ n
  have hm : 0 < m := sum_pos (fun i hi => hw i (hsub hi)) hs
  have hzero : E 0 = fun _ => 0 := by
    have h (x) : F 0 x = m := by simp [F, mixtureDensity, k, m]
    funext x
    simp [E, h, div_self hm.ne']
  have hstep (n : ℕ) (hn : n < N) :
      Integrable (E (n+1)) (ρ (n+1)) ∧ (∀ x, Integrable (C n x) (ν n)) ∧
      Integrable (cost n) (ρ n) ∧ L (n+1) = L n + ∫ x, cost n x ∂ρ n := by
    let H := mixtureDensity s w
      (fun i (z : (∀ t : Fin n, B t.val) × B n) => k n i z.1 * f n i z.2)
    have he : E (n+1) ∘ appendObs B n = fun z => H z * log (H z / m) := by
      funext z
      simp only [Function.comp_apply, E, F, H, mixtureDensity, ha]
    obtain ⟨hh, _, hc, _, hi, ht⟩ := mixture_entropy_chain (k := k n) (l := f n)
      (μ := ρ n) (ν := ν n) hs hsub hw (hpos n hn.le)
      (fun i h => hf n hn i (hsub h)) (fun i h => (hk n hn.le i h).1)
      (h₁ n hn) (fun i h => (hk n hn.le i h).2) (hlog n hn)
    refine ⟨?_, hc, hi, ?_⟩
    · apply ((append_measure ν n).integrable_comp_emb (appendObs B n).measurableEmbedding).mp
      rw [he]
      exact hh
    · unfold L
      rw [← (append_measure ν n).integral_comp' (E (n+1))]
      change (∫ z, (E (n+1) ∘ appendObs B n) z ∂(ρ n).prod (ν n)) = _
      rw [he]
      exact ht
  refine ⟨?_, fun n h => (hstep n h).2.1, fun n h => (hstep n h).2.2.1, ?_⟩
  · intro n hn
    change Integrable (E n) (ρ n)
    cases n with
    | zero => rw [hzero]; exact integrable_zero _ _ _
    | succ n => exact (hstep n hn).1
  · have hz : L 0 = 0 := by simp [L, hzero]
    calc
      _ = ∑ n ∈ range N, (L (n+1) - L n) := by
        refine sum_congr rfl fun n hn => ?_
        rw [(hstep n (mem_range.mp hn)).2.2.2, add_sub_cancel_left]
      _ = L N := by rw [sum_range_sub, hz, sub_zero]

end InformationTheory


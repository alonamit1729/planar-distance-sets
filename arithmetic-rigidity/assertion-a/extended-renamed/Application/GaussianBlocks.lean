module

public import Application.GaussianTelescope
import Mathlib.Tactic.Choose

/-!
# Summing the Gaussian obstruction over a finite collection of scalar fields

The comparison pays for one discrete pair of observables, regardless of the
number of blocks. Block families are indexed by natural
numbers and can be padded past the last coordinate. Prediction is required only
on the actual prefix. No cardinality bound for the atom or label sets
enters the choice of the gap.
-/

public section

open MeasureTheory Real Finset InformationTheory WithLp
namespace PriceEntropy

private theorem sum_lower {γ : Type} [Fintype γ] (N : ℕ)
    (δ U J : ℝ) (R : γ → ℝ) (d : ℕ → ℝ) (b : ℕ → γ → ℝ)
    (S H I E : ℕ → ℝ)
    (hU : ∑ n ∈ range N, d n = U) (hJ : ∑ n ∈ range N, I n ≤ J)
    (hR : ∀ i, ∑ n ∈ range N, b n i = R i)
    (h : ∀ n ∈ range N, δ ≤ (∑ i, b n i) + S n + H n - d n / 2 + I n + E n) :
    N * δ ≤ (∑ i, R i) + (∑ n ∈ range N, S n) + (∑ n ∈ range N, H n) - U / 2 +
      J + ∑ n ∈ range N, E n := by
  have hm := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_add_distrib,
    sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_div, hU, sum_comm] at hm
  simp_rw [hR] at hm
  exact le_trans hm (add_le_add_left (add_le_add_right hJ _) _)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 6500000
variable {F : Type} [Fintype F] [Nonempty F] {K : F → Type} [∀ f, RCLike (K f)]
local notation "V" f:max => EuclideanSpace (K f) (Fin 2)
local notation "Y" f:max => (V f) × (V f)

/-- Finite lower bound for the affine-graph obstruction. The same positive
gap and threshold work across every ordering and length of the blocks,
and with repeated directions. The finite menus depend on the directions,
list index and cap. The selected tests use only the observed prefix, including
its current block. The error uses a noiseless predictor for each motion. -/
theorem gaussian_blocks {W : ∀ f, ℕ → Finset ((Y f) → ℝ)} (hW : ∀ f, SliceLists (W f)) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ j ≥ N, ∀ D : ℝ, N ≤ D →
      ∀ (l : ℕ → F) {γ : Type} [Fintype γ] [Nonempty γ] [DecidableEq γ]
        (u : ∀ n, γ → V (l n)), (∀ n i, ‖u n i‖ = 1) →
      ∃ (m : ℕ → ℕ) (w : ∀ n, Fin (m n) → (Y (l n)) → ℝ)
        (B : ∀ n, Fin (m n) → Matrix (Fin 2) (Fin 2) (K (l n))),
        (∀ n k, w n k ∈ W (l n) j ∧ (B n k).det = 1 ∧
          ‖(B n k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D)) ∧
      ∀ (L : ℕ) {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ]
        [DecidableEq ι] [DecidableEq κ]
        (d : α → ℝ) (a : α → ι × κ) (t : α → γ), Function.Surjective t →
        (∀ i, 0 < d i) → ∑ i, d i = 1 →
      ∀ (z : ∀ n, α → (Y (l n))) (X C : ∀ n, (Y (l n)) →ₗ[ℝ] V (l n))
        (ξ : ∀ n, ι → V (l n)) (χ : ∀ n, κ → V (l n)) (σ M : ℝ),
        0 < σ → M - D ≤ -(N : ℝ) →
        (∀ n i, X n (z n i) = ξ n (a i).1) → (∀ n i, C n (z n i) = χ n (a i).2) →
        (∀ n y, ‖X n y‖ ^ 2 + ‖C n y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) →
        (∀ n i, exp (-M) ≤ |LinearMap.det (endpointAlong (u n i) (X n))|) →
        (∀ n i, exp (-M) ≤ |LinearMap.det (endpointAlong (u n i) (C n))|) →
      ∃ g : ∀ n, (PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val)))) × (Y (l n)) → Fin (m n),
        (∀ n, Measurable (g n) ∧ Measurable (fun x : ((PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val)))) × (Y (l n))) × (Y (l n)) =>
          w n (g n x.1) (leftColumns (B n (g n x.1)) x.2))) ∧
        let Z n i := piProdL2 (fun i : Fin n => V (l i.val)) (fun i : Fin n => V (l i.val))
          (fun q => z q.val i)
        let h n i (x : PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val)))) := gaussianDifference σ (x,Z n i)
        let μ n := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ d (h n) x))
        let p n := mixturePosterior univ d (h n)
        let A n x := ∫ y, ∑ i, (∑ b with t b = i, p n x b * gaussianColumns σ (z n b) y) *
          log (sliceC (u n i) (w n (g n (x,y)) ∘ leftColumns (B n (g n (x,y)))))
        let H n := (Module.finrank ℝ (V (l n)) : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
        ∀ (ρ τ : ℕ → ℝ) (c : ∀ n, γ → V (l n)) (T : ∀ n, γ → (PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val)))) →L[ℝ] V (l n)),
          (∀ n < L, ∀ i, ‖offset (u n (t i)) (z n i) -
            (c n (t i) + T n (t i) (Z n i))‖ ≤ ρ n) →
          (∀ n < L, ∀ i, ‖T n i‖ ≤ τ n) →
          (∀ n < L, IsProbabilityMeasure (μ n) ∧ Integrable (A n) (μ n)) ∧
          L * δ ≤ (∑ i, prefixScore (univ.filter fun b => t b = i) d (h L)) +
            (∑ n ∈ range L, ∫ x, A n x ∂μ n) + (∑ n ∈ range L, H n) -
            prefixScore univ d (h L) / 2 +
            finsetMutualInfo univ (fun b => ∑ i with a i = b, d i) +
            ∑ n ∈ range L, ((ρ n / σ) ^ 2 + τ n ^ 2 * Module.finrank ℝ (PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val))))) := by
  classical
  choose N δ hδ H using fun f => gaussian_prefix_step.{0,0,0} (hW f)
  let N' := univ.sup N
  let δ' := univ.inf' univ_nonempty δ
  refine ⟨N', δ', (lt_inf'_iff _).mpr (fun f _ => hδ f), ?_⟩
  intro j hj D hD l γ _ _ _ u hu
  have hn (f) : N f ≤ N' := le_sup (mem_univ f)
  have hd (f) : δ' ≤ δ f := inf'_le δ (mem_univ f)
  choose m w B hB step using fun n => H (l n) j ((hn _).trans hj) D
    (le_trans (Nat.cast_le.mpr (hn _)) hD) (u n) (hu n)
  refine ⟨m,w,B,hB,?_⟩
  intro L α ι κ _ _ _ _ _ d a t ht hd0 hd1 z X C ξ χ σ M hs hM hx hc ho hl hr
  obtain ⟨v,r,hv,hr',hI⟩ := gaussian_history_budget (N := L) d a hd0 hd1 z X C ξ χ hx hc ho hs
  have hM' (f) : M - D ≤ -(N f : ℝ) := hM.trans (neg_le_neg (Nat.cast_le.mpr (hn f)))
  choose g hg hm bound using fun n =>
    step n (Ω := PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val)))) (z n) t ht (X n) (C n) σ M hs (hM' _) (ho n) (hl n) (hr n)
      d (fun i => piProdL2 (fun i : Fin n => V (l i.val)) (fun i : Fin n => V (l i.val))
        (fun q => z q.val i)) (v n) (r n) hd0 hd1 (hv n).1 (hr' n).1
        (hv n).2.1 (hv n).2.2 (hr' n).2.1 (hr' n).2.2
  refine ⟨g, fun n => ⟨hg n,hm n⟩, ?_⟩
  intro Z h μ p A H' ρ τ c T hc' ht'
  have hh (n) (hn : n < L) := bound n (ρ n) (τ n) (c n) (T n) (hc' n hn) (ht' n hn)
  refine ⟨fun n hn => ⟨(hh n hn).1,(hh n hn).2.1⟩,?_⟩
  let k' n i (x : (PiLp 2 (fun i : Fin n => WithLp 2 (Y (l i.val)))) × (Y (l n))) := h n i x.1 * gaussianColumns σ (z n i) x.2
  let Δ n (s : Finset α) := prefixScore s d (k' n) - prefixScore s d (h n)
  refine sum_lower L δ' _ _ _ (fun n => Δ n univ)
    (fun n i => Δ n (univ.filter fun b => t b = i)) _ _ _ _
    (gaussian_prefix_telescope L d univ z hs) hI
    (fun i => gaussian_prefix_telescope L d (univ.filter fun b => t b = i) z hs) ?_
  exact fun n hn => (hd (l n)).trans (hh n (mem_range.mp hn)).2.2.2

end PriceEntropy

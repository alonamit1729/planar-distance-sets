module

public import Reusable.MeasureTheory.FiniteMajorant

/-!
# Normalization by the squared mass of a marginal

A nonnegative function can be reweighted by one of its own marginals.
The normalizer is the integral of the squared marginal. Coordinates may
be supplied by any measure-preserving map into a product.
-/

public section

namespace MeasureTheory

variable {X T N : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace N]
  {μ : Measure X} {α : Measure T} {β : Measure N} [SFinite α] [SFinite β]
  {e : X → T × N} {ρ : N → ℝ} {c : ℝ}

/-- Weight a nonnegative function by the mass of its section over the first
coordinate. The normalized pullback has integral one. Only almost every section
must be integrable, and no integrability of the unweighted joint function is
needed. -/
theorem MeasurePreserving.integral_mul_snd_marginal_div {w : X → ℝ} {f : T × N → ℝ}
    (he : MeasurePreserving e μ (α.prod β)) (hw : w =ᵐ[μ] f ∘ e)
    (hf : AEStronglyMeasurable f (α.prod β)) (hn : ∀ᵐ z ∂α.prod β, 0 ≤ f z)
    (hi : ∀ᵐ s ∂β, Integrable (fun t => f (t, s)) α)
    (hρ : ρ =ᵐ[β] fun s => ∫ t, f (t, s) ∂α)
    (hc : (∫ s, ρ s ^ 2 ∂β) = c) (hp : 0 < c) :
    (∫ x, w x * ρ (e x).2 / c ∂μ) = 1 := by
  let g (z : T × N) := f z * ρ z.2
  have hm : AEStronglyMeasurable ρ β :=
    hf.prod_swap.integral_prod_right'.congr hρ.symm
  have hg : AEStronglyMeasurable g (α.prod β) :=
    hf.mul (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hg₁ : ∀ᵐ s ∂β, (∫ t, g (t, s) ∂α) = ρ s ^ 2 := by
    filter_upwards [hρ] with s hs
    dsimp only [g]
    rw [integral_mul_const, ← hs, sq]
  have hg₂ : Integrable g (α.prod β) := by
    apply (integrable_prod_iff' hg).mpr
    refine ⟨hi.mono fun s hs => hs.mul_const (ρ s), ?_⟩
    have hsq : Integrable (fun s => ρ s ^ 2) β :=
      Integrable.of_integral_ne_zero (hc.trans_ne hp.ne')
    apply hsq.congr
    have hnn : ∀ᵐ s ∂β, ∀ᵐ t ∂α, 0 ≤ f (t, s) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hn)
    filter_upwards [hρ, hnn, hg₁] with s hs hns hgs
    have hpos : 0 ≤ ρ s := hs.symm ▸ integral_nonneg_of_ae hns
    rw [← hgs]
    exact integral_congr_ae (hns.mono fun t ht =>
      (Real.norm_of_nonneg (mul_nonneg ht hpos)).symm)
  rw [integral_div]
  have h : (∫ x, w x * ρ (e x).2 ∂μ) = ∫ x, g (e x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
    rfl
  rw [h, ← integral_map he.aemeasurable (show AEStronglyMeasurable g (Measure.map e μ) by
    rwa [he.map_eq]), he.map_eq, integral_prod_symm _ hg₂]
  rw [integral_congr_ae hg₁, hc, div_self hp.ne']

/-- The product of a normalized first-coordinate factor and the normalized
square of a second-coordinate factor has integral one in the original space.
This identity also applies to signed first-coordinate factors. -/
theorem MeasurePreserving.integral_fst_mul_snd_sq_div {τ : T → ℝ}
    (he : MeasurePreserving e μ (α.prod β)) (hτ : (∫ t, τ t ∂α) = 1)
    (hc : (∫ s, ρ s ^ 2 ∂β) = c) (hp : 0 < c) :
    (∫ x, τ (e x).1 * ρ (e x).2 ^ 2 / c ∂μ) = 1 := by
  let g (z : T × N) := τ z.1 * ρ z.2 ^ 2
  have hg : (∫ z, g z ∂α.prod β) = c := by
    rw [integral_prod_mul τ (fun s => ρ s ^ 2), hτ, hc, one_mul]
  have hi : Integrable g (Measure.map e μ) := by
    rw [he.map_eq]
    exact Integrable.of_integral_ne_zero (hg.trans_ne hp.ne')
  rw [integral_div]
  change (∫ x, g (e x) ∂μ) / c = 1
  rw [← integral_map he.aemeasurable hi.aestronglyMeasurable, he.map_eq, hg, div_self hp.ne']

/-- A normalized base density combined with normalized conditional sections
gives a normalized joint density. Only the product needs joint measurability
and nonnegativity. -/
theorem integral_prod_mul_of_integral_eq_one {p : T → ℝ} {k : T → N → ℝ}
    (hp : (∫ t, p t ∂α) = 1) (hk : ∀ᵐ t ∂α, (∫ s, k t s ∂β) = 1)
    (hf : AEStronglyMeasurable (fun z : T × N => p z.1 * k z.1 z.2) (α.prod β))
    (hn : ∀ᵐ z ∂α.prod β, 0 ≤ p z.1 * k z.1 z.2) :
    (∫ z, p z.1 * k z.1 z.2 ∂α.prod β) = 1 := by
  have hi := (integrable_prod_of_kernel_majorant (c := 1) hf hn
    (integrable_of_integral_eq_one hp) hk (ae_of_all _ fun z => by simp)).1
  rw [integral_prod _ hi, ← hp]
  apply integral_congr_ae
  filter_upwards [hk] with t ht
  rw [integral_const_mul, ht, mul_one]

end MeasureTheory

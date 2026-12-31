module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Autocorrelations and squared slice integrals

Translation within the first coordinate of a measure-preserving decomposition
relates an integrated autocorrelation to the squared norm of a marginal.
-/

public section

namespace MeasureTheory

variable {T N X : Type*} [MeasurableSpace T] [MeasurableSpace N] [MeasurableSpace X]
  {μ : Measure T} {ν : Measure N} {ρ : Measure X}
  [SFinite μ] [SFinite ν] [AddCommGroup T] [MeasurableAdd T] [μ.IsAddLeftInvariant]
  [Add X] {e : T × N → X} {L : T → X} {w : X → ℝ}

omit [MeasurableSpace N] [MeasurableSpace X] [SFinite μ] in
private theorem translate_slice (h : ∀ t s z, e (t, s) + L z = e (t + z, s)) (t : T) (s : N) :
    (∫ z, w (e (t, s) + L z) ∂μ) = ∫ z, w (e (z, s)) ∂μ := by
  simp_rw [h]
  exact integral_add_left_eq_self (fun z => w (e (z, s))) t

/-- The autocorrelation of a function integrated over a translation subgroup
is the integral of its squared slice integrals in product coordinates. -/
theorem MeasurePreserving.integral_mul_integral_add_eq_integral_sq
    (he : MeasurePreserving e (μ.prod ν) ρ) (hemb : MeasurableEmbedding e)
    (h : ∀ t s z, e (t, s) + L z = e (t + z, s))
    (hi : Integrable (fun y => w y * ∫ z, w (y + L z) ∂μ) ρ) :
    (∫ y, w y * (∫ z, w (y + L z) ∂μ) ∂ρ) =
      ∫ s, (∫ t, w (e (t, s)) ∂μ) ^ 2 ∂ν := by
  let F := fun y => w y * ∫ z, w (y + L z) ∂μ
  rw [← he.integral_comp hemb F, integral_prod_symm (fun z => F (e z)) (he.integrable_comp_of_integrable hi)]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp_rw [F, translate_slice h, integral_mul_const, sq]

omit [SFinite ν] in
/-- The integrated autocorrelation is integrable whenever the function in
product coordinates is continuous and compactly supported. This applies to
continuous, compactly supported functions in the original coordinates if the
change of variables is a homeomorphism. -/
theorem MeasurePreserving.integrable_mul_integral_add
    [TopologicalSpace T] [TopologicalSpace N] [T2Space T] [T2Space N]
    [SecondCountableTopology T] [SecondCountableTopology N]
    [BorelSpace T] [BorelSpace N] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (he : MeasurePreserving e (μ.prod ν) ρ) (hemb : MeasurableEmbedding e)
    (h : ∀ t s z, e (t, s) + L z = e (t + z, s))
    (hw : Continuous (w ∘ e)) (hc : HasCompactSupport (w ∘ e)) :
    Integrable (fun y => w y * ∫ z, w (y + L z) ∂μ) ρ := by
  let F := fun z : (T × N) × T => w (e z.1) * w (e (z.2, z.1.2))
  have hf : Continuous F := (hw.comp continuous_fst).mul
    (hw.comp (continuous_snd.prodMk continuous_fst.snd))
  have hs : HasCompactSupport F := by
    have hk : IsCompact (tsupport (w ∘ e)) := hc
    apply HasCompactSupport.of_support_subset_isCompact (hk.prod (hk.image continuous_fst))
    intro z hz
    have hne := Function.mem_support.mp hz
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    exact ⟨subset_tsupport (w ∘ e) h₁,
      ⟨(z.2, z.1.2), subset_tsupport (w ∘ e) h₂, rfl⟩⟩
  have hi : Integrable F ((μ.prod ν).prod μ) := hf.integrable_of_hasCompactSupport hs
  rw [← he.integrable_comp_emb hemb]
  apply hi.integral_prod_left.congr
  refine ae_of_all _ fun ⟨t, s⟩ => ?_
  simp only [F, integral_const_mul, Function.comp_apply, translate_slice h]

end MeasureTheory
